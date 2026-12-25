#!/usr/bin/env node
// Universal WebWindows .wasm splitter: splits any wwt-translated .wasm into
// ~45 MB chunks so browsers never hit V8 renderer memory limits during compilation.
import fs from 'node:fs';
import path from 'node:path';

const inputPath = process.argv[2];
const maxChunkMB = Number(process.argv[3] ?? 45);
if (!inputPath) {
  console.error('Usage: node tools/split-wasm.mjs <file.wasm> [chunkSizeMB=45]');
  process.exit(1);
}

const buf = fs.readFileSync(inputPath);

function readVarU(b, st) {
  let res = 0, shift = 0;
  while (true) {
    const byte = b[st.p++];
    res |= (byte & 0x7f) << shift;
    if (!(byte & 0x80)) return res >>> 0;
    shift += 7;
  }
}
function readVarS(b, st) {
  let res = 0, shift = 0, byte;
  do {
    byte = b[st.p++];
    res |= (byte & 0x7f) << shift;
    shift += 7;
  } while (byte & 0x80);
  if (shift < 32 && (byte & 0x40)) res |= (~0 << shift);
  return res;
}
function writeVarU(n) {
  const out = [];
  do {
    let b = n & 0x7f;
    n >>>= 7;
    if (n) b |= 0x80;
    out.push(b);
  } while (n);
  return Buffer.from(out);
}
function makeSection(id, payload) {
  return Buffer.concat([Buffer.from([id]), writeVarU(payload.length), payload]);
}
function makeCustom(name, data) {
  const nb = Buffer.from(name, 'utf8');
  return makeSection(0, Buffer.concat([writeVarU(nb.length), nb, data]));
}

// 1. Parse top-level sections
const secs = new Map();
const customSecs = new Map();
{
  const st = { p: 8 };
  while (st.p < buf.length) {
    const id = buf[st.p++];
    const len = readVarU(buf, st);
    const end = st.p + len;
    if (id === 0) {
      const nlen = readVarU(buf, st);
      const cname = buf.subarray(st.p, st.p + nlen).toString('utf8');
      customSecs.set(cname, buf.subarray(st.p + nlen, end));
    } else {
      secs.set(id, buf.subarray(st.p, end));
    }
    st.p = end;
  }
}

// 2. Count imported functions (kind === 0)
let numImports = 0;
if (secs.has(2)) {
  const imp = secs.get(2);
  const st = { p: 0 };
  const count = readVarU(imp, st);
  for (let i = 0; i < count; i++) {
    const mlen = readVarU(imp, st); st.p += mlen;
    const flen = readVarU(imp, st); st.p += flen;
    const kind = imp[st.p++];
    if (kind === 0) { numImports++; readVarU(imp, st); }
    else if (kind === 1) { st.p++; const f = imp[st.p++]; readVarU(imp, st); if (f & 1) readVarU(imp, st); }
    else if (kind === 2) { const f = imp[st.p++]; readVarU(imp, st); if (f & 1) readVarU(imp, st); }
    else if (kind === 3) { st.p += 2; }
  }
}

// 3. Parse Function (3) & Code (10)
const fnBuf = secs.get(3);
const fnSt = { p: 0 };
const totalDef = readVarU(fnBuf, fnSt);
const typeIndices = new Uint32Array(totalDef);
for (let i = 0; i < totalDef; i++) typeIndices[i] = readVarU(fnBuf, fnSt);

const codeBuf = secs.get(10);
const codeSt = { p: 0 };
const codeCount = readVarU(codeBuf, codeSt);
const bodies = new Array(codeCount);
for (let i = 0; i < codeCount; i++) {
  const blen = readVarU(codeBuf, codeSt);
  bodies[i] = codeBuf.subarray(codeSt.p, codeSt.p + blen);
  codeSt.p += blen;
}

// 4. Parse Elem (9)
const elemBuf = secs.get(9);
const eSt = { p: 0 };
const segCount = readVarU(elemBuf, eSt);
if (segCount !== 1) throw new Error(`Expected 1 Elem segment, got ${segCount}`);
const elemFlags = readVarU(elemBuf, eSt);
if (elemFlags === 2) readVarU(elemBuf, eSt);
while (elemBuf[eSt.p++] !== 0x0b) {}
if (elemFlags === 2) eSt.p++;
const elemCount = readVarU(elemBuf, eSt);
const elemFuncIdx = new Uint32Array(elemCount);
for (let i = 0; i < elemCount; i++) elemFuncIdx[i] = readVarU(elemBuf, eSt);

const is64 = customSecs.has('wwt.funcs64');
const wfBuf = customSecs.get(is64 ? 'wwt.funcs64' : 'wwt.funcs');
const wfCount = wfBuf.readUInt32LE(0);
const wfStride = is64 ? 8 : 4;
const wfAligned = Buffer.from(wfBuf.subarray(4, 4 + wfCount * wfStride));

if (wfCount !== elemCount) throw new Error(`Mismatch: wwt.funcs=${wfCount}, Elem=${elemCount}`);

const inElem = new Set(elemFuncIdx);
const helperDefIndices = [];
for (let d = 0; d < totalDef; d++) {
  if (!inElem.has(numImports + d)) helperDefIndices.push(d);
}

function scanOrRemap(body, remapFn) {
  const st = { p: 0 };
  const groups = readVarU(body, st);
  for (let g = 0; g < groups; g++) { readVarU(body, st); st.p++; }
  const out = remapFn ? [] : null;
  let lastCopy = 0;
  let changed = false;

  while (st.p < body.length) {
    const op = body[st.p++];
    if (op === 0x10 || op === 0x12 || op === 0xd2) { // call, return_call, ref.func
      const idxPos = st.p;
      const oldIdx = readVarU(body, st);
      if (remapFn) {
        const newIdx = remapFn(oldIdx);
        if (newIdx !== oldIdx) {
          out.push(body.subarray(lastCopy, idxPos), writeVarU(newIdx));
          lastCopy = st.p;
          changed = true;
        }
      }
    } else if (op === 0x11 || op === 0x13) { // call_indirect, return_call_indirect
      readVarU(body, st); readVarU(body, st);
    } else if (op === 0x02 || op === 0x03 || op === 0x04) { // block, loop, if
      const b = body[st.p];
      if (b === 0x40 || (b >= 0x70 && b <= 0x7f)) st.p++;
      else readVarS(body, st);
    } else if (op === 0x0c || op === 0x0d || op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 || op === 0x24 || op === 0x25 || op === 0x26 || op === 0xd0) {
      readVarU(body, st);
    } else if (op === 0x41 || op === 0x42) { // i32.const, i64.const
      readVarS(body, st);
    } else if (op === 0x43) { // f32.const
      st.p += 4;
    } else if (op === 0x44) { // f64.const
      st.p += 8;
    } else if (op === 0x0e) { // br_table
      const cnt = readVarU(body, st);
      for (let k = 0; k <= cnt; k++) readVarU(body, st);
    } else if (op === 0x1c) { // select t*
      const cnt = readVarU(body, st);
      st.p += cnt;
    } else if (op >= 0x28 && op <= 0x3e) { // memory load/store
      readVarU(body, st); readVarU(body, st);
    } else if (op === 0x3f || op === 0x40) { // memory.size, memory.grow
      readVarU(body, st);
    } else if (op === 0xfc) { // misc / bulk-memory / saturating-trunc
      const sub = readVarU(body, st);
      if (sub === 8 || sub === 10 || sub === 12 || sub === 14) { readVarU(body, st); readVarU(body, st); }
      else if (sub === 9 || sub === 11 || sub === 13 || sub === 15 || sub === 16 || sub === 17) { readVarU(body, st); }
    } else if (op === 0xfd) { // SIMD 128-bit
      const sub = readVarU(body, st);
      if ((sub >= 0 && sub <= 11) || (sub >= 92 && sub <= 93)) { readVarU(body, st); readVarU(body, st); }
      else if (sub === 12 || sub === 13) { st.p += 16; }
      else if (sub >= 21 && sub <= 34) { st.p += 1; }
      else if (sub >= 84 && sub <= 91) { readVarU(body, st); readVarU(body, st); st.p += 1; }
    } else if (op === 0xfe) { // threads / atomics
      const sub = readVarU(body, st);
      if (sub === 0x03) { readVarU(body, st); }
      else { readVarU(body, st); readVarU(body, st); }
    }
  }
  if (!remapFn || !changed) return body;
  out.push(body.subarray(lastCopy));
  return Buffer.concat(out);
}

const TARGET_BYTES = maxChunkMB * 1024 * 1024;
const ranges = [];
let start = 0;
while (start < wfCount) {
  let end = start;
  let bytes = 0;
  while (end < wfCount && (bytes < TARGET_BYTES || end === start)) {
    const defIdx = elemFuncIdx[end] - numImports;
    if (defIdx >= 0 && defIdx < bodies.length) bytes += bodies[defIdx].length;
    end++;
  }
  ranges.push([start, end]);
  start = end;
}

const ownerChunk = new Map();
ranges.forEach(([s, e], cIdx) => {
  for (let i = s; i < e; i++) ownerChunk.set(elemFuncIdx[i], cIdx);
});

const chunkImports = ranges.map(() => new Set());
const chunkExports = ranges.map(() => new Set());

ranges.forEach(([s, e], cIdx) => {
  const localSet = new Set();
  for (let i = 0; i < numImports; i++) localSet.add(i);
  for (const h of helperDefIndices) localSet.add(numImports + h);
  for (let i = s; i < e; i++) localSet.add(elemFuncIdx[i]);

  const checkBody = (body) => {
    scanOrRemap(body, (callee) => {
      if (!localSet.has(callee) && ownerChunk.has(callee)) {
        chunkImports[cIdx].add(callee);
        chunkExports[ownerChunk.get(callee)].add(callee);
      }
      return callee;
    });
  };
  for (const h of helperDefIndices) checkBody(bodies[h]);
  for (let i = s; i < e; i++) {
    const defIdx = elemFuncIdx[i] - numImports;
    if (defIdx >= 0) checkBody(bodies[defIdx]);
  }
});

const dir = path.dirname(inputPath);
const baseName = path.basename(inputPath, '.wasm');
const manifest = [];

ranges.forEach(([s, e], cIdx) => {
  const count = e - s;
  const extraImps = [...chunkImports[cIdx]];
  const totalImps = numImports + extraImps.length;

  const remap = new Map();
  for (let i = 0; i < numImports; i++) remap.set(i, i);
  extraImps.forEach((oldIdx, k) => remap.set(oldIdx, numImports + k));

  let nextDef = 0;
  for (const h of helperDefIndices) remap.set(numImports + h, totalImps + nextDef++);
  for (let i = s; i < e; i++) {
    const oldIdx = elemFuncIdx[i];
    if (oldIdx >= numImports && !remap.has(oldIdx)) {
      remap.set(oldIdx, totalImps + nextDef++);
    }
  }

  const origImp = secs.get(2);
  const impSt = { p: 0 };
  const origImpCount = readVarU(origImp, impSt);
  const impParts = [writeVarU(origImpCount + extraImps.length), origImp.subarray(impSt.p)];
  for (const oldIdx of extraImps) {
    const typeIdx = typeIndices[oldIdx - numImports];
    const modName = Buffer.from('chunk', 'utf8');
    const fldName = Buffer.from(`f_${oldIdx}`, 'utf8');
    impParts.push(writeVarU(modName.length), modName, writeVarU(fldName.length), fldName, Buffer.from([0x00]), writeVarU(typeIdx));
  }

  const fnParts = [writeVarU(nextDef)];
  const codeParts = [writeVarU(nextDef)];
  for (const h of helperDefIndices) {
    fnParts.push(writeVarU(typeIndices[h]));
    const b = scanOrRemap(bodies[h], (x) => remap.get(x) ?? x);
    codeParts.push(writeVarU(b.length), b);
  }
  const emittedDef = new Set(helperDefIndices);
  for (let i = s; i < e; i++) {
    const defIdx = elemFuncIdx[i] - numImports;
    if (defIdx >= 0 && !emittedDef.has(defIdx)) {
      emittedDef.add(defIdx);
      fnParts.push(writeVarU(typeIndices[defIdx]));
      const b = scanOrRemap(bodies[defIdx], (x) => remap.get(x) ?? x);
      codeParts.push(writeVarU(b.length), b);
    }
  }

  const exps = [...chunkExports[cIdx]];
  const expParts = exps.length ? [writeVarU(exps.length)] : null;
  for (const oldIdx of exps) {
    const ename = Buffer.from(`f_${oldIdx}`, 'utf8');
    expParts.push(writeVarU(ename.length), ename, Buffer.from([0x00]), writeVarU(remap.get(oldIdx)));
  }

  const elemParts = [writeVarU(1)];
  if (elemFlags === 2) elemParts.push(Buffer.from([0x02, 0x00, 0x23, 0x00, 0x0b, 0x00]));
  else elemParts.push(Buffer.from([0x00, 0x23, 0x00, 0x0b]));
  elemParts.push(writeVarU(count));
  for (let i = s; i < e; i++) elemParts.push(writeVarU(remap.get(elemFuncIdx[i])));

  const wfOut = Buffer.allocUnsafe(4 + count * wfStride);
  wfOut.writeUInt32LE(count, 0);
  wfAligned.subarray(s * wfStride, e * wfStride).copy(wfOut, 4);

  const outParts = [
    Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]),
    makeSection(1, secs.get(1)),
    makeSection(2, Buffer.concat(impParts)),
    makeSection(3, Buffer.concat(fnParts)),
  ];
  if (expParts) outParts.push(makeSection(7, Buffer.concat(expParts)));
  outParts.push(
    makeSection(9, Buffer.concat(elemParts)),
    makeSection(10, Buffer.concat(codeParts)),
    makeCustom(is64 ? 'wwt.funcs64' : 'wwt.funcs', wfOut),
    makeCustom('wwt.meta', customSecs.get('wwt.meta')),
  );
  if (cIdx === 0 && customSecs.has('wwt.residue')) {
    outParts.push(makeCustom('wwt.residue', customSecs.get('wwt.residue')));
  }

  const fname = `${baseName}.${cIdx}.wasm`;
  const outBuf = Buffer.concat(outParts);
  fs.writeFileSync(path.join(dir, fname), outBuf);
  manifest.push({
    file: fname,
    funcs: count,
    mb: (outBuf.length / 1048576).toFixed(1),
    imports: extraImps.map((x) => `f_${x}`),
    exports: exps.map((x) => `f_${x}`),
  });
});

fs.writeFileSync(path.join(dir, `${baseName}.chunks.json`), JSON.stringify(manifest, null, 2));
console.log(`Split ${path.basename(inputPath)} into ${manifest.length} universal chunks:`);
console.table(manifest.map(({ file, funcs, mb, imports, exports }) => ({ file, funcs, mb, crossImports: imports.length, crossExports: exports.length })));
