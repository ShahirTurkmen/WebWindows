// Runs one Windows program in a Web Worker: translates it (or loads the
// cached translation), then executes it over a shared memory. Messages to
// the page: {type: 'log' | 'stdout' | 'stderr' | 'screen' | 'exit', ...}.
//
// Windowed programs on Wine draw into the screen the page shares with the
// worker (`display`: its pixels, a frame counter the page polls, and an
// InputRing of keyboard and mouse events); 'screen' tells the page the
// first frame is there.

import { Machine, ProcessExit, GuestFault, hasMemory64, trapsMappable } from '../runtime.mjs';
import { Process } from '../win32.mjs';
import { peArch } from '../pe.mjs';
import { FastTranslator, enableFastMode } from '../fastmode.mjs';
import { filetimeFromMs } from '../wine/syscalls.mjs';
import { WineHost, parsePe, peImports, rebaseImage, recordCase } from '../wine/host.mjs';
import { loadWineUnix } from '../wine/unix.mjs';
import { Display } from '../wine/display.mjs';
import { StatusSampler } from '../wine/status.mjs';
import { InputRing } from '../wine/input-ring.mjs';
import { compileNativeHeap } from '../wine/heap.mjs';
import { startD3D } from '../wine/d3d.mjs';
import { WebGLBridge } from '../wine/webgl.mjs';
import { ringWriter } from '../wine/audio-sink.mjs';
import { compileNativeStrings } from '../wine/strings.mjs';

const log = (text) => postMessage({ type: 'log', text });

async function sha256(bytes) {
  const d = await crypto.subtle.digest('SHA-256', bytes);
  return [...new Uint8Array(d)].map((b) => b.toString(16).padStart(2, '0')).join('');
}

// ---- Cache in the origin private file system --------------------------------

// Wine's address space (the bundle is translated for it, see
// runtime/node/wine-bundle.mjs).
const WINE_GUEST_LIMIT = 0x8000_0000;

async function cacheDir() {
  try {
    const root = await navigator.storage.getDirectory();
    return await root.getDirectoryHandle('wwt-cache', { create: true });
  } catch {
    return null;
  }
}

async function cacheRead(dir, name) {
  if (!dir) return null;
  try {
    const f = await (await dir.getFileHandle(name)).getFile();
    // An interrupted write leaves an empty file: treat it as missing.
    return f.size ? new Uint8Array(await f.arrayBuffer()) : null;
  } catch {
    return null;
  }
}

async function cacheWrite(dir, name, bytes) {
  if (!dir) return;
  const h = await dir.getFileHandle(name, { create: true });
  const w = await h.createWritable();
  await w.write(bytes);
  await w.close();
}

/**
 * Runs the program on translated Wine (Milestone 2): Wine's DLLs come
 * pre-translated in the bundle; the .exe is translated here and cached.
 * 64-bit programs use the x86_64 bundle (Wine's x86_64 DLLs and the wasm64
 * Unix side) on a 64-bit memory; without 64-bit WebAssembly memory (WebKit),
 * its 32-bit-memory variant: the same DLLs below 2 GB, translated for a
 * 32-bit memory, and the Unix side lowered to one.
 */
async function runOnWine({ exeName, exePath, exe, folder, times = {}, argv, ft, abi, dir, key, memTraps, bundleUrl, bundle64Url, bundle64m32Url, memory64, display: shared, debug, unixTrace, d3dCanvas, d3dOffscreen, d3dPort }) {
  const x64 = peArch(exe) === 'x64';
  const mem64 = false;
  const base = new URL(mem64 ? bundle64Url : x64 ? bundle64m32Url : bundleUrl, self.location.href);
  const manifestResponse = await fetch(new URL('manifest.json', base));
  if (x64 && !mem64 && !manifestResponse.ok) {
    // A limit of this site's build, not a bug: no stack trace.
    throw Object.assign(new Error('64-bit programs on Wine need a browser with 64-bit WebAssembly memory (Chrome 133, Firefox 134 or later), or this site\'s 32-bit-memory build of 64-bit Wine, which it does not have'), { plain: true });
  }
  const manifest = await manifestResponse.json();
  if (x64 && !mem64) {
    // A 64-bit .exe prefers 0x1_4000_0000, above the guest region: move it
    // below before translating, so the host maps the translated image as it
    // is instead of relocating and translating it again.
    const info = parsePe(exe);
    if (exeName.toLowerCase() !== "node.exe" && !manifest.dlls[exeName.toLowerCase()]?.wasm && info.imageBase + info.sizeOfImage > 0x8000_0000) exe = rebaseImage(exe, info, 0x40_0000) ?? exe;
  }
  const t0 = performance.now();
  const bytesOf = async (rel) => new Uint8Array(await (await fetch(new URL(rel, base))).arrayBuffer());
  // Wine's Unix side (windowed programs): its layout decides the machine's.
  const unixFiles = manifest.unix && shared
    ? await Promise.all([
        fetch(new URL(manifest.unix.layout, base)).then((r) => r.json()),
        fetch(new URL(manifest.unix.syscalls, base)).then((r) => r.json()),
        Promise.all(Object.entries(manifest.unix.data).map(async ([path, rel]) => [path, await bytesOf(rel)])),
        fetch(new URL(manifest.unix.ntCalls, base)).then((r) => r.json()),
      ])
    : null;
  const files = new Map();
  const compiled = new Map();
  const sys32 = 'c:\\windows\\system32';
  // Direct3D 8/9 and OpenGL programs (imports or LoadLibrary, so by name,
  // in the program or a DLL of its folder: Quake II's OpenGL renderer is
  // ref_gl.dll): they get wined3d's WebGPU backend, OpenGL through
  // opengl32's Direct3D 9. DirectDraw keeps wined3d without 3D. (The
  // backend's bridge serves i386 Wine so far.)
  const names3d = (bytes) => /d3d[89]\.dll|opengl32/i.test(new TextDecoder('latin1').decode(bytes));
  const wantsD3D =
    !x64 &&
    (names3d(exe) || Object.entries(folder).some(([rel, b]) => /\.dll$/i.test(rel) && names3d(b instanceof Uint8Array ? b : new Uint8Array(b))));
  // wined3d's WebGPU backend executes on a render worker of its own, which
  // presents to the page's canvas over the screen. It starts now, loading
  // its core and setting up WebGPU while Wine's DLLs load.
  const d3dStarting =
    manifest.unix && shared && wantsD3D
      ? startD3D(new URL('../wine/d3d-worker.mjs', import.meta.url), log, {
          canvas: d3dCanvas,
          offscreen: d3dOffscreen,
          port: d3dPort,
          onWindow: (w) => postMessage({ type: 'd3d-window', ...w }),
        })
      : null;
  // The optional groups (sound, DirectDraw and Direct3D; networking) only
  // for a program that imports one of their DLLs, itself or in a DLL of its
  // folder (Direct3D also when it names one).
  const groupOf = new Map(Object.entries(manifest.dlls).filter(([, f]) => f.group).map(([n, f]) => [n.toLowerCase(), f.group]));
  const wanted = new Set();
  {
    const local = new Map(Object.entries(folder).map(([rel, b]) => [rel.split('/').pop().toLowerCase(), b]));
    const seen = new Set();
    const visit = (bytes) => {
      let names;
      try {
        names = peImports(bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes));
      } catch {
        return;
      }
      for (const n of names) {
        if (groupOf.has(n)) wanted.add(groupOf.get(n));
        if (local.has(n) && !seen.has(n)) {
          seen.add(n);
          visit(local.get(n));
        }
      }
    };
    visit(exe);
    // And the folder's other DLLs: games load theirs with LoadLibrary
    // (Far Cry's CrySystem.dll imports WININET).
    for (const [name, bytes] of local) if (name.endsWith('.dll') && !seen.has(name)) visit(bytes);
    if (wantsD3D) wanted.add('media');
    // Rich edit is loaded by name (LoadLibrary("RICHED32.DLL")): wanted
    // when the program or a DLL of its folder names it, in ANSI or UTF-16.
    const names = (b) => /riched/i.test(new TextDecoder('latin1').decode(b instanceof Uint8Array ? b : new Uint8Array(b)).replace(/\0/g, ''));
    if (names(exe) || [...local].some(([n, b]) => (n.endsWith('.dll') || n.endsWith('.exe')) && names(b))) wanted.add('richedit');
  }
  await Promise.all([
    ...Object.entries(manifest.dlls).filter(([, f]) => !f.group || wanted.has(f.group)).map(async ([name, f]) => {
      const [pe, mod] = await Promise.all([
        fetch(new URL(f.pe, base)).then((r) => r.arrayBuffer()),
        // Streaming compilation: browsers cache the compiled code by URL.
        WebAssembly.compileStreaming(fetch(new URL(f.wasm, base))),
      ]);
      files.set(`${sys32}\\${name}`, new Uint8Array(pe));
      compiled.set(`${sys32}\\${name}`, mod);
    }),
    ...[...manifest.nls, ...(manifest.system32 ?? [])].map(async (n) => {
      files.set(`${sys32}\\${n}`, new Uint8Array(await (await fetch(new URL(n, base))).arrayBuffer()));
    }),
  ]);
  files.set('c:\\windows\\globalization\\sorting\\sortdefault.nls', files.get(`${sys32}\\sortdefault.nls`));
  log(`loaded Wine ${manifest.wine} (${compiled.size} DLLs) in ${(performance.now() - t0).toFixed(0)} ms`);
  // The chosen folder is C:\app; a program given by URL runs from C:\.
  const caseNames = new Map();
  const fileTimes = new Map();
  for (const [rel, bytes] of Object.entries(folder)) {
    files.set(`c:\\app\\${rel.replaceAll('/', '\\').toLowerCase()}`, new Uint8Array(bytes));
    recordCase(caseNames, `c:\\app\\${rel.replaceAll('/', '\\')}`);
    if (times[rel]) fileTimes.set(`c:\\app\\${rel.replaceAll('/', '\\').toLowerCase()}`, filetimeFromMs(times[rel]));
  }
  const exeWin = exePath ? `C:\\app\\${exePath.replaceAll('/', '\\')}` : `C:\\${exeName}`;
  const exeDos = exeWin.toLowerCase();
  files.set(exeDos, exe);
  const translateTimed = (path, bytes) => {
    const t = performance.now();
    // With bounds traps where the engine maps them: the program and its own
    // DLLs (a game's engine), and Wine's DLLs moved from their base. The
    // bundle's are translated ahead of time, faithfully, for every browser.
    const w = ft.translatePe(bytes, { mem64, guestLimit: WINE_GUEST_LIMIT, memTraps });
    log(`translated ${path} in ${(performance.now() - t).toFixed(0)} ms`);
    return w;
  };
  // The .exe is translated before boot so its cache write completes before
  // the program runs (the worker may be terminated as soon as it exits).
  const wkey = `${key}${x64 && !mem64 ? '-m32' : ''}`;
  const isChunkedNode = false;
  const nodeChunks = isChunkedNode ? await fetch(new URL('node.exe.chunks.json', base)).then((r) => r.json()) : null;
  let exeWasm = nodeChunks ? true : await cacheRead(dir, `${wkey}.wine.wasm`);
  if (exeWasm) {
    log(`loaded cached translation of ${exeDos}`);
  } else {
    exeWasm = translateTimed(exeDos, exe);
    await cacheWrite(dir, `${wkey}.wine.wasm`, exeWasm);
  }
  // By file, too: an assembly's DLL is also installed in C:\windows\winsxs.
  const compiledFor = new Map([...compiled].map(([path, mod]) => [files.get(path), mod]));
  const dllCache = await openDllCache(dir, files, `${wkey.replace(/^[0-9a-f]+-/, '')}-dll`, log);
  const translate = (path, bytes, { rebased, base, original = bytes }) => {
    // The bundle's modules (and the cached .exe) were translated at the
    // image's own base.
    if (!rebased && compiledFor.has(bytes)) return compiledFor.get(bytes);
    if (!rebased && path === exeDos) return chunk0Rec ?? exeWasm;
    // The folder's DLLs, also when moved (a game's DLLs share bases; where
    // each lands is the same from one launch to the next).
    const entry = dllCache.get(original);
    if (entry?.module && entry.base === base) {
      log(`loaded cached translation of ${path}${rebased ? ` (at 0x${base.toString(16)})` : ''}`);
      return entry.module;
    }
    const w = translateTimed(path, bytes);
    entry?.write?.(w, base);
    return w;
  };
  const [layout, win32uNames, dataFiles, ntCalls] = unixFiles ?? [];
  const machine = new Machine({
    abi,
    kernel: ft.kernel({ mem64, code64: mem64 }),
    // x86_64 Wine's DLLs load at 0x1_7000_0000 and up (below 2 GB in the
    // 32-bit-memory bundle).
    ...(mem64 ? { arch: 'x64', mem64: true, guestLimit: 0x2_0000_0000 } : { arch: x64 ? 'x64' : 'x86', guestLimit: WINE_GUEST_LIMIT }),
    ...(layout && { nativeSize: layout.nativeSize, extraSize: layout.extraSize }),
    log,
  });
  await machine.init();
  enableFastMode(machine, ft, { log, memTraps });
  let chunk0Rec = null;
  if (nodeChunks) {
    chunk0Rec = await machine.loadChunked(base, nodeChunks);
  }
  let unix = null;
  let display = null;
  // The last lines the program printed, for status samples.
  const tail = [];
  const keepTail = (bytes) => {
    for (const line of new TextDecoder('latin1').decode(bytes).split('\n')) {
      if (line.trim()) tail.push(line.slice(0, 200));
    }
    if (tail.length > 16) tail.splice(0, tail.length - 16);
  };
  let statusSampler = null;
  if (layout) {
    const ring = new InputRing(shared.input);
    const frame = new Int32Array(shared.frame);
    display = new Display({
      width: shared.width,
      height: shared.height,
      buffer: shared.screen,
      onChange: () => {
        if (Atomics.add(frame, 0, 1) === 0) postMessage({ type: 'screen' });
      },
      inputSource: (d) => ring.drain(d),
      // The page locks the pointer while the program confines the cursor.
      onClip: (rect) => postMessage({ type: 'clip', rect }),
    });
    unix = await loadWineUnix(machine, {
      factory: async () => (await import(new URL(manifest.unix.module, base).href)).default,
      layout,
      dataFiles: new Map(dataFiles),
      display,
      // The program waits: sleep until its timeout or the page's next event.
      wait: (ms) => {
        statusSampler?.tick();
        if (display.hasInput()) return 1;
        ring.wait(ms);
        return display.hasInput() ? 1 : 0;
      },
      stderr: (s) => postMessage({ type: 'stderr', bytes: new TextEncoder().encode(s) }),
      win32uNames,
      ntCalls,
    });
    if (unixTrace) unix.setTrace(unixTrace);
    log(`loaded Wine's Unix side (wineserver, win32u) in ${(performance.now() - t0).toFixed(0)} ms`);
  }
  const d3d = layout && d3dStarting ? await d3dStarting : null;
  const host = new WineHost(machine, {
    translate,
    d3d,
    // OpenGL on a WebGL 2 context of the worker's own, made on first use.
    // ?unixtrace=gl logs every call.
    webgl: typeof OffscreenCanvas === 'function'
      ? new WebGLBridge(log, undefined, String(unixTrace ?? '').split(',').includes('gl'))
      : null,
    debug,
    files,
    caseNames,
    fileTimes,
    argv: [exeWin, ...argv],
    exePath: exeWin,
    stdout: (b) => (keepTail(b), postMessage({ type: 'stdout', bytes: b })),
    stderr: (b) => (keepTail(b), postMessage({ type: 'stderr', bytes: b })),
    unix,
    // The bundle's ntdll uses the native heap when the bundle has it.
    nativeHeap: manifest.heap ? compileNativeHeap(await bytesOf(manifest.heap)) : undefined,
    audioSink: shared?.audio ? ringWriter(shared.audio.buffer, shared.audio.rate) : null,
    // Likewise the native string functions.
    nativeStrings: manifest.strings ? compileNativeStrings(await bytesOf(manifest.strings)) : undefined,
  });
  // The first faults go to stderr with where they happened, so the page's
  // record of the run shows a crash.
  host.traceFaults = 20;
  // Status samples every 2 s (../wine/status.mjs), to the page, which keeps
  // them (window.webwindows.status()) and logs them on the console.
  host.status = statusSampler = new StatusSampler(host, {
    display,
    emit: (status) => postMessage({ type: 'status', status }),
    extra: () => ({ output: tail.slice(-4) }),
  });
  // The program's own files that it writes in C:\app (a game's log.txt), to
  // the page as they change (at most every 2 s, and at the end): the page
  // keeps them with its record of the run, which outlives a hang or crash.
  // The worker runs the program without returning to its event loop, so
  // the writes themselves send them.
  const changed = new Set();
  let sentAt = 0;
  const sendFiles = () => {
    const out = {};
    for (const path of changed) {
      const bytes = files.get(path);
      if (bytes && bytes.length <= 1 << 20) out[path] = new TextDecoder('latin1').decode(bytes.subarray(Math.max(0, bytes.length - (256 << 10))));
    }
    changed.clear();
    sentAt = performance.now();
    if (Object.keys(out).length) postMessage({ type: 'files', files: out });
  };
  host.onFileWrite = (path) => {
    if (!path?.startsWith('c:\\app\\')) return;
    changed.add(path);
    if (performance.now() - sentAt > 2000) sendFiles();
  };
  let r;
  let tr;
  try {
    host.boot(`${sys32}\\ntdll.dll`, exeDos);
    await host.startClock();
    log(`Wine process ready in ${(performance.now() - t0).toFixed(0)} ms; running`);
    tr = performance.now();
    r = host.run();
  } finally {
    dllCache.close();
  }
  sendFiles();
  return { ...r, runMs: performance.now() - tr };
}

/**
 * Translations of the DLLs in the program's folder (a game's engine), cached
 * by content like the .exe's: they take most of a game's start (Far Cry's 27
 * DLLs, 50 s). The program loads them while it runs, synchronously, without
 * returning to the worker's event loop, so everything asynchronous happens
 * here before it starts: each cached translation is read and compiled, and
 * every DLL gets a synchronous file handle that a new translation is written
 * through when the program loads it. A cache file is the base the DLL was
 * translated at (4 bytes, little-endian) and the module; a DLL that lands
 * elsewhere next time is translated again and the file replaced.
 * @returns {{ get(bytes): { module?: WebAssembly.Module, base?: number, write?(wasm, base): void } | undefined, close(): void }}
 */
async function openDllCache(dir, files, suffix, log) {
  const entries = new Map();
  const handles = [];
  // The origin private file system can leave a call unsettled (a file a
  // previous page still holds): each step gives up after a while, and that
  // DLL is translated without the cache this launch.
  const timed = (promise, ms, what) =>
    Promise.race([promise, new Promise((_, reject) => setTimeout(() => reject(new Error(`${what} did not finish in ${ms / 1000} s`)), ms))]);
  if (dir) {
    const t = performance.now();
    let hits = 0;
    await Promise.all(
      [...files]
        .filter(([path]) => path.startsWith('c:\\app\\') && path.endsWith('.dll'))
        .map(async ([path, bytes]) => {
          const name = `${await sha256(bytes)}-${suffix}.wasm`;
          const entry = {};
          const cached = await timed(cacheRead(dir, name), 10000, `reading the cached ${path}`).catch((e) => (log(`DLL cache: ${e.message}`), null));
          if (cached && cached.length > 4) {
            try {
              entry.module = await timed(WebAssembly.compile(cached.subarray(4)), 120000, `compiling the cached ${path}`);
              entry.base = new DataView(cached.buffer, cached.byteOffset).getUint32(0, true);
              hits++;
            } catch (e) {
              // A write cut short: translate it again.
              if (/did not finish/.test(e.message)) log(`DLL cache: ${e.message}`);
            }
          }
          try {
            const opening = dir.getFileHandle(name, { create: true }).then((h) => h.createSyncAccessHandle());
            // One that opens after giving up on it is closed, or it would
            // keep the file locked.
            const handle = await timed(opening, 10000, `opening the cache file of ${path}`).catch((e) => {
              opening.then((h) => h.close(), () => {});
              throw e;
            });
            handles.push(handle);
            entry.write = (w, base) => {
              try {
                const head = new Uint8Array(4);
                new DataView(head.buffer).setUint32(0, base, true);
                handle.truncate(0);
                handle.write(head, { at: 0 });
                handle.write(w, { at: 4 });
                handle.flush();
              } catch (e) {
                log(`could not cache the translation of ${path}: ${e.message}`);
              }
            };
          } catch (e) {
            // Another tab has it open: this launch doesn't write it.
            if (/did not finish/.test(e.message)) log(`DLL cache: ${e.message}`);
          }
          entries.set(bytes, entry);
        }),
    );
    if (entries.size) log(`DLL cache: ${hits} of ${entries.size} of the folder's DLLs translated already (${(performance.now() - t).toFixed(0)} ms)`);
  }
  return {
    get: (bytes) => entries.get(bytes),
    close() {
      for (const h of handles.splice(0)) {
        try {
          h.close();
        } catch {}
      }
    },
  };
}

onmessage = async (e) => {
  const { exeName, exePath, exeBytes, files = {}, times = {}, argv = [], translatorUrl, guestLimitMB = 512, noCache, wine, bundleUrl, bundle64Url, bundle64m32Url, display, audio, debug, unixTrace, d3dCanvas, d3dOffscreen, d3dPort } = e.data;
  // The page tests for 64-bit WebAssembly memory once (hasMemory64).
  const memory64 = e.data.memory64 ?? hasMemory64();
  // Bounds traps instead of memory checks where this engine's stack traces
  // locate a trap (docs/memory-traps.md), unless the page says otherwise.
  const memTraps = e.data.memTraps ?? trapsMappable();
  log(`memory checks: ${memTraps ? 'bounds traps' : 'faithful'}`);
  const enc = new TextEncoder();
  try {
    const t0 = performance.now();
    const translatorBytes = await (await fetch(translatorUrl)).arrayBuffer();
    const ft = await FastTranslator.load(translatorBytes);
    const abi = ft.abi();
    const exe = new Uint8Array(exeBytes);
    // Cached translations belong to the translator that made them, not only
    // to its ABI: a fix in code generation keeps the ABI.
    const translatorId = (await sha256(new Uint8Array(translatorBytes))).slice(0, 12);
    const key = `${await sha256(exe)}-abi${abi.version}-t${translatorId}-g${guestLimitMB}${memTraps ? '-traps' : ''}`;
    const dir = noCache ? null : await cacheDir();
    if (wine) {
      const r = await runOnWine({ exeName, exePath, exe, folder: files, times, argv, ft, abi, dir, key, memTraps, bundleUrl, bundle64Url, bundle64m32Url, memory64, display: display && { ...display, audio }, debug, unixTrace, d3dCanvas, d3dOffscreen, d3dPort });
      if (r.error) postMessage({ type: 'stderr', bytes: enc.encode(`\n*** ${r.error.message}\n`) });
      postMessage({ type: 'exit', code: r.error ? null : r.exitCode, translated: false, runMs: r.runMs, wine: true });
      return;
    }
    // 64-bit programs run on a 64-bit (memory64) memory where the browser
    // has one (Chrome 133, Firefox 134), otherwise below 4 GB in a 32-bit
    // memory.
    const arch = peArch(exe);
    const mem64 = arch === 'x64' && memory64;
    if (arch === 'x64') log(mem64 ? '64-bit program: 64-bit WebAssembly memory' : '64-bit program: this browser has no 64-bit WebAssembly memory; running it below 4 GB');
    // 64-bit images load at their preferred bases (0x1_4000_0000 for an
    // .exe) on a 64-bit memory, so its guest region is 8 GB; on a 32-bit one
    // they fold to 1 GB and up, and the region is at least 2 GB.
    const limitMB = arch === 'x64' ? Math.max(guestLimitMB, mem64 ? 8192 : 2048) : guestLimitMB;
    const mkey = `${key}${mem64 ? '-m64' : ''}${limitMB !== guestLimitMB ? `-g${limitMB}` : ''}`;
    // The profile lists code found at run time on earlier launches (as
    // float64s: 64-bit code addresses are above 4 GB). Images load at other
    // bases on the two memories, so each has its own.
    const profileBytes = await cacheRead(dir, `${mkey}.profile`);
    const profile = profileBytes ? [...new Float64Array(profileBytes.buffer)] : [];
    let wasm = await cacheRead(dir, `${mkey}.wasm`);
    let translated = false;
    if (!wasm) {
      const t = performance.now();
      wasm = ft.translatePe(exe, { profile, mem64, guestLimit: limitMB * 1024 * 1024, memTraps });
      if (!wasm.length) throw new Error('translation failed');
      translated = true;
      log(`translated ${exeName} in ${(performance.now() - t).toFixed(0)} ms (${(wasm.length / 1024).toFixed(0)} KB${profile.length ? `, ${profile.length} profiled entries` : ''})`);
      await cacheWrite(dir, `${mkey}.wasm`, wasm);
    } else {
      log(`loaded cached translation of ${exeName} (${(wasm.length / 1024).toFixed(0)} KB)`);
    }

    const code64 = arch === 'x64' && mem64;
    const machine = new Machine({ abi, kernel: ft.kernel({ mem64, code64 }), arch, mem64, guestLimit: limitMB * 1024 * 1024, log });
    await machine.init();
    enableFastMode(machine, ft, { log, memTraps });
    const mod = await machine.loadModule(wasm, exeName);
    const fileMap = new Map(Object.entries(files).map(([k, v]) => [k.toLowerCase(), new Uint8Array(v)]));
    const proc = new Process(machine, {
      argv: [exeName, ...argv],
      stdout: (b) => postMessage({ type: 'stdout', bytes: b }),
      stderr: (b) => postMessage({ type: 'stderr', bytes: b }),
      files: fileMap,
    });
    proc.load(exe, mod.meta.image);
    log(`ready in ${(performance.now() - t0).toFixed(0)} ms; running`);
    let exitCode;
    let error = null;
    const tr = performance.now();
    try {
      exitCode = proc.start();
    } catch (err) {
      if (err instanceof ProcessExit) exitCode = err.exitCode;
      else error = err;
    }
    const runMs = performance.now() - tr;
    // Fold code found at run time into the next ahead-of-time pass.
    if (machine.profile.size) {
      const all = new Set([...profile, ...machine.profile]);
      await cacheWrite(dir, `${mkey}.profile`, new Uint8Array(Float64Array.from(all).buffer));
      if (dir && all.size > profile.length) {
        try {
          await dir.removeEntry(`${mkey}.wasm`);
        } catch {}
        log(`${machine.profile.size} addresses translated at run time; the next launch includes them`);
      }
    }
    if (error) {
      postMessage({ type: 'stderr', bytes: enc.encode(`\n*** ${error instanceof GuestFault ? 'guest fault' : 'error'}: ${error.message}\n`) });
    }
    postMessage({ type: 'exit', code: error ? null : exitCode, translated, runMs });
  } catch (err) {
    postMessage({ type: 'stderr', bytes: enc.encode(`\n*** ${err.plain ? err.message : (err.stack ?? err)}\n`) });
    postMessage({ type: 'exit', code: null });
  }
};
