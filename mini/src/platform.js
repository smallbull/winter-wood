// 微信小游戏适配层。
// 小游戏里没有 window / document / localStorage，这个文件提供同名的替身，
// 由 esbuild 的 inject 把游戏代码、three.js、Rapier 里对这些名字的引用全部换成这里的导出，
// 所以不往全局对象上挂东西，开发者工具和真机走的是同一条路。
/* global wx, GameGlobal, WXWebAssembly */

const G = typeof GameGlobal !== 'undefined' ? GameGlobal : globalThis;

// ── 出错时弹窗，免得真机上只看到黑屏
let failed = false;
function fail(err) {
  // iOS 的 err.stack 只有调用栈、不带报错文字，所以两样都要
  const msg = (err && err.message ? err.message + '\n' : '') + (err && err.stack ? String(err.stack) : err && err.message ? '' : String(err));
  console.error('[冬柴] ' + msg);
  if (failed) return;
  failed = true;
  diag.error = msg; saveDiag();
  try { wx.hideLoading(); } catch (e) { /* 忽略 */ }
  try { wx.showModal({ title: '出错了', content: msg.slice(0, 480), showCancel: false }); } catch (e) { /* 忽略 */ }
}
try { if (wx.onError) wx.onError((e) => fail(e && e.message ? e.message + '\n' + (e.stack || '') : e)); } catch (e) { /* 忽略 */ }
try { if (wx.onUnhandledRejection) wx.onUnhandledRejection((e) => fail(e && e.reason ? e.reason : e)); } catch (e) { /* 忽略 */ }

// ── 诊断信息同时写进用户数据目录的一个小文件（开发者工具的模拟器里它就在本机磁盘上，方便查看）
const diag = { notes: {}, error: null, at: 0 };
let diagTimer = 0;
function flushDiag() {
  diagTimer = 0;
  try {
    diag.at = Date.now();
    wx.getFileSystemManager().writeFile({ filePath: wx.env.USER_DATA_PATH + '/dongchai-diag.json', data: JSON.stringify(diag), encoding: 'utf8', fail() {} });
  } catch (e) { /* 忽略 */ }
}
function saveDiag() { if (!diagTimer) diagTimer = setTimeout(flushDiag, 300); }

// ── 画布：第一次 createCanvas 拿到的是上屏的那块，之后的都是离屏画布
function newCanvas() {
  const c = wx.createCanvas();
  if (!c.style) c.style = {};
  return c;
}
const mainCanvas = newCanvas();

// ── 事件
function emitter() {
  const map = {};
  return {
    add(type, fn) { (map[type] || (map[type] = [])).push(fn); },
    remove(type, fn) { const a = map[type]; if (a) { const i = a.indexOf(fn); if (i >= 0) a.splice(i, 1); } },
    emit(type, ev) { const a = map[type]; if (a) for (const fn of a.slice()) fn(ev); },
  };
}
const canvasEv = emitter(), windowEv = emitter();
mainCanvas.addEventListener = (type, fn) => canvasEv.add(type, fn);
mainCanvas.removeEventListener = (type, fn) => canvasEv.remove(type, fn);
mainCanvas.setPointerCapture = () => {};
mainCanvas.releasePointerCapture = () => {};

// ── 窗口尺寸
function readWin() {
  let i = null;
  try { i = wx.getWindowInfo ? wx.getWindowInfo() : null; } catch (e) { /* 忽略 */ }
  if (!i) i = wx.getSystemInfoSync();
  return i;
}
let win = readWin();
try {
  if (wx.onWindowResize) wx.onWindowResize(() => { win = readWin(); windowEv.emit('resize', { type: 'resize' }); });
} catch (e) { /* 忽略 */ }

// ── 假的 DOM 元素：游戏照常往上面写文字、切 class，HUD 那边读出来画到画布上
class FakeEl {
  constructor(id) {
    this.id = id; this.hidden = false; this.style = {}; this._text = ''; this._cls = {}; this._on = {};
    const cls = this._cls;
    this.classList = {
      add: (c) => { cls[c] = true; },
      remove: (c) => { delete cls[c]; },
      toggle: (c, force) => { const on = force === undefined ? !cls[c] : !!force; if (on) cls[c] = true; else delete cls[c]; return on; },
      contains: (c) => !!cls[c],
    };
  }
  get textContent() { return this._text; }
  set textContent(v) {
    this._text = String(v);
    if (this.id === 'loading' && this._text.indexOf('加载失败') === 0) fail(this._text);
  }
  has(c) { return !!this._cls[c]; }
  addEventListener(type, fn) { (this._on[type] || (this._on[type] = [])).push(fn); }
  removeEventListener() {}
  appendChild(c) { return c; }
  click() { const a = this._on.click; if (a) for (const fn of a.slice()) fn({ type: 'click', preventDefault() {} }); }
}
const els = {};
function el(id) { return els[id] || (els[id] = new FakeEl(id)); }
// 和 index.html 里的初始状态保持一致
el('btn-haul').hidden = true; el('btn-back').hidden = true;
el('row-hauled').hidden = true; el('row-stock').hidden = true;
el('loading').textContent = '生火中…';
el('progress').textContent = '劈柴';
el('hint').textContent = '左右拖动转视角 · 点哪劈哪';
el('btn-mute').textContent = '声音 开';
el('btn-haul').textContent = '开皮卡运走'; el('btn-back').textContent = '回去劈柴';
el('score').textContent = '0'; el('pile').textContent = '0';

// ── 触摸 → pointer 事件。HUD 上的按钮先拦一道
const mini = {
  canvas: mainCanvas,
  notes: diag.notes,
  note(k, v, quiet) { this.notes[k] = v; saveDiag(); if (!quiet) console.log('[冬柴] ' + k + ': ' + v); },
  fail,
  el,
  win: () => win,
  wasmMem: null, wasmBuf0: null,
  // WASM 内存现状：大小、每次取 buffer 是不是同一个对象、最初那块缓冲区在内存增长后有没有被清空
  memInfo() {
    try {
      const m = this.wasmMem, b = m.buffer, b0 = this.wasmBuf0, mb = (n) => (n / 1048576).toFixed(0);
      return mb(b0.byteLength) + '→' + mb(b.byteLength) + 'MB' + (b === m.buffer ? '' : ' · buffer不稳定') + (b0 !== b && b0.byteLength !== 0 ? ' · 旧缓冲未清空' : '');
    } catch (e) { return '读不到'; }
  },
  // 读包里一个用 brotli 压过的文件，返回 ArrayBuffer；读不出来返回 null
  readPacked(name) {
    try { return wx.getFileSystemManager().readCompressedFileSync({ filePath: name, compressionAlgorithm: 'br' }); } catch (e) { console.warn('[冬柴] 读不到 ' + name, e); return null; }
  },
  hitTest: null,      // (x, y) => 按钮对象 | null，由 hud.js 填
  ready() {},         // 由 hud.js 填
  afterRender() {},   // 由 hud.js 填
};

let primary = null, held = null;
const xy = (t) => ({ x: t.clientX !== undefined ? t.clientX : t.pageX, y: t.clientY !== undefined ? t.clientY : t.pageY });
const pe = (type, t) => { const p = xy(t); return { type, clientX: p.x, clientY: p.y, pointerId: 1, pointerType: 'touch', preventDefault() {} }; };
const pick = (e) => { const list = e.changedTouches || e.touches || []; for (let i = 0; i < list.length; i++) if (list[i].identifier === primary) return list[i]; return null; };
wx.onTouchStart((e) => {
  if (primary !== null) return;
  const t = (e.changedTouches || e.touches || [])[0];
  if (!t) return;
  primary = t.identifier;
  const p = xy(t);
  held = mini.hitTest ? mini.hitTest(p.x, p.y) : null;
  if (!held) canvasEv.emit('pointerdown', pe('pointerdown', t));
});
wx.onTouchMove((e) => {
  const t = pick(e);
  if (t && !held) canvasEv.emit('pointermove', pe('pointermove', t));
});
function touchEnd(type) {
  return (e) => {
    const t = pick(e);
    if (!t) return;
    primary = null;
    if (held) {
      const p = xy(t), b = held;
      held = null;
      // 按钮列表每帧重建，所以按 id 比，不按对象比
      const now = type === 'pointerup' && mini.hitTest ? mini.hitTest(p.x, p.y) : null;
      if (now && now.id === b.id) now.tap();
      return;
    }
    canvasEv.emit(type, pe(type, t));
  };
}
wx.onTouchEnd(touchEnd('pointerup'));
wx.onTouchCancel(touchEnd('pointercancel'));

// ── 下面是被注入到整包里的替身 ─────────────────────────────

const T0 = Date.now();
// 小游戏各端 performance.now() 的单位不统一，这里统一成毫秒
export const performance = { now: () => Date.now() - T0 };

const rawRaf = typeof G.requestAnimationFrame === 'function' ? (cb) => G.requestAnimationFrame(cb)
  : typeof mainCanvas.requestAnimationFrame === 'function' ? (cb) => mainCanvas.requestAnimationFrame(cb)
  : (cb) => setTimeout(cb, 16);
export const requestAnimationFrame = (cb) => rawRaf(() => cb(performance.now()));

export const navigator = { userAgent: 'wxgame' };

export const localStorage = {
  getItem(k) { try { const v = wx.getStorageSync(k); return v === '' || v === undefined || v === null ? null : String(v); } catch (e) { return null; } },
  setItem(k, v) { try { wx.setStorageSync(k, String(v)); } catch (e) { /* 忽略 */ } },
  removeItem(k) { try { wx.removeStorageSync(k); } catch (e) { /* 忽略 */ } },
};

export const document = {
  getElementById: el,
  createElement(tag) { return tag === 'canvas' ? newCanvas() : new FakeEl(tag); },
  createElementNS(ns, tag) { return tag === 'canvas' ? newCanvas() : new FakeEl(tag); },
  addEventListener() {}, removeEventListener() {},
  body: new FakeEl('body'), documentElement: new FakeEl('html'),
};

export const window = {
  get innerWidth() { return win.windowWidth; },
  get innerHeight() { return win.windowHeight; },
  get devicePixelRatio() { return win.pixelRatio || 1; },
  addEventListener(type, fn) { windowEv.add(type, fn); },
  removeEventListener(type, fn) { windowEv.remove(type, fn); },
  matchMedia: () => ({ matches: true }),
  AudioContext: wx.createWebAudioContext ? function () { return wx.createWebAudioContext(); } : undefined,
  requestAnimationFrame, performance, document, localStorage, navigator,
};

// Rapier 的胶水代码只用 TextDecoder 读错误信息和版本号；真机上不一定有，补一个最小的
class Utf8Decoder {
  decode(u8) {
    if (!u8) return '';
    let s = '', i = 0;
    const n = u8.length;
    while (i < n) {
      let c = u8[i++];
      if (c >= 0xf0) { c = (((c & 7) << 18) | ((u8[i++] & 63) << 12) | ((u8[i++] & 63) << 6) | (u8[i++] & 63)) - 0x10000; s += String.fromCharCode(0xd800 + (c >> 10)); c = 0xdc00 + (c & 1023); }
      else if (c >= 0xe0) c = ((c & 15) << 12) | ((u8[i++] & 63) << 6) | (u8[i++] & 63);
      else if (c >= 0xc0) c = ((c & 31) << 6) | (u8[i++] & 63);
      s += String.fromCharCode(c);
    }
    return s;
  }
}
export const TextDecoder = typeof G.TextDecoder === 'function' ? G.TextDecoder : Utf8Decoder;

// 小游戏只认 WXWebAssembly.instantiate(包内路径, imports)，不收内存里的字节。
// 构建脚本已经把 Rapier 里内嵌的 base64 换成了 { wasmPath }，在这里转给 WXWebAssembly。
const realWA = G.WebAssembly;
export const WebAssembly = {
  Instance: function () {},
  async instantiate(src, imports) {
    if (src && src.wasmPath) {
      if (typeof WXWebAssembly === 'undefined') throw new Error('这个环境没有 WXWebAssembly');
      const t = Date.now();
      const r = await WXWebAssembly.instantiate(src.wasmPath, imports);
      mini.note('wasmLoad', (Date.now() - t) + 'ms');
      const inst = r && r.instance ? r.instance : r;
      try { const m = inst.exports.memory; mini.wasmMem = m; mini.wasmBuf0 = m.buffer; } catch (e) { /* 忽略 */ }
      return r && r.instance ? r : { instance: r };
    }
    return realWA.instantiate(src, imports);
  },
};

export const __WW_MINI__ = mini;

// 浏览器模拟测试用的口子：真的 wx 上没有 __expose，这行什么都不做
try { if (typeof wx.__expose === 'function') wx.__expose({ mini, window }); } catch (e) { /* 忽略 */ }
