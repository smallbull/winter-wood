// 小游戏里的 HUD：没有 DOM，所以把文字和按钮画进几块小画布，贴成纹理叠在 3D 画面上。
// 另外带一块诊断面板（帧率、最慢帧、机型、WebGL / WASM / 音频状态），这次验证主要看它。
/* global wx */
import * as THREE from 'three';
import { __WW_MINI__ as mini } from './platform.js';

// 调试包 true；node mini/build.mjs --release 出的发布包 false：不跑自动对比测试，诊断面板只剩一行画质开关
const DEBUG = __WW_DEBUG__;
const EMBER = '#ffb066', INK = '#fff4e2', DIM = 'rgba(255,244,226,0.72)';
const FONT = (w, px) => `${w} ${px}px sans-serif`;

let W = 0, H = 0, S = 1, safeTop = 20, safeBottom = 0;
let ctx3 = null;           // main.js 交过来的 { renderer, composer, bloom, scene, setPixelRatio }
const scene = new THREE.Scene();
const cam = new THREE.OrthographicCamera(0, 1, 1, 0, -1, 1);
const panels = [];
const buttons = [];        // 当前可点的区域 { x, y, w, h, tap }

function panel(order) {
  const canvas = document.createElement('canvas');
  const g = canvas.getContext('2d');
  const tex = new THREE.CanvasTexture(canvas);
  tex.colorSpace = THREE.SRGBColorSpace; tex.generateMipmaps = false; tex.minFilter = THREE.LinearFilter;
  const mat = new THREE.MeshBasicMaterial({ map: tex, transparent: true, depthTest: false, depthWrite: false, toneMapped: false, fog: false });
  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), mat);
  mesh.frustumCulled = false; mesh.renderOrder = order; mesh.visible = false;
  scene.add(mesh);
  const p = {
    canvas, g, tex, mesh, w: 0, h: 0, x: 0, y: 0, key: null,
    size(w, h) {
      if (w === p.w && h === p.h) return;
      p.w = w; p.h = h; canvas.width = Math.ceil(w * S); canvas.height = Math.ceil(h * S);
      mesh.scale.set(w, h, 1); p.key = null; p.place(p.x, p.y);
      tex.dispose();
    },
    place(x, y) { p.x = x; p.y = y; mesh.position.set(x + p.w / 2, H - y - p.h / 2, 0); },
    // key 没变就不重画、不重传纹理
    draw(key, fn) {
      if (key === p.key) return;
      p.key = key;
      g.setTransform(1, 0, 0, 1, 0, 0); g.clearRect(0, 0, canvas.width, canvas.height);
      g.setTransform(S, 0, 0, S, 0, 0);
      fn(g);
      tex.needsUpdate = true;
    },
  };
  panels.push(p);
  return p;
}

function text(g, str, x, y, font, color, align) {
  g.font = font; g.textAlign = align || 'left'; g.textBaseline = 'alphabetic';
  g.lineJoin = 'round'; g.lineWidth = 3; g.strokeStyle = 'rgba(8,10,26,0.6)';
  g.strokeText(str, x, y);
  g.fillStyle = color; g.fillText(str, x, y);
}
function rrect(g, x, y, w, h, r) {
  g.beginPath();
  g.moveTo(x + r, y); g.lineTo(x + w - r, y); g.arc(x + w - r, y + r, r, -Math.PI / 2, 0);
  g.lineTo(x + w, y + h - r); g.arc(x + w - r, y + h - r, r, 0, Math.PI / 2);
  g.lineTo(x + r, y + h); g.arc(x + r, y + h - r, r, Math.PI / 2, Math.PI);
  g.lineTo(x, y + r); g.arc(x + r, y + r, r, Math.PI, Math.PI * 1.5);
  g.closePath();
}

const info = panel(10), diag = panel(10), bar = panel(10), toast = panel(11), maxTag = panel(11);
const fade = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.MeshBasicMaterial({ color: 0x05060f, transparent: true, opacity: 0, depthTest: false, depthWrite: false, toneMapped: false, fog: false }));
fade.frustumCulled = false; fade.renderOrder = 5; fade.visible = false; scene.add(fade);

function layout() {
  const win = mini.win();
  W = win.windowWidth; H = win.windowHeight;
  S = Math.min(win.pixelRatio || 1, 2);
  const sa = win.safeArea;
  safeTop = sa && sa.top > 0 ? sa.top : 20;
  safeBottom = sa && sa.bottom > 0 ? Math.max(0, H - sa.bottom) : 0;
  cam.left = 0; cam.right = W; cam.top = H; cam.bottom = 0; cam.updateProjectionMatrix();
  fade.scale.set(W, H, 1); fade.position.set(W / 2, H / 2, 0);
  for (const p of panels) { p.w = 0; p.h = 0; }
  info.size(190, 136); info.place(14, safeTop + 6);
  if (DEBUG) diag.size(W - 28, 174); else diag.size(150, 26);   // 发布包里只留一行画质开关
  diag.place(14, safeTop + 6 + 136 + 6);
  bar.size(W, 96); bar.place(0, H - safeBottom - 96 - 10);
  toast.size(Math.min(W - 40, 320), 40); toast.place((W - toast.w) / 2, H * 0.36);
  maxTag.size(70, 34);
}

// ── 画质档：点诊断面板切换，用来看哪一档在这台机器上跑得动
const TIERS = [
  { name: '高', pr: 2, bloom: true, shadow: true },
  { name: '中', pr: 1.5, bloom: false, shadow: true },
  { name: '低', pr: 1, bloom: false, shadow: false },
];
let tier = 0, zone = '';
// 点光源的阴影要把场景朝 6 个方向各画一遍，两盏就是 12 遍，是整帧里最贵的东西。
// 院子的灯只在院子里有用，壁炉的火只在小屋里有用，开车时两盏都照不到镜头前，所以按场景只开用得上的。
const ZONES = { yard: '劈柴', load: '劈柴', drive: '开车', arrive: '开车', hearth: '小屋' };
let outdoor = null;   // 屋外的树和草（都是 InstancedMesh，整批画、没法按距离剔除）
let farLights = null; // 小屋那一带的灯（炉火、落地灯、门廊灯）：离院子一百多米，最远只照 16 米
// 某个场景下每盏灯该是什么样：Map(灯 → { visible, castShadow })。
// applyShadows 照它设灯；main.js 的预热也照它提前把那个场景要用的 shader 编出来，所以两边必须出自同一处。
function lightPlan(z) {
  const on = TIERS[tier].shadow, L = ctx3.lights, plan = new Map();
  if (!outdoor) {
    outdoor = []; farLights = [];
    ctx3.scene.traverse((o) => { if (o.isInstancedMesh && o.visible && !o.userData.indoor) outdoor.push(o); if (o.isLight && o.userData.indoor) farLights.push(o); });
  }
  plan.set(L.moon, { castShadow: on });
  plan.set(L.lamp, { castShadow: on && z === '劈柴' });
  // 在院子里小屋那几盏灯一点光都照不过来，可只要开着，每个像素就得替每盏灯算一遍
  for (const l of farLights) plan.set(l, { visible: z !== '劈柴', castShadow: false });
  plan.set(L.fire, { visible: z !== '劈柴', castShadow: on && z === '小屋' });
  return plan;
}
function applyShadows() {
  if (!ctx3) return;
  const on = TIERS[tier].shadow, L = ctx3.lights;
  for (const [l, want] of lightPlan(zone)) { if (want.visible !== undefined) l.visible = want.visible; l.castShadow = want.castShadow; }
  // 在屋里看不到屋外的树和草，但不藏起来的话，每盏灯的阴影都要把它们再画一遍
  for (const o of outdoor) o.visible = zone !== '小屋';
  // 院子里两盏灯的阴影贴图轮流重画（见 shadowPace）；其他场景照常每帧画。刚切过来的头一帧两张都画
  const pace = on && zone === '劈柴';
  L.moon.shadow.autoUpdate = L.lamp.shadow.autoUpdate = !pace;
  L.moon.shadow.needsUpdate = L.lamp.shadow.needsUpdate = true; paceHold = true;
  // 屋里月光的影子是死的（整间屋压在屋顶的影子底下，位置也不动），进屋画过半秒就冻住，不再每帧重画
  moonFreezeAt = zone === '小屋' ? performance.now() + 500 : 0;
}
let moonFreezeAt = 0;
function moonFreeze(now) {
  if (moonFreezeAt && now > moonFreezeAt) { ctx3.lights.moon.shadow.autoUpdate = false; moonFreezeAt = 0; }
}
// 院子里重画阴影贴图是最贵的一步（近处的树枝一层叠一层，月光画一遍、马灯朝六个方向各画一遍）。
// 改成一帧只画一盏灯的：月光、马灯轮流，各自每两帧更新一次。代价是动得快的东西，影子最多晚一帧。
let paceFlip = false, paceHold = false;
function shadowPace() {
  if (zone !== '劈柴' || !TIERS[tier].shadow) return;
  if (paceHold) { paceHold = false; return; }
  const L = ctx3.lights;
  paceFlip = !paceFlip;
  L.moon.shadow.needsUpdate = paceFlip; L.lamp.shadow.needsUpdate = !paceFlip;
}

// ── 自动对比测试：进一个场景几秒后，轮流关掉一样东西各跑一小段，量出各自的帧率。
// 只在“高”画质下跑；跑到一半离开场景，下次回来接着跑。
// 发布包（node mini/build.mjs --release）里不跑：它会自己停音、关阴影、降分辨率，只该在调试时出现
const TESTS = [
  ['原样', () => {}, () => {}],
  // audioHold：停着的这两秒里点屏幕既不许把音频叫醒、也不许新建，不然这一项就白测了
  // 第四项：量完时核对这一项是不是真生效了。暂停失败、或者压根还没有音频时，量到的其实是“原样”，结果后面打个问号
  ['停音', () => { mini.audioHold = true; if (mini.audioCtl) mini.audioCtl('suspend'); }, () => { mini.audioHold = false; if (mini.audioCtl) mini.audioCtl('resume'); },
    () => { const a = mini.actx; return !!a && a.state === 'suspended'; }],
  ['无点影', () => { ctx3.lights.lamp.castShadow = ctx3.lights.fire.castShadow = false; }, () => applyShadows()],
  ['无影', () => { const L = ctx3.lights; L.moon.castShadow = L.lamp.castShadow = L.fire.castShadow = false; }, () => applyShadows()],
  ['无泛光', () => { ctx3.bloom.enabled = false; }, () => { ctx3.bloom.enabled = TIERS[tier].bloom; }],
  ['1倍', () => { ctx3.setPixelRatio(1); }, () => { ctx3.setPixelRatio(Math.min(mini.win().pixelRatio || 1, TIERS[tier].pr)); }],
];
const testBad = {};    // 场景 → { 第几项: true }，那一项没真生效
const testRes = {};    // 场景 → 已测出的帧率数组
let test = null, zoneSince = 0;
// 开关某一项时出错只记一笔。先清状态再还原，不然还原那一步一抛异常，自测就卡在这一项上每帧重抛
function testRun(i, k) { try { TESTS[i][k](); } catch (e) { mini.note('自测出错', TESTS[i][0] + '：' + (e && e.message ? e.message : e)); } }
function testStop() { if (test) { const i = test.i; test = null; testRun(i, 2); } }
function testStep(now) {
  if (!DEBUG || !ctx3 || !zone) return;
  if (!test) {
    const done = testRes[zone] || (testRes[zone] = []);
    if (tier !== 0 || done.length >= TESTS.length || now < zoneSince + 1500) return;
    test = { zone, i: done.length, warm: now + 500, end: now + 2000, t0: 0, n: 0 };
    testRun(test.i, 1);
    return;
  }
  if (test.zone !== zone || tier !== 0) { testStop(); return; }
  if (now < test.warm) return;
  if (!test.t0) { test.t0 = now; test.n = 0; return; }
  test.n++;
  if (now < test.end) return;
  let took = true;
  try { const chk = TESTS[test.i][3]; if (chk) took = !!chk(); } catch (e) { took = false; }
  if (!took) (testBad[zone] || (testBad[zone] = {}))[test.i] = true;
  testRes[zone].push(Math.round(test.n * 1000 / (now - test.t0)));
  testStop();
  mini.note('自测·' + zone, testText(zone));
  zoneSince = now - 1500;   // 紧接着跑下一项
}
function testText(z) {
  const r = testRes[z] || [];
  const bad = testBad[z] || {};
  return r.map((v, i) => TESTS[i][0] + v + (bad[i] ? '?' : '')).join(' ');
}
function applyTier() {
  if (!ctx3) return;
  testStop();
  const t = TIERS[tier], dpr = mini.win().pixelRatio || 1;
  ctx3.setPixelRatio(Math.min(dpr, t.pr));
  ctx3.bloom.enabled = t.bloom;
  applyShadows();
  mini.note('quality', t.name + ' · 像素比 ' + Math.min(dpr, t.pr));
  resetStats();
  for (const k in zoneStat) delete zoneStat[k];
  // 这一档画质下三个场景各自的灯光配置，交给 main.js 在后台慢慢预热（先院子，再开车、小屋）。
  // 院子里画不到小屋，小屋里画不到屋外，各自只预热画得到的那部分；开车一路上两边都会经过
  if (ctx3.warm) ctx3.warm([
    { lights: lightPlan('劈柴'), part: 'outside' },
    { lights: lightPlan('开车') },
    { lights: lightPlan('小屋'), part: 'inside' },
  ]);
}

// ── 帧率统计
let frames = 0, winStart = 0, lastT = 0, worstNow = 0, fps = 0, worst = 0, logAt = 0;
let costNow = '';
const zoneStat = {};   // 当前画质档下，各场景累计的帧数和时间
let zoneSkip = 0;      // 刚切场景的头一秒不计（要编译 shader，会卡一下）
function zoneLine() {
  const parts = [];
  for (const z of ['劈柴', '开车', '小屋']) { const s = zoneStat[z]; if (s && s.ms > 1500) parts.push(z + ' ' + Math.round(s.n * 1000 / s.ms)); }
  return parts.length ? '本档平均 fps：' + parts.join(' · ') : '本档平均 fps：统计中';
}
const worstHist = [];
function resetStats() { frames = 0; winStart = lastT = performance.now(); worstNow = 0; worstHist.length = 0; fps = 0; worst = 0; }
function costLine() {
  const s = zoneStat[zone];
  if (!s || s.n < 20) return '当前场景每帧：统计中';
  const all = s.ms / s.n, js = s.js / s.n, draw = s.draw / s.n;
  return `${zone}每帧 ${all.toFixed(0)}ms = 逻辑 ${js.toFixed(1)} + 提交绘制 ${draw.toFixed(1)} + 其余 ${Math.max(0, all - js - draw).toFixed(0)}`;
}
function tick(jsMs, drawMs) {
  const now = performance.now();
  if (lastT) {
    worstNow = Math.max(worstNow, now - lastT);
    if (now > zoneSkip && zone && !test) { const s = zoneStat[zone] || (zoneStat[zone] = { n: 0, ms: 0, js: 0, draw: 0 }); s.n++; s.ms += now - lastT; s.js += jsMs || 0; s.draw += drawMs || 0; }
  }
  lastT = now; frames++;
  testStep(now);
  if (ctx3) { moonFreeze(now); shadowPace(); }
  if (now - winStart >= 500) {
    fps = Math.round(frames * 1000 / (now - winStart));
    worstHist.push(worstNow); if (worstHist.length > 4) worstHist.shift();
    worst = Math.round(Math.max.apply(null, worstHist));
    frames = 0; winStart = now; worstNow = 0; costNow = costLine();
    mini.note('perf', `${fps} fps · 最慢帧 ${worst}ms · 画质 ${TIERS[tier].name} · ${zoneLine()} · ${costLine()}`, true);
    if (now - logAt > 5000) { logAt = now; console.log(`[冬柴] ${fps} fps · 最慢帧 ${worst}ms · 画质 ${TIERS[tier].name}`); }
  }
}

let device = '';
function readDevice() {
  let d = null, b = null;
  try { d = wx.getDeviceInfo ? wx.getDeviceInfo() : null; } catch (e) { /* 忽略 */ }
  try { b = wx.getAppBaseInfo ? wx.getAppBaseInfo() : null; } catch (e) { /* 忽略 */ }
  let s = null;
  if (!d || !b) { try { s = wx.getSystemInfoSync(); } catch (e) { s = {}; } }
  const model = (d || s).model || '?', sys = (d || s).system || '?', sdk = (b || s).SDKVersion || '?';
  const bench = (d || s).benchmarkLevel;
  device = `${model} · ${sys} · 基础库 ${sdk}` + (bench !== undefined && bench >= 0 ? ` · 性能分 ${bench}` : '');
  mini.note('device', device);
}

mini.ready = (c) => {
  ctx3 = c; mini.ctx = c;
  try { wx.hideLoading(); } catch (e) { /* 忽略 */ }
  layout();
  readDevice();
  const gl = c.renderer.getContext();
  let ver = '?';
  try { ver = String(gl.getParameter(gl.VERSION)); } catch (e) { /* 忽略 */ }
  const ext = c.renderer.extensions;
  mini.note('gl', ver.slice(0, 40) + (ext.has('EXT_color_buffer_float') ? '' : ext.has('EXT_color_buffer_half_float') ? ' · 仅半浮点' : ' · 无浮点缓冲'));
  readyAt = performance.now();
  mini.note('boot', (readyAt / 1000).toFixed(1) + 's');
  // 手机上省显存读写的两处（网页版不动）：
  // 马灯阴影贴图每面 1024 → 512，模糊半径跟着减半，影子边缘虚的宽度不变
  c.lights.lamp.shadow.mapSize.set(512, 512); c.lights.lamp.shadow.radius = 2;
  // 抗锯齿 4 倍 → 2 倍：这张缓冲每帧都要整张存下来再合并，4 倍时是最大的一笔显存流量
  for (const rt of [c.composer.renderTarget1, c.composer.renderTarget2]) { rt.samples = 2; rt.dispose(); }
  zone = ZONES[c.trip.view] || '';
  zoneSince = performance.now() + 2000;
  applyTier();
};

function drawInfo() {
  const hauled = !mini.el('row-hauled').hidden, stock = !mini.el('row-stock').hidden;
  const key = [mini.el('progress').textContent, mini.el('score').textContent, mini.el('pile').textContent, hauled, mini.el('hauled').textContent, stock, mini.el('stock').textContent].join('|');
  info.mesh.visible = true;
  info.draw(key, (g) => {
    text(g, '冬柴', 2, 26, FONT(700, 24), INK);
    text(g, mini.el('progress').textContent, 2, 46, FONT(400, 12), DIM);
    let y = 70;
    const row = (label, value, big) => {
      text(g, label, 2, y, FONT(400, 12), DIM);
      g.font = FONT(400, 12);
      text(g, String(value), 2 + g.measureText(label).width + 8, y, FONT(700, big ? 20 : 15), big ? INK : EMBER);
      y += big ? 20 : 18;
    };
    row('这根劈成', mini.el('score').textContent, true);
    row('柴垛', mini.el('pile').textContent);
    if (hauled) row('已运回', mini.el('hauled').textContent + ' 车');
    if (stock) row('炉边存柴', mini.el('stock').textContent);
  });
}

function drawDiag() {
  if (!DEBUG) {
    const s = `画质 ${TIERS[tier].name} · 点这里切换`;
    diag.mesh.visible = true;
    diag.draw(s, (g) => {
      g.fillStyle = 'rgba(8,10,26,0.45)'; rrect(g, 0, 0, diag.w, diag.h, 8); g.fill();
      text(g, s, 8, 18, FONT(400, 12), DIM);
    });
    buttons.push({ x: diag.x, y: diag.y, w: diag.w, h: 26, id: 'tier', tap() { tier = (tier + 1) % TIERS.length; applyTier(); } });
    return;
  }
  const n = mini.notes;
  const l1 = `${fps} fps · 最慢帧 ${worst}ms · 画质 ${TIERS[tier].name}（点这里切换）`;
  const l2 = device;
  const l3 = `${n.gl || 'GL ?'} · 启动 ${n.boot || '?'} + 首帧 ${n.first || '?'}`;
  const l4 = `${n.wasm || 'WASM ?'}（${n.wasmLoad || '?'}）· 音频 ${n.audio || '还没点过'}`;
  const l5 = `内存 ${mini.memInfo()}` + (n.hull ? ' · ' + n.hull : ' · 碰撞体正常') + (n.maps ? ' · ' + n.maps : '');
  diag.mesh.visible = true;
  const l6 = zoneLine(), l7 = fps ? costNow : '';
  const tl = ['劈柴', '开车', '小屋'].map((z) => {
    const running = test && test.zone === z, r = testRes[z] || [];
    if (!r.length && !running) return `自测 ${z}：还没测`;
    return `自测 ${z}：${testText(z)}` + (running ? ` …测${TESTS[test.i][0]}中` : r.length < TESTS.length ? ' …未测完' : '');
  });
  diag.draw([l1, l2, l3, l4, l5, l6, l7].concat(tl).join('|'), (g) => {
    g.fillStyle = 'rgba(8,10,26,0.45)'; rrect(g, 0, 0, diag.w, diag.h, 8); g.fill();
    const good = fps >= 50, ok = fps >= 30;
    text(g, l1, 8, 18, FONT(700, 13), good ? '#9df0a8' : ok ? '#ffd27a' : '#ff8a7a');
    text(g, l2, 8, 35, FONT(400, 11), DIM);
    text(g, l3, 8, 51, FONT(400, 11), DIM);
    text(g, l4, 8, 67, FONT(400, 11), /出错|起不来/.test(l4) ? '#ff8a7a' : DIM);
    text(g, l5, 8, 83, FONT(400, 11), /失败|未清空|不稳定|读不到/.test(l5) ? '#ff8a7a' : DIM);
    text(g, l6, 8, 100, FONT(700, 12), EMBER);
    text(g, l7, 8, 116, FONT(400, 11), DIM);
    tl.forEach((s, i) => text(g, s, 8, 133 + i * 16, FONT(700, 11), '#9fd0ff'));
  });
  buttons.push({ x: diag.x, y: diag.y, w: diag.w, h: 26, id: 'tier', tap() { tier = (tier + 1) % TIERS.length; applyTier(); } });
}

function drawBar() {
  const ids = ['btn-haul', 'btn-back', 'btn-mute'].filter((id) => !mini.el(id).hidden);
  const hint = mini.el('hint').textContent;
  const key = hint + '|' + ids.map((id) => id + ':' + mini.el(id).textContent).join('|');
  bar.mesh.visible = true;
  const g = bar.g;
  g.setTransform(S, 0, 0, S, 0, 0);
  const specs = ids.map((id) => {
    const primary = id !== 'btn-mute';
    g.font = FONT(primary ? 700 : 400, primary ? 15 : 13);
    return { id, primary, label: mini.el(id).textContent, w: Math.ceil(g.measureText(mini.el(id).textContent).width) + (primary ? 48 : 30), h: primary ? 44 : 36 };
  });
  let total = -10; for (const s of specs) total += s.w + 10;
  let x = (bar.w - total) / 2;
  for (const s of specs) { s.x = x; s.y = 40 + (44 - s.h) / 2; x += s.w + 10; }
  bar.draw(key, () => {
    text(g, hint, bar.w / 2, 22, FONT(400, 13), DIM, 'center');
    for (const s of specs) {
      rrect(g, s.x, s.y, s.w, s.h, s.h / 2);
      g.fillStyle = s.primary ? EMBER : 'rgba(8,10,26,0.5)'; g.fill();
      if (!s.primary) { g.lineWidth = 1; g.strokeStyle = 'rgba(255,244,226,0.3)'; g.stroke(); }
      g.font = FONT(s.primary ? 700 : 400, s.primary ? 15 : 13); g.textAlign = 'center'; g.textBaseline = 'middle';
      g.fillStyle = s.primary ? '#2b1d10' : INK; g.fillText(s.label, s.x + s.w / 2, s.y + s.h / 2 + 1);
    }
  });
  for (const s of specs) buttons.push({ x: bar.x + s.x, y: bar.y + s.y, w: s.w, h: s.h, id: s.id, tap() { mini.el(s.id).click(); } });
}

function drawToast() {
  const e = mini.el('toast');
  toast.mesh.visible = e.has('show');
  if (!toast.mesh.visible) return;
  toast.draw(e.textContent, (g) => {
    g.fillStyle = 'rgba(8,10,26,0.72)'; rrect(g, 0, 0, toast.w, toast.h, 20); g.fill();
    g.font = FONT(600, 15); g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillStyle = INK;
    g.fillText(e.textContent, toast.w / 2, toast.h / 2 + 1);
  });
}

function drawMax() {
  const e = mini.el('max');
  maxTag.mesh.visible = e.has('show');
  if (!maxTag.mesh.visible) return;
  maxTag.place((parseFloat(e.style.left) || W / 2) - maxTag.w / 2, (parseFloat(e.style.top) || H / 2) - maxTag.h);
  maxTag.draw('max', (g) => {
    rrect(g, 1, 1, maxTag.w - 2, maxTag.h - 2, 8); g.fillStyle = EMBER; g.fill();
    g.font = FONT(800, 17); g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillStyle = '#2b1d10';
    g.fillText('MAX', maxTag.w / 2, maxTag.h / 2 + 1);
  });
}

let fadeO = 0, readyAt = 0, firstFrame = true;
mini.afterRender = (renderer, dt, jsMs, drawMs) => {
  if (firstFrame) {
    // 第一帧要编译全部 shader、上传全部纹理，单独记下来，不算进帧率
    firstFrame = false;
    mini.note('first', ((performance.now() - readyAt) / 1000).toFixed(1) + 's');
    resetStats();
  }
  const z = ZONES[ctx3.trip.view] || zone;
  if (z !== zone) { testStop(); zone = z; applyShadows(); zoneSkip = performance.now() + 1000; zoneSince = performance.now(); }
  tick(jsMs, drawMs);
  const win = mini.win();
  if (win.windowWidth !== W || win.windowHeight !== H) layout();
  buttons.length = 0;
  drawInfo(); drawDiag(); drawBar(); drawToast(); drawMax();
  const target = mini.el('fade').has('on') ? 1 : 0;
  fadeO += (target - fadeO) * (1 - Math.exp(-dt * 9));
  fade.visible = fadeO > 0.01; fade.material.opacity = fadeO;

  const ac = renderer.autoClear;
  renderer.autoClear = false;
  renderer.setRenderTarget(null);
  renderer.render(scene, cam);
  renderer.autoClear = ac;
};

mini.hitTest = (x, y) => {
  for (const b of buttons) if (x >= b.x && x <= b.x + b.w && y >= b.y && y <= b.y + b.h) return b;
  return null;
};

try { wx.showLoading({ title: '生火中…', mask: false }); } catch (e) { /* 忽略 */ }
