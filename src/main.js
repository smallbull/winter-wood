import * as THREE from 'three';
import RAPIER from '@dimforge/rapier3d-compat';
import { EffectComposer } from 'three/examples/jsm/postprocessing/EffectComposer.js';
import { RenderPass } from 'three/examples/jsm/postprocessing/RenderPass.js';
import { UnrealBloomPass } from 'three/examples/jsm/postprocessing/UnrealBloomPass.js';
import { OutputPass } from 'three/examples/jsm/postprocessing/OutputPass.js';
import { RoomEnvironment } from 'three/examples/jsm/environments/RoomEnvironment.js';
import { mergeGeometries } from 'three/examples/jsm/utils/BufferGeometryUtils.js';
import { RoundedBoxGeometry } from 'three/examples/jsm/geometries/RoundedBoxGeometry.js';
import { FullScreenQuad } from 'three/examples/jsm/postprocessing/Pass.js';
import { clamp, lerp, vnoise, ridge, MAPS, PACKED_NAME, unpackMap } from './maps.js';

// ───────────────────────── 基础工具 ─────────────────────────
const TAU = Math.PI * 2;
const $ = (id) => document.getElementById(id);
const V3 = THREE.Vector3;
// 微信小游戏构建时由适配层注入；网页版里它不存在
const MINI = typeof __WW_MINI__ !== 'undefined' ? __WW_MINI__ : null;

function rngFrom(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ───────────────────────── 多边形几何（木头截面，CCW） ─────────────────────────
function polyArea(p) {
  let s = 0;
  for (let i = 0; i < p.length; i++) {
    const a = p[i], b = p[(i + 1) % p.length];
    s += a[0] * b[1] - b[0] * a[1];
  }
  return s / 2;
}
function polyCentroid(p) {
  let cx = 0, cz = 0, s = 0;
  for (let i = 0; i < p.length; i++) {
    const a = p[i], b = p[(i + 1) % p.length];
    const k = a[0] * b[1] - b[0] * a[1];
    cx += (a[0] + b[0]) * k; cz += (a[1] + b[1]) * k; s += k;
  }
  if (Math.abs(s) < 1e-9) return [p[0][0], p[0][1]];
  return [cx / (3 * s), cz / (3 * s)];
}
function convexHull(points) {
  const pts = points.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const cross = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
  const lower = [];
  for (const p of pts) {
    while (lower.length >= 2 && cross(lower[lower.length - 2], lower[lower.length - 1], p) <= 0) lower.pop();
    lower.push(p);
  }
  const upper = [];
  for (let i = pts.length - 1; i >= 0; i--) {
    const p = pts[i];
    while (upper.length >= 2 && cross(upper[upper.length - 2], upper[upper.length - 1], p) <= 0) upper.pop();
    upper.push(p);
  }
  lower.pop(); upper.pop();
  const hull = lower.concat(upper);
  if (polyArea(hull) < 0) hull.reverse();
  return hull;
}
function chordOf(poly, p0, n) {
  const out = [];
  const N = poly.length;
  for (let i = 0; i < N; i++) {
    const a = poly[i], b = poly[(i + 1) % N];
    const da = (a[0] - p0[0]) * n[0] + (a[1] - p0[1]) * n[1];
    const db = (b[0] - p0[0]) * n[0] + (b[1] - p0[1]) * n[1];
    if ((da >= 0) !== (db >= 0)) {
      const t = da / (da - db);
      out.push([a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t]);
    }
  }
  return out.length === 2 ? out : null;
}
function dedupe(part) {
  const pts = [], kinds = [];
  const N = part.pts.length;
  for (let i = 0; i < N; i++) {
    const a = part.pts[i], b = part.pts[(i + 1) % N];
    if (Math.hypot(a[0] - b[0], a[1] - b[1]) < 1e-5) continue;
    pts.push(a); kinds.push(part.kinds[i]);
  }
  return { pts, kinds };
}
// kinds[i] 是边 i→i+1 的材质（'bark' | 'cut'）
function splitPoly(poly, kinds, p0, n) {
  const A = { pts: [], kinds: [] }, B = { pts: [], kinds: [] };
  const N = poly.length;
  const d = poly.map((p) => (p[0] - p0[0]) * n[0] + (p[1] - p0[1]) * n[1]);
  let crossings = 0;
  for (let i = 0; i < N; i++) {
    const j = (i + 1) % N;
    const a = poly[i], b = poly[j], da = d[i], db = d[j], k = kinds[i];
    if (da >= 0) { A.pts.push(a); A.kinds.push(k); } else { B.pts.push(a); B.kinds.push(k); }
    if ((da >= 0) !== (db >= 0)) {
      crossings++;
      const t = da / (da - db);
      const m = [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
      if (da >= 0) { A.pts.push(m); A.kinds.push('cut'); B.pts.push(m); B.kinds.push(k); }
      else { B.pts.push(m); B.kinds.push('cut'); A.pts.push(m); A.kinds.push(k); }
    }
  }
  if (crossings !== 2) return null;
  const a = dedupe(A), b = dedupe(B);
  if (a.pts.length < 3 || b.pts.length < 3) return null;
  return [a, b];
}
function segDist(p, a, b) {
  const vx = b[0] - a[0], vz = b[1] - a[1];
  const L = vx * vx + vz * vz || 1e-9;
  const t = clamp(((p[0] - a[0]) * vx + (p[1] - a[1]) * vz) / L, 0, 1);
  return Math.hypot(p[0] - (a[0] + vx * t), p[1] - (a[1] + vz * t));
}

// ───────────────────────── 程序化贴图 ─────────────────────────
const RT = 0.6; // 年轮贴图覆盖 ±RT

function canvasTex(canvas, { repeat = false, linear = false } = {}) {
  const t = new THREE.CanvasTexture(canvas);
  t.colorSpace = linear ? THREE.NoColorSpace : THREE.SRGBColorSpace;
  t.flipY = false;
  t.anisotropy = 8;
  if (repeat) t.wrapS = t.wrapT = THREE.RepeatWrapping;
  return t;
}

function dataTex(data, W, H, { repeat = false, linear = false } = {}) {
  const t = new THREE.DataTexture(new Uint8Array(data.buffer, data.byteOffset, data.length), W, H, THREE.RGBAFormat, THREE.UnsignedByteType);
  t.colorSpace = linear ? THREE.NoColorSpace : THREE.SRGBColorSpace;
  t.magFilter = THREE.LinearFilter; t.minFilter = THREE.LinearMipmapLinearFilter; t.generateMipmaps = true;
  t.anisotropy = 8;
  if (repeat) t.wrapS = t.wrapT = THREE.RepeatWrapping;
  t.needsUpdate = true;
  return t;
}

// 树皮 / 木茬 / 雪地这几张纯数学的贴图（算法在 src/maps.js）。
// 小游戏包里带着构建时预先算好的一份，直接拿来用；没有（网页版）或者读不出来就现算，像素是一样的。
let packedMaps = null;
function mathMaps(key) {
  const m = MAPS[key], d = unpackMap(packedMaps, key) || m.make();
  return {
    map: d.color ? dataTex(d.color, m.W, m.H, { repeat: true }) : null,
    normalMap: dataTex(d.normal, m.W, m.H, { repeat: true, linear: true }),
  };
}

// 把一张画好的贴图的明暗当高度，算出法线贴图。
// 交给显卡算：一张 1024 的图有一百万个像素，手机上用 JS 一个个算要将近一秒。
// wrapEdge：边上的像素拿对边的当邻居（可平铺的图）；false 就拿自己当邻居。
let gpu = null, lumQuad = null;
function normalFromLum(canvas, strength, repeat = true, wrapEdge = true) {
  const W = canvas.width, H = canvas.height;
  const src = new THREE.CanvasTexture(canvas);
  src.flipY = false; src.generateMipmaps = false; src.minFilter = src.magFilter = THREE.NearestFilter;
  src.wrapS = src.wrapT = wrapEdge ? THREE.RepeatWrapping : THREE.ClampToEdgeWrapping;
  const wrap = repeat ? THREE.RepeatWrapping : THREE.ClampToEdgeWrapping;
  const rt = new THREE.WebGLRenderTarget(W, H, { depthBuffer: false, generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter, magFilter: THREE.LinearFilter, anisotropy: 8, wrapS: wrap, wrapT: wrap });
  if (!lumQuad) {
    lumQuad = new FullScreenQuad(new THREE.ShaderMaterial({
      uniforms: { tSrc: { value: null }, px: { value: new THREE.Vector2() }, k: { value: 1 } },
      vertexShader: 'varying vec2 vUv; void main() { vUv = uv; gl_Position = vec4( position.xy, 0.0, 1.0 ); }',
      fragmentShader: /* glsl */`
        precision highp float;
        uniform sampler2D tSrc; uniform vec2 px; uniform float k; varying vec2 vUv;
        float lum( vec2 uv ) { vec3 c = texture2D( tSrc, uv ).rgb; return c.r * 0.3 + c.g * 0.59 + c.b * 0.11; }
        void main() {
          float nx = - ( lum( vUv + vec2( px.x, 0.0 ) ) - lum( vUv - vec2( px.x, 0.0 ) ) ) * k;
          float ny = - ( lum( vUv + vec2( 0.0, px.y ) ) - lum( vUv - vec2( 0.0, px.y ) ) ) * k;
          float il = 1.0 / sqrt( nx * nx + ny * ny + 1.0 );
          gl_FragColor = vec4( nx * il * 0.5 + 0.5, ny * il * 0.5 + 0.5, il * 0.5 + 0.5, 1.0 );
        }`,
      depthTest: false, depthWrite: false,
    }));
  }
  const u = lumQuad.material.uniforms;
  u.tSrc.value = src; u.px.value.set(1 / W, 1 / H); u.k.value = strength;
  const prev = gpu.getRenderTarget();
  gpu.setRenderTarget(rt); lumQuad.render(gpu); gpu.setRenderTarget(prev);
  u.tSrc.value = null; src.dispose();
  return rt.texture;
}

// 写成生成器：每画完一圈年轮、每处理完一条噪点就 yield 一次，调用的人可以做一点歇一帧。
// 一口气跑完（makeRingTexture）和分着跑，随机数的取用顺序一样，出来的图也一样。
function* ringTextureGen(rng, { poly = null, knots = [], weathered = false, S = 768 } = {}) {
  const k = S / 512;
  const c = document.createElement('canvas');
  c.width = c.height = S;
  const g = c.getContext('2d');
  const px = (x, z) => [(x / (2 * RT) + 0.5) * S, (z / (2 * RT) + 0.5) * S];

  g.fillStyle = weathered ? '#9c8872' : '#e4bb7e';
  g.fillRect(0, 0, S, S);

  const [cx, cy] = px((rng() - 0.5) * 0.1, (rng() - 0.5) * 0.1);
  const heart = g.createRadialGradient(cx, cy, 0, cx, cy, S * 0.4);
  heart.addColorStop(0, weathered ? 'rgba(74,58,46,.6)' : 'rgba(160,88,40,.62)');
  heart.addColorStop(0.5, weathered ? 'rgba(84,66,52,.2)' : 'rgba(190,116,56,.26)');
  heart.addColorStop(1, 'rgba(0,0,0,0)');
  g.fillStyle = heart;
  g.fillRect(0, 0, S, S);

  // 年轮：早材宽浅、晚材窄深
  const p1 = rng() * TAU, p2 = rng() * TAU, p3 = rng() * TAU;
  let r = 2 * k;
  while (r < S * 0.75) {
    r += (3 + rng() * 8) * k;
    g.beginPath();
    for (let a = 0; a <= TAU + 0.05; a += 0.045) {
      const rr = r * (1 + 0.04 * Math.sin(a * 2 + p1) + 0.022 * Math.sin(a * 5 + p2) + 0.012 * Math.sin(a * 11 + p3));
      const x = cx + Math.cos(a) * rr, y = cy + Math.sin(a) * rr;
      if (a === 0) g.moveTo(x, y); else g.lineTo(x, y);
    }
    g.strokeStyle = weathered ? `rgba(56,42,32,${0.2 + rng() * 0.32})` : `rgba(122,68,26,${0.2 + rng() * 0.42})`;
    g.lineWidth = (0.8 + rng() * 2.4) * k;
    g.stroke();
    yield;
  }

  // 髓射线（很淡的放射细纹）
  for (let i = 0; i < 90; i++) {
    const a = rng() * TAU, r0 = (10 + rng() * 60) * k, r1 = r0 + (30 + rng() * 150) * k;
    g.beginPath();
    g.moveTo(cx + Math.cos(a) * r0, cy + Math.sin(a) * r0);
    g.lineTo(cx + Math.cos(a) * r1, cy + Math.sin(a) * r1);
    g.strokeStyle = `rgba(255,236,200,${0.05 + rng() * 0.08})`;
    g.lineWidth = 1 * k;
    g.stroke();
  }

  // 干裂
  const cracks = weathered ? 16 : 5;
  for (let i = 0; i < cracks; i++) {
    const a = rng() * TAU, r0 = rng() * 30 * k, r1 = r0 + (40 + rng() * (weathered ? 210 : 110)) * k;
    g.beginPath();
    g.moveTo(cx + Math.cos(a) * r0, cy + Math.sin(a) * r0);
    const am = a + (rng() - 0.5) * 0.1;
    g.lineTo(cx + Math.cos(am) * (r0 + r1) * 0.5, cy + Math.sin(am) * (r0 + r1) * 0.5);
    g.lineTo(cx + Math.cos(a + (rng() - 0.5) * 0.06) * r1, cy + Math.sin(a + (rng() - 0.5) * 0.06) * r1);
    g.strokeStyle = `rgba(44,26,14,${0.3 + rng() * 0.35})`;
    g.lineWidth = (0.8 + rng() * 1.8) * k;
    g.stroke();
  }

  if (weathered) {
    for (let i = 0; i < 34; i++) {
      const x = S * (0.18 + rng() * 0.64), y = S * (0.18 + rng() * 0.64), a = rng() * TAU, L = (14 + rng() * 52) * k;
      g.beginPath();
      g.moveTo(x - Math.cos(a) * L, y - Math.sin(a) * L);
      g.lineTo(x + Math.cos(a) * L, y + Math.sin(a) * L);
      g.strokeStyle = `rgba(36,26,20,${0.25 + rng() * 0.4})`;
      g.lineWidth = (1 + rng() * 2.2) * k;
      g.stroke();
    }
  }

  for (const kn of knots) {
    const [kx, ky] = px(kn.x, kn.z);
    const kr = (kn.r / (2 * RT)) * S;
    const grd = g.createRadialGradient(kx, ky, 0, kx, ky, kr * 1.3);
    grd.addColorStop(0, '#231106');
    grd.addColorStop(0.45, '#4f2a0d');
    grd.addColorStop(0.8, 'rgba(104,58,22,.85)');
    grd.addColorStop(1, 'rgba(104,58,22,0)');
    g.fillStyle = grd;
    g.beginPath(); g.arc(kx, ky, kr * 1.3, 0, TAU); g.fill();
    for (let j = 1; j <= 4; j++) {
      g.beginPath();
      g.ellipse(kx, ky, (kr * j) / 3.6, (kr * j) / 4.2, kn.rot, 0, TAU);
      g.strokeStyle = 'rgba(18,8,3,.5)';
      g.lineWidth = 1.3 * k;
      g.stroke();
    }
  }

  if (poly) {
    g.beginPath();
    poly.forEach((p, i) => { const [x, y] = px(p[0], p[1]); if (i) g.lineTo(x, y); else g.moveTo(x, y); });
    g.closePath();
    g.lineJoin = 'round';
    g.strokeStyle = 'rgba(120,70,34,.55)'; g.lineWidth = 46 * k; g.stroke(); // 形成层
    g.strokeStyle = '#33231a'; g.lineWidth = 26 * k; g.stroke(); // 树皮
  } else {
    g.beginPath(); g.arc(S / 2, S / 2, S / 2 - 6 * k, 0, TAU);
    g.strokeStyle = '#2a1d16'; g.lineWidth = 18 * k; g.stroke();
  }

  // 颗粒噪点：一条一条地读回、加噪、写回
  const ROWS = 8;
  for (let y = 0; y < S; y += ROWS) {
    const img = g.getImageData(0, y, S, Math.min(ROWS, S - y)), d = img.data;
    for (let i = 0; i < d.length; i += 4) {
      const nz = (rng() - 0.5) * 13;
      d[i] += nz; d[i + 1] += nz; d[i + 2] += nz;
    }
    g.putImageData(img, 0, y);
    yield;
  }
  return canvasTex(c);
}
function makeRingTexture(rng, opts) {
  const it = ringTextureGen(rng, opts);
  let r = it.next();
  while (!r.done) r = it.next();
  return r.value;
}

// ───────────────────────── 木块网格 ─────────────────────────
// 材质组：0 = 端面(年轮)  1 = 树皮  2 = 劈开的新茬
function buildPieceGeometry(poly, kinds, h, uOff = 0) {
  const bk = [0, 1, 2].map(() => ({ p: [], n: [], u: [] }));
  const push = (b, x, y, z, nx, ny, nz, u, v) => { b.p.push(x, y, z); b.n.push(nx, ny, nz); b.u.push(u, v); };
  const tu = (x) => x / (2 * RT) + 0.5;
  const c = polyCentroid(poly);
  const N = poly.length;
  for (let i = 0; i < N; i++) {
    const a = poly[i], b = poly[(i + 1) % N];
    for (const q of [c, b, a]) push(bk[0], q[0], h, q[1], 0, 1, 0, tu(q[0]), tu(q[1]));
    for (const q of [c, a, b]) push(bk[0], q[0], 0, q[1], 0, -1, 0, tu(q[0]), tu(q[1]));
    const dx = b[0] - a[0], dz = b[1] - a[1], len = Math.hypot(dx, dz) || 1e-6;
    const bark = kinds[i] === 'bark';
    let na, nb, ua, ub;
    if (bark) {
      const la = Math.hypot(a[0], a[1]) || 1, lb = Math.hypot(b[0], b[1]) || 1;
      na = [a[0] / la, a[1] / la]; nb = [b[0] / lb, b[1] / lb];
      ua = (Math.atan2(a[1], a[0]) / TAU) * 4; ub = (Math.atan2(b[1], b[0]) / TAU) * 4;
      if (ub - ua > 2) ub -= 4; else if (ua - ub > 2) ub += 4;
    } else {
      na = nb = [dz / len, -dx / len];
      ua = uOff; ub = uOff + len * 1.6;
    }
    const A = [a[0], 0, a[1], na, ua, 0], Bv = [b[0], 0, b[1], nb, ub, 0];
    const C = [b[0], h, b[1], nb, ub, 1], D = [a[0], h, a[1], na, ua, 1];
    const bucket = bk[bark ? 1 : 2];
    for (const q of [A, C, Bv, A, D, C]) push(bucket, q[0], q[1], q[2], q[3][0], 0, q[3][1], q[4], q[5]);
  }
  const geo = new THREE.BufferGeometry();
  const pos = [], nor = [], uv = [];
  let start = 0;
  bk.forEach((b, i) => {
    const count = b.p.length / 3;
    if (count) geo.addGroup(start, count, i);
    start += count;
    for (const v of b.p) pos.push(v);
    for (const v of b.n) nor.push(v);
    for (const v of b.u) uv.push(v);
  });
  geo.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
  geo.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3));
  geo.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
  return geo;
}

// ───────────────────────── 云杉枝 ─────────────────────────
// 一根压着雪的云杉枝（从上往下看）：中间一根主枝，两边对生的小枝，密密的针叶，雪积在枝背上。
function makeBranchTexture(seed) {
  const W = 256, H = 512, rng = rngFrom(seed);
  const c = document.createElement('canvas'); c.width = W; c.height = H;
  const g = c.getContext('2d');
  const greens = ['#12241a', '#183021', '#1f3d29', '#274a32', '#17362a', '#2e5439', '#0f1f17'];
  g.lineCap = 'round';
  const snowAt = [];
  const twig = (x0, y0, ang, len, w, depth) => {
    const x1 = x0 + Math.cos(ang) * len, y1 = y0 + Math.sin(ang) * len;
    const n = Math.ceil(len / 2.1);
    for (let i = 0; i <= n; i++) {
      const t = i / n, px = lerp(x0, x1, t), py = lerp(y0, y1, t), nl = (depth === 2 ? 9 : 7.5) * (0.7 + rng() * 0.7);
      for (const sd of [-1, 1]) {
        const a = ang + sd * (0.7 + rng() * 0.55);
        g.strokeStyle = greens[Math.floor(rng() * greens.length)]; g.lineWidth = 1.3 + rng() * 0.9;
        g.beginPath(); g.moveTo(px, py); g.lineTo(px + Math.cos(a) * nl, py + Math.sin(a) * nl); g.stroke();
      }
      if (i % 5 === 0) snowAt.push([px, py, depth === 2 ? 11 : depth === 1 ? 7.5 : 5]);
    }
    g.strokeStyle = '#231810'; g.lineWidth = w; g.beginPath(); g.moveTo(x0, y0); g.lineTo(x1, y1); g.stroke();
    if (depth > 0) {
      const k = Math.floor(len / (depth === 2 ? 21 : 15));
      for (let j = 0; j < k; j++) {
        const t = 0.1 + 0.86 * ((j + rng() * 0.6) / k), sd = j % 2 ? 1 : -1;
        const sl = depth === 2 ? 112 * Math.pow(1 - t, 0.75) * (0.3 + 0.7 * Math.min(1, t * 5)) * (0.8 + rng() * 0.35) : len * 0.42 * (1 - t * 0.6);
        if (sl > 9) twig(lerp(x0, x1, t), lerp(y0, y1, t), ang + sd * (0.82 + rng() * 0.28), sl, w * 0.55, depth - 1);
      }
    }
  };
  twig(W / 2, H - 8, -Math.PI / 2, H - 30, 5, 2);
  // 雪：只落在枝叶上，中间厚、边上薄
  g.globalCompositeOperation = 'source-atop';
  for (const [x, y, r] of snowAt) {
    if (rng() < 0.4) continue;
    const rr = r * (0.7 + rng() * 0.75), b = g.createRadialGradient(x, y, 0, x, y, rr);
    b.addColorStop(0, 'rgba(244,247,255,0.96)'); b.addColorStop(0.6, 'rgba(214,224,246,0.8)'); b.addColorStop(1, 'rgba(190,204,236,0)');
    g.fillStyle = b; g.beginPath(); g.ellipse(x, y, rr, rr * (0.7 + rng() * 0.3), rng() * 3, 0, TAU); g.fill();
  }
  g.globalCompositeOperation = 'source-over';
  const t = new THREE.CanvasTexture(c);
  t.colorSpace = THREE.SRGBColorSpace; t.flipY = false; t.anisotropy = 4;
  return t;
}

// ───────────────────────── 劈柴墩 ─────────────────────────
// 一截老树桩：轮廓不是正圆，侧面是深沟的树皮，根部往外撑开几条板根；
// 顶面风化发灰，从髓心往外有干裂，中间一带全是斧子留下的印子。
function buildStump(R0, H, barkMaps, seed) {
  const rng = rngFrom(seed), ph = [0, 1, 2, 3].map(() => rng() * TAU);
  const lobe = (a) => 0.03 * Math.sin(2 * a + ph[0]) + 0.026 * Math.sin(3 * a + ph[1]) + 0.016 * Math.sin(5 * a + ph[2]) + 0.009 * Math.sin(9 * a + ph[3]);
  const rimR = (a) => R0 * (1.085 + lobe(a));                 // 顶面外沿（最窄处也不小于 R0）
  const BARK = 0.04;                                           // 树皮厚
  const roots = Array.from({ length: 6 }, (_, i) => ({ a: ((i + 0.2 + rng() * 0.6) / 6) * TAU, w: 0.17 + rng() * 0.14, s: 0.1 + rng() * 0.14 }));
  const flare = (a) => {
    let f = 0.06;
    for (const r of roots) { const d = Math.abs((((a - r.a + Math.PI) % TAU) + TAU) % TAU - Math.PI); f += r.s * Math.exp(-((d / r.w) ** 2)); }
    return f;
  };
  const group = new THREE.Group();
  const NA = 200;

  // 侧面
  {
    const TS = [0, 0.035, 0.1, 0.2, 0.32, 0.45, 0.58, 0.7, 0.8, 0.88, 0.95, 1.0, 1.1];
    const pos = [], uv = [], col = [], idx = [];
    for (let j = 0; j < TS.length; j++) {
      const t = TS[j];
      for (let i = 0; i <= NA; i++) {
        const a = (i / NA) * TAU, ai = (i % NA) / NA;
        const g = ridge(vnoise(ai * 38, t * 2.2 + 0.4 * Math.sin(a * 3), 38, 64, seed + 3));      // 1 = 树皮棱，0 = 沟底
        const plate = vnoise(ai * 11, t * 1.5, 11, 64, seed + 4) - 0.5;
        const lip = j === 0 ? -0.006 : j === 1 ? 0.012 : 0;                                         // 顶上一圈树皮略微外翻
        const r = rimR(a) * (1 + flare(a) * Math.pow(t, 2.3)) + (g - 1) * 0.052 + plate * 0.036 + lip;
        pos.push(Math.cos(a) * r, H * (1 - t) - (j === 0 ? 0.012 : 0), Math.sin(a) * r);
        uv.push((i / NA) * 5, t * 0.95);
        const c = (0.36 + 0.64 * g) * (0.66 + 0.34 * (1 - t)) * (0.94 + plate * 0.3);
        col.push(c, c * 0.97, c * 0.93);
      }
    }
    for (let j = 0; j < TS.length - 1; j++) for (let i = 0; i < NA; i++) {
      const a = j * (NA + 1) + i, b = a + 1, c = a + NA + 1, d = c + 1;
      idx.push(a, b, c, b, d, c);
    }
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
    g.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
    g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
    g.setIndex(idx); g.computeVertexNormals();
    // 接缝两边的法线对齐，免得出一条竖线
    const n = g.attributes.normal;
    for (let j = 0; j < TS.length; j++) { const a = j * (NA + 1), b = a + NA; const x = n.getX(a) + n.getX(b), y = n.getY(a) + n.getY(b), z = n.getZ(a) + n.getZ(b), l = Math.hypot(x, y, z) || 1; n.setXYZ(a, x / l, y / l, z / l); n.setXYZ(b, x / l, y / l, z / l); }
    const mat = new THREE.MeshStandardMaterial({ map: barkMaps.map, normalMap: barkMaps.normalMap, normalScale: new THREE.Vector2(2.1, 2.1), roughness: 0.97, vertexColors: true, color: 0xc4b3a2 });
    const m = new THREE.Mesh(g, mat); m.castShadow = true; m.receiveShadow = true; group.add(m);
  }

  // 顶面贴图
  const RM = R0 * 1.2, S = 1024, K = S / (2 * RM);
  const c = document.createElement('canvas'); c.width = c.height = S;
  const g = c.getContext('2d');
  const px = (x, z) => [(x / (2 * RM) + 0.5) * S, (z / (2 * RM) + 0.5) * S];
  const [cx, cy] = px((rng() - 0.5) * 0.22, (rng() - 0.5) * 0.22);          // 髓心不在正中
  const Rpx = R0 * 1.085 * K;
  {
    g.fillStyle = '#8f8171'; g.fillRect(0, 0, S, S);
    const tone = g.createRadialGradient(cx, cy, 0, cx, cy, Rpx);
    tone.addColorStop(0, '#5f4e40'); tone.addColorStop(0.22, '#796856'); tone.addColorStop(0.62, '#93836f'); tone.addColorStop(0.86, '#a79986'); tone.addColorStop(1, '#9d8f7c');
    g.fillStyle = tone; g.fillRect(0, 0, S, S);
    // 年轮：越往外越跟着外轮廓走
    let r = 2;
    const q1 = rng() * TAU, q2 = rng() * TAU;
    while (r < Rpx * 1.15) {
      r += 2.6 + rng() * 5.5;
      const f = clamp(r / Rpx, 0, 1);
      g.beginPath();
      for (let a = 0; a <= TAU + 0.03; a += 0.03) {
        const rr = r * (1 + lobe(a) * f * 0.92 + 0.02 * Math.sin(a * 4 + q1) * (1 - f) + 0.008 * Math.sin(a * 13 + q2));
        const ox = lerp(cx, S / 2, f * f), oy = lerp(cy, S / 2, f * f);
        const x = ox + Math.cos(a) * rr, y = oy + Math.sin(a) * rr;
        if (a === 0) g.moveTo(x, y); else g.lineTo(x, y);
      }
      g.strokeStyle = `rgba(46,33,24,${0.14 + rng() * 0.36})`; g.lineWidth = 0.7 + rng() * 1.9; g.stroke();
    }
    // 风化的深浅斑
    for (let i = 0; i < 46; i++) {
      const x = rng() * S, y = rng() * S, rr = 30 + rng() * 110, dark = rng() < 0.6;
      const b = g.createRadialGradient(x, y, 0, x, y, rr);
      b.addColorStop(0, dark ? `rgba(40,30,24,${0.06 + rng() * 0.13})` : `rgba(210,200,184,${0.05 + rng() * 0.1})`); b.addColorStop(1, 'rgba(0,0,0,0)');
      g.fillStyle = b; g.fillRect(x - rr, y - rr, rr * 2, rr * 2);
    }
    // 锯痕：一排差不多平行的细线
    const sa = rng() * Math.PI, sdx = Math.cos(sa), sdy = Math.sin(sa);
    for (let i = 0; i < 70; i++) {
      const o = (i / 70 - 0.5) * S * 1.3 + (rng() - 0.5) * 8, bend = (rng() - 0.5) * 26;
      g.beginPath();
      g.moveTo(S / 2 - sdy * o - sdx * S, S / 2 + sdx * o - sdy * S);
      g.quadraticCurveTo(S / 2 - sdy * (o + bend), S / 2 + sdx * (o + bend), S / 2 - sdy * o + sdx * S, S / 2 + sdx * o + sdy * S);
      g.strokeStyle = rng() < 0.5 ? `rgba(28,20,14,${0.03 + rng() * 0.07})` : `rgba(232,222,204,${0.03 + rng() * 0.06})`; g.lineWidth = 0.8 + rng() * 1.6; g.stroke();
    }
    // 干裂：从髓心往外，越往外越细
    const crack = (a, r0, r1, w, alpha) => {
      const n = 9, pts = [];
      let aa = a;
      for (let i = 0; i <= n; i++) { aa += (rng() - 0.5) * 0.045; const rr = lerp(r0, r1, i / n); pts.push([cx + Math.cos(aa) * rr, cy + Math.sin(aa) * rr]); }
      for (let i = 0; i < n; i++) {
        const ww = w * (1 - (i / n) * 0.82);
        g.beginPath(); g.moveTo(pts[i][0] + 1.2, pts[i][1] + 1.2); g.lineTo(pts[i + 1][0] + 1.2, pts[i + 1][1] + 1.2);
        g.strokeStyle = `rgba(214,200,178,${alpha * 0.22})`; g.lineWidth = ww; g.stroke();            // 裂口一侧被磨亮的边
        g.beginPath(); g.moveTo(pts[i][0], pts[i][1]); g.lineTo(pts[i + 1][0], pts[i + 1][1]);
        g.strokeStyle = `rgba(20,13,8,${alpha})`; g.lineWidth = ww; g.stroke();
      }
    };
    g.lineCap = 'round';
    for (let i = 0; i < 11; i++) crack((i / 11) * TAU + rng() * 0.5, rng() * 14, Rpx * (0.5 + rng() * 0.48), 3 + rng() * 4.5, 0.82);
    for (let i = 0; i < 34; i++) crack(rng() * TAU, Rpx * rng() * 0.6, Rpx * (0.3 + rng() * 0.68), 0.8 + rng() * 1.3, 0.5);
    // 斧痕：集中在放木头的中间一带，有旧的（发黑）也有新的（露出浅色木茬）
    for (let i = 0; i < 120; i++) {
      const d = Math.abs(rng() + rng() + rng() - 1.5) / 1.5 * Rpx * 0.7, pa = rng() * TAU;
      const x = S / 2 + Math.cos(pa) * d, y = S / 2 + Math.sin(pa) * d, a = rng() * Math.PI, L = 9 + rng() * 34, w = 1.2 + rng() * 2.2, fresh = rng() < 0.25;
      const dx = Math.cos(a) * L, dy = Math.sin(a) * L, nx = -Math.sin(a) * (w * 0.8), ny = Math.cos(a) * (w * 0.8);
      if (fresh) { g.beginPath(); g.moveTo(x - dx + nx, y - dy + ny); g.lineTo(x + dx + nx, y + dy + ny); g.strokeStyle = `rgba(206,180,138,${0.2 + rng() * 0.3})`; g.lineWidth = w * 1.4; g.stroke(); }
      g.beginPath(); g.moveTo(x - dx, y - dy); g.lineTo(x + dx, y + dy);
      g.strokeStyle = `rgba(24,16,10,${0.4 + rng() * 0.45})`; g.lineWidth = w; g.stroke();
    }
    // 木屑碎渣
    for (let i = 0; i < 420; i++) {
      const d = Math.pow(rng(), 0.7) * Rpx, pa = rng() * TAU;
      g.save(); g.translate(S / 2 + Math.cos(pa) * d, S / 2 + Math.sin(pa) * d); g.rotate(rng() * TAU);
      g.fillStyle = `rgba(${220 + rng() * 25},${190 + rng() * 30},${140 + rng() * 40},${0.25 + rng() * 0.45})`; g.fillRect(0, 0, 1.5 + rng() * 5, 1 + rng() * 1.6); g.restore();
    }
    // 一圈树皮 + 内侧一道浅色的形成层
    const ring = (rOut, rIn) => { g.beginPath(); for (let a = 0; a <= TAU + 0.02; a += 0.02) { const rr = rOut(a) * K; g.lineTo(S / 2 + Math.cos(a) * rr, S / 2 + Math.sin(a) * rr); } for (let a = TAU; a >= -0.02; a -= 0.02) { const rr = rIn(a) * K; g.lineTo(S / 2 + Math.cos(a) * rr, S / 2 + Math.sin(a) * rr); } g.closePath(); };
    const wob = (a) => 0.008 * Math.sin(a * 17 + ph[0]) + 0.006 * Math.sin(a * 31 + ph[1]);
    ring((a) => rimR(a) + 0.2, (a) => rimR(a) - BARK + wob(a)); g.fillStyle = '#241a14'; g.fill();
    ring((a) => rimR(a) - BARK + wob(a) + 0.004, (a) => rimR(a) - BARK + wob(a) - 0.007); g.fillStyle = 'rgba(198,176,142,0.5)'; g.fill();
    for (let i = 0; i < 1500; i++) {
      const a = rng() * TAU, rr = (rimR(a) - rng() * BARK * 0.95) * K, v = 30 + rng() * 60;
      g.fillStyle = `rgba(${v + 14},${v},${v - 10},${0.3 + rng() * 0.5})`; g.fillRect(S / 2 + Math.cos(a) * rr, S / 2 + Math.sin(a) * rr, 1 + rng() * 3, 1 + rng() * 3);
    }
    // 边上落的一点霜
    for (let i = 0; i < 900; i++) {
      const a = rng() * TAU, rr = rimR(a) * K * (1 - Math.pow(rng(), 2.2) * 0.42);
      g.fillStyle = `rgba(236,240,252,${0.1 + rng() * 0.32})`; g.fillRect(S / 2 + Math.cos(a) * rr, S / 2 + Math.sin(a) * rr, 1 + rng() * 2.2, 1 + rng() * 2.2);
    }
  }
  // 法线：把贴图的明暗当高度（裂缝、斧痕是凹的）
  const topNormal = normalFromLum(c, 3.2, false, false);
  // 顶面：木头部分是平的，最外一圈树皮往下塌一点
  {
    const pos = [0, H, 0], uv = [0.5, 0.5], idx = [];
    const rings = [(a) => rimR(a) * 0.5, (a) => rimR(a) - BARK, (a) => rimR(a) + 0.004];
    rings.forEach((rf, j) => {
      for (let i = 0; i <= NA; i++) {
        const a = (i / NA) * TAU, r = rf(a), x = Math.cos(a) * r, z = Math.sin(a) * r;
        pos.push(x, j === 2 ? H - 0.014 : H, z); uv.push(x / (2 * RM) + 0.5, z / (2 * RM) + 0.5);
      }
    });
    for (let i = 0; i < NA; i++) idx.push(0, 2 + i, 1 + i);
    for (let j = 0; j < 2; j++) for (let i = 0; i < NA; i++) { const a = 1 + j * (NA + 1) + i, b = a + 1, c2 = a + NA + 1, d = c2 + 1; idx.push(a, b, c2, b, d, c2); }
    const tg = new THREE.BufferGeometry();
    tg.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
    tg.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
    tg.setIndex(idx); tg.computeVertexNormals();
    const m = new THREE.Mesh(tg, new THREE.MeshStandardMaterial({ map: canvasTex(c), normalMap: topNormal, normalScale: new THREE.Vector2(1.3, 1.3), roughness: 0.94, side: THREE.DoubleSide }));
    m.receiveShadow = true; group.add(m);
  }
  return group;
}

// ───────────────────────── 树影 ─────────────────────────
// 月光穿过枝叶落下来的碎影。R = 低处的枝叶（影子清楚），G = 高处的树冠（影子发虚），两层都能无缝平铺。
function makeDappleTexture(seed) {
  const S = 1024, PAD = 128, rng = rngFrom(seed);
  const layer = (boughs, leafLen, twigW, blurTo) => {
    const c = document.createElement('canvas'); c.width = c.height = S;
    const g = c.getContext('2d');
    g.fillStyle = '#fff'; g.fillRect(0, 0, S, S);
    g.fillStyle = g.strokeStyle = '#000'; g.lineCap = 'round';
    const wrap = (x, y, r, fn) => {
      for (const ox of [-S, 0, S]) for (const oy of [-S, 0, S]) {
        if (x + ox < -r || x + ox > S + r || y + oy < -r || y + oy > S + r) continue;
        g.save(); g.translate(ox, oy); fn(); g.restore();
      }
    };
    const leaf = (x, y, a, l) => wrap(x, y, l, () => { g.beginPath(); g.ellipse(x, y, l, l * 0.44, a, 0, TAU); g.fill(); });
    const twig = (x0, y0, x1, y1, w) => wrap((x0 + x1) / 2, (y0 + y1) / 2, Math.hypot(x1 - x0, y1 - y0), () => { g.lineWidth = w; g.beginPath(); g.moveTo(x0, y0); g.lineTo(x1, y1); g.stroke(); });
    const grow = (x, y, a, len, w, depth) => {
      const x1 = x + Math.cos(a) * len, y1 = y + Math.sin(a) * len;
      twig(x, y, x1, y1, w);
      if (depth <= 1) {
        const n = 7 + rng() * 12;
        for (let i = 0; i < n; i++) {
          const t = 0.15 + rng() * 0.95;
          leaf(lerp(x, x1, t) + (rng() - 0.5) * leafLen * 3.4, lerp(y, y1, t) + (rng() - 0.5) * leafLen * 3.4, rng() * TAU, leafLen * (0.6 + rng() * 0.75));
        }
      }
      if (depth > 0) {
        const k = 2 + (rng() < 0.45 ? 1 : 0);
        for (let j = 0; j < k; j++) {
          const t = 0.4 + rng() * 0.6;
          grow(lerp(x, x1, t), lerp(y, y1, t), a + (rng() - 0.5) * 1.7, len * (0.52 + rng() * 0.26), Math.max(1.2, w * 0.62), depth - 1);
        }
      }
    };
    for (let b = 0; b < boughs; b++) grow(rng() * S, rng() * S, rng() * TAU, 130 + rng() * 120, twigW, 3);
    // 糊一下：先带着平铺的边缩小再放大，接缝不会露
    const big = document.createElement('canvas'); big.width = big.height = S + PAD * 2;
    const bg = big.getContext('2d');
    for (const ox of [-S, 0, S]) for (const oy of [-S, 0, S]) bg.drawImage(c, PAD + ox, PAD + oy);
    const k = blurTo / S, sm = document.createElement('canvas'); sm.width = sm.height = Math.round((S + PAD * 2) * k);
    const sg = sm.getContext('2d'); sg.imageSmoothingQuality = 'high';
    sg.drawImage(big, 0, 0, sm.width, sm.height);
    g.imageSmoothingQuality = 'high';
    g.drawImage(sm, PAD * k, PAD * k, S * k, S * k, 0, 0, S, S);
    return c;
  };
  const low = layer(12, 6.5, 5, 440), high = layer(10, 13, 9, 150);
  // 两层各占一个通道（R = 低处，G = 高处）。让显卡来拼：
  // 用 JS 拼要把两张图读回来、再把一百万个像素挨个抄一遍，手机上要零点几秒。
  const rt = new THREE.WebGLRenderTarget(S, S, { depthBuffer: false, generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter, magFilter: THREE.LinearFilter, anisotropy: 8, wrapS: THREE.RepeatWrapping, wrapT: THREE.RepeatWrapping });
  const src = [low, high].map((cv) => { const t = new THREE.CanvasTexture(cv); t.generateMipmaps = false; t.minFilter = t.magFilter = THREE.NearestFilter; return t; });
  const quad = new FullScreenQuad(new THREE.ShaderMaterial({
    uniforms: { tA: { value: src[0] }, tB: { value: src[1] } },
    vertexShader: 'varying vec2 vUv; void main() { vUv = uv; gl_Position = vec4( position.xy, 0.0, 1.0 ); }',
    fragmentShader: 'uniform sampler2D tA; uniform sampler2D tB; varying vec2 vUv; void main() { gl_FragColor = vec4( texture2D( tA, vUv ).r, texture2D( tB, vUv ).r, 0.0, 1.0 ); }',
    depthTest: false, depthWrite: false,
  }));
  const prev = gpu.getRenderTarget();
  gpu.setRenderTarget(rt); quad.render(gpu); gpu.setRenderTarget(prev);
  src.forEach((t) => t.dispose()); quad.material.dispose();
  return rt.texture;
}

// ───────────────────────── 劈柴声 ─────────────────────────
function biquad(type, f, q, sr) {
  const w = Math.PI * 2 * f / sr, c = Math.cos(w), al = Math.sin(w) / (2 * q);
  let b0, b1, b2;
  if (type === 'lp') { b0 = (1 - c) / 2; b1 = 1 - c; b2 = b0; } else { b0 = (1 + c) / 2; b1 = -(1 + c); b2 = b0; }
  const a0 = 1 + al, k = [b0 / a0, b1 / a0, b2 / a0, -2 * c / a0, (1 - al) / a0];
  let x1 = 0, x2 = 0, y1 = 0, y2 = 0;
  return (x) => { const y = k[0] * x + k[1] * x1 + k[2] * x2 - k[3] * y1 - k[4] * y2; x2 = x1; x1 = x; y2 = y1; y1 = y; return y; };
}
// 一声劈柴：~15ms 的干脆冲击 + 几十毫秒的低频余震 + 零星的纤维崩裂声。size 大 → 更沉；extra → 木块弹开的第二下
function synthChop(sr, size = 1, extra = false, rnd = Math.random) {
  const n = Math.floor(sr * (extra ? 0.2 : 0.15)), d = new Float32Array(n);
  const pitch = Math.pow(size, -0.22) * (0.9 + rnd() * 0.2), bright = 0.75 + rnd() * 0.6;
  // 粉噪声
  let p0 = 0, p1 = 0, p2 = 0;
  const pink = () => { const w = rnd() * 2 - 1; p0 = 0.99765 * p0 + w * 0.099046; p1 = 0.963 * p1 + w * 0.2965164; p2 = 0.57 * p2 + w * 1.0526913; return (p0 + p1 + p2 + w * 0.1848) * 0.25; };
  const burst = (t0, amp, rise, hold, fall, lpF) => {
    const lp = biquad('lp', lpF, 0.7, sr), lp2 = biquad('lp', lpF * 1.5, 0.6, sr), hp = biquad('hp', 95, 0.7, sr);
    const i0 = Math.floor(t0 * sr), len = Math.floor((rise + hold + fall * 3.2) * sr);
    for (let i = 0; i < len && i0 + i < n; i++) {
      const t = i / sr;
      let e = t < rise ? Math.pow(Math.sin(t / rise * Math.PI / 2), 2) : 1;
      if (t > rise + hold) { const u = (t - rise - hold) / fall; e *= Math.exp(-u * u); }
      d[i0 + i] += hp(lp2(lp(pink() + (rnd() * 2 - 1) * 0.04 * bright))) * e * amp;
    }
  };
  const mode = (t0, f, amp, tau) => {
    const i0 = Math.floor(t0 * sr), ph = rnd() * TAU, len = Math.floor(tau * 7 * sr);
    for (let i = 0; i < len && i0 + i < n; i++) { const t = i / sr; d[i0 + i] += Math.sin(TAU * f * t + ph) * Math.exp(-t / tau) * Math.min(1, t / 0.0025) * amp; }
  };
  const tick = (t0, amp) => {
    const i0 = Math.floor(t0 * sr), len = Math.floor(0.009 * sr), tau = 0.0009 + rnd() * 0.0016, lp = biquad('lp', 900 + rnd() * 1800, 1.4, sr);
    for (let i = 0; i < len && i0 + i < n; i++) d[i0 + i] += lp(rnd() * 2 - 1) * Math.exp(-(i / sr) / tau) * amp;
  };
  // 冲击主体
  burst(0, 1.0, 0.006, 0.005, 0.0042, 2000 + bright * 1200);
  mode(0.002, 172 * pitch, 0.6, 0.016);
  mode(0.002, (430 + rnd() * 90) * pitch, 0.2, 0.007);
  mode(0.002, (960 + rnd() * 120) * pitch, 0.12 * bright, 0.005);
  mode(0.002, (1900 + rnd() * 240) * pitch, 0.09 * bright, 0.0035);
  // 木墩的余震
  mode(0.003, (58 + rnd() * 24) * pitch, 0.2 * Math.min(1.4, size), 0.042);
  mode(0.006, (250 + rnd() * 90) * pitch, 0.05, 0.02);
  // 纤维崩裂
  const nt = 2 + Math.floor(rnd() * 4);
  for (let i = 0; i < nt; i++) tick(0.022 + rnd() * 0.055, 0.12 + rnd() * 0.25);
  burst(0.019, 0.2, 0.006, 0.012, 0.02, 2200);
  // 木块弹开、互相磕到的第二下
  if (extra) {
    const t1 = 0.034 + rnd() * 0.016;
    burst(t1, 0.42 + rnd() * 0.2, 0.002, 0.006 + rnd() * 0.008, 0.005, 2600);
    mode(t1, (300 + rnd() * 160) * pitch, 0.16, 0.012);
    if (rnd() < 0.6) burst(t1 + 0.014 + rnd() * 0.012, 0.3, 0.0015, 0.003, 0.004, 3000);
  }
  let pk = 0; for (let i = 0; i < n; i++) pk = Math.max(pk, Math.abs(d[i]));
  const g = 0.8 / (pk || 1); for (let i = 0; i < n; i++) d[i] *= g;
  for (let i = 0; i < 96 && i < n; i++) d[n - 1 - i] *= i / 96;
  return d;
}

// ───────────────────────── 斧子模型 ─────────────────────────
const AXE_L = 1.12, AXE_S = 1.55, AXE_REACH = AXE_L * AXE_S, A_TOP = 2.1, A_HIT = -0.04, BLADE = 0.3 * AXE_S;

function makeAxe(woodMaps) {
  const axe = new THREE.Group();

  // 握把：略带 S 弯的椭圆截面
  const curve = new THREE.CatmullRomCurve3([
    new V3(0, -0.035, 0.1), new V3(0, -0.012, -0.12), new V3(0, 0.022, -0.5),
    new V3(0, 0.012, -0.88), new V3(0, 0, -AXE_L - 0.075),
  ]);
  const handle = new THREE.Mesh(
    new THREE.TubeGeometry(curve, 28, 0.031, 10, false),
    new THREE.MeshStandardMaterial({ color: 0xb98550, map: woodMaps.map, normalMap: woodMaps.normalMap, roughness: 0.62 })
  );
  handle.material.map = woodMaps.map; handle.scale.x = 0.72;
  handle.castShadow = true; axe.add(handle);
  const knob = new THREE.Mesh(new THREE.SphereGeometry(0.04, 12, 8), handle.material);
  knob.position.set(0, -0.038, 0.1); knob.scale.set(0.75, 1, 1.1); knob.castShadow = true; axe.add(knob);

  // 斧头：沿 r（斧背→刃口）放样；s 沿握把方向
  const NS = 10, NR = 14;
  const P = (s, r, side) => {
    const yTop = 0.082, yBot = -0.3 - 0.04 * Math.sin(Math.PI * s);
    const y = lerp(yTop, yBot, r);
    const flare = Math.pow(r, 1.7);
    const z0 = lerp(-0.062, -0.165, flare), z1 = lerp(0.062, 0.12, flare);
    const t = 0.052 * (r < 0.22 ? 1 : Math.pow(1 - (r - 0.22) / 0.78, 0.85));
    return [side * t, y, lerp(z0, z1, s)];
  };
  const pos = [], col = [], idx = [];
  const dark = new THREE.Color(0x3d424c), bright = new THREE.Color(0xdfe5ee);
  const addGrid = (nu, nv, fn) => {
    const base = pos.length / 3;
    for (let j = 0; j <= nv; j++) for (let i = 0; i <= nu; i++) {
      const [p, r] = fn(i / nu, j / nv);
      pos.push(p[0], p[1], p[2]);
      const c = r > 0.7 ? bright : dark;
      col.push(c.r, c.g, c.b);
    }
    for (let j = 0; j < nv; j++) for (let i = 0; i < nu; i++) {
      const a = base + j * (nu + 1) + i, b = a + 1, c = a + nu + 1, d = c + 1;
      idx.push(a, c, b, b, c, d);
    }
  };
  addGrid(NS, NR, (s, r) => [P(s, r, 1), r]);
  addGrid(NS, NR, (s, r) => [P(s, r, -1), r]);
  addGrid(1, NR, (u, r) => [P(0, r, u * 2 - 1), r]);
  addGrid(1, NR, (u, r) => [P(1, r, u * 2 - 1), r]);
  addGrid(NS, 1, (s, u) => [P(s, 0, u * 2 - 1), 0]);
  const hg = new THREE.BufferGeometry();
  hg.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
  hg.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
  hg.setIndex(idx);
  hg.computeVertexNormals();
  const head = new THREE.Mesh(hg, new THREE.MeshStandardMaterial({
    vertexColors: true, metalness: 0.92, roughness: 0.36, envMapIntensity: 4.5, side: THREE.DoubleSide,
  }));
  head.position.z = -AXE_L; head.castShadow = true; axe.add(head);
  return axe;
}

// ───────────────────────── 启动 ─────────────────────────
async function main() {
  await RAPIER.init();
  if (MINI) MINI.note('wasm', 'Rapier ' + RAPIER.version());
  if (MINI && MINI.readPacked) {
    packedMaps = MINI.readPacked(PACKED_NAME);
    MINI.note('maps', unpackMap(packedMaps, 'bark') ? '贴图预制' : '贴图现算');
  }

  const stage = $('stage');
  const renderer = new THREE.WebGLRenderer({ canvas: MINI ? MINI.canvas : undefined, antialias: false, powerPreference: 'high-performance' });
  let PR = Math.min(window.devicePixelRatio || 1, 2);
  renderer.setPixelRatio(PR);
  gpu = renderer;
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  renderer.toneMapping = THREE.ACESFilmicToneMapping;
  renderer.toneMappingExposure = 1.08;
  stage.appendChild(renderer.domElement);

  const scene = new THREE.Scene();
  const DUSK = new THREE.Color(0x171a3c);
  scene.background = DUSK;
  scene.fog = new THREE.Fog(DUSK, 7.5, 23);
  {
    const pm = new THREE.PMREMGenerator(renderer);
    scene.environment = pm.fromScene(new RoomEnvironment(), 0.04).texture;
    scene.environmentIntensity = 0.2;
    pm.dispose();
  }

  const camera = new THREE.PerspectiveCamera(40, 1, 0.1, 80);
  const STUMP_R = 1.2, STUMP_TOP = 0.55;
  const cam = { az: 0.35, pitch: 0.58, azT: 0.35, pitchT: 0.58, turn: null, dist: 5.7, target: new V3(0, STUMP_TOP + 0.42, 0), spin: 0, baseFov: 40, kick: 0, thump: 9 };

  // resolveDepthBuffer: false —— 后面没人读深度，合并抗锯齿采样时就不必把深度也合并一遍
  const composer = new EffectComposer(renderer, new THREE.WebGLRenderTarget(4, 4, { type: THREE.HalfFloatType, samples: 4, resolveDepthBuffer: false }));
  composer.addPass(new RenderPass(scene, camera));
  const bloom = new UnrealBloomPass(new THREE.Vector2(4, 4), 0.22, 0.6, 1.0);
  composer.addPass(bloom);
  const outPass = new OutputPass();
  composer.addPass(outPass);
  // 泛光的最后一步本来是把光晕"加"回那张 4 倍采样的大缓冲：整张缓冲要再读进来、再存回去、再合并一遍，手机上很贵。
  // 改成在最后输出那一步顺手加上，省掉这一整趟。原来是按 alpha 加权叠加的（SRC_ALPHA, ONE），这里照样乘上 alpha，颜色不变。
  {
    const m = outPass.material;
    const fs = m.fragmentShader
      .replace('uniform sampler2D tDiffuse;', 'uniform sampler2D tDiffuse;\nuniform sampler2D tBloom;\nuniform float uBloom;')
      .replace('gl_FragColor = texture2D( tDiffuse, vUv );', 'gl_FragColor = texture2D( tDiffuse, vUv );\nvec4 bloomTexel = texture2D( tBloom, vUv );\ngl_FragColor.rgb += bloomTexel.rgb * bloomTexel.a * uBloom;');
    if (fs.includes('uniform sampler2D tBloom;') && fs.includes('tBloom, vUv')) {   // three 换了写法、没改成的话就保持原来的做法
      m.fragmentShader = fs;
      outPass.uniforms.tBloom = { value: null }; outPass.uniforms.uBloom = { value: 0 };
      const quad = bloom.fsQuad, drawQuad = quad.render.bind(quad);
      quad.render = (r) => { if (quad.material !== bloom.blendMaterial) drawQuad(r); };
      const outRender = outPass.render.bind(outPass);
      outPass.render = (...a) => {
        outPass.uniforms.tBloom.value = bloom.renderTargetsHorizontal[0].texture;
        outPass.uniforms.uBloom.value = bloom.enabled ? 1 : 0;
        outRender(...a);
      };
    }
  }

  function resize() {
    const w = window.innerWidth, h = window.innerHeight;
    renderer.setSize(w, h);
    composer.setPixelRatio(PR);
    composer.setSize(w, h);
    const aspect = w / h;
    camera.aspect = aspect;
    cam.baseFov = Math.max(40, THREE.MathUtils.radToDeg(2 * Math.atan(0.33 / aspect)));
    camera.fov = cam.baseFov;
    camera.updateProjectionMatrix();
  }
  window.addEventListener('resize', resize);
  resize();

  // ── 灯光
  const hemi = new THREE.HemisphereLight(0x9fb0ff, 0x3a3046, 0.85);
  scene.add(hemi);
  const MOON_DIR = new V3(-4.5, 7.5, 3).normalize();
  const moon = new THREE.DirectionalLight(0xcfd9ff, 1.5);
  moon.castShadow = true;
  moon.shadow.mapSize.set(2048, 2048);
  Object.assign(moon.shadow.camera, { left: -7, right: 7, top: 7, bottom: -7, near: 2, far: 60 });
  moon.shadow.bias = -0.0002; moon.shadow.normalBias = 0.025; moon.shadow.radius = 3;
  scene.add(moon, moon.target);
  // 阴影范围跟着镜头看的地方走（院子 / 路上 / 小屋），并对齐到阴影贴图的像素格免得影子抖
  const MOON_R = new V3().crossVectors(new V3(0, 1, 0), MOON_DIR).normalize(), MOON_U = new V3().crossVectors(MOON_DIR, MOON_R);
  let shadowHalf = 7;
  function setFocus(x, z, half) {
    if (half !== shadowHalf) { shadowHalf = half; const c = moon.shadow.camera; c.left = c.bottom = -half; c.right = c.top = half; c.updateProjectionMatrix(); }
    const texel = (2 * half) / 2048;
    const a = x * MOON_R.x + z * MOON_R.z, b = x * MOON_U.x + z * MOON_U.z;
    const da = Math.round(a / texel) * texel - a, db = Math.round(b / texel) * texel - b;
    const fx = x + MOON_R.x * da + MOON_U.x * db, fy = MOON_U.y * db, fz = z + MOON_R.z * da + MOON_U.z * db;
    moon.target.position.set(fx, fy, fz);
    moon.position.set(fx + MOON_DIR.x * 28, fy + MOON_DIR.y * 28, fz + MOON_DIR.z * 28);
    moon.target.updateMatrixWorld();
  }
  setFocus(0, 0, 7);

  // ── 树影：把一张枝叶影子的贴图顺着月光方向"投"到所有受光的面上，两层各自缓缓晃动。
  //    直接乘在月光上，所以雪地、木墩、木头、斧子、皮卡身上的影子是连贯的。
  const DAPPLE_TILE = 12;
  const dappleU = { tex: { value: makeDappleTexture(97) }, mat: { value: new THREE.Matrix4() }, t: { value: 0 } };
  const DAPPLE_P = new THREE.Matrix4().set(
    MOON_R.x / DAPPLE_TILE, MOON_R.y / DAPPLE_TILE, MOON_R.z / DAPPLE_TILE, 0,
    MOON_U.x / DAPPLE_TILE, MOON_U.y / DAPPLE_TILE, MOON_U.z / DAPPLE_TILE, 0,
    0, 0, 1, 0, 0, 0, 0, 1);
  const windU = { value: 0 };
  THREE.ShaderChunk.lights_pars_begin = /* glsl */`
    uniform sampler2D uDapple; uniform mat4 uDappleMat; uniform float uDappleT;
    float moonDapple( vec3 viewPos ) {
      vec2 uv = ( uDappleMat * vec4( viewPos, 1.0 ) ).xy;
      float t = uDappleT;
      vec2 a = uv + 0.009 * vec2( sin( uv.y * 23.0 + t * 1.3 ), cos( uv.x * 19.0 + t * 1.07 ) ) + 0.004 * vec2( sin( t * 0.61 ), cos( t * 0.47 ) );
      vec2 b = uv * 1.37 + vec2( 0.31, 0.57 ) + 0.015 * vec2( cos( uv.y * 13.0 - t * 0.83 ), sin( uv.x * 15.0 + t * 0.71 ) ) + 0.007 * vec2( cos( t * 0.39 ), sin( t * 0.52 ) );
      return texture2D( uDapple, a ).r * texture2D( uDapple, b ).g;
    }
  ` + THREE.ShaderChunk.lights_pars_begin;
  THREE.ShaderChunk.lights_fragment_begin = THREE.ShaderChunk.lights_fragment_begin.replace(
    'getDirectionalLightInfo( directionalLight, directLight );',
    'getDirectionalLightInfo( directionalLight, directLight ); directLight.color *= moonDapple( geometryPosition );');
  const shareUniforms = (shader) => { shader.uniforms.uDapple = dappleU.tex; shader.uniforms.uDappleMat = dappleU.mat; shader.uniforms.uDappleT = dappleU.t; };
  THREE.Material.prototype.onBeforeCompile = shareUniforms;

  const LAMP = new V3(2.5, 1.72, -1.8);
  const lamp = new THREE.PointLight(0xff9c42, 24, 13, 2);
  lamp.position.copy(LAMP);
  lamp.castShadow = true;
  lamp.shadow.mapSize.set(1024, 1024);
  lamp.shadow.camera.near = 0.15; lamp.shadow.camera.far = 8;
  lamp.shadow.bias = -0.004; lamp.shadow.normalBias = 0.03; lamp.shadow.radius = 4;
  scene.add(lamp);

  // ── 物理世界
  const world = new RAPIER.World({ x: 0, y: -12, z: 0 });
  world.timestep = 1 / 60;
  const eventQueue = new RAPIER.EventQueue(true);
  const fixed = (desc, friction = 0.9) => world.createCollider(desc.setFriction(friction).setRestitution(0.02));
  fixed(RAPIER.ColliderDesc.cuboid(40, 0.5, 40).setTranslation(0, -0.5, 0), 1.0);
  fixed(RAPIER.ColliderDesc.cylinder(STUMP_TOP / 2, STUMP_R).setTranslation(0, STUMP_TOP / 2, 0), 0.85);

  const wrng = rngFrom(20261217);

  // ── 共享材质
  const barkMaps = mathMaps('bark');
  const splitMaps = mathMaps('split');
  const matBark = new THREE.MeshStandardMaterial({ map: barkMaps.map, normalMap: barkMaps.normalMap, normalScale: new THREE.Vector2(1.5, 1.5), roughness: 0.96 });
  const matCut = new THREE.MeshStandardMaterial({ map: splitMaps.map, normalMap: splitMaps.normalMap, normalScale: new THREE.Vector2(1.1, 1.1), roughness: 0.78 });
  const darkWood = new THREE.MeshStandardMaterial({ color: 0x4a3526, map: barkMaps.map, normalMap: barkMaps.normalMap, roughness: 0.95 });

  // ── 去小屋的路：几个控制点用 Catmull-Rom 采样成折线
  const ROAD_PTS = [[-6.8, -4.6], [-22, -9], [-40, -4], [-58, -16], [-74, -34], [-96, -38], [-112, -30]];
  const ROAD_HALF = 3.2;
  const road = [];
  {
    const P = ROAD_PTS, n = P.length;
    const at = (i) => P[clamp(i, 0, n - 1)];
    for (let i = 0; i < n - 1; i++) {
      const p0 = at(i - 1), p1 = at(i), p2 = at(i + 1), p3 = at(i + 2);
      for (let k = 0; k < 24; k++) {
        const t = k / 24, t2 = t * t, t3 = t2 * t;
        const f = (a, b, c, d) => 0.5 * (2 * b + (c - a) * t + (2 * a - 5 * b + 4 * c - d) * t2 + (3 * b - a - 3 * c + d) * t3);
        road.push([f(p0[0], p1[0], p2[0], p3[0]), f(p0[1], p1[1], p2[1], p3[1])]);
      }
    }
    road.push(P[n - 1]);
  }
  // 到路中心线的最近点
  function roadNearest(x, z) {
    let best = Infinity, bx = 0, bz = 0, bi = 0;
    for (let i = 0; i < road.length - 1; i++) {
      const a = road[i], b = road[i + 1];
      const dx = b[0] - a[0], dz = b[1] - a[1];
      const t = clamp(((x - a[0]) * dx + (z - a[1]) * dz) / (dx * dx + dz * dz), 0, 1);
      const px = a[0] + dx * t, pz = a[1] + dz * t, d = Math.hypot(x - px, z - pz);
      if (d < best) { best = d; bx = px; bz = pz; bi = i; }
    }
    return { d: best, x: bx, z: bz, i: bi };
  }
  // "离路是不是不到 thr 米"。种草时要问六千多遍，而整条路有几百段；
  // 院子周围的点只可能挨着院子附近那一小段路，就只查那一小段，结果和查整条路一样。
  const YARD_R = 17, NEAR_THR = 6;
  const yardSegs = [];
  for (let i = 0; i < road.length - 1; i++) {
    const a = road[i], b = road[i + 1], len = Math.hypot(b[0] - a[0], b[1] - a[1]);
    // 这一段上离原点最近的点，不会比"端点到原点的距离 - 段长"更近
    if (Math.min(Math.hypot(a[0], a[1]), Math.hypot(b[0], b[1])) - len < YARD_R + NEAR_THR) yardSegs.push(i);
  }
  function roadWithin(x, z, thr) {
    if (thr > NEAR_THR || x * x + z * z >= YARD_R * YARD_R) return roadNearest(x, z).d < thr;
    for (const i of yardSegs) {
      const a = road[i], b = road[i + 1];
      const dx = b[0] - a[0], dz = b[1] - a[1];
      const t = clamp(((x - a[0]) * dx + (z - a[1]) * dz) / (dx * dx + dz * dz), 0, 1);
      if (Math.hypot(x - (a[0] + dx * t), z - (a[1] + dz * t)) < thr) return true;
    }
    return false;
  }
  const ROAD_END = road[road.length - 1];
  const START_TH = Math.atan2(road[1][0] - road[0][0], road[1][1] - road[0][1]);
  const endDir = (() => { const a = road[road.length - 4], b = ROAD_END, l = Math.hypot(b[0] - a[0], b[1] - a[1]); return [(b[0] - a[0]) / l, (b[1] - a[1]) / l]; })();
  const CABIN = new V3(ROAD_END[0] + endDir[0] * 11.5, 0, ROAD_END[1] + endDir[1] * 11.5);
  const CABIN_ROT = Math.atan2(-endDir[0], -endDir[1]); // 门朝着来路

  // ── 雪地
  {
    const sn = mathMaps('snow').normalMap;
    sn.repeat.set(110, 110);
    const ground = new THREE.Mesh(
      new THREE.PlaneGeometry(580, 580),
      new THREE.MeshStandardMaterial({ color: 0xcbd6f4, roughness: 0.95, normalMap: sn, normalScale: new THREE.Vector2(0.55, 0.55) })
    );
    ground.rotation.x = -Math.PI / 2;
    ground.position.set(-60, 0, -18);
    ground.receiveShadow = true;
    scene.add(ground);
  }
  // ── 压实的雪路，带两道车辙
  {
    const c = document.createElement('canvas'); c.width = 128; c.height = 256;
    const g = c.getContext('2d');
    const grd = g.createLinearGradient(0, 0, 128, 0);
    grd.addColorStop(0, 'rgba(170,182,218,0)'); grd.addColorStop(0.18, 'rgba(170,182,218,.9)');
    grd.addColorStop(0.82, 'rgba(170,182,218,.9)'); grd.addColorStop(1, 'rgba(170,182,218,0)');
    g.fillStyle = grd; g.fillRect(0, 0, 128, 256);
    for (const x of [42, 86]) for (let y = 0; y < 256; y += 2) {
      g.fillStyle = `rgba(112,124,168,${0.45 + Math.random() * 0.35})`;
      g.fillRect(x - 7 + (Math.random() - 0.5) * 2.5, y, 14, 2);
    }
    const pos = [], nrm = [], uv = [], idx = [];
    let len = 0;
    for (let i = 0; i < road.length; i++) {
      const a = road[Math.max(0, i - 1)], b = road[Math.min(road.length - 1, i + 1)];
      const tx = b[0] - a[0], tz = b[1] - a[1], tl = Math.hypot(tx, tz) || 1;
      const nx = tz / tl, nz = -tx / tl;
      if (i) len += Math.hypot(road[i][0] - road[i - 1][0], road[i][1] - road[i - 1][1]);
      pos.push(road[i][0] + nx * ROAD_HALF, 0.015, road[i][1] + nz * ROAD_HALF, road[i][0] - nx * ROAD_HALF, 0.015, road[i][1] - nz * ROAD_HALF);
      nrm.push(0, 1, 0, 0, 1, 0);
      uv.push(0, len / 7, 1, len / 7);
      if (i) { const k = i * 2; idx.push(k - 2, k - 1, k, k, k - 1, k + 1); }
    }
    const geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
    geo.setAttribute('normal', new THREE.Float32BufferAttribute(nrm, 3));
    geo.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
    geo.setIndex(idx);
    const m = new THREE.Mesh(geo, new THREE.MeshStandardMaterial({ map: canvasTex(c, { repeat: true }), transparent: true, depthWrite: false, roughness: 0.85, polygonOffset: true, polygonOffsetFactor: -2 }));
    m.receiveShadow = true;
    scene.add(m);
  }
  const snowMat = new THREE.MeshStandardMaterial({ color: 0xdbe4fb, roughness: 0.95 });
  const mounds = [], treeSpots = [];
  for (let i = 0; i < 26; i++) {
    const a = wrng() * TAU, d = 3.4 + wrng() * 8;
    const x = Math.cos(a) * d, z = Math.sin(a) * d, r = 0.7 + wrng() * 1.2, sy = 0.28 + wrng() * 0.2;
    if (roadNearest(x, z).d < 5.4) continue;
    const m = new THREE.Mesh(new THREE.SphereGeometry(r, 20, 12), snowMat);
    m.position.set(x, -0.3, z);
    m.scale.y = sy;
    mounds.push({ x, z, r, sy });
    m.receiveShadow = true;
    scene.add(m);
  }

  // ── 云杉林：院子一圈、路两边、小屋背后。
  //    每棵树 = 一根带锥度的树干 + 一轮一轮的枝条（下面的长而下垂，越往上越短越翘），枝条是贴着针叶和积雪的面片。
  {
    // 一根枝：一片平的 + 一片竖的，交叉着，哪个方向看都有厚度。沿 +x 伸出去，长度 1。
    const pos = [], nrm = [], uv = [], idx = [];
    const card = (vertical) => {
      const v0 = pos.length / 3, SEG = 2;
      for (let i = 0; i <= SEG; i++) {
        const t = i / SEG, sag = -0.1 * t * t;
        for (const sd of [-1, 1]) {
          if (vertical) { pos.push(t, sag + (sd > 0 ? 0.16 : -0.4) * (1 - t * 0.35), 0); nrm.push(0.25, 0.75, sd * 0.6); }
          else { pos.push(t, sag, sd * 0.36); nrm.push(0.2, 0.95, sd * 0.25); }
          uv.push(sd > 0 ? 1 : 0, 1 - t);
        }
      }
      for (let i = 0; i < SEG; i++) { const k = v0 + i * 2; idx.push(k, k + 1, k + 2, k + 1, k + 3, k + 2); }
    };
    card(false); card(true);
    const branchGeo = new THREE.BufferGeometry();
    branchGeo.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
    branchGeo.setAttribute('normal', new THREE.Float32BufferAttribute(nrm, 3));
    branchGeo.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
    branchGeo.setIndex(idx);
    const branchTex = makeBranchTexture(53);
    const branchMat = new THREE.MeshStandardMaterial({ map: branchTex, alphaTest: 0.4, side: THREE.DoubleSide, roughness: 0.9 });
    branchMat.onBeforeCompile = (shader) => {
      shareUniforms(shader);
      shader.fragmentShader = shader.fragmentShader.replace('#include <normal_fragment_begin>', 'float faceDirection = 1.0; vec3 normal = normalize( vNormal ); vec3 nonPerturbedNormal = normal;');
    };
    branchMat.customProgramCacheKey = () => 'branch';
    const branchDepth = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking, map: branchTex, alphaTest: 0.4 });
    const branchDist = new THREE.MeshDistanceMaterial({ map: branchTex, alphaTest: 0.4 });
    const trunkGeo = new THREE.CylinderGeometry(0.22, 1, 1, 8, 4, true); trunkGeo.translate(0, 0.5, 0);
    const trunkTex = barkMaps.map.clone(); trunkTex.repeat.set(2, 3);
    const trunkNrm = barkMaps.normalMap.clone(); trunkNrm.repeat.set(2, 3);
    const trunkMat = new THREE.MeshStandardMaterial({ color: 0x6d5a4c, map: trunkTex, normalMap: trunkNrm, normalScale: new THREE.Vector2(1.6, 1.6), roughness: 1 });
    // 画阴影时 three 给所有物体共用一个深度材质；批量绘制的树干夹在普通物体中间，每切换一次就要重新推导一遍着色器。
    // 给树干单独的深度材质，就不用来回切了。
    const trunkDepth = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking });
    const trunkDist = new THREE.MeshDistanceMaterial();

    const sets = { near: { br: [], tint: [], tr: [] }, far: { br: [], tint: [], tr: [] } };
    const m4 = new THREE.Matrix4(), q = new THREE.Quaternion(), qLean = new THREE.Quaternion(), e = new THREE.Euler(), v = new V3(), sc = new V3();
    // maxR：枝条最远能伸到哪（别伸到镜头和路上）；dense：近处的树枝条密一些
    const plant = (x, z, s, maxR, set, dense) => {
      let H = 3.15 * s * (0.92 + wrng() * 0.2), R = H * (0.2 + wrng() * 0.05);
      if (R > maxR) { const k = Math.max(0.55, maxR / R); R *= k; H *= 0.75 + 0.25 * k; }
      treeSpots.push([x, z, s]);
      qLean.setFromEuler(e.set((wrng() - 0.5) * 0.07, wrng() * TAU, (wrng() - 0.5) * 0.07));
      const tr = 0.03 * H + 0.03;
      set.tr.push(m4.compose(v.set(x, -0.05, z), qLean, sc.set(tr, H * 0.98, tr)).clone());
      const whorls = Math.round((dense ? 9 : 7) + H * (dense ? 1.4 : 1.05));
      for (let k = 0; k < whorls; k++) {
        const t = k / (whorls - 1), y = H * lerp(0.13, 0.985, Math.pow(t, 0.92));
        const n = t > 0.93 ? 3 : Math.round(lerp(dense ? 7.5 : 6.4, 4, t)), a0 = wrng() * TAU;
        for (let i = 0; i < n; i++) {
          const yaw = a0 + (i / n) * TAU + (wrng() - 0.5) * 0.5;
          const L = (R * Math.pow(1 - t, 0.82) + 0.16) * (0.82 + wrng() * 0.36);
          const pitch = t > 0.93 ? 0.95 : lerp(-0.5, 0.22, t) + (wrng() - 0.5) * 0.22;      // 下面的枝往下垂，梢头往上翘
          q.setFromEuler(e.set((wrng() - 0.5) * 0.5, yaw, pitch, 'YZX'));
          v.set(0, y + (wrng() - 0.5) * 0.12, 0).applyQuaternion(qLean); v.x += x; v.z += z;
          set.br.push(m4.compose(v, qLean.clone().multiply(q), sc.set(L, L, L * (0.85 + wrng() * 0.4))).clone());
          set.tint.push(0.78 + wrng() * 0.3);
        }
      }
    };
    for (let i = 0; i < 54; i++) {
      const a = (i / 54) * TAU + (wrng() - 0.5) * 0.12, d = 6.4 + wrng() * 10.5;
      const x = Math.cos(a) * d, z = Math.sin(a) * d, s = 1.35 + wrng() * 1.3;
      if (roadNearest(x, z).d < 5.2) continue;
      plant(x, z, s, d - 5.5, sets.near, true);
    }
    for (let i = 6; i < road.length; i += 4) {
      const a = road[i - 1], b = road[i];
      const tx = b[0] - a[0], tz = b[1] - a[1], tl = Math.hypot(tx, tz) || 1;
      for (const side of [-1, 1]) for (let k = 0; k < 2; k++) {
        const off = 4.9 + k * 4.5 + wrng() * 4.5, along = (wrng() - 0.5) * 3;
        const x = b[0] + (tz / tl) * side * off + (tx / tl) * along, z = b[1] - (tx / tl) * side * off + (tz / tl) * along;
        const s = 1.5 + wrng() * 1.6, rd = roadNearest(x, z).d;
        if (Math.hypot(x, z) < 7 || Math.hypot(x - CABIN.x, z - CABIN.z) < 10.5 || rd < 4.7) continue;
        plant(x, z, s, rd - 3.5, sets.far, false);
      }
    }
    for (let i = 0; i < 30; i++) {
      const a = wrng() * TAU, d = 10.5 + wrng() * 10;
      const x = CABIN.x + Math.cos(a) * d, z = CABIN.z + Math.sin(a) * d, s = 1.6 + wrng() * 1.6, rd = roadNearest(x, z).d;
      if (rd < 5.2) continue;
      plant(x, z, s, Math.min(rd - 3.5, d - 6.5), sets.far, false);
    }
    const tintC = new THREE.Color();
    for (const [key, set] of Object.entries(sets)) {
      const br = new THREE.InstancedMesh(branchGeo, branchMat, set.br.length);
      set.br.forEach((m, i) => { br.setMatrixAt(i, m); br.setColorAt(i, tintC.setScalar(set.tint[i])); });
      br.castShadow = key === 'near'; br.receiveShadow = true; br.frustumCulled = false;   // 远处的枝叶不投影，地上的树影由"树影贴图"负责
      br.customDepthMaterial = branchDepth; br.customDistanceMaterial = branchDist;
      scene.add(br);
      const tk = new THREE.InstancedMesh(trunkGeo, trunkMat, set.tr.length);
      set.tr.forEach((m, i) => tk.setMatrixAt(i, m));
      tk.castShadow = true; tk.receiveShadow = true; tk.frustumCulled = false;
      tk.customDepthMaterial = trunkDepth; tk.customDistanceMaterial = trunkDist;
      scene.add(tk);
    }
  }

  // ── 马灯（转到镜头正前方时淡出，免得挡住木墩）
  const lampFade = [];
  {
    const lampGroup = new THREE.Group();
    scene.add(lampGroup);
    const addLamp = (m) => {
      lampGroup.add(m);
      if (!lampFade.includes(m.material)) { m.material.transparent = true; m.material.userData.baseOpacity = m.material.opacity; lampFade.push(m.material); }
    };
    const metal = new THREE.MeshStandardMaterial({ color: 0x1d1e28, roughness: 0.55, metalness: 0.6 });
    const PX = LAMP.x + 0.3;
    const post = new THREE.Mesh(new THREE.CylinderGeometry(0.035, 0.05, 2.05, 10), darkWood.clone());
    post.position.set(PX, 1.02, LAMP.z); post.castShadow = true; addLamp(post);
    fixed(RAPIER.ColliderDesc.cylinder(1.0, 0.06).setTranslation(PX, 1.0, LAMP.z));
    const arm = new THREE.Mesh(new THREE.BoxGeometry(0.36, 0.03, 0.03), metal);
    arm.position.set(PX - 0.15, 1.98, LAMP.z); addLamp(arm);
    const chain = new THREE.Mesh(new THREE.CylinderGeometry(0.006, 0.006, 0.12, 5), metal);
    chain.position.set(LAMP.x, 1.92, LAMP.z); addLamp(chain);
    const glass = new THREE.Mesh(
      new THREE.CylinderGeometry(0.075, 0.06, 0.19, 12),
      new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffb866).multiplyScalar(3.2), fog: false })
    );
    glass.position.copy(LAMP); addLamp(glass);
    const capTop = new THREE.Mesh(new THREE.ConeGeometry(0.115, 0.085, 12), metal);
    capTop.position.set(LAMP.x, LAMP.y + 0.14, LAMP.z); addLamp(capTop);
    const base = new THREE.Mesh(new THREE.CylinderGeometry(0.075, 0.085, 0.03, 12), metal);
    base.position.set(LAMP.x, LAMP.y - 0.11, LAMP.z); addLamp(base);
    for (let i = 0; i < 4; i++) {
      const bar = new THREE.Mesh(new THREE.CylinderGeometry(0.005, 0.005, 0.2, 4), metal);
      const a = (i / 4) * TAU + 0.4;
      bar.position.set(LAMP.x + Math.cos(a) * 0.08, LAMP.y, LAMP.z + Math.sin(a) * 0.08); addLamp(bar);
    }
    const hc = document.createElement('canvas'); hc.width = hc.height = 128;
    const hg = hc.getContext('2d'); const gr = hg.createRadialGradient(64, 64, 0, 64, 64, 64);
    gr.addColorStop(0, 'rgba(255,186,104,.32)'); gr.addColorStop(0.3, 'rgba(255,160,70,.08)'); gr.addColorStop(1, 'rgba(255,150,60,0)');
    hg.fillStyle = gr; hg.fillRect(0, 0, 128, 128);
    const halo = new THREE.Sprite(new THREE.SpriteMaterial({ map: new THREE.CanvasTexture(hc), transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, fog: false }));
    halo.position.copy(LAMP); halo.scale.setScalar(1.7); addLamp(halo);
  }

  // ── 劈柴墩
  {
    scene.add(buildStump(STUMP_R, STUMP_TOP, barkMaps, 4177));
    fixed(RAPIER.ColliderDesc.cylinder(0.09, STUMP_R * 1.2).setTranslation(0, 0.09, 0), 0.85);   // 根部撑开的那一圈
    // 根周围的雪堆：板根是从雪里伸出来的
    const m = { x: 0, z: 0, r: 2.5, sy: 0.196 };
    const sk = new THREE.Mesh(new THREE.SphereGeometry(m.r, 40, 16), snowMat);
    sk.position.set(0, -0.3, 0); sk.scale.y = m.sy; sk.receiveShadow = true; scene.add(sk);
    mounds.push(m);
  }

  // ── 柴垛
  const PILE_COLS = 6, PILE_ROWS = 6;
  const PILE_POS = new V3(-3.7, 0, -2.3);
  const pileSlots = [];
  let pileCount = 0;   // 已经码在垛上的
  let pileIn = 0;      // 算进这一垛的：码上的 + 还在半空的。满不满按它算，不按落地先后算
  let wedgeGeo = null, wedgeMats = null;
  {
    const post = new THREE.CylinderGeometry(0.05, 0.055, 1.6, 8);
    for (const x of [-0.16, PILE_COLS * 0.32 - 0.16]) {
      const m = new THREE.Mesh(post, darkWood);
      m.position.set(PILE_POS.x + x, 0.8, PILE_POS.z); m.castShadow = true; scene.add(m);
    }
    const rail = new THREE.Mesh(new THREE.BoxGeometry(PILE_COLS * 0.32 + 0.24, 0.07, 0.5), darkWood);
    rail.position.set(PILE_POS.x + (PILE_COLS * 0.32) / 2 - 0.16, 0.05, PILE_POS.z); rail.castShadow = true; scene.add(rail);
    fixed(RAPIER.ColliderDesc.cuboid(PILE_COLS * 0.16 + 0.16, 0.8, 0.3).setTranslation(PILE_POS.x + (PILE_COLS * 0.32) / 2 - 0.16, 0.8, PILE_POS.z));

    const wedge = [[0, 0]];
    for (let i = 0; i <= 8; i++) wedge.push([Math.cos((i / 8) * Math.PI * 0.5) * 0.23, Math.sin((i / 8) * Math.PI * 0.5) * 0.23]);
    const wKinds = ['cut', ...Array(8).fill('bark'), 'cut'];
    const wc = polyCentroid(wedge);
    const wGeo = buildPieceGeometry(wedge, wKinds, 0.62);
    wGeo.translate(-wc[0], -0.31, -wc[1]);
    const wMats = [new THREE.MeshStandardMaterial({ map: makeRingTexture(wrng, { S: 256 }), roughness: 0.85 }), matBark, matCut];
    wedgeGeo = wGeo; wedgeMats = wMats;
    const qx = new THREE.Quaternion().setFromAxisAngle(new V3(1, 0, 0), Math.PI / 2);
    for (let r = 0; r < PILE_ROWS; r++) {
      for (let c = 0; c < PILE_COLS; c++) {
        const m = new THREE.Mesh(wGeo, wMats);
        m.position.set(PILE_POS.x + c * 0.32 + (r % 2) * 0.07 + (wrng() - 0.5) * 0.04, 0.24 + r * 0.235, PILE_POS.z + (wrng() - 0.5) * 0.08);
        m.quaternion.copy(qx).multiply(new THREE.Quaternion().setFromAxisAngle(new V3(0, 1, 0), wrng() * TAU));
        m.castShadow = true; m.receiveShadow = true; m.userData.pop = 1;
        scene.add(m);
        if (r > 0) { m.visible = false; pileSlots.push(m); }
      }
    }
  }
  const PILE_TARGET = new V3(PILE_POS.x + 0.8, 1.05, PILE_POS.z);

  // ── 雪里戳出来的枯草：一丛一丛的，随风晃，有自己的影子
  {
    const pos = [], nrm = [], col = [], idx = [];
    const g = rngFrom(77), cBase = new THREE.Color(0x5d5236), cTip = new THREE.Color(0xd9c58c), cc = new THREE.Color();
    for (let b = 0; b < 9; b++) {
      const a = g() * TAU, h = 0.17 + g() * 0.21, w = 0.008 + g() * 0.006, bend = 0.04 + g() * 0.17, r0 = g() * 0.04;
      const dx = Math.cos(a), dz = Math.sin(a), SEG = 3, v0 = pos.length / 3, tint = 0.82 + g() * 0.3;
      for (let i = 0; i <= SEG; i++) {
        const t = i / SEG, out = r0 + bend * t * t, ww = w * (1 - t * 0.86);
        for (const sd of [-1, 1]) {
          pos.push(dx * out - dz * ww * sd, h * t * (1 - 0.18 * t * bend / 0.2), dz * out + dx * ww * sd);
          const nl = Math.hypot(dx * 0.45, 0.9, dz * 0.45); nrm.push(dx * 0.45 / nl, 0.9 / nl, dz * 0.45 / nl);
          cc.copy(cBase).lerp(cTip, Math.pow(t, 0.8)).multiplyScalar(tint); col.push(cc.r, cc.g, cc.b);
        }
      }
      for (let i = 0; i < SEG; i++) { const k = v0 + i * 2; idx.push(k, k + 1, k + 2, k + 1, k + 3, k + 2); }
    }
    const tuft = new THREE.BufferGeometry();
    tuft.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
    tuft.setAttribute('normal', new THREE.Float32BufferAttribute(nrm, 3));
    tuft.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
    tuft.setIndex(idx);

    // 风：整丛朝同一个方向倒，越往梢上晃得越厉害；影子用同一套位移
    const sway = (shader) => {
      shader.uniforms.uWind = windU;
      shader.vertexShader = 'uniform float uWind;\n' + shader.vertexShader.replace('#include <begin_vertex>', /* glsl */`
        #include <begin_vertex>
        {
          vec3 ip = instanceMatrix[3].xyz;
          float ph = ip.x * 0.9 + ip.z * 1.3;
          float gust = 0.55 + 0.45 * sin( uWind * 0.37 + ip.x * 0.21 - ip.z * 0.13 );
          float wv = ( 0.5 + sin( uWind * 1.7 + ph ) * 0.6 + sin( uWind * 3.3 + ph * 1.9 ) * 0.22 ) * gust;
          vec3 wl = normalize( vec3( 1.0, 0.0, 0.45 ) * mat3( instanceMatrix ) );
          transformed += wl * ( wv * position.y * position.y * 1.5 );
        }`);
    };
    const grassMat = new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.92, side: THREE.DoubleSide });
    grassMat.onBeforeCompile = (shader) => {
      shareUniforms(shader); sway(shader);
      // 叶片两面都按朝上的法线受光，不然背面一片黑
      shader.fragmentShader = shader.fragmentShader.replace('#include <normal_fragment_begin>', 'float faceDirection = 1.0; vec3 normal = normalize( vNormal ); vec3 nonPerturbedNormal = normal;');
    };
    grassMat.customProgramCacheKey = () => 'grass';
    const grassDepth = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking });
    grassDepth.onBeforeCompile = sway; grassDepth.customProgramCacheKey = () => 'grass-depth';
    const grassDist = new THREE.MeshDistanceMaterial();
    grassDist.onBeforeCompile = sway; grassDist.customProgramCacheKey = () => 'grass-dist';

    const groundY = (x, z) => {
      let y = 0;
      for (const m of mounds) { const d2 = (x - m.x) ** 2 + (z - m.z) ** 2; if (d2 < m.r * m.r) y = Math.max(y, -0.3 + m.sy * Math.sqrt(m.r * m.r - d2)); }
      return y;
    };
    const blocked = (x, z) => Math.hypot(x, z) < STUMP_R * 1.42 || roadWithin(x, z, 3.7)
      || (x > PILE_POS.x - 0.5 && x < PILE_POS.x + 2.4 && Math.abs(z - PILE_POS.z) < 0.65)
      || Math.hypot(x - LAMP.x, z - LAMP.z) < 0.22;
    const build = (spots, cast) => {
      const im = new THREE.InstancedMesh(tuft, grassMat, spots.length);
      const m4 = new THREE.Matrix4(), q = new THREE.Quaternion(), e = new THREE.Euler();
      spots.forEach(([x, z, sc], i) => {
        e.set((wrng() - 0.5) * 0.25, wrng() * TAU, (wrng() - 0.5) * 0.25);
        m4.compose(new V3(x, groundY(x, z) - 0.015, z), q.setFromEuler(e), new V3(sc, sc * (0.8 + wrng() * 0.5), sc));
        im.setMatrixAt(i, m4);
      });
      im.castShadow = cast; im.receiveShadow = true; im.frustumCulled = false;
      im.customDepthMaterial = grassDepth; im.customDistanceMaterial = grassDist;
      scene.add(im);
    };
    const yard = [], far = [];
    // 院子：成片地长，木墩根、树根、柴架脚下更密；木柴会落到的近处只留矮草
    const patch = (x, z) => Math.sin(x * 0.83 + 1.3) * Math.sin(z * 1.07 + 0.7) + 0.55 * Math.sin(x * 2.1 + z * 1.7);
    for (let i = 0; i < 6400; i++) {
      const a = wrng() * TAU, d = STUMP_R + 0.1 + Math.pow(wrng(), 0.7) * 11.5, x = Math.cos(a) * d, z = Math.sin(a) * d;
      if (blocked(x, z) || wrng() > 0.16 + 0.84 * clamp((patch(x, z) + 0.25) / 1.1, 0, 1)) continue;
      yard.push([x, z, d < 3.9 ? 0.4 + wrng() * 0.3 : 0.7 + wrng() * 0.75]);
    }
    for (let i = 0; i < 90; i++) { const a = wrng() * TAU, d = STUMP_R * 1.42 + wrng() * 0.4; yard.push([Math.cos(a) * d, Math.sin(a) * d, 0.45 + wrng() * 0.5]); }
    for (const [tx, tz, ts] of treeSpots) {
      if (Math.hypot(tx, tz) > 15) continue;
      for (let k = 0; k < 7; k++) { const a = wrng() * TAU, d = 0.14 * ts + wrng() * 0.5, x = tx + Math.cos(a) * d, z = tz + Math.sin(a) * d; if (!blocked(x, z)) yard.push([x, z, 0.7 + wrng() * 0.8]); }
    }
    for (let k = 0; k < 26; k++) yard.push([PILE_POS.x - 0.3 + wrng() * 2.5, PILE_POS.z + (wrng() < 0.5 ? -1 : 1) * (0.68 + wrng() * 0.2), 0.5 + wrng() * 0.5]);
    // 路两边稀稀拉拉的几丛（远，不投影）
    for (let i = 8; i < road.length; i += 1) {
      const a = road[i - 1], b = road[i], tx = b[0] - a[0], tz = b[1] - a[1], tl = Math.hypot(tx, tz) || 1;
      for (const side of [-1, 1]) for (let k = 0; k < 3; k++) {
        const off = 3.8 + wrng() * 3.4, x = b[0] + (tz / tl) * side * off + (wrng() - 0.5) * 2, z = b[1] - (tx / tl) * side * off + (wrng() - 0.5) * 2;
        if (Math.hypot(x, z) < 13 || roadNearest(x, z).d < 3.7 || Math.hypot(x - CABIN.x, z - CABIN.z) < 7) continue;
        far.push([x, z, 0.7 + wrng() * 0.8]);
      }
    }
    build(yard, true); build(far, false);
  }

  // ───────────────────────── 运柴：皮卡 / 小屋 / 壁炉 ─────────────────────────
  const PILE_CAP = pileSlots.length;
  const mk = (geo, mat, x, y, z, parent) => { const m = new THREE.Mesh(geo, mat); m.position.set(x, y, z); m.castShadow = true; m.receiveShadow = true; parent.add(m); return m; };
  // 按实际尺寸铺 UV 的盒子，贴图密度到处一致
  const uvBox = (w, h, d, s = 1.6) => {
    const g = new THREE.BoxGeometry(w, h, d), uv = g.attributes.uv;
    const dims = [[d, h], [d, h], [w, d], [w, d], [w, h], [w, h]];
    for (let f = 0; f < 6; f++) for (let k = 0; k < 4; k++) { const i = f * 4 + k; uv.setXY(i, (uv.getX(i) * dims[f][0]) / s, (uv.getY(i) * dims[f][1]) / s); }
    return g;
  };
  const QX90 = new THREE.Quaternion().setFromAxisAngle(new V3(1, 0, 0), Math.PI / 2);
  const lyingQuat = () => QX90.clone().multiply(new THREE.Quaternion().setFromAxisAngle(new V3(0, 1, 0), wrng() * TAU));

  // ── 皮卡（车头朝 +z）：按特斯拉 Cybertruck 的实际尺寸建的折面车身
  //    长 5.68 / 宽 2.03 / 高 1.79 / 轴距 3.63 / 轮胎直径 0.89（米）。不放任何车标。
  const truck = new THREE.Group(), truckBody = new THREE.Group();
  truck.add(truckBody); scene.add(truck);
  const cargo = [], wheels = [], frontPivots = [];
  const headMat = new THREE.MeshBasicMaterial({ color: 0x3a3626 });
  const tailMat = new THREE.MeshBasicMaterial({ color: 0x3a0c0a });
  const headLight = new THREE.SpotLight(0xfff0cf, 0, 38, 0.62, 0.75, 1.4);
  {
    const D = THREE.DoubleSide;
    const steel = new THREE.MeshStandardMaterial({ color: 0xc3c7cd, roughness: 0.4, metalness: 0.82, envMapIntensity: 5, side: D });
    const glass = new THREE.MeshStandardMaterial({ color: 0x141a28, roughness: 0.1, metalness: 0.35, envMapIntensity: 6, side: D });
    const trim = new THREE.MeshStandardMaterial({ color: 0x15161b, roughness: 0.8, metalness: 0.2, side: D });
    const tire = new THREE.MeshStandardMaterial({ color: 0x121216, roughness: 0.92 });
    const capMat = new THREE.MeshStandardMaterial({ color: 0x6e727a, roughness: 0.5, metalness: 0.6 });

    const NOSE = 2.72, TAIL = -2.94, AXLE = 1.82, CAB = -0.92, ROCK = 0.42, FLOOR = 0.84;
    const creaseY = (z) => lerp(1.04, 1.2, (NOSE - z) / (NOSE - TAIL));            // 腰线：从车头一路微微抬到车尾
    const creaseW = (z) => (z > 1.9 ? lerp(1.015, 0.985, (z - 1.9) / (NOSE - 1.9)) : 1.015);
    // 车顶棱线：车头 → 前挡根部 → 最高点 → 驾驶室后沿 → 车尾   [z, y, 半宽]
    const TOP = [[NOSE, 1.04, 0.985], [1.72, 1.245, 0.9], [0.5, 1.79, 0.7], [CAB, 1.575, 0.815], [TAIL, 1.27, 0.985]];
    const topAt = (z) => {
      for (let i = 0; i < TOP.length - 1; i++) if (z <= TOP[i][0] && z >= TOP[i + 1][0]) {
        const t = (TOP[i][0] - z) / (TOP[i][0] - TOP[i + 1][0]);
        return [lerp(TOP[i][1], TOP[i + 1][1], t), lerp(TOP[i][2], TOP[i + 1][2], t)];
      }
      return [TOP[0][1], TOP[0][2]];
    };
    const tris = new Map();
    const face = (mat, ...p) => { let a = tris.get(mat); if (!a) tris.set(mat, (a = [])); for (let i = 1; i < p.length - 1; i++) a.push(...p[0], ...p[i], ...p[i + 1]); };
    const both = (fn) => { fn(1); fn(-1); };
    // 上侧板上的一点：t=0 在腰线，t=1 在车顶棱线；out 是往外凸出一点（贴车窗用）
    const upper = (sx, z, t, out = 0) => { const [ty, tw] = topAt(z); return [sx * (lerp(creaseW(z), tw, t) + out), lerp(creaseY(z), ty, t), z]; };

    // 顶面：前备箱盖、前挡、玻璃顶
    const T = (i, sx) => [sx * TOP[i][2], TOP[i][1], TOP[i][0]];
    face(steel, T(0, -1), T(0, 1), T(1, 1), T(1, -1));
    face(glass, T(1, -1), T(1, 1), T(2, 1), T(2, -1));
    face(glass, T(2, -1), T(2, 1), T(3, 1), T(3, -1));
    both((sx) => {
      // 上侧板（含货斗两边的斜撑）+ 车窗
      for (let i = 0; i < TOP.length - 1; i++) { const z0 = TOP[i][0], z1 = TOP[i + 1][0]; face(steel, upper(sx, z0, 1), upper(sx, z1, 1), upper(sx, z1, 0), upper(sx, z0, 0)); }
      for (const W of [[[1.46, 0.22, 0.8], [0.5, 0.13, 0.9], [-0.14, 0.148, 0.885]], [[-0.2, 0.15, 0.88], [-0.84, 0.17, 0.86]]]) { // 前门窗、后门窗，中间隔一道 B 柱
        for (let i = 0; i < W.length - 1; i++) {
          const [z0, a0, b0] = W[i], [z1, a1, b1] = W[i + 1];
          face(glass, upper(sx, z0, b0, 0.006), upper(sx, z1, b1, 0.006), upper(sx, z1, a1, 0.006), upper(sx, z0, a0, 0.006));
        }
      }
      // 斜撑的顶面和内侧
      const r = upper(sx, CAB, 1), t = upper(sx, TAIL, 1), ri = [r[0] - sx * 0.13, r[1], r[2]], ti = [t[0] - sx * 0.13, t[1], t[2] + 0.1];
      face(steel, r, t, ti, ri);
      face(trim, ri, ti, [ti[0], FLOOR, ti[2]], [ri[0], FLOOR, ri[2]]);
      // 后视镜
      const mz = 1.3, m0 = upper(sx, mz, 0.42);
      mk(new THREE.BoxGeometry(0.2, 0.11, 0.07), trim, m0[0] + sx * 0.09, m0[1] + 0.02, mz, truckBody);
    });
    // 驾驶室后墙 + 后窗
    { const r = upper(1, CAB, 1), l = upper(-1, CAB, 1); face(steel, l, r, [0.86, FLOOR, CAB], [-0.86, FLOOR, CAB]); face(glass, [-0.6, 1.5, CAB - 0.006], [0.6, 1.5, CAB - 0.006], [0.6, 1.2, CAB - 0.006], [-0.6, 1.2, CAB - 0.006]); }
    // 货斗底、尾门（外、顶、内）
    face(trim, [-0.87, FLOOR, CAB], [0.87, FLOOR, CAB], [0.87, FLOOR, TAIL + 0.1], [-0.87, FLOOR, TAIL + 0.1]);
    { const ty = 1.27, w = 0.985, cw = creaseW(TAIL);
      face(steel, [-w, ty, TAIL], [w, ty, TAIL], [cw, creaseY(TAIL), TAIL], [cw, 0.62, TAIL], [-cw, 0.62, TAIL], [-cw, creaseY(TAIL), TAIL]);
      face(steel, [-w, ty, TAIL], [w, ty, TAIL], [w, ty, TAIL + 0.1], [-w, ty, TAIL + 0.1]);
      face(trim, [-0.87, ty, TAIL + 0.1], [0.87, ty, TAIL + 0.1], [0.87, FLOOR, TAIL + 0.1], [-0.87, FLOOR, TAIL + 0.1]);
      face(trim, [-cw, 0.62, TAIL], [cw, 0.62, TAIL], [0.975, ROCK, TAIL + 0.14], [-0.975, ROCK, TAIL + 0.14]); }
    // 车头：钢面 + 下面的黑色保险杠
    { const w = 0.985; face(steel, [-w, 1.04, NOSE], [w, 1.04, NOSE], [w, 0.62, NOSE], [-w, 0.62, NOSE]); face(trim, [-w, 0.62, NOSE], [w, 0.62, NOSE], [0.975, ROCK, NOSE - 0.1], [-0.975, ROCK, NOSE - 0.1]); }
    for (const [mat, arr] of tris) {
      const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(arr, 3)); g.computeVertexNormals();
      mk(g, mat, 0, 0, 0, truckBody);
    }
    // 下侧板：腰线以下，带两个梯形轮拱；越往下略微内收
    {
      const sh = new THREE.Shape();
      const P = [[NOSE, creaseY(NOSE)], [TAIL, creaseY(TAIL)], [TAIL, 0.62], [TAIL + 0.14, ROCK],
        [-AXLE - 0.62, ROCK], [-AXLE - 0.37, 0.96], [-AXLE + 0.37, 0.96], [-AXLE + 0.62, ROCK],
        [AXLE - 0.62, ROCK], [AXLE - 0.37, 0.96], [AXLE + 0.37, 0.96], [AXLE + 0.62, ROCK], [NOSE - 0.1, ROCK], [NOSE, 0.62]];
      sh.moveTo(P[0][0], P[0][1]); for (let i = 1; i < P.length; i++) sh.lineTo(P[i][0], P[i][1]);
      const flare = (zc) => {
        const f = new THREE.Shape();
        f.moveTo(zc - 0.75, ROCK); f.lineTo(zc - 0.46, 1.07); f.lineTo(zc + 0.46, 1.07); f.lineTo(zc + 0.75, ROCK);
        f.lineTo(zc + 0.62, ROCK); f.lineTo(zc + 0.37, 0.96); f.lineTo(zc - 0.37, 0.96); f.lineTo(zc - 0.62, ROCK);
        return f;
      };
      const bend = (shape, sx, out) => {
        const g = new THREE.ShapeGeometry(shape), pa = g.attributes.position;
        for (let i = 0; i < pa.count; i++) { const z = pa.getX(i), y = pa.getY(i); pa.setXYZ(i, sx * (lerp(0.975, creaseW(z), clamp((y - ROCK) / (creaseY(z) - ROCK), 0, 1)) + out), y, z); }
        g.computeVertexNormals(); return g;
      };
      both((sx) => {
        mk(bend(sh, sx, 0), steel, 0, 0, 0, truckBody);
        for (const zc of [AXLE, -AXLE]) {
          mk(bend(flare(zc), sx, 0.03), trim, 0, 0, 0, truckBody);                               // 黑色轮眉
          mk(new THREE.BoxGeometry(0.4, 0.04, 1.0), trim, sx * 0.84, 0.98, zc, truckBody);        // 轮拱顶
        }
      });
    }
    const b = (w, h, d, mat, x, y, z) => mk(new THREE.BoxGeometry(w, h, d), mat, x, y, z, truckBody);
    b(1.3, 0.56, NOSE - TAIL - 0.2, trim, 0, 0.68, (NOSE + TAIL) / 2);    // 底盘
    b(1.94, 0.035, 0.03, headMat, 0, 1.018, NOSE + 0.012);               // 车头贯穿灯带
    b(1.96, 0.045, 0.03, tailMat, 0, 1.2, TAIL - 0.012);                 // 车尾贯穿灯带
    for (const sx of [-1, 1]) b(0.26, 0.05, 0.03, headMat, sx * 0.7, 0.76, NOSE + 0.012); // 保险杠里的大灯
    headLight.position.set(0, 0.95, NOSE - 0.1); headLight.target.position.set(0, 0.1, 13);
    truck.add(headLight, headLight.target);

    const wg = new THREE.CylinderGeometry(0.445, 0.445, 0.32, 24); wg.rotateZ(Math.PI / 2);
    const hg = new THREE.CylinderGeometry(0.3, 0.3, 0.33, 7); hg.rotateZ(Math.PI / 2);
    const sg = new THREE.BoxGeometry(0.34, 0.07, 0.5);
    for (const [sx, z] of [[-1, AXLE], [1, AXLE], [-1, -AXLE], [1, -AXLE]]) {
      const pivot = new THREE.Group(); pivot.position.set(sx * 0.86, 0.445, z); truck.add(pivot);
      const w = new THREE.Group(); pivot.add(w);
      mk(wg, tire, 0, 0, 0, w); mk(hg, trim, 0, 0, 0, w);
      for (let k = 0; k < 3; k++) mk(sg, capMat, 0, 0, 0, w).rotation.x = (k * Math.PI) / 3;
      wheels.push(w); if (z > 0) frontPivots.push(pivot);
    }
    // 货斗里的柴：和柴垛一块对一块
    for (let i = 0; i < PILE_CAP; i++) {
      const layer = Math.floor(i / 15), r = Math.floor((i % 15) / 5), c = i % 5;
      const m = mk(wedgeGeo, wedgeMats, -0.62 + c * 0.31 + (wrng() - 0.5) * 0.04, FLOOR + 0.13 + layer * 0.235, -2.5 + r * 0.62 + (wrng() - 0.5) * 0.04, truckBody);
      m.quaternion.copy(lyingQuat());
      m.visible = false; cargo.push(m);
    }
  }
  truck.position.set(road[0][0], 0, road[0][1]); truck.rotation.y = START_TH;

  // ── 小屋（门朝 +z，壁炉在后墙）
  const cabin = new THREE.Group();
  cabin.position.copy(CABIN); cabin.rotation.y = CABIN_ROT; scene.add(cabin);
  const CW = 9, CD = 7, WALL_H = 3.0, FLOOR = 0.2, FX = -1.3, Z0 = -CD / 2 + 0.3, ROOF_A = 0.6;
  const HEARTH_COLS = 10, HEARTH_ROWS = 6, FIRE_I = 17;
  const flames = [], hearthSlots = [], smoke = [];
  let feedLog = null, hearthShadow = null, hearthShadowN = -1;
  const fireLight = new THREE.PointLight(0xff8a3a, FIRE_I, 16, 1.8);
  // 烧着的柴：焦黑的底子上有一道道发红的裂纹
  const fireLogMat = (() => {
    const c = document.createElement('canvas'); c.width = 256; c.height = 128;
    const g = c.getContext('2d'), r = rngFrom(311);
    g.fillStyle = '#000'; g.fillRect(0, 0, 256, 128);
    g.lineCap = 'round';
    for (let i = 0; i < 34; i++) {
      let x = r() * 256, y = r() * 128; const hot = r();
      g.strokeStyle = `rgba(255,${Math.round(50 + hot * 90)},${Math.round(6 + hot * 24)},${0.3 + hot * 0.55})`; g.lineWidth = 0.8 + r() * 1.8;
      g.beginPath(); g.moveTo(x, y);
      for (let k = 0; k < 5; k++) { x += (r() - 0.5) * 44; y += (r() - 0.5) * 16; g.lineTo(x, y); }
      g.stroke();
    }
    return new THREE.MeshStandardMaterial({ color: 0x120c09, roughness: 1, emissive: 0xffffff, emissiveMap: canvasTex(c, { repeat: true }), emissiveIntensity: 1, normalMap: barkMaps.normalMap });
  })();
  const NOISE_GLSL = /* glsl */`
    float hash(vec2 p){ return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453); }
    float noise(vec2 p){ vec2 i = floor(p), f = fract(p); f = f * f * (3.0 - 2.0 * f);
      return mix(mix(hash(i), hash(i + vec2(1.0, 0.0)), f.x), mix(hash(i + vec2(0.0, 1.0)), hash(i + vec2(1.0, 1.0)), f.x), f.y); }
    float fbm(vec2 p){ float a = 0.5, s = 0.0; for (int i = 0; i < 5; i++) { s += a * noise(p); p = p * 2.03 + vec2(1.7, 9.2); a *= 0.5; } return s; }`;
  const fireU = { t: { value: 0 }, power: { value: 1 } };
  const EMBERS = 70, emberPos = new Float32Array(EMBERS * 3), emberVel = new Float32Array(EMBERS * 3), emberCol = new Float32Array(EMBERS * 3), emberLife = new Float32Array(EMBERS * 2);
  const emberGeo = new THREE.BufferGeometry();
  {
    const wallTex = barkMaps.map.clone(); wallTex.rotation = Math.PI / 2;
    const wallNrm = barkMaps.normalMap.clone(); wallNrm.rotation = Math.PI / 2;
    const wallMat = new THREE.MeshStandardMaterial({ color: 0xb08a66, map: wallTex, normalMap: wallNrm, roughness: 0.95 });
    const paint = (w, h, fn) => { const cv = document.createElement('canvas'); cv.width = w; cv.height = h; fn(cv.getContext('2d'), w, h); return cv; };
    const ir = rngFrom(909);
    // 地板：一条条宽木板，深浅不一，有拼缝和钉眼，磨得有点发亮
    const plankCv = paint(512, 512, (g, W, H) => {
      const N = 8, ph = H / N;
      for (let r = 0; r < N; r++) {
        let x = -ir() * 200;
        while (x < W) {
          const w = 170 + ir() * 220, v = ir();
          g.fillStyle = `rgb(${Math.round(128 + v * 44)},${Math.round(82 + v * 32)},${Math.round(46 + v * 22)})`;
          g.fillRect(x, r * ph, w, ph);
          for (let k = 0; k < 26; k++) { g.fillStyle = `rgba(${ir() < 0.5 ? '60,34,16' : '214,160,104'},${0.04 + ir() * 0.08})`; g.fillRect(x, r * ph + ir() * ph, w, 1 + ir() * 1.6); }
          g.fillStyle = 'rgba(30,18,10,0.75)'; g.fillRect(x + w - 2, r * ph, 2.5, ph);
          for (const dy of [0.25, 0.75]) { g.fillStyle = 'rgba(24,16,10,0.7)'; g.beginPath(); g.arc(x + w - 12, (r + dy) * ph, 2, 0, TAU); g.fill(); }
          x += w;
        }
        g.fillStyle = 'rgba(26,15,8,0.8)'; g.fillRect(0, r * ph, W, 2.5);
      }
    });
    const floorMat = new THREE.MeshStandardMaterial({ map: canvasTex(plankCv, { repeat: true }), normalMap: normalFromLum(plankCv, 2.2), roughness: 0.58, color: 0xd9c2a8 });
    // 格子呢（毯子、窗帘用）
    const plaidCv = paint(128, 128, (g, W) => {
      g.fillStyle = '#8d2222'; g.fillRect(0, 0, W, W);
      const band = (o, w, col) => { g.fillStyle = col; g.fillRect(o, 0, w, W); g.fillRect(0, o, W, w); };
      band(0, 30, 'rgba(34,48,40,0.55)'); band(64, 30, 'rgba(34,48,40,0.55)'); band(42, 5, 'rgba(240,226,196,0.6)'); band(106, 5, 'rgba(240,226,196,0.6)'); band(13, 3, 'rgba(226,190,90,0.5)'); band(77, 3, 'rgba(226,190,90,0.5)');
      for (let i = 0; i < W; i += 2) { g.fillStyle = 'rgba(0,0,0,0.07)'; g.fillRect(i, 0, 1, W); g.fillRect(0, i, W, 1); }
    });
    const plaidTex = canvasTex(plaidCv, { repeat: true });
    const plaidMat = new THREE.MeshStandardMaterial({ map: plaidTex, roughness: 1, side: THREE.DoubleSide });
    // 窗外：夜色里的雪林
    const nightCv = paint(256, 192, (g, W, H) => {
      const sky = g.createLinearGradient(0, 0, 0, H); sky.addColorStop(0, '#0b1230'); sky.addColorStop(0.65, '#1c2a5c'); sky.addColorStop(1, '#31407a');
      g.fillStyle = sky; g.fillRect(0, 0, W, H);
      for (let i = 0; i < 9; i++) {
        const x = ir() * W, h = 70 + ir() * 80, w = h * 0.36, far = ir();
        for (let k = 0; k < 7; k++) { const t = k / 7; g.fillStyle = `rgb(${Math.round(10 + far * 24)},${Math.round(20 + far * 30)},${Math.round(34 + far * 44)})`; g.beginPath(); g.moveTo(x, H - 24 - h + t * h * 0.9); g.lineTo(x - w * (0.25 + t * 0.75), H - 24 - h + (t + 0.22) * h); g.lineTo(x + w * (0.25 + t * 0.75), H - 24 - h + (t + 0.22) * h); g.fill();
          g.fillStyle = 'rgba(206,218,246,0.5)'; g.fillRect(x - w * (0.15 + t * 0.5), H - 24 - h + (t + 0.1) * h, w * (0.3 + t), 2); }
      }
      g.fillStyle = '#aab8e2'; g.fillRect(0, H - 26, W, 26);
      for (let i = 0; i < 150; i++) { g.fillStyle = `rgba(240,244,255,${0.3 + ir() * 0.6})`; g.beginPath(); g.arc(ir() * W, ir() * H, 0.6 + ir() * 1.3, 0, TAU); g.fill(); }
      for (const [cx, cy] of [[0, 0], [W, 0], [0, H], [W, H]]) { const f = g.createRadialGradient(cx, cy, 0, cx, cy, 70); f.addColorStop(0, 'rgba(226,236,255,0.55)'); f.addColorStop(1, 'rgba(226,236,255,0)'); g.fillStyle = f; g.fillRect(0, 0, W, H); }
    });
    // 石块贴图
    const sc = document.createElement('canvas'); sc.width = sc.height = 256;
    const sg = sc.getContext('2d'), sr = rngFrom(77);
    sg.fillStyle = '#2a2624'; sg.fillRect(0, 0, 256, 256);
    for (let row = 0; row < 6; row++) {
      let x = -sr() * 40;
      while (x < 256) {
        const w = 38 + sr() * 52, v = Math.round(92 + sr() * 46);
        sg.fillStyle = `rgb(${v + 6},${v},${v - 6})`;
        sg.beginPath();
        if (sg.roundRect) sg.roundRect(x + 2, row * 43 + 2, w - 4, 39, 6); else sg.rect(x + 2, row * 43 + 2, w - 4, 39);
        sg.fill();
        x += w;
      }
    }
    for (let i = 0; i < 900; i++) { sg.fillStyle = `rgba(0,0,0,${sr() * 0.12})`; sg.fillRect(sr() * 256, sr() * 256, 2, 2); }
    const stoneTex = canvasTex(sc, { repeat: true });
    const stone = new THREE.MeshStandardMaterial({ map: stoneTex, bumpMap: stoneTex, bumpScale: 1.5, roughness: 1 });
    const soot = new THREE.MeshStandardMaterial({ color: 0x0b0908, roughness: 1 });
    const c = (w, h, d, mat, x, y, z, s) => mk(uvBox(w, h, d, s), mat, x, y, z, cabin);

    c(CW, FLOOR, CD, floorMat, 0, FLOOR / 2, 0, 1.2);
    const wy = FLOOR + WALL_H / 2, TOP = FLOOR + WALL_H;
    c(CW, WALL_H, 0.3, wallMat, 0, wy, -CD / 2 + 0.15);
    for (const sx of [-1, 1]) c(0.3, WALL_H, CD - 0.6, wallMat, sx * (CW / 2 - 0.15), wy, 0);
    const fw = CW / 2 - 0.75;
    for (const sx of [-1, 1]) c(fw, WALL_H, 0.3, wallMat, sx * (0.75 + fw / 2), wy, CD / 2 - 0.15);
    c(1.5, WALL_H - 2.2, 0.3, wallMat, 0, FLOOR + 2.2 + (WALL_H - 2.2) / 2, CD / 2 - 0.15);
    c(1.5, 2.2, 0.1, darkWood, 0, FLOOR + 1.1, CD / 2 - 0.15);       // 门
    c(2.2, 0.14, 0.9, floorMat, 0, 0.07, CD / 2 + 0.45);              // 门槛

    // 人字屋顶 + 积雪
    const run = CD / 2 + 0.5, slope = run / Math.cos(ROOF_A), tanA = Math.tan(ROOF_A);
    for (const sz of [-1, 1]) {
      const y = TOP + (CD / 2 - run / 2) * tanA, ny = Math.cos(ROOF_A), nz = Math.sin(ROOF_A) * sz;
      const slab = c(CW + 1.0, 0.2, slope, darkWood, 0, y + ny * 0.12, sz * (run / 2) + nz * 0.12);
      slab.rotation.x = sz * ROOF_A;
      const sn = mk(new THREE.BoxGeometry(CW + 1.1, 0.16, slope + 0.1), snowMat, 0, y + ny * 0.3, sz * (run / 2) + nz * 0.3, cabin);
      sn.rotation.x = sz * ROOF_A;
    }
    {
      const sh = new THREE.Shape(); sh.moveTo(-CD / 2, 0); sh.lineTo(CD / 2, 0); sh.lineTo(0, (CD / 2) * tanA); sh.closePath();
      const gg = new THREE.ExtrudeGeometry(sh, { depth: 0.3, bevelEnabled: false }); gg.rotateY(-Math.PI / 2);
      mk(gg, wallMat, CW / 2, TOP, 0, cabin); mk(gg, wallMat, -CW / 2 + 0.3, TOP, 0, cabin);
    }
    for (const z of [-1.3, 1.3]) c(CW - 0.6, 0.22, 0.22, darkWood, 0, TOP - 0.05, z);   // 横梁

    // 烟囱（屋外）
    c(1.7, 6.6, 1.0, stone, FX, 3.3, -CD / 2 - 0.35);
    c(1.95, 0.16, 1.25, stone, FX, 6.68, -CD / 2 - 0.35);

    // 壁炉
    const HB = FLOOR + 0.16;                                         // 炉床面
    c(3.2, 0.16, 1.4, stone, FX, FLOOR + 0.08, Z0 + 0.7);
    for (const sx of [-1, 1]) c(0.62, 1.55, 0.75, stone, FX + sx * 1.06, HB + 0.775, Z0 + 0.375);
    c(3.1, 0.2, 0.95, darkWood, FX, HB + 1.65, Z0 + 0.475);           // 壁炉架
    c(2.4, 1.3, 0.6, stone, FX, HB + 1.75 + 0.65, Z0 + 0.3);          // 烟道
    c(1.5, 1.55, 0.06, soot, FX, HB + 0.775, Z0 + 0.16);
    c(1.5, 0.02, 0.75, soot, FX, HB + 0.01, Z0 + 0.375);
    const lg = new THREE.CylinderGeometry(0.1, 0.115, 0.95, 10); lg.rotateZ(Math.PI / 2);
    mk(lg, fireLogMat, FX, HB + 0.13, Z0 + 0.3, cabin);
    mk(lg, fireLogMat, FX + 0.04, HB + 0.13, Z0 + 0.54, cabin).rotation.y = 0.12;
    const topLog = mk(lg, fireLogMat, FX - 0.03, HB + 0.32, Z0 + 0.42, cabin); topLog.rotation.set(0, 0.5, 0.1);
    mk(lg, fireLogMat, FX + 0.36, HB + 0.3, Z0 + 0.36, cabin).rotation.set(0, -0.9, -0.12);
    // 炭火床：一粒粒暗红的炭，亮处随呼吸明灭
    {
      const m = new THREE.Mesh(new THREE.PlaneGeometry(1.3, 0.62), new THREE.ShaderMaterial({
        uniforms: { uTime: fireU.t, uPower: fireU.power },
        vertexShader: 'varying vec2 vUv; void main(){ vUv = uv; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }',
        fragmentShader: /* glsl */`uniform float uTime; uniform float uPower; varying vec2 vUv;` + NOISE_GLSL + /* glsl */`
          void main(){
            vec2 p = vUv * vec2(26.0, 13.0), c = floor(p), f = fract(p) - 0.5;
            float coal = hash(c + 3.1);
            float lump = 1.0 - smoothstep(0.22, 0.5, length(f + (vec2(hash(c), hash(c + 7.7)) - 0.5) * 0.3));
            float breath = 0.35 + 0.65 * fbm(vUv * vec2(5.0, 3.0) + vec2(uTime * 0.22, -uTime * 0.31) + coal * 4.0);
            float heat = lump * (0.25 + 0.75 * coal) * breath * (0.45 + 0.75 * uPower);
            float edge = smoothstep(0.0, 0.16, vUv.x) * smoothstep(0.0, 0.16, 1.0 - vUv.x) * smoothstep(0.0, 0.2, vUv.y) * smoothstep(0.0, 0.2, 1.0 - vUv.y);
            heat *= edge;
            vec3 col = mix(vec3(0.45, 0.03, 0.0), vec3(1.0, 0.3, 0.03), smoothstep(0.15, 0.5, heat));
            col = mix(col, vec3(1.0, 0.72, 0.25), smoothstep(0.5, 0.85, heat));
            gl_FragColor = vec4(col * heat * 2.6, 1.0);
          }`,
        blending: THREE.AdditiveBlending, depthWrite: false, transparent: true,
      }));
      m.rotation.x = -Math.PI / 2; m.position.set(FX, HB + 0.03, Z0 + 0.42); cabin.add(m);
    }

    // 火焰：前后叠几层面片。每层先把坐标用噪声扭一遍再取噪声，往上窜的同时被"吃"成一条条火舌；
    //       颜色按温度走：根部发白发黄，往上橙、红，贴着柴的地方带一点蓝。
    const FLAME_VS = 'varying vec2 vUv; void main(){ vUv = uv; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }';
    const FLAME_FS = /* glsl */`
      uniform float uTime; uniform float uSeed; uniform float uPower; uniform float uGain; varying vec2 vUv;` + NOISE_GLSL + /* glsl */`
      void main(){
        float y = clamp(vUv.y, 0.0, 1.0); // 多重采样的边缘会外插出负数，pow 出 NaN 后被辉光抹成一大片黑
        float x = (vUv.x - 0.5) * 2.0, t = uTime;
        x += (fbm(vec2(y * 1.3 - t * 0.75, uSeed * 3.1)) - 0.5) * 0.75 * y;                 // 整片被气流带着左右摆
        vec2 q = vec2(x * 1.9 + uSeed, y * 2.3 - t * 2.1);
        vec2 w = vec2(fbm(q * 1.15 + vec2(0.0, -t * 0.7)), fbm(q * 1.15 + vec2(5.2, 1.3 - t * 0.55)));
        float n = fbm(q + (w - 0.5) * 1.5);
        float fine = fbm(vec2(x * 5.5 - uSeed, y * 6.5 - t * 4.0));
        // 火根：沿着柴有几处起火点
        float a1 = 0.1 + 0.25 * sin(uSeed), a2 = -0.52 + 0.14 * cos(uSeed * 2.3), a3 = 0.56 + 0.1 * sin(uSeed * 1.7);
        float base = 0.95 * exp(-pow((x - a1) / 0.42, 2.0)) + 0.6 * exp(-pow((x - a2) / 0.24, 2.0)) + 0.6 * exp(-pow((x - a3) / 0.22, 2.0));
        base = clamp(base, 0.0, 1.0) * (0.5 + 0.5 * uPower);
        float h = y / (0.42 + 0.58 * uPower);                                              // 火旺就窜得高
        float temp = base * (1.05 - 0.2 * h) + (n - 0.5) * 1.5 + (fine - 0.5) * 0.35 - h * (1.0 + 1.3 * (1.0 - base)) - 0.1;
        temp *= smoothstep(0.0, 0.05, y) * smoothstep(1.0, 0.86, y);
        temp = clamp(temp * 1.7, 0.0, 1.3);
        vec3 col = mix(vec3(0.3, 0.015, 0.0), vec3(1.0, 0.16, 0.015), smoothstep(0.04, 0.34, temp));
        col = mix(col, vec3(1.0, 0.46, 0.05), smoothstep(0.3, 0.6, temp));
        col = mix(col, vec3(1.0, 0.8, 0.28), smoothstep(0.56, 0.92, temp));
        col = mix(col, vec3(1.0, 0.95, 0.74), smoothstep(0.95, 1.25, temp));
        col += vec3(0.05, 0.12, 0.5) * smoothstep(0.14, 0.02, y) * base;                     // 贴着柴的蓝焰
        float a = smoothstep(0.03, 0.42, temp);
        gl_FragColor = vec4(max(col * (0.45 + temp * 0.42) * uGain, 0.0), clamp(a, 0.0, 1.0));
      }`;
    //            x      z     朝向   种子   宽    高    亮度
    for (const [dx, dz, ry, seed, fw, fh, gain] of [
      [0.0, -0.16, 0.0, 1.3, 1.45, 1.55, 0.4], [-0.05, 0.0, 0.12, 4.9, 1.4, 1.45, 0.44], [0.06, 0.14, -0.1, 8.2, 1.35, 1.3, 0.44],
      [-0.3, 0.05, 0.75, 12.6, 0.95, 1.2, 0.26], [0.32, 0.05, -0.75, 17.3, 0.95, 1.2, 0.26], [0.0, 0.24, 0.0, 23.7, 1.2, 0.95, 0.3],
    ]) {
      const m = new THREE.Mesh(new THREE.PlaneGeometry(fw, fh), new THREE.ShaderMaterial({
        uniforms: { uTime: fireU.t, uPower: fireU.power, uSeed: { value: seed }, uGain: { value: gain } },
        vertexShader: FLAME_VS, fragmentShader: FLAME_FS, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, side: THREE.DoubleSide,
      }));
      m.position.set(FX + dx, HB + 0.08 + fh / 2, Z0 + 0.42 + dz); m.rotation.y = ry;
      cabin.add(m); flames.push(m);
    }
    fireLight.position.set(FX, HB + 0.85, Z0 + 1.15);
    fireLight.castShadow = true;
    fireLight.shadow.mapSize.set(512, 512);
    fireLight.shadow.camera.near = 0.1; fireLight.shadow.camera.far = 12;
    fireLight.shadow.bias = -0.004; fireLight.shadow.normalBias = 0.03; fireLight.shadow.radius = 5;
    cabin.add(fireLight); fireLight.userData.indoor = true;   // indoor：只照得到小屋这一带的灯，小游戏包在院子里会把它们关掉
    // 火星
    for (let i = 0; i < EMBERS; i++) emberPos[i * 3 + 1] = -99;
    emberGeo.setAttribute('position', new THREE.BufferAttribute(emberPos, 3));
    emberGeo.setAttribute('color', new THREE.BufferAttribute(emberCol, 3));
    const ep = new THREE.Points(emberGeo, new THREE.PointsMaterial({ vertexColors: true, size: 0.03, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending }));
    ep.frustumCulled = false; cabin.add(ep);

    // 壁炉旁的柴架
    c(3.6, 0.07, 0.6, darkWood, 2.4, FLOOR + 0.035, Z0 + 0.36);
    for (const x of [0.62, 4.02]) mk(new THREE.CylinderGeometry(0.05, 0.055, 1.7, 8), darkWood, x, FLOOR + 0.85, Z0 + 0.36, cabin);
    for (let r = 0; r < HEARTH_ROWS; r++) for (let k = 0; k < HEARTH_COLS; k++) {
      const m = mk(wedgeGeo, wedgeMats, 0.86 + k * 0.32 + (r % 2) * 0.07 + (wrng() - 0.5) * 0.04, FLOOR + 0.24 + r * 0.235, Z0 + 0.36 + (wrng() - 0.5) * 0.08, cabin);
      m.quaternion.copy(lyingQuat()); m.visible = false; m.userData.pop = 1;
      hearthSlots.push(m);
    }
    // 存柴的影子替身。每根柴是 3 组材质 = 3 次绘制，炉火是点光，阴影要按立方体的面各画一遍，
    // 60 根柴的影子就占掉屋里一半的绘制调用（手机上正是卡在调用次数上）。
    // 所以柴自己不投影了，由这一个 InstancedMesh 替它们投：同样的形状和位置，一次画完；
    // 主画面里它不写颜色也不写深度，等于看不见
    for (const m of hearthSlots) m.castShadow = false;
    hearthShadow = new THREE.InstancedMesh(wedgeGeo, new THREE.MeshBasicMaterial({ colorWrite: false, depthWrite: false }), hearthSlots.length);
    hearthShadow.castShadow = true; hearthShadow.frustumCulled = false; hearthShadow.count = 0;
    // 和树干一样：批量绘制的，用自己的深度材质
    hearthShadow.customDepthMaterial = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking });
    hearthShadow.customDistanceMaterial = new THREE.MeshDistanceMaterial();
    hearthShadow.userData.indoor = true;   // 小游戏进屋时会把屋外的 InstancedMesh 藏起来，这个是屋里的，别藏
    cabin.add(hearthShadow);

    feedLog = mk(wedgeGeo, wedgeMats, 0, 0, 0, cabin); feedLog.visible = false;

    // ── 屋里的陈设 ──
    const BX = 2.5, BY = 2.25;                                        // 后墙上那扇窗的中心
    // 原木墙：后墙和两面山墙的里侧，一根根横着垒起来，窗洞处断开
    {
      const logTex = splitMaps.map.clone(); logTex.repeat.set(1, 3);
      const logNrm = splitMaps.normalMap.clone(); logNrm.repeat.set(1, 3);
      const logMat = new THREE.MeshStandardMaterial({ color: 0xb98652, map: logTex, normalMap: logNrm, roughness: 0.72 });
      const LR = 0.155, parts = [];
      const seg = (along, a0, a1, y, fixedCoord) => {
        const g = new THREE.CylinderGeometry(LR, LR, a1 - a0, 12, 1, true);
        if (along === 'x') { g.rotateZ(Math.PI / 2); g.translate((a0 + a1) / 2, y, fixedCoord); } else { g.rotateX(Math.PI / 2); g.translate(fixedCoord, y, (a0 + a1) / 2); }
        parts.push(g);
      };
      for (let k = 0; k < 10; k++) {
        const y = FLOOR + 0.15 + k * 0.3 + (ir() - 0.5) * 0.012;
        const xa = -CW / 2 + 0.3, xb = CW / 2 - 0.3, za = -CD / 2 + 0.3, zb = CD / 2 - 0.3;
        if (y > BY - 0.62 && y < BY + 0.62) { seg('x', xa, BX - 0.74, y, Z0 - 0.03); seg('x', BX + 0.74, xb, y, Z0 - 0.03); } else seg('x', xa, xb, y, Z0 - 0.03);
        for (const sx of [-1, 1]) {
          const fx = sx * (CW / 2 - 0.3 + 0.03);
          if (y > 1.9 - 0.62 && y < 1.9 + 0.62) { seg('z', za, 0.5 - 0.74, y, fx); seg('z', 0.5 + 0.74, zb, y, fx); } else seg('z', za, zb, y, fx);
        }
      }
      mk(mergeGeometries(parts), logMat, 0, 0, 0, cabin);
    }

    // 窗：屋外看是暖黄的，屋里看是夜色里的雪林
    const warm = new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffb060).multiplyScalar(1.7) });
    const night = new THREE.MeshBasicMaterial({ map: canvasTex(nightCv), color: new THREE.Color(0xffffff).multiplyScalar(0.85) });
    const pane = new THREE.PlaneGeometry(1.4, 1.0);
    const win = (mat, x, y, z, ry) => { const m = new THREE.Mesh(pane, mat); m.position.set(x, y, z); m.rotation.y = ry; cabin.add(m); };
    win(warm, 2.6, 1.9, CD / 2 + 0.012, 0); win(night, 2.6, 1.9, CD / 2 - 0.312, Math.PI);
    win(warm, -2.6, 1.9, CD / 2 + 0.012, 0); win(night, -2.6, 1.9, CD / 2 - 0.312, Math.PI);
    win(warm, -CW / 2 - 0.012, 1.9, 0.5, -Math.PI / 2); win(night, -CW / 2 + 0.312, 1.9, 0.5, Math.PI / 2);
    win(warm, CW / 2 + 0.012, 1.9, 0.5, Math.PI / 2); win(night, CW / 2 - 0.312, 1.9, 0.5, -Math.PI / 2);
    win(warm, BX, BY, -CD / 2 - 0.012, Math.PI); win(night, BX, BY, Z0 + 0.012, 0);
    for (const [x, z, ry] of [[2.6, CD / 2 + 0.02, 0], [-2.6, CD / 2 + 0.02, 0], [2.6, CD / 2 - 0.32, 0], [-2.6, CD / 2 - 0.32, 0]]) {
      c(1.5, 0.07, 0.06, darkWood, x, 1.9, z); c(0.07, 1.1, 0.06, darkWood, x, 1.9, z);
    }
    // 后墙那扇窗：窗框、窗棂、窗台、两幅格子呢窗帘
    {
      const zf = Z0 + 0.15;
      c(1.72, 0.1, 0.08, darkWood, BX, BY + 0.56, zf); c(1.72, 0.1, 0.08, darkWood, BX, BY - 0.56, zf);
      for (const sx of [-1, 1]) c(0.1, 1.22, 0.08, darkWood, BX + sx * 0.76, BY, zf);
      c(1.4, 0.04, 0.04, darkWood, BX, BY, Z0 + 0.04); c(0.04, 1.0, 0.04, darkWood, BX, BY, Z0 + 0.04);
      c(1.9, 0.05, 0.3, darkWood, BX, BY - 0.63, Z0 + 0.2);
      mk(new THREE.CylinderGeometry(0.018, 0.018, 2.1, 8).rotateZ(Math.PI / 2), darkWood, BX, BY + 0.72, Z0 + 0.24, cabin);
      for (const sx of [-1, 1]) {
        const g = new THREE.PlaneGeometry(0.46, 1.42, 14, 4), pa = g.attributes.position, uva = g.attributes.uv;
        for (let i = 0; i < pa.count; i++) { const x = pa.getX(i), y = pa.getY(i); pa.setZ(i, Math.sin(x * 34) * 0.035 * (0.6 + 0.4 * (0.71 - y))); pa.setX(i, x * (0.82 + 0.18 * (0.71 - y) / 1.42)); uva.setXY(i, uva.getX(i) * 2.2, uva.getY(i) * 3.2); }
        g.computeVertexNormals();
        mk(g, plaidMat, BX + sx * 0.84, BY + 0.0, Z0 + 0.24, cabin);
      }
      // 窗台上一盏小烛灯
      mk(new THREE.CylinderGeometry(0.035, 0.04, 0.11, 10), new THREE.MeshStandardMaterial({ color: 0xe9dcc2, roughness: 0.7 }), BX - 0.45, BY - 0.55, Z0 + 0.22, cabin);
      mk(new THREE.SphereGeometry(0.02, 8, 6), new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffc56a).multiplyScalar(5) }), BX - 0.45, BY - 0.475, Z0 + 0.22, cabin).scale.y = 1.7;
    }

    // 地毯：织花的，两头带流苏
    {
      const rugCv = paint(512, 320, (g, W, H) => {
        g.fillStyle = '#6e1f1d'; g.fillRect(0, 0, W, H);
        g.strokeStyle = '#e2cfa4'; g.lineWidth = 6; g.strokeRect(14, 14, W - 28, H - 28);
        g.strokeStyle = '#1f3040'; g.lineWidth = 10; g.strokeRect(30, 30, W - 60, H - 60);
        g.strokeStyle = '#c9963f'; g.lineWidth = 3; g.strokeRect(46, 46, W - 92, H - 92);
        const dia = (x, y, r, col) => { g.fillStyle = col; g.beginPath(); g.moveTo(x, y - r); g.lineTo(x + r * 1.3, y); g.lineTo(x, y + r); g.lineTo(x - r * 1.3, y); g.closePath(); g.fill(); };
        dia(W / 2, H / 2, 86, '#1f3040'); dia(W / 2, H / 2, 66, '#e2cfa4'); dia(W / 2, H / 2, 46, '#8d2a22'); dia(W / 2, H / 2, 22, '#c9963f');
        for (const sx of [-1, 1]) { dia(W / 2 + sx * 150, H / 2, 40, '#e2cfa4'); dia(W / 2 + sx * 150, H / 2, 26, '#1f3040'); dia(W / 2 + sx * 150, H / 2, 10, '#c9963f'); }
        for (let x = 70; x < W - 60; x += 28) for (const y of [70, H - 70]) dia(x, y, 7, '#e2cfa4');
        for (let i = 0; i < W; i += 2) { g.fillStyle = `rgba(0,0,0,${0.05 + ir() * 0.07})`; g.fillRect(i, 0, 1, H); }
        for (let i = 0; i < H; i += 3) { g.fillStyle = 'rgba(255,240,210,0.05)'; g.fillRect(0, i, W, 1); }
      });
      const rugMat = new THREE.MeshStandardMaterial({ map: canvasTex(rugCv), normalMap: normalFromLum(rugCv, 1.2, false), roughness: 1 });
      const rx = FX + 0.3, rz = Z0 + 2.7;
      const rug = mk(new THREE.BoxGeometry(3.4, 0.025, 2.2), [darkWood, darkWood, rugMat, darkWood, darkWood, darkWood], rx, FLOOR + 0.0125, rz, cabin); rug.castShadow = false;
      const fr = [], fm = new THREE.MeshStandardMaterial({ color: 0xe6d6b0, roughness: 1 });
      for (const sx of [-1, 1]) for (let i = 0; i < 44; i++) { const g = new THREE.BoxGeometry(0.11 + ir() * 0.04, 0.008, 0.016); g.rotateY((ir() - 0.5) * 0.3); g.translate(sx * (1.7 + 0.055), 0, -1.07 + (i / 43) * 2.14); fr.push(g); }
      mk(mergeGeometries(fr), fm, rx, FLOOR + 0.006, rz, cabin).castShadow = false;
    }

    // 扶手椅：圆角的座、靠背、扶手、木腿，搭一条格子毯，放一个靠枕；旁边小圆几上一杯热茶、一本书
    {
      const chair = new THREE.Group(); chair.position.set(2.75, FLOOR, 0.15); chair.rotation.y = -0.75 + Math.PI; cabin.add(chair);
      const fabCv = paint(64, 64, (g) => { g.fillStyle = '#4a6a56'; g.fillRect(0, 0, 64, 64); for (let i = 0; i < 64; i += 2) { g.fillStyle = `rgba(0,0,0,${0.08 + ir() * 0.1})`; g.fillRect(i, 0, 1, 64); g.fillStyle = `rgba(255,255,255,${0.03 + ir() * 0.05})`; g.fillRect(0, i, 64, 1); } });
      const fabTex = canvasTex(fabCv, { repeat: true }); fabTex.repeat.set(5, 5);
      const fab = new THREE.MeshStandardMaterial({ map: fabTex, normalMap: normalFromLum(fabCv, 1.5), roughness: 0.95 });
      fab.normalMap.repeat.set(5, 5);
      const rb = (w, h, d, r, mat, x, y, z) => mk(new RoundedBoxGeometry(w, h, d, 4, r), mat, x, y, z, chair);
      rb(0.98, 0.3, 0.92, 0.07, fab, 0, 0.33, 0);                    // 座框
      rb(0.74, 0.17, 0.74, 0.08, fab, 0, 0.53, 0.06);                // 坐垫
      const back = rb(0.98, 0.98, 0.24, 0.1, fab, 0, 0.86, -0.42); back.rotation.x = -0.13;
      rb(0.72, 0.6, 0.16, 0.08, fab, 0, 0.92, -0.3).rotation.x = -0.13; // 靠背垫
      for (const sx of [-1, 1]) { rb(0.22, 0.42, 0.9, 0.1, fab, sx * 0.5, 0.56, 0.0); mk(new THREE.CylinderGeometry(0.11, 0.11, 0.88, 14).rotateX(Math.PI / 2), fab, sx * 0.5, 0.76, 0.0, chair); }
      for (const sx of [-1, 1]) for (const sz of [-1, 1]) mk(new THREE.CylinderGeometry(0.035, 0.025, 0.2, 8), darkWood, sx * 0.4, 0.1, sz * 0.36, chair);
      const bl = new THREE.MeshStandardMaterial({ map: plaidTex, roughness: 1 });
      const throwTop = rb(0.56, 0.05, 0.34, 0.024, bl, 0.2, 1.37, -0.47); throwTop.rotation.x = -0.13;   // 搭在靠背上的毯子
      rb(0.56, 0.62, 0.04, 0.02, bl, 0.2, 1.07, -0.6).rotation.x = -0.1;
      rb(0.56, 0.3, 0.04, 0.02, bl, 0.2, 1.22, -0.26).rotation.x = -0.13;
      const pil = rb(0.42, 0.42, 0.15, 0.07, new THREE.MeshStandardMaterial({ color: 0xd8c39a, roughness: 1 }), -0.14, 0.8, -0.14); pil.rotation.set(-0.35, 0.25, 0.2);
      // 小圆几
      const tb = new THREE.Group(); tb.position.set(1.7, FLOOR, 0.85); cabin.add(tb);
      mk(new THREE.CylinderGeometry(0.3, 0.3, 0.035, 28), darkWood, 0, 0.56, 0, tb);
      for (let i = 0; i < 3; i++) { const a = (i / 3) * TAU; const leg = mk(new THREE.CylinderGeometry(0.02, 0.016, 0.57, 8), darkWood, Math.cos(a) * 0.2, 0.28, Math.sin(a) * 0.2, tb); leg.rotation.set(Math.sin(a) * 0.14, 0, -Math.cos(a) * 0.14); }
      const mugMat = new THREE.MeshStandardMaterial({ color: 0xe8e0d0, roughness: 0.35 });
      mk(new THREE.CylinderGeometry(0.045, 0.04, 0.09, 16), mugMat, -0.08, 0.622, 0.05, tb);
      mk(new THREE.TorusGeometry(0.028, 0.008, 8, 14), mugMat, -0.13, 0.622, 0.05, tb);
      mk(new THREE.CylinderGeometry(0.038, 0.038, 0.004, 16), new THREE.MeshStandardMaterial({ color: 0x3a1c0c, roughness: 0.3 }), -0.08, 0.664, 0.05, tb);
      const book = mk(new THREE.BoxGeometry(0.2, 0.035, 0.14), new THREE.MeshStandardMaterial({ color: 0x7a2b2b, roughness: 0.8 }), 0.1, 0.596, -0.06, tb); book.rotation.y = 0.5;
      mk(new THREE.BoxGeometry(0.19, 0.027, 0.13), new THREE.MeshStandardMaterial({ color: 0xefe6d2, roughness: 0.9 }), 0.1, 0.596, -0.06, tb).rotation.y = 0.5;
    }

    // 壁炉架上：松枝花环 + 一串小灯、三支蜡烛、座钟、相框；烟道上挂一个松枝圈
    {
      const pine = new THREE.MeshStandardMaterial({ color: 0x23472f, roughness: 1, flatShading: true });
      const bulb = new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffc46a).multiplyScalar(4.5) });
      const berry = new THREE.MeshStandardMaterial({ color: 0xb3202a, roughness: 0.4 });
      const wax = new THREE.MeshStandardMaterial({ color: 0xefe3c8, roughness: 0.6, emissive: 0xff9a40, emissiveIntensity: 0.12 });
      const flame = new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffc56a).multiplyScalar(5) });
      const MY = FLOOR + 0.16 + 1.75, MZ = Z0 + 0.95;
      const tufts = [], bulbs = [], berries = [];
      const tuft = (x, y, z, r) => { const g = new THREE.IcosahedronGeometry(r, 0); g.scale(1.3, 0.8, 1); g.rotateY(ir() * TAU); g.rotateZ((ir() - 0.5) * 0.8); g.translate(x, y, z); tufts.push(g); };
      const dot = (list, x, y, z, r) => { const g = new THREE.SphereGeometry(r, 8, 6); g.translate(x, y, z); list.push(g); };
      for (let i = 0; i <= 40; i++) {
        const t = i / 40, x = FX - 1.5 + t * 3.0, sag = Math.sin(t * Math.PI * 3) * 0.035;
        tuft(x + (ir() - 0.5) * 0.04, MY - 0.03 - Math.abs(sag) + (ir() - 0.5) * 0.03, MZ + 0.02 + (ir() - 0.5) * 0.03, 0.07 + ir() * 0.03);
        if (i % 3 === 1) dot(bulbs, x, MY - 0.09 - Math.abs(sag), MZ + 0.09, 0.016);
        if (i % 7 === 3) dot(berries, x + 0.03, MY - 0.02, MZ + 0.1, 0.022);
      }
      const WX = FX, WY = MY + 0.78, WZ = Z0 + 0.6 + 0.07, WR = 0.33;
      for (let i = 0; i < 30; i++) {
        const a = (i / 30) * TAU, r = WR + (ir() - 0.5) * 0.05;
        tuft(WX + Math.cos(a) * r, WY + Math.sin(a) * r, WZ + (ir() - 0.5) * 0.03, 0.075 + ir() * 0.03);
        if (i % 3 === 0) dot(bulbs, WX + Math.cos(a) * (WR + 0.02), WY + Math.sin(a) * (WR + 0.02), WZ + 0.08, 0.015);
        if (i % 5 === 2) dot(berries, WX + Math.cos(a) * (WR - 0.03), WY + Math.sin(a) * (WR - 0.03), WZ + 0.085, 0.022);
      }
      mk(mergeGeometries(tufts), pine, 0, 0, 0, cabin); mk(mergeGeometries(bulbs), bulb, 0, 0, 0, cabin).castShadow = false; mk(mergeGeometries(berries), berry, 0, 0, 0, cabin);
      const bow = new THREE.MeshStandardMaterial({ color: 0xa3232a, roughness: 0.7 });
      for (const sx of [-1, 1]) { mk(new THREE.BoxGeometry(0.16, 0.09, 0.03), bow, WX + sx * 0.08, WY - WR - 0.0, WZ + 0.09, cabin).rotation.z = sx * 0.45; mk(new THREE.BoxGeometry(0.05, 0.2, 0.02), bow, WX + sx * 0.045, WY - WR - 0.13, WZ + 0.09, cabin).rotation.z = sx * 0.22; }
      for (const [dx, h] of [[-1.18, 0.3], [-1.02, 0.2], [-0.88, 0.25]]) {
        mk(new THREE.CylinderGeometry(0.032, 0.032, h, 12), wax, FX + dx, MY + h / 2, Z0 + 0.76, cabin);
        const f = mk(new THREE.SphereGeometry(0.02, 8, 6), flame, FX + dx, MY + h + 0.035, Z0 + 0.76, cabin); f.scale.y = 1.9; f.castShadow = false;
      }
      // 座钟
      const clockCv = paint(128, 128, (g) => {
        g.fillStyle = '#efe6cf'; g.beginPath(); g.arc(64, 64, 60, 0, TAU); g.fill(); g.strokeStyle = '#b08a3a'; g.lineWidth = 5; g.stroke();
        g.strokeStyle = '#2a2018'; for (let i = 0; i < 12; i++) { const a = (i / 12) * TAU; g.lineWidth = i % 3 ? 2 : 4; g.beginPath(); g.moveTo(64 + Math.cos(a) * 46, 64 + Math.sin(a) * 46); g.lineTo(64 + Math.cos(a) * 54, 64 + Math.sin(a) * 54); g.stroke(); }
        g.lineCap = 'round'; g.lineWidth = 5; g.beginPath(); g.moveTo(64, 64); g.lineTo(64 - 24, 64 - 18); g.stroke(); g.lineWidth = 3; g.beginPath(); g.moveTo(64, 64); g.lineTo(64 + 14, 64 - 40); g.stroke();
      });
      c(0.34, 0.36, 0.14, darkWood, FX + 0.25, MY + 0.18, Z0 + 0.72);
      mk(new THREE.CylinderGeometry(0.2, 0.2, 0.14, 20, 1, false, 0, Math.PI).rotateX(Math.PI / 2).rotateZ(Math.PI / 2), darkWood, FX + 0.25, MY + 0.36, Z0 + 0.72, cabin);
      mk(new THREE.CircleGeometry(0.13, 24), new THREE.MeshStandardMaterial({ map: canvasTex(clockCv), roughness: 0.5 }), FX + 0.25, MY + 0.26, Z0 + 0.795, cabin);
      // 相框（壁炉架上一个小的，左边墙上一幅大的雪山）
      const picCv = paint(256, 180, (g, W, H) => {
        const sky = g.createLinearGradient(0, 0, 0, H); sky.addColorStop(0, '#f0c48a'); sky.addColorStop(0.5, '#e6a488'); sky.addColorStop(1, '#8a9cc4'); g.fillStyle = sky; g.fillRect(0, 0, W, H);
        const ridge2 = (base, amp, col) => { g.fillStyle = col; g.beginPath(); g.moveTo(0, H); for (let x = 0; x <= W; x += 8) g.lineTo(x, base - amp * Math.abs(Math.sin(x * 0.021 + base)) - amp * 0.4 * Math.sin(x * 0.07 + base * 2)); g.lineTo(W, H); g.fill(); };
        ridge2(96, 46, '#c9d3ea'); ridge2(120, 30, '#8ea0c8'); ridge2(142, 18, '#4f6690'); g.fillStyle = '#e8eefc'; g.fillRect(0, 150, W, 30);
        for (let i = 0; i < 14; i++) { const x = ir() * W, h = 18 + ir() * 22; g.fillStyle = '#23392f'; g.beginPath(); g.moveTo(x, 156 - h); g.lineTo(x - h * 0.3, 158); g.lineTo(x + h * 0.3, 158); g.fill(); }
      });
      const picMat = new THREE.MeshStandardMaterial({ map: canvasTex(picCv), roughness: 0.7, color: 0xa8a8a8 });
      const frame = (x, y, z, w, h, rx) => { const gFr = new THREE.Group(); gFr.position.set(x, y, z); gFr.rotation.x = rx; cabin.add(gFr); mk(new THREE.BoxGeometry(w + 0.07, h + 0.07, 0.03), darkWood, 0, 0, 0, gFr); mk(new THREE.PlaneGeometry(w, h), picMat, 0, 0, 0.017, gFr); };
      frame(FX + 0.95, MY + 0.13, Z0 + 0.7, 0.26, 0.19, -0.16);
      frame(-3.3, 2.02, Z0 + 0.16, 0.74, 0.5, 0);
    }

    // 壁炉左边：落地灯（暖光）、火钳架、墙上一块搁板摆着书和小盆栽
    {
      const iron = new THREE.MeshStandardMaterial({ color: 0x1c1c20, roughness: 0.55, metalness: 0.7 });
      const lx = -3.72, lz = Z0 + 0.62;
      mk(new THREE.CylinderGeometry(0.17, 0.19, 0.03, 20), iron, lx, FLOOR + 0.015, lz, cabin);
      mk(new THREE.CylinderGeometry(0.014, 0.014, 1.42, 8), iron, lx, FLOOR + 0.72, lz, cabin);
      const shade = mk(new THREE.CylinderGeometry(0.15, 0.25, 0.3, 24, 1, true), new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffc98a).multiplyScalar(1.15), side: THREE.DoubleSide }), lx, FLOOR + 1.52, lz, cabin); shade.castShadow = false;
      const lampL = new THREE.PointLight(0xffb46a, 4.2, 7, 2); lampL.position.set(lx, FLOOR + 1.5, lz + 0.05); lampL.userData.indoor = true; cabin.add(lampL);
      const tx = -3.02, tz = Z0 + 0.42;
      mk(new THREE.CylinderGeometry(0.13, 0.15, 0.03, 16), iron, tx, FLOOR + 0.015, tz, cabin);
      mk(new THREE.CylinderGeometry(0.012, 0.012, 0.8, 8), iron, tx, FLOOR + 0.42, tz, cabin);
      mk(new THREE.BoxGeometry(0.3, 0.02, 0.02), iron, tx, FLOOR + 0.78, tz, cabin);
      for (const [dx, kind] of [[-0.12, 0], [0, 1], [0.12, 2]]) {
        mk(new THREE.CylinderGeometry(0.008, 0.008, 0.62, 6), iron, tx + dx, FLOOR + 0.46, tz + 0.03, cabin);
        if (kind === 0) mk(new THREE.BoxGeometry(0.09, 0.12, 0.012), iron, tx + dx, FLOOR + 0.12, tz + 0.03, cabin);                 // 铲
        else if (kind === 1) mk(new THREE.ConeGeometry(0.02, 0.09, 6), iron, tx + dx, FLOOR + 0.12, tz + 0.03, cabin).rotation.x = Math.PI; // 火钩
        else mk(new THREE.BoxGeometry(0.1, 0.09, 0.04), new THREE.MeshStandardMaterial({ color: 0x6b4a2a, roughness: 1 }), tx + dx, FLOOR + 0.13, tz + 0.03, cabin); // 刷
      }
      const sy = 2.66, sx0 = -3.55;
      c(1.1, 0.04, 0.24, darkWood, sx0, sy, Z0 + 0.25);
      for (const dx of [-0.42, 0.42]) c(0.04, 0.16, 0.2, darkWood, sx0 + dx, sy - 0.1, Z0 + 0.24);
      let bx = sx0 - 0.48;
      const cols = [0x7a2b2b, 0x2f4a66, 0x3f5a3a, 0xb98a3a, 0x5a3a55, 0xd8c8a8, 0x8a4a2a, 0x2a3a3a];
      for (let i = 0; i < 8; i++) {
        const w = 0.04 + ir() * 0.03, h = 0.2 + ir() * 0.09;
        const bk = mk(new THREE.BoxGeometry(w, h, 0.15), new THREE.MeshStandardMaterial({ color: cols[i], roughness: 0.85 }), bx + w / 2, sy + 0.02 + h / 2, Z0 + 0.24, cabin);
        if (i === 7) { bk.rotation.z = -0.28; bk.position.x += 0.035; }
        bx += w + 0.004;
      }
      mk(new THREE.CylinderGeometry(0.06, 0.045, 0.09, 12), new THREE.MeshStandardMaterial({ color: 0xb5633c, roughness: 0.9 }), sx0 + 0.36, sy + 0.065, Z0 + 0.25, cabin);
      const leafG = []; for (let i = 0; i < 7; i++) { const g = new THREE.ConeGeometry(0.035, 0.16, 5); g.translate(0, 0.08, 0); g.rotateZ((ir() - 0.5) * 1.1); g.rotateY(ir() * TAU); g.translate(sx0 + 0.36, sy + 0.1, Z0 + 0.25); leafG.push(g); }
      mk(mergeGeometries(leafG), new THREE.MeshStandardMaterial({ color: 0x2f5a3a, roughness: 1, flatShading: true }), 0, 0, 0, cabin);
    }

    // 门廊灯
    const porch = new THREE.PointLight(0xffa860, 9, 12, 2);
    porch.position.set(1.25, 2.5, CD / 2 + 0.9); porch.userData.indoor = true; cabin.add(porch);
    mk(new THREE.BoxGeometry(0.16, 0.22, 0.16), new THREE.MeshBasicMaterial({ color: new THREE.Color(0xffb866).multiplyScalar(3) }), 1.25, 2.5, CD / 2 + 0.28, cabin).castShadow = false;

    // 烟囱的烟
    const smc = document.createElement('canvas'); smc.width = smc.height = 64;
    const smg = smc.getContext('2d'), sgr = smg.createRadialGradient(32, 32, 0, 32, 32, 32);
    sgr.addColorStop(0, 'rgba(190,196,220,.5)'); sgr.addColorStop(1, 'rgba(190,196,220,0)');
    smg.fillStyle = sgr; smg.fillRect(0, 0, 64, 64);
    const smTex = new THREE.CanvasTexture(smc);
    for (let i = 0; i < 12; i++) {
      const s = new THREE.Sprite(new THREE.SpriteMaterial({ map: smTex, transparent: true, depthWrite: false, opacity: 0 }));
      cabin.add(s); smoke.push({ s, age: i / 12 });
    }
  }
  cabin.updateMatrixWorld(true);
  const HEARTH_CAP = hearthSlots.length, PER_LOAD = 30;
  const BURN_EVERY = 10;                                              // 每隔这么多秒往火里添一块柴
  const FIRE_POS = new V3(FX + 0.05, FLOOR + 0.16 + 0.42, Z0 + 0.42);  // 添进去的柴落在这
  const CHIMNEY = new V3(FX, 6.9, -CD / 2 - 0.35);

  // ── 状态
  const fadeEl = $('fade'), maxEl = $('max');
  const keys = new Set();
  const trip = {
    view: 'yard', t: 0, busy: false, x: road[0][0], z: road[0][1], th: START_TH, v: 0, steer: 0, spin: 0, pitch: 0, roll: 0,
    camP: new V3(), camL: new V3(), fromP: new V3(), fromL: new V3(), fovAdd: 0,
    delivered: 0, stock: 0, shown: 0, popT: 0, flare: 1, fireT: 0, engine: null, hum: null, left: 0,
    burnT: 0, fuel: 0, power: 0.3, feed: null, sparks: 0,
  };
  try { trip.delivered = Math.max(0, parseInt(localStorage.getItem('winterwood.delivered'), 10) || 0); } catch (e) { /* 忽略 */ }
  try {
    const saved = localStorage.getItem('winterwood.stock');
    trip.stock = saved === null ? Math.min(HEARTH_CAP, trip.delivered * 20) : clamp(parseInt(saved, 10) || 0, 0, HEARTH_CAP);
  } catch (e) { /* 忽略 */ }
  trip.shown = trip.stock; trip.fuel = trip.stock > 0 ? 1 : 0; trip.power = trip.stock > 0 ? 1 : 0.3;
  for (let i = 0; i < trip.shown; i++) hearthSlots[i].visible = true;
  const saveStock = () => { try { localStorage.setItem('winterwood.stock', String(trip.stock)); } catch (e) { /* 忽略 */ } };
  const LOAD_P = new V3(0.6, 4.3, 3.4), LOAD_L = new V3(-4.7, 0.9, -3.7);
  const VIEW_FOG = { yard: [7.5, 23], load: [9, 28], drive: [16, 54], arrive: [16, 54], hearth: [40, 90] };
  const wrapPi = (a) => ((a + Math.PI) % TAU + TAU) % TAU - Math.PI;

  const COARSE = !!(window.matchMedia && window.matchMedia('(pointer: coarse)').matches);
  function syncTripUi() {
    const v = trip.view, full = pileCount >= PILE_CAP;
    $('btn-haul').hidden = !(v === 'yard' && full);
    $('btn-back').hidden = !(v === 'hearth' && trip.shown >= trip.stock && !trip.busy);
    maxEl.classList.toggle('show', v === 'yard' && full);
    $('row-hauled').hidden = trip.delivered === 0;
    $('hauled').textContent = trip.delivered;
    $('row-stock').hidden = trip.delivered === 0;
    $('stock').textContent = trip.stock;
    $('hint').textContent =
      v === 'yard' ? (full ? '柴垛满了 · 开皮卡运去小屋' : '左右拖动转视角 · 点哪劈哪')
      : v === 'load' ? '装车中…'
      : v === 'drive' ? (COARSE ? '按住屏幕前进 · 偏左偏右按着转向' : 'W/↑ 油门 · A/D 转向 · S 刹车　也可以按住鼠标前进')
      : v === 'arrive' ? '到了' : '壁炉一直烧着';
    $('progress').textContent = v === 'hearth' ? '小屋' : v === 'yard' || v === 'load' ? '劈柴' : `去小屋 · 还有 ${trip.left} 米`;
  }

  function setHeadlights(on) {
    headLight.intensity = on ? 200 : 0;
    headMat.color.set(0xfff0cf).multiplyScalar(on ? 3.2 : 0.22);
    tailMat.color.set(0xff1808).multiplyScalar(on ? 1.3 : 0.2);
  }
  setHeadlights(false);

  function placeTruck() {
    truck.position.set(trip.x, 0, trip.z); truck.rotation.y = trip.th;
    truckBody.rotation.set(trip.pitch, 0, trip.roll);
    for (const w of wheels) w.rotation.x = trip.spin;
    for (const p of frontPivots) p.rotation.y = -trip.steer;
  }

  // 发动机声：两个振荡器过低通，音高跟车速走
  // 这两路持续的声音不在 sfx 里，自己兜住：出错就只是没声，不能把转场和主循环带崩
  function loopSoundFail(name, e) {
    trip[name + 'Dead'] = true;
    // 整路拆掉。只打个“坏了”的标记的话，之后熄火那一下也会被跳过，声音就一直响下去了
    const n = trip[name];
    trip[name] = null;
    if (n) {
      for (const k of ['o1', 'o2', 'src']) if (n[k]) { try { n[k].stop(); } catch (err) { /* 忽略 */ } }
      try { n.g.disconnect(); } catch (err) { /* 忽略 */ }
    }
    console.warn(e);
    if (MINI) MINI.note('audio', name + '：' + (e && e.message ? e.message : e));
  }
  function engineSet(on) {
    if (!actx || trip.engineDead) return;
    try { engineSet0(on); } catch (e) { loopSoundFail('engine', e); }
  }
  function engineSet0(on) {
    if (!trip.engine && on) {
      const o1 = actx.createOscillator(), o2 = actx.createOscillator(), f = actx.createBiquadFilter(), g = actx.createGain();
      // 先登记再接线、启动：启动到一半出错时，loopSoundFail 才找得到已经响起来的那个去停
      trip.engine = { o1, o2, g };
      o1.type = 'sawtooth'; o2.type = 'square'; f.type = 'lowpass'; f.frequency.value = 300; g.gain.value = 0;
      o1.connect(f); o2.connect(f); f.connect(g); g.connect(master); o1.start(); o2.start();
    }
    const e = trip.engine;
    if (!e) return;
    const t = actx.currentTime, s = Math.abs(trip.v), base = 36 + s * 7;
    // 小游戏的音频每次调参数都要过一道原生桥，每帧调三次太重；一秒十次听不出差别
    if (MINI) { if (t - (e.at || 0) < 0.1 && on === e.on) return; e.at = t; }
    // 熄火后把振荡器真的停掉，不然它们音量为 0 也一直在跑
    if (!on && e.on !== false) setTimeout(() => { if (trip.engine === e && e.on === false) { try { e.o1.stop(); e.o2.stop(); } catch (err) { /* 忽略 */ } trip.engine = null; } }, 1500);
    e.on = on;
    e.o1.frequency.setTargetAtTime(base, t, 0.08); e.o2.frequency.setTargetAtTime(base * 0.5, t, 0.08);
    e.g.gain.setTargetAtTime(on ? 0.05 + s * 0.003 : 0, t, 0.2);
  }
  // 壁炉的底噪：一段循环噪声过低通
  function humSet(on) {
    if (!actx || trip.humDead) return;
    try { humSet0(on); } catch (e) { loopSoundFail('hum', e); }
  }
  function humSet0(on) {
    if (!trip.hum && on) {
      const src = actx.createBufferSource(); src.buffer = noiseBuffer; src.loop = true;
      const f = actx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = 240;
      const g = actx.createGain(); g.gain.value = 0;
      trip.hum = { g, src };
      src.connect(f); f.connect(g); g.connect(master); src.start();
    }
    if (trip.hum) trip.hum.g.gain.setTargetAtTime(on ? 0.16 : 0, actx.currentTime, 0.4);
  }

  function fadeThen(fn) {
    trip.busy = true;
    fadeEl.classList.add('on');
    // fn 里出什么错都得把黑幕收回去，不然人就困在黑屏里了
    setTimeout(() => { try { fn(); } finally { setTimeout(() => { fadeEl.classList.remove('on'); trip.busy = false; syncTripUi(); }, 150); } }, 520);
  }

  // 柴垛 → 货斗
  function startHaul() {
    if (trip.view !== 'yard' || pileCount < PILE_CAP || trip.busy) return;
    trip.view = 'load'; trip.t = 0;
    guide.visible = false; cam.turn = null; cam.spin = 0;
    trip.fromP.copy(camera.position); trip.fromL.copy(cam.target);
    truck.updateMatrixWorld(true);
    pileSlots.forEach((s, i) => {
      s.visible = false;
      const m = new THREE.Mesh(wedgeGeo, wedgeMats);
      m.castShadow = true; m.position.copy(s.position); m.quaternion.copy(s.quaternion); scene.add(m);
      const c = cargo[i];
      flyers.push({
        mesh: m, p0: s.position.clone(), q0: s.quaternion.clone(), p1: c.getWorldPosition(new V3()), q1: c.getWorldQuaternion(new THREE.Quaternion()),
        t: -0.7 - (PILE_CAP - 1 - i) * 0.045, dur: 0.5, arc: 0.9, s1: 1, keepGeo: true, done: () => { c.visible = true; sfx.tok(); },
      });
    });
    pileCount = 0; pileIn = 0;
    setHeadlights(true);
    updateHud(); syncTripUi();
  }

  function startDrive() {
    trip.view = 'drive'; trip.t = 0; trip.v = 0;
    trip.camP.copy(camera.position); trip.camL.copy(LOAD_L);
    syncTripUi();
  }

  function enterHearth() {
    trip.view = 'hearth'; trip.t = 0; trip.v = 0;
    for (const c of cargo) c.visible = false;
    trip.delivered++;
    try { localStorage.setItem('winterwood.delivered', String(trip.delivered)); } catch (e) { /* 忽略 */ }
    const before = trip.stock;
    trip.stock = Math.min(HEARTH_CAP, trip.stock + PER_LOAD); saveStock();
    trip.popT = -0.9; trip.flare = 1.6;
    if (trip.fuel < 0.5) trip.burnT = BURN_EVERY - 3.6;
    hemi.intensity = 0.2; snowPts.visible = false;
    scene.fog.near = VIEW_FOG.hearth[0]; scene.fog.far = VIEW_FOG.hearth[1];
    setFocus(CABIN.x, CABIN.z, 9);
    engineSet(false); humSet(true);
    toast(trip.stock > before ? '柴码到壁炉边了' : '壁炉边已经码满了');
  }

  function leaveHearth() {
    trip.view = 'yard'; trip.t = 0; trip.fovAdd = 0;
    trip.x = road[0][0]; trip.z = road[0][1]; trip.th = START_TH; trip.v = 0; trip.steer = 0; trip.pitch = 0; trip.roll = 0;
    placeTruck(); setHeadlights(false);
    hemi.intensity = 0.85; snowPts.visible = true; snowPts.position.set(0, 0, 0);
    scene.fog.near = VIEW_FOG.yard[0]; scene.fog.far = VIEW_FOG.yard[1];
    setFocus(0, 0, 7);
    humSet(false);
  }

  const tA = new V3(), tB = new V3();
  function updateTrip(dt) {
    const T = trip, v = T.view;
    T.t += dt;

    // 壁炉：不管镜头在哪，火一直烧
    T.fireT += dt;
    T.flare = lerp(T.flare, 1, 1 - Math.exp(-dt * 0.9));
    // 烧柴：隔一阵从柴架顶上拿一块扔进火里；柴架空了，火就慢慢小下去，只剩小火苗和炭
    T.burnT += dt;
    if (T.burnT >= BURN_EVERY) {
      T.burnT = 0;
      if (T.stock > 0) {
        T.stock--; saveStock();
        if (T.shown > T.stock) {
          const s = hearthSlots[--T.shown]; s.visible = false;
          T.feed = { t: 0, p0: s.position.clone(), q0: s.quaternion.clone() };
          feedLog.material = wedgeMats; feedLog.scale.setScalar(1); feedLog.visible = true;
        } else T.fuel = 1;
        if (T.stock === 0) toast('壁炉边的柴烧完了');
        syncTripUi();
      }
    }
    if (T.feed) {
      const F = T.feed; F.t += dt;
      const u = clamp(F.t / 0.75, 0, 1), e = u * u * (3 - 2 * u);
      feedLog.position.lerpVectors(F.p0, FIRE_POS, e); feedLog.position.y += Math.sin(u * Math.PI) * 0.55;
      feedLog.quaternion.copy(F.q0); feedLog.rotateY(e * 2.2); feedLog.rotateZ(e * 0.5);
      if (u >= 1) {                                   // 落进火里：变成一块烧着的柴，火往上一窜，溅起一片火星
        T.feed = null; T.fuel = 1; T.flare = 1.45; T.sparks = 16;
        feedLog.material = fireLogMat; feedLog.scale.setScalar(0.92);
        if (v === 'hearth' && actx) { const t0 = actx.currentTime; tone(t0, 0.09, 'sine', 150, 70, 0.22); for (let i = 0; i < 6; i++) noise(t0 + 0.02 + Math.random() * 0.35, 0.02 + Math.random() * 0.03, 'highpass', 1600 + Math.random() * 3200, 0.9, 0.12 + Math.random() * 0.14); }
      }
    }
    T.fuel = Math.max(0, T.fuel - dt / 30);
    T.power = lerp(T.power, 0.3 + 0.7 * clamp(T.fuel / 0.6, 0, 1), 1 - Math.exp(-dt * 0.8));
    const P = T.power;
    // 火光：用平滑噪声闪，光源自己也跟着晃，影子就会跳
    const vn = (x) => { const i = Math.floor(x), f = x - i, h = (k) => { const q = Math.sin(k * 127.1) * 43758.5453; return q - Math.floor(q); }; return lerp(h(i), h(i + 1), f * f * (3 - 2 * f)); };
    const fl = 0.8 + 0.26 * (vn(T.fireT * 8.3) - 0.5) + 0.2 * (vn(T.fireT * 19.7 + 31) - 0.5) + 0.12 * (vn(T.fireT * 3.1 + 77) - 0.5);
    fireLight.intensity = FIRE_I * fl * T.flare * (0.22 + 0.78 * P);
    fireLight.position.set(FX + (vn(T.fireT * 5.1 + 3) - 0.5) * 0.2, FLOOR + 0.16 + 0.8 + (vn(T.fireT * 6.3 + 9) - 0.5) * 0.14, Z0 + 1.15);
    fireLogMat.emissiveIntensity = (0.4 + 0.7 * fl) * (0.35 + 0.65 * P);
    fireU.t.value = T.fireT; fireU.power.value = P * (0.88 + 0.14 * T.flare);
    for (let i = 0; i < EMBERS; i++) {
      const j = i * 3, k = i * 2;
      emberLife[k] -= dt;
      if (emberLife[k] <= 0) {
        if (T.sparks > 0) T.sparks--; else if (Math.random() > dt * 1.6 * P * T.flare) { emberPos[j + 1] = -99; continue; }
        emberPos[j] = FX + (Math.random() - 0.5) * 1.0; emberPos[j + 1] = FLOOR + 0.3 + Math.random() * 0.25; emberPos[j + 2] = Z0 + 0.25 + Math.random() * 0.35;
        emberVel[j] = (Math.random() - 0.5) * 0.5; emberVel[j + 1] = 0.6 + Math.random() * 1.5; emberVel[j + 2] = (Math.random() - 0.3) * 0.5;
        emberLife[k] = emberLife[k + 1] = 0.5 + Math.random() * 1.3;
      }
      emberVel[j] += Math.sin(T.fireT * 7 + i * 1.7) * 1.6 * dt; emberVel[j + 1] -= 0.5 * dt;
      emberPos[j] += emberVel[j] * dt; emberPos[j + 1] += emberVel[j + 1] * dt; emberPos[j + 2] += emberVel[j + 2] * dt;
      const life = clamp(emberLife[k] / emberLife[k + 1], 0, 1), b = life * life * 3.2;     // 越飞越暗、越红
      emberCol[j] = b; emberCol[j + 1] = b * (0.25 + 0.5 * life); emberCol[j + 2] = b * 0.12 * life;
    }
    emberGeo.attributes.color.needsUpdate = true;
    emberGeo.attributes.position.needsUpdate = true;
    for (const p of smoke) {
      p.age = (p.age + dt * 0.16) % 1;
      const a = p.age;
      p.s.position.set(CHIMNEY.x + a * 1.6 + Math.sin(a * 9 + p.s.id) * 0.2, CHIMNEY.y + a * 4.5, CHIMNEY.z + Math.sin(a * 7 + p.s.id * 2) * 0.25);
      p.s.scale.setScalar(0.7 + a * 2.6);
      p.s.material.opacity = Math.sin(a * Math.PI) * 0.75 * (0.35 + 0.65 * T.power);
    }

    // 雾跟着场景变
    const fg = VIEW_FOG[v], fk = 1 - Math.exp(-dt * 2.5);
    scene.fog.near = lerp(scene.fog.near, fg[0], fk); scene.fog.far = lerp(scene.fog.far, fg[1], fk);
    T.fovAdd = v === 'hearth' ? 12 : lerp(T.fovAdd, v === 'drive' || v === 'arrive' ? 8 + Math.abs(T.v) * 0.45 : 0, 1 - Math.exp(-dt * 3));

    if (v === 'yard') {
      if (pileCount >= PILE_CAP) {
        tA.set(PILE_POS.x + 0.8, 1.72, PILE_POS.z).project(camera);
        maxEl.style.left = ((tA.x + 1) / 2) * window.innerWidth + 'px';
        maxEl.style.top = Math.max(46, ((1 - tA.y) / 2) * window.innerHeight) + 'px';
        maxEl.classList.toggle('show', tA.z < 1);
      }
      return;
    }

    if (v === 'load') {
      const u = clamp(T.t / 1.0, 0, 1), e = u * u * (3 - 2 * u);
      camera.position.lerpVectors(T.fromP, LOAD_P, e);
      camera.lookAt(tA.lerpVectors(T.fromL, LOAD_L, e));
      if (T.t > 3.0) startDrive();
      return;
    }

    if (v === 'drive' || v === 'arrive') {
      const v0 = T.v;
      const ex = ROAD_END[0] - T.x, ez = ROAD_END[1] - T.z, remain = Math.hypot(ex, ez);
      if (v === 'drive') {
        let thr = 0, st = 0;
        if (keys.has('w') || keys.has('arrowup')) thr += 1;
        if (keys.has('s') || keys.has('arrowdown')) thr -= 1;
        if (keys.has('a') || keys.has('arrowleft')) st -= 1;
        if (keys.has('d') || keys.has('arrowright')) st += 1;
        if (ptr.down) { thr = 1; st = clamp((ptr.x / window.innerWidth - 0.5) * 3.2, -1, 1); }
        const maxSteer = lerp(0.6, 0.2, clamp(Math.abs(T.v) / 13, 0, 1));
        T.steer = lerp(T.steer, st * maxSteer, 1 - Math.exp(-dt * 7));
        if (thr > 0) T.v += 8.5 * dt; else if (thr < 0) T.v -= (T.v > 0.3 ? 17 : 5) * dt;
        T.v -= T.v * 0.45 * dt;
        if (thr === 0) T.v -= Math.sign(T.v) * Math.min(Math.abs(T.v), 1.2 * dt);
        T.v = clamp(T.v, -4, 13.5);
      } else {
        // 快到了：自动对准路的尽头、减速停稳
        const err = wrapPi(Math.atan2(ex, ez) - T.th);
        T.steer = lerp(T.steer, clamp(-err * 1.4, -0.5, 0.5), 1 - Math.exp(-dt * 6));
        // 到点了、或者 6 秒还没绕到点上，就认定该停了：之后一路刹到底。
        // 不记下来的话，没对准终点的车会被 2.2 的最低车速一直顶在路尽头，永远慢不到能进屋的速度
        if (remain < 0.9 || T.t > 6) T.park = true;
        const vT = T.park ? 0 : clamp(remain * 1.3, 2.2, 13.5);
        T.v = lerp(T.v, vT, 1 - Math.exp(-dt * (vT < T.v ? 5 : 2)));
        if (!T.busy && T.park && Math.abs(T.v) < 0.25) fadeThen(enterHearth);
      }
      T.th -= (T.v / 3.1) * Math.tan(T.steer) * dt;
      T.x += Math.sin(T.th) * T.v * dt; T.z += Math.cos(T.th) * T.v * dt;
      // 路肩的雪堆：挤回路上，顺便把车头带正
      const nr = roadNearest(T.x, T.z), LIM = ROAD_HALF - 1.0;
      if (nr.d > LIM) {
        const k = LIM / nr.d;
        T.x = nr.x + (T.x - nr.x) * k; T.z = nr.z + (T.z - nr.z) * k;
        T.v *= Math.exp(-dt * 0.7);
        const a = road[nr.i], b = road[nr.i + 1];
        const inward = Math.atan2(nr.x - T.x, nr.z - T.z), along = Math.atan2(b[0] - a[0], b[1] - a[1]);
        if (T.v > 0) T.th += wrapPi(along + wrapPi(inward - along) * 0.12 - T.th) * Math.min(1, dt * 3);
      }
      T.left = Math.round(remain);
      if (v === 'drive' && nr.i >= road.length - 13) { T.view = 'arrive'; T.t = 0; T.park = false; syncTripUi(); }
      // 车身姿态
      const acc = (T.v - v0) / Math.max(dt, 1e-4);
      T.pitch = lerp(T.pitch, clamp(-acc * 0.004, -0.05, 0.05), 1 - Math.exp(-dt * 6));
      T.roll = lerp(T.roll, clamp(T.v * Math.tan(T.steer) * 0.012, -0.07, 0.07), 1 - Math.exp(-dt * 5));
      T.spin += (T.v / 0.44) * dt;
      placeTruck();
      truckBody.position.y = Math.sin(T.fireT * 31) * 0.004 * Math.min(1, Math.abs(T.v) / 4);
      engineSet(v === 'drive' || Math.abs(T.v) > 0.3);
      // 追尾镜头
      const fx = Math.sin(T.th), fz = Math.cos(T.th);
      tA.set(T.x - fx * 8.8, 4.4, T.z - fz * 8.8); tB.set(T.x + fx * 3.2, 1.3, T.z + fz * 3.2);
      T.camP.lerp(tA, 1 - Math.exp(-dt * 3)); T.camL.lerp(tB, 1 - Math.exp(-dt * 6));
      camera.position.copy(T.camP); camera.lookAt(T.camL);
      setFocus(T.x + fx * 5, T.z + fz * 5, 16);
      snowPts.position.set(T.x + fx * 4, 0, T.z + fz * 4);
      $('progress').textContent = `去小屋 · 还有 ${T.left} 米`;
      return;
    }

    // 小屋里
    if (T.shown < T.stock) {
      T.popT += dt;
      while (T.popT > 0.07 && T.shown < T.stock) {
        T.popT -= 0.07;
        const s = hearthSlots[T.shown++]; s.visible = true; s.userData.pop = 0;
        sfx.tok();
        if (T.shown >= T.stock) syncTripUi();
      }
    }
    let moved = T.shown !== hearthShadowN;
    for (const s of hearthSlots) {
      if (s.visible && s.userData.pop < 1) { s.userData.pop = Math.min(1, s.userData.pop + dt * 5); s.scale.setScalar(1 + Math.sin(s.userData.pop * Math.PI) * 0.22); moved = true; }
    }
    if (moved) {   // 影子替身跟上：码着的柴有增减、或者正在弹出来
      let n = 0;
      for (const s of hearthSlots) if (s.visible) { s.updateMatrix(); hearthShadow.setMatrixAt(n++, s.matrix); }
      hearthShadow.count = n; hearthShadow.instanceMatrix.needsUpdate = true; hearthShadowN = T.shown;
    }
    if (actx && Math.random() < dt * 5 * T.power) noise(actx.currentTime, 0.02 + Math.random() * 0.03, 'highpass', 1800 + Math.random() * 3000, 0.9, 0.05 + Math.random() * 0.13);
    const narrow = camera.aspect < 1, sway = (ptr.x / window.innerWidth - 0.5) * 0.5;
    tA.set(FX + (narrow ? 0.9 : 2.0) + Math.sin(T.fireT * 0.23) * 0.05 + sway, 1.7, 2.85);
    tB.set(FX + (narrow ? 0.3 : 1.05), 1.25, Z0);
    camera.position.copy(cabin.localToWorld(tA)); camera.lookAt(cabin.localToWorld(tB));
  }

  $('btn-haul').addEventListener('click', () => { initAudio(); startHaul(); });
  $('btn-back').addEventListener('click', () => { initAudio(); if (trip.view === 'hearth' && !trip.busy) { $('btn-back').hidden = true; fadeThen(leaveHearth); } });
  window.addEventListener('keydown', (e) => { keys.add(e.key.toLowerCase()); if (trip.view === 'drive' && e.key.startsWith('Arrow')) e.preventDefault(); });
  window.addEventListener('keyup', (e) => keys.delete(e.key.toLowerCase()));
  window.addEventListener('blur', () => keys.clear());

  // ── 飘雪
  const SNOW_N = 700;
  const snowPos = new Float32Array(SNOW_N * 3);
  const snowSeed = new Float32Array(SNOW_N);
  for (let i = 0; i < SNOW_N; i++) {
    snowPos[i * 3] = (wrng() - 0.5) * 20; snowPos[i * 3 + 1] = wrng() * 7.5; snowPos[i * 3 + 2] = (wrng() - 0.5) * 20;
    snowSeed[i] = wrng() * TAU;
  }
  let snowPts = null;
  const snowGeo = new THREE.BufferGeometry();
  snowGeo.setAttribute('position', new THREE.BufferAttribute(snowPos, 3));
  {
    const c = document.createElement('canvas'); c.width = c.height = 32;
    const g = c.getContext('2d'); const gr = g.createRadialGradient(16, 16, 0, 16, 16, 16);
    gr.addColorStop(0, 'rgba(255,255,255,1)'); gr.addColorStop(0.45, 'rgba(255,255,255,.65)'); gr.addColorStop(1, 'rgba(255,255,255,0)');
    g.fillStyle = gr; g.fillRect(0, 0, 32, 32);
    const pts = new THREE.Points(snowGeo, new THREE.PointsMaterial({ color: 0xffffff, size: 0.07, transparent: true, opacity: 0.85, depthWrite: false, map: new THREE.CanvasTexture(c) }));
    pts.frustumCulled = false;
    scene.add(pts);
    snowPts = pts;
  }

  // ── 斧子
  const axe = makeAxe(splitMaps);
  scene.add(axe);
  const QY = new THREE.Quaternion(), QX = new THREE.Quaternion();
  const X_AXIS = new V3(1, 0, 0), Y_AXIS = new V3(0, 1, 0);
  const axePose = (yaw, a, out) => out.copy(QY.setFromAxisAngle(Y_AXIS, yaw)).multiply(QX.setFromAxisAngle(X_AXIS, a));
  // 斧子平时不在画面里，挥的时候才从镜头右上方抡进来
  axe.scale.setScalar(AXE_S);
  axe.traverse((o) => { o.frustumCulled = false; });
  axe.position.set(0, -30, 0); // 第一帧先画一次把着色器编译掉，之后才藏起来，免得第一斧卡一下
  let axeAnim = null, axeWarm = 2;

  // ── 瞄准线（劈面矩形的四条边，贴在木块表面）
  const guide = new THREE.Group();
  const guideMat = new THREE.MeshBasicMaterial({ color: new THREE.Color(0xfff0b4).multiplyScalar(1.6), transparent: true, opacity: 0.95, fog: false });
  const guideBars = [0, 1, 2, 3].map(() => { const m = new THREE.Mesh(new THREE.BoxGeometry(0.013, 0.013, 1), guideMat); guide.add(m); return m; });
  guide.visible = false;
  const Z_AXIS = new V3(0, 0, 1);
  function setBar(bar, a, b) {
    bar.position.copy(a).add(b).multiplyScalar(0.5);
    const d = b.clone().sub(a), L = d.length();
    bar.quaternion.setFromUnitVectors(Z_AXIS, d.multiplyScalar(1 / (L || 1)));
    bar.scale.z = L + 0.012;
  }

  // ── 木屑
  const CHIPS = 90;
  const chipGeo = new THREE.BoxGeometry(0.075, 0.012, 0.022);
  const chipMat = new THREE.MeshStandardMaterial({ color: 0xf0d09a, roughness: 0.85 });
  const chips = [];
  for (let i = 0; i < CHIPS; i++) {
    const m = new THREE.Mesh(chipGeo, chipMat);
    m.visible = false; m.castShadow = true; scene.add(m);
    chips.push({ m, v: new V3(), w: new V3(), life: 0, rest: false });
  }
  let chipCursor = 0;
  function burst(at, dir, count, power = 1) {
    for (let i = 0; i < count; i++) {
      const c = chips[chipCursor++ % CHIPS];
      c.m.visible = true; c.life = 2.5 + Math.random() * 2; c.rest = false;
      c.m.position.copy(at);
      c.m.scale.set(0.35 + Math.random() * 1.1, 1, 0.5 + Math.random() * 1.2);
      const side = (Math.random() < 0.5 ? -1 : 1) * (0.6 + Math.random() * 2.4);
      c.v.set(dir.x * side + (Math.random() - 0.5) * 1.4, 1.4 + Math.random() * 3, dir.z * side + (Math.random() - 0.5) * 1.4).multiplyScalar(power);
      c.w.set(Math.random() * 24 - 12, Math.random() * 24 - 12, Math.random() * 24 - 12);
    }
  }

  // ───────────────────────── 音效 ─────────────────────────
  let actx = null, master = null, punch = null, muted = false, noiseBuffer = null, lastKnock = 0, audioDead = false;
  try { muted = localStorage.getItem('winterwood.muted') === '1'; } catch (e) { /* 忽略 */ }
  // 暂停 / 恢复统一走这里：它们可能同步抛异常，也可能返回一个被拒绝的 Promise
  //（小游戏里没人接的拒绝会弹致命错误框）。出错只记一笔，不能连累调用它的按钮和自测
  function audioCtl(op) {
    if (!actx || typeof actx[op] !== 'function') return;
    try { const p = actx[op](); if (p && typeof p.catch === 'function') p.catch((e) => soundFail(op, e)); } catch (e) { soundFail(op, e); }
  }
  if (MINI) MINI.audioCtl = audioCtl;
  function initAudio() {
    // audioHold：自测正在量“停音”，这两秒里既不叫醒也不新建音频
    if (audioDead || (MINI && MINI.audioHold)) return;
    if (actx) { if (actx.state === 'suspended') audioCtl('resume'); return; }
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return;
    try { buildAudio(AC); if (MINI) { MINI.actx = actx; MINI.note('audio', 'ok ' + actx.sampleRate + 'Hz'); } }
    catch (e) {
      // 建到一半失败：把已经建出来的清掉，不留半套节点（master 有、punch 没有）给别处踩
      const half = actx;
      actx = master = punch = noiseBuffer = null; audioDead = true;
      try { if (half && typeof half.close === 'function') { const p = half.close(); if (p && typeof p.catch === 'function') p.catch(() => {}); } } catch (err) { /* 忽略 */ }
      console.warn(e); if (MINI) MINI.note('audio', '起不来：' + (e && e.message ? e.message : e));
    }
  }
  function buildAudio(AC) {
    actx = new AC();
    const comp = actx.createDynamicsCompressor();
    comp.threshold.value = -14; comp.ratio.value = 5;
    master = actx.createGain();
    master.gain.value = muted ? 0 : 0.85;
    master.connect(comp); comp.connect(actx.destination);
    punch = actx.createGain(); punch.gain.value = muted ? 0 : 1; punch.connect(actx.destination); // 劈柴声不过压缩器，免得起音被压扁
    noiseBuffer = actx.createBuffer(1, actx.sampleRate * 2, actx.sampleRate);
    const d = noiseBuffer.getChannelData(0);
    for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
  }
  // noise / tone 除了 sfx 还被壁炉的噼啪声直接调用，所以在这一层就兜住
  const soundWarned = {};
  function soundFail(k, e) {
    if (MINI) MINI.note('audio', k + ' 出错：' + (e && e.message ? e.message : e));
    else if (!soundWarned[k]) { soundWarned[k] = true; console.warn('audio ' + k, e); }
  }
  function noise(...a) { try { noise0(...a); } catch (e) { soundFail('noise', e); } }
  function tone(...a) { try { tone0(...a); } catch (e) { soundFail('tone', e); } }
  function noise0(t0, dur, type, freq, q, vol) {
    if (!actx) return;
    const src = actx.createBufferSource(); src.buffer = noiseBuffer; src.loop = true;
    const f = actx.createBiquadFilter(); f.type = type; f.frequency.value = freq; f.Q.value = q;
    const g = actx.createGain();
    g.gain.setValueAtTime(vol, t0); g.gain.exponentialRampToValueAtTime(0.0006, t0 + dur);
    src.connect(f); f.connect(g); g.connect(master);
    src.start(t0, Math.random()); src.stop(t0 + dur + 0.02);
  }
  function tone0(t0, dur, type, f0, f1, vol) {
    if (!actx) return;
    const o = actx.createOscillator(); o.type = type;
    o.frequency.setValueAtTime(f0, t0); o.frequency.exponentialRampToValueAtTime(Math.max(20, f1), t0 + dur);
    const g = actx.createGain();
    g.gain.setValueAtTime(vol, t0); g.gain.exponentialRampToValueAtTime(0.0006, t0 + dur);
    o.connect(g); g.connect(master);
    o.start(t0); o.stop(t0 + dur + 0.02);
  }
  const sfx = {
    // 劈开的一声：每次现合成一段，干脆、没有拖尾（挥斧本身不出声）
    chop(size = 1, extra = false) {
      if (!actx) return;
      const d = synthChop(actx.sampleRate, size, extra);
      const buf = actx.createBuffer(1, d.length, actx.sampleRate); buf.getChannelData(0).set(d);
      const src = actx.createBufferSource(); src.buffer = buf; src.connect(punch); src.start();
    },
    glance() { if (actx) { const t = actx.currentTime; noise(t, 0.05, 'bandpass', 2000, 1.2, 0.32); tone(t, 0.08, 'sine', 230, 120, 0.28); } },
    knock(speed, size) {
      if (!actx) return;
      const now = performance.now();
      if (now - lastKnock < 42) return;
      lastKnock = now;
      const t = actx.currentTime, v = clamp(speed * 0.16, 0.03, 0.6);
      const f = clamp(520 / Math.pow(size + 0.06, 0.45), 160, 1500) * (0.9 + Math.random() * 0.2);
      noise(t, 0.07 + size * 0.1, 'bandpass', f, 6, v * 1.6);
      tone(t, 0.09, 'sine', f * 0.5, f * 0.32, v * 0.8);
      noise(t, 0.02, 'highpass', 2600, 0.7, v * 0.35);
    },
    tok() { if (actx) { const t = actx.currentTime; tone(t, 0.07, 'sine', 320 + Math.random() * 140, 180, 0.2); noise(t, 0.03, 'bandpass', 1500, 1, 0.12); } },
    chime(stars) {
      if (!actx) return; const t = actx.currentTime;
      [523.25, 659.25, 783.99, 1046.5].slice(0, stars + 1).forEach((f, i) => {
        tone(t + i * 0.1, 0.55, 'triangle', f, f, 0.15); tone(t + i * 0.1, 0.35, 'sine', f * 2, f * 2, 0.045);
      });
    },
  };

  // 某个音频接口不灵时只丢声音，不能把主循环带崩（网页端主循环里没有兜底，一抛异常画面就冻住）
  for (const k of Object.keys(sfx)) {
    const f = sfx[k];
    sfx[k] = (...a) => { try { return f.apply(sfx, a); } catch (e) { soundFail(k, e); } };
  }

  // ───────────────────────── 游戏状态 ─────────────────────────
  // 规则：
  //  · 点哪劈哪，只劈被点中的那一块；切面竖直、沿视线方向。
  //  · 一刀两侧至少各留 MIN_T 厚；这块在当前方向薄到下不了刀，就把视角转 90°，接着横劈。
  //  · 劈开后还够大的留在墩上原地立着，劈小了的成品柴被崩下木墩。
  //  · 墩上一块不剩时，地上的柴收进柴垛，上一根新木头。
  const MIN_T = 0.2;       // 一刀两侧的最小厚度（占原木直径）
  const DONE_AREA = 0.235; // 截面小于原木的这个比例……
  const DONE_SPAN = 0.6;   // ……且最长边小于直径的这个比例，就算成品柴
  const GAP = 0.06;        // 劈开后两半之间的缝
  const game = { state: 'boot', dropAt: 0, lastChop: 0 };
  let log = null;
  let shake = 0;
  const flyers = [];
  const colMap = new Map();
  let hullFails = 0;
  let seedCounter = (Date.now() ^ 0x5bd1e995) >>> 0;

  function makeLogPoly(rng, irr) {
    const R = 0.37 + rng() * 0.05, n = 44, pts = [];
    const ex = 1 + (rng() - 0.5) * irr, rot = rng() * TAU;
    const ph = rng() * TAU, ph2 = rng() * TAU;
    for (let i = 0; i < n; i++) {
      const a = (i / n) * TAU;
      const r = R * (1 + (0.02 + irr * 0.12) * Math.sin(a * 3 + ph) + 0.015 * Math.sin(a * 5 + ph2) + (rng() - 0.5) * 0.02);
      const x = Math.cos(a) * r * ex, z = (Math.sin(a) * r) / ex;
      pts.push([x * Math.cos(rot) - z * Math.sin(rot), x * Math.sin(rot) + z * Math.cos(rot)]);
    }
    const hull = convexHull(pts);
    const c = polyCentroid(hull);
    return hull.map((p) => [p[0] - c[0], p[1] - c[1]]);
  }

  // standing：立在墩上、还能接着劈的木块，锁住倾倒方向的转动，只会平移和绕竖轴转
  function createPiece(poly, kinds, pos, quat, linvel, angvel, standing) {
    const c = polyCentroid(poly), h = log.h;
    const geo = buildPieceGeometry(poly, kinds, h, Math.random());
    geo.translate(-c[0], -h / 2, -c[1]);
    const mesh = new THREE.Mesh(geo, log.mats);
    mesh.castShadow = true; mesh.receiveShadow = true;
    mesh.position.copy(pos); mesh.quaternion.copy(quat);
    scene.add(mesh);

    const body = world.createRigidBody(
      RAPIER.RigidBodyDesc.dynamic()
        .setTranslation(pos.x, pos.y, pos.z)
        .setRotation({ x: quat.x, y: quat.y, z: quat.z, w: quat.w })
        .setLinvel(linvel.x, linvel.y, linvel.z)
        .setAngvel({ x: angvel.x, y: angvel.y, z: angvel.z })
        .setLinearDamping(0.1).setAngularDamping(standing ? 3 : 0.6)
        .enabledRotations(!standing, true, !standing)
    );
    const pts = new Float32Array(poly.length * 6);
    poly.forEach((p, i) => {
      pts[i * 6] = p[0] - c[0]; pts[i * 6 + 1] = -h / 2; pts[i * 6 + 2] = p[1] - c[1];
      pts[i * 6 + 3] = p[0] - c[0]; pts[i * 6 + 4] = h / 2; pts[i * 6 + 5] = p[1] - c[1];
    });
    let col;
    try {
      col = world.createCollider(RAPIER.ColliderDesc.convexHull(pts).setDensity(600).setFriction(0.8).setRestitution(0.05), body);
    } catch (e) {
      // 凸包算不出来（点退化，或者运行环境的 WASM 内存有问题）：退回包围盒，别让游戏停住
      let hx = 0.03, hz = 0.03;
      for (const p of poly) { hx = Math.max(hx, Math.abs(p[0] - c[0])); hz = Math.max(hz, Math.abs(p[1] - c[1])); }
      col = world.createCollider(RAPIER.ColliderDesc.cuboid(hx, h / 2, hz).setDensity(600).setFriction(0.8).setRestitution(0.05), body);
      hullFails++;
      if (MINI) MINI.note('hull', `凸包失败 ${hullFails} 次 · ${poly.length} 点 · ` + (pts.some((v) => v !== v) ? '有 NaN' : 'p0=' + pts[0].toFixed(3) + ',' + pts[2].toFixed(3)) + ' · ' + (e && e.message ? e.message : e));
      else console.warn('convexHull failed', e);
    }
    col.setActiveEvents(RAPIER.ActiveEvents.COLLISION_EVENTS);

    const piece = { poly, kinds, mesh, body, col, area: polyArea(poly), centroid: c, speed: 0, standing, idle: 0 };
    mesh.userData.piece = piece;
    colMap.set(col.handle, piece);
    log.pieces.push(piece);
    return piece;
  }

  function destroyPiece(piece, keepMesh) {
    if (guide.parent === piece.mesh) { piece.mesh.remove(guide); guide.visible = false; }
    colMap.delete(piece.col.handle);
    world.removeRigidBody(piece.body);
    if (!keepMesh) { scene.remove(piece.mesh); piece.mesh.geometry.dispose(); }
  }

  // 不再立着：放开转动，交给物理
  function topple(piece) {
    if (!piece.standing) return;
    piece.standing = false;
    piece.body.setEnabledRotations(true, true, true, true);
    piece.body.setAngularDamping(0.6);
  }

  // 把一块拨下木墩
  function throwOff(piece) {
    topple(piece);
    const t = piece.body.translation();
    let dx = t.x, dz = t.z;
    const len = Math.hypot(dx, dz);
    if (len < 0.05) { const a = Math.random() * TAU; dx = Math.cos(a); dz = Math.sin(a); } else { dx /= len; dz /= len; }
    piece.body.setLinvel({ x: dx * 2.6, y: 2.2, z: dz * 2.6 }, true);
    piece.body.setAngvel({ x: -dz * 3, y: 0, z: dx * 3 }, true);
    piece.idle = 0;
  }

  // 一根木头的"规格"：形状、节疤、年轮贴图、高度、落下时的朝向。
  // 画年轮贴图是换木头时最慢的一步（手机上会顿一下），所以写成能分步跑的：
  // 上一根还在劈的时候就把下一根的一点一点备好（见 prepNextLog），换木头时直接拿来用。
  function* logSpecGen(seed) {
    const rng = rngFrom(seed);
    const r = rng();
    const irr = 0.08 + rng() * 0.26;
    const poly = makeLogPoly(rng, irr);
    // 节疤只是年轮上的花纹，不影响下斧
    const knots = [], want = r < 0.45 ? 1 : r < 0.65 ? 2 : 0;
    let guard = 0;
    while (knots.length < want && guard++ < 40) {
      const a = rng() * TAU, d = 0.1 + rng() * 0.17;
      const k = { x: Math.cos(a) * d, z: Math.sin(a) * d, r: 0.04 + rng() * 0.014, rot: rng() * TAU };
      if (knots.every((o) => Math.hypot(o.x - k.x, o.z - k.z) > 0.17)) knots.push(k);
    }
    const tex = yield* ringTextureGen(rng, { poly, knots });
    const h = 0.84 + rng() * 0.12, rot = rng() * TAU, spin = (rng() - 0.5) * 0.8;
    return { poly, knots, tex, h, rot, spin };
  }
  // next = { it, spec, at }：it 是还没跑完的生成器，spec 是备好的规格，at 是几时开始备
  let nextLog = null;
  function prepNextLog(now) {
    if (!nextLog) nextLog = { it: null, spec: null, at: now + 700 };
    const n = nextLog;
    if (n.spec || now < n.at) return;
    if (!n.it) n.it = logSpecGen(seedCounter++);
    // 每帧最多花 2 毫秒
    const t0 = performance.now();
    do {
      const r = n.it.next();
      if (r.done) { n.spec = r.value; n.it = null; renderer.initTexture(n.spec.tex); return; }
    } while (performance.now() - t0 < 2);
  }
  function takeLogSpec() {
    const n = nextLog; nextLog = null;
    if (n && n.spec) return n.spec;
    // 还没备完（或者压根没开始，比如刚启动）：当场做完
    const it = n && n.it ? n.it : logSpecGen(seedCounter++);
    let r = it.next();
    while (!r.done) r = it.next();
    return r.value;
  }

  function newLog() {
    const { poly, knots, tex, h, rot, spin } = takeLogSpec();
    const matTop = new THREE.MeshStandardMaterial({ map: tex, roughness: 0.8 });
    const area = polyArea(poly);
    log = { pieces: [], knots, h, area, D: 2 * Math.sqrt(area / Math.PI), tex, matTop, mats: [matTop, matBark, matCut] };
    const q = new THREE.Quaternion().setFromAxisAngle(Y_AXIS, rot);
    createPiece(poly, poly.map(() => 'bark'), new V3(0, STUMP_TOP + h / 2 + 1.7, 0), q, new V3(0, -1, 0), new V3(0, spin, 0), true);
    game.state = 'drop';
    game.dropAt = performance.now();
    updateHud();
  }

  // ───────────────────────── 瞄准 / 下斧 ─────────────────────────
  const raycaster = new THREE.Raycaster();
  const ndc = new THREE.Vector2();

  // 返回 null：没点中能劈的木块；{ thin }：点中了但这个方向太薄；否则是一刀的完整计划
  function aimAt(cx, cy) {
    if (!log) return null;
    ndc.set((cx / window.innerWidth) * 2 - 1, -(cy / window.innerHeight) * 2 + 1);
    raycaster.setFromCamera(ndc, camera);
    const hits = raycaster.intersectObjects(log.pieces.map((p) => p.mesh), false);
    if (!hits.length) return null;
    const piece = hits[0].object.userData.piece;
    if (!piece.standing) return null; // 掉下墩子的不能再劈
    const hit = hits[0].point.clone();
    const Q = piece.mesh.quaternion, T = piece.mesh.position;
    const Qi = Q.clone().invert();
    // 斧刃所在的竖直面：包含视线的水平方向，法线 = 相机的右方向
    const nl = new V3(Math.cos(cam.az), 0, -Math.sin(cam.az)).applyQuaternion(Qi);
    const nlen = Math.hypot(nl.x, nl.z) || 1;
    const n = [nl.x / nlen, nl.z / nlen];
    // 这块木头沿法线方向（厚度）和沿切线方向（长度）各占多宽
    let lo = Infinity, hi = -Infinity, tlo = Infinity, thi = -Infinity;
    for (const p of piece.poly) {
      const s = p[0] * n[0] + p[1] * n[1], u = p[1] * n[0] - p[0] * n[1];
      if (s < lo) lo = s; if (s > hi) hi = s; if (u < tlo) tlo = u; if (u > thi) thi = u;
    }
    const minT = MIN_T * log.D;
    if (hi - lo < 2 * minT) return { piece, thin: true, stuck: thi - tlo < 2 * minT };
    const pl = hit.clone().sub(T).applyQuaternion(Qi);
    const c = piece.centroid, h = log.h;
    let px = pl.x + c[0], pz = pl.z + c[1];
    const s0 = px * n[0] + pz * n[1];
    const s = clamp(s0, lo + minT, hi - minT); // 太靠边就往里收，保证劈下来的那片够厚
    px += (s - s0) * n[0]; pz += (s - s0) * n[1];
    const p0 = [px, pz];
    const chord = chordOf(piece.poly, p0, n);
    if (!chord) return null;
    const local = [
      new V3(chord[0][0] - c[0], h / 2, chord[0][1] - c[1]), new V3(chord[1][0] - c[0], h / 2, chord[1][1] - c[1]),
      new V3(chord[1][0] - c[0], -h / 2, chord[1][1] - c[1]), new V3(chord[0][0] - c[0], -h / 2, chord[0][1] - c[1]),
    ];
    const wc = local.map((v) => v.clone().applyQuaternion(Q).add(T)).sort((a, b) => b.y - a.y);
    const target = wc[0].clone().add(wc[1]).multiplyScalar(0.5);
    const nw = new V3(n[0], 0, n[1]).applyQuaternion(Q);
    return { piece, p0, n, chord, local, hit, target, yaw: cam.az, nw };
  }

  function showGuide(plan) {
    if (!plan || plan.thin) { guide.visible = false; return; }
    if (guide.parent !== plan.piece.mesh) plan.piece.mesh.add(guide);
    const L = plan.local;
    setBar(guideBars[0], L[0], L[1]); setBar(guideBars[1], L[1], L[2]);
    setBar(guideBars[2], L[2], L[3]); setBar(guideBars[3], L[3], L[0]);
    guide.visible = true;
  }

  // 成品柴：比原木的四分之一还小，而且已经不是一整片长板
  function isDone(pts, n, area) {
    let lo = Infinity, hi = -Infinity, tlo = Infinity, thi = -Infinity;
    for (const p of pts) {
      const s = p[0] * n[0] + p[1] * n[1], u = p[1] * n[0] - p[0] * n[1];
      if (s < lo) lo = s; if (s > hi) hi = s; if (u < tlo) tlo = u; if (u > thi) thi = u;
    }
    return area / log.area < DONE_AREA && Math.max(hi - lo, thi - tlo) < DONE_SPAN * log.D;
  }

  function startSwing(plan) {
    const parts = splitPoly(plan.piece.poly, plan.piece.kinds, plan.p0, plan.n);
    plan.outcome = parts ? 'split' : 'glance';
    if (parts) { plan.parts = parts; plan.areas = [polyArea(parts[0].pts), polyArea(parts[1].pts)]; }
    const yaw = plan.yaw;
    const back = new V3(Math.sin(yaw), 0, Math.cos(yaw));    // 朝相机的水平方向
    const right = new V3(Math.cos(yaw), 0, -Math.sin(yaw));  // 画面右边
    // hit：砍中那一刻斧头装柄处的位置（刃口吃进顶面 0.1）
    const hit = plan.target.clone(); hit.y += BLADE - 0.1;
    const grip = new V3(0, 0, AXE_REACH).applyQuaternion(axePose(yaw + PSI_HIT, A_HIT, new THREE.Quaternion())).add(hit);
    // low：顺着劈缝带到墩面；out：朝身前偏左收出画面（找到画面下沿外面为止）
    const low = hit.clone(); if (parts) low.y = STUMP_TOP + BLADE + 0.05;
    const slide = back.clone().addScaledVector(right, -0.22);
    let D = 1.5;
    for (; D < 7; D += 0.25) if (tmpV.copy(low).addScaledVector(slide, D).project(camera).y < -1.3) break;
    const rise = clamp(2.0 * Math.tan(THREE.MathUtils.degToRad(camera.fov / 2)) / Math.tan(THREE.MathUtils.degToRad(20)), 2.0, 3.6);
    axeAnim = { phase: 'swing', t: 0, plan, yaw, back, right, hit, grip, low, slide: slide.multiplyScalar(D), rise };
    axe.visible = true;
    game.state = 'swing';
    guide.visible = false;
    updateAxe(0);
  }

  function impact(plan) {
    const P = plan.piece;
    if (!log || !log.pieces.includes(P) || !P.standing) return;
    const at = plan.target.clone(); at.y += 0.03;
    const side = plan.nw;
    if (plan.outcome !== 'split') { sfx.glance(); shake = 0.02; burst(at, side, 4, 0.6); return; }

    const t = P.body.translation(), r = P.body.rotation(), lv = P.body.linvel();
    const T = new V3(t.x, t.y, t.z), Q = new THREE.Quaternion(r.x, r.y, r.z, r.w);
    const n3 = new V3(plan.n[0], 0, plan.n[1]).applyQuaternion(Q);
    const tipAxis = new V3(0, 1, 0).applyQuaternion(Q).cross(n3);
    const pc = P.centroid;
    destroyPiece(P);
    log.pieces.splice(log.pieces.indexOf(P), 1);

    let flew = false;
    plan.parts.forEach((part, k) => {
      const sign = k === 0 ? 1 : -1;
      const c = polyCentroid(part.pts);
      const d = new V3(c[0] - pc[0], 0, c[1] - pc[1]).applyQuaternion(Q);
      const pos = T.clone().add(d).addScaledVector(n3, sign * GAP * 0.5);
      if (isDone(part.pts, plan.n, plan.areas[k])) {
        flew = true;
        // 成品柴：往两边崩出去，翻着落到雪地上
        const v = n3.clone().multiplyScalar(sign * (3.5 + Math.random() * 0.8)).applyAxisAngle(Y_AXIS, (Math.random() - 0.5) * 0.5);
        v.y = 1.1 + Math.random() * 0.6;
        const w = tipAxis.clone().multiplyScalar(sign * (8 + Math.random() * 4))
          .add(new V3(Math.random() - 0.5, (Math.random() - 0.5) * 2, Math.random() - 0.5));
        createPiece(part.pts, part.kinds, pos, Q, v, w, false);
      } else {
        // 还能接着劈：原地立着，只让开一道缝
        const v = new V3(lv.x, 0.9, lv.z).addScaledVector(n3, sign * 0.55); // 被震得一跳，往两边让开
        createPiece(part.pts, part.kinds, pos, Q, v, new V3(), true);
      }
    });

    game.lastChop = performance.now();
    sfx.chop(clamp(P.area / log.area * 2 + 0.4, 0.4, 2), flew);
    shake = 0.15; cam.kick = 1; cam.thump = 0;
    burst(at, side, 32, 1.3);
    updateHud();
  }

  // ───────────────────────── 流程 ─────────────────────────
  function sendToPile() {
    if (!log) return;
    const old = log;
    old.pieces.forEach((p, i) => {
      destroyPiece(p, true);
      // 垛满之后劈出来的不码，哪怕它落地时垛已经被装车清空 —— 起飞时就定下来
      const stack = pileIn < PILE_CAP;
      if (stack) pileIn++;
      flyers.push({
        mesh: p.mesh, p0: p.mesh.position.clone(), q0: p.mesh.quaternion.clone(),
        p1: PILE_TARGET.clone().add(new V3((Math.random() - 0.5) * 0.9, Math.random() * 0.4, 0)),
        q1: new THREE.Quaternion().setFromEuler(new THREE.Euler(Math.PI / 2, Math.random() * TAU, Math.random() * 0.6)),
        t: -Math.min(i, 14) * 0.045, dur: 0.6,
        stack,
      });
    });
    setTimeout(() => { old.tex.dispose(); old.matTop.dispose(); }, 3000);
    log = null;
  }

  // 墩子空了：收柴，上新木头
  function advance() {
    sendToPile();
    game.state = 'between';
    setTimeout(newLog, 380);
  }

  // ───────────────────────── HUD ─────────────────────────
  let toastTimer = 0;
  function toast(msg) {
    const el = $('toast');
    el.textContent = msg; el.classList.add('show');
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => el.classList.remove('show'), 1700);
  }
  function updateHud() {
    $('score').textContent = log ? log.pieces.length : 0;
    $('pile').textContent = pileCount >= PILE_CAP ? 'MAX' : `${pileCount}/${PILE_CAP}`;
  }

  // ───────────────────────── 输入 ─────────────────────────
  const el = renderer.domElement;
  const ptr = { id: -1, down: false, moved: false, sx: 0, sy: 0, lx: 0, ly: 0, lt: 0, x: 0, y: 0, inside: false, type: 'mouse' };

  // 只认一根手指：按着的时候别的手指落下、移动、抬起都不理。
  // 例外是新来的手指自称 primary —— 那说明原来那根其实已经不在了（抬起事件丢了），让它接手，免得输入被锁死
  el.addEventListener('pointerdown', (e) => {
    initAudio();
    if (ptr.down && e.pointerId !== ptr.id && e.isPrimary === false) return;
    ptr.id = e.pointerId;
    ptr.down = true; ptr.moved = false; ptr.type = e.pointerType;
    ptr.sx = ptr.lx = ptr.x = e.clientX; ptr.sy = ptr.ly = ptr.y = e.clientY; ptr.inside = true;
    cam.spin = 0;
    try { el.setPointerCapture(e.pointerId); } catch (err) { /* 忽略 */ }
  });
  el.addEventListener('pointermove', (e) => {
    if (ptr.down && e.pointerId !== ptr.id) return;
    ptr.x = e.clientX; ptr.y = e.clientY; ptr.type = e.pointerType; ptr.inside = true;
    if (!ptr.down || trip.view !== 'yard') return;
    if (!ptr.moved && Math.hypot(e.clientX - ptr.sx, e.clientY - ptr.sy) > 6) { ptr.moved = true; cam.turn = null; stage.classList.add('dragging'); }
    if (ptr.moved) {
      // 只有左右拖动转视角
      const d = -(e.clientX - ptr.lx) * 0.0075;
      cam.azT += d;
      cam.spin = lerp(cam.spin, d, 0.5);
    }
    ptr.lx = e.clientX; ptr.ly = e.clientY; ptr.lt = performance.now();
  });
  function release(e) {
    if (!ptr.down || e.pointerId !== ptr.id) return;
    ptr.down = false;
    stage.classList.remove('dragging');
    if (trip.view !== 'yard') { ptr.moved = false; return; }
    if (performance.now() - ptr.lt > 70) cam.spin = 0; else cam.spin = clamp(cam.spin * 0.6, -0.1, 0.1);
    if (!ptr.moved && e.type === 'pointerup') onTap(e.clientX, e.clientY);
    ptr.moved = false;
  }
  el.addEventListener('pointerup', release);
  el.addEventListener('pointercancel', release);
  el.addEventListener('pointerleave', (e) => { if (!ptr.down || e.pointerId === ptr.id) ptr.inside = false; });

  const canChop = () => trip.view === 'yard' && (game.state === 'idle' || game.state === 'drop') && log && !cam.turn && (!axeAnim || (axeAnim.phase === 'out' && axeAnim.t > AXE_FREE));

  // 视角自动转 90°（和向右拖同一个方向），原来的竖劈就变成横劈
  function autoTurn() {
    cam.spin = 0;
    cam.turn = { a0: cam.azT, a1: cam.azT - Math.PI / 2, t: 0 };
    sfx.tok();
  }

  function onTap(x, y) {
    if (!canChop()) return;
    const plan = aimAt(x, y);
    if (!plan) return;
    if (!plan.thin) { startSwing(plan); return; }
    if (plan.stuck) { throwOff(plan.piece); game.lastChop = performance.now(); return; } // 横竖都下不了刀的小块，直接拨下去
    autoTurn();
  }

  window.addEventListener('keydown', (e) => {
    if (trip.view !== 'yard') return;
    if (e.key === 'ArrowLeft' || e.key === 'a') cam.spin = 0.05;
    else if (e.key === 'ArrowRight' || e.key === 'd') cam.spin = -0.05;
  });
  const muteBtn = $('btn-mute');
  function syncMute() { muteBtn.textContent = muted ? '声音 关' : '声音 开'; if (master) master.gain.value = muted ? 0 : 0.85; if (punch) punch.gain.value = muted ? 0 : 1; }
  muteBtn.addEventListener('click', () => {
    initAudio(); muted = !muted; syncMute();
    try { localStorage.setItem('winterwood.muted', muted ? '1' : '0'); } catch (e) { /* 忽略 */ }
  });
  syncMute();

  // ───────────────────────── 主循环 ─────────────────────────
  const tmpV = new V3(), tmpQ = new THREE.Quaternion();
  let last = performance.now(), time = 0, acc = 0;

  function stepPhysics(dt) {
    acc = Math.min(acc + dt, 0.1);
    while (acc >= 1 / 60) {
      acc -= 1 / 60;
      if (log) for (const p of log.pieces) { const v = p.body.linvel(), w = p.body.angvel(); p.speed = Math.hypot(v.x, v.y, v.z) + 0.25 * Math.hypot(w.x, w.y, w.z); }
      world.step(eventQueue);
      eventQueue.drainCollisionEvents((h1, h2, started) => {
        if (!started) return;
        const a = colMap.get(h1), b = colMap.get(h2);
        const p = a || b;
        if (!p || !log) return;
        const speed = Math.max(a ? a.speed : 0, b ? b.speed : 0);
        if (speed > 0.7) { sfx.knock(speed, p.area / log.area * (log.h + 0.2)); if (speed > 3 && p.area > log.area * 0.6) shake = Math.max(shake, 0.035); }
      });
    }
    if (!log) return;
    for (const p of log.pieces) {
      const t = p.body.translation(), r = p.body.rotation();
      p.mesh.position.set(t.x, t.y, t.z);
      p.mesh.quaternion.set(r.x, r.y, r.z, r.w);
      const rad = Math.hypot(t.x, t.z);
      if (p.standing) {
        // 滑出墩面或者掉下去了，就不算立着
        if (rad > STUMP_R - 0.03 || t.y < STUMP_TOP + log.h / 2 - 0.12) topple(p);
      } else if (t.y > STUMP_TOP && rad < STUMP_R + 0.12 && p.speed < 0.3) {
        // 倒在墩面上不动的，拨下去，别挡着后面下斧
        p.idle += dt;
        if (p.idle > 0.3) throwOff(p);
      } else p.idle = 0;
      if (t.y < -3 || rad > 9) { p.body.setTranslation({ x: 2.4, y: 1.5, z: 2.4 }, true); p.body.setLinvel({ x: 0, y: 0, z: 0 }, true); }
    }
  }

  // 挥斧的节奏照着参考实测：点下去约 0.1s 砍中。握把先从画面右上方落下来，斧头最后才甩过头顶；
  // 砍开后不停，斧头顺着劈缝一路带到墩面，再朝身前偏左匀速收出画面。
  const SWING_T = 0.1, OUT_T = 0.5, AXE_FREE = 0.12, PSI_HIT = 0.26;
  function updateAxe(dt) {
    const A = axeAnim;
    if (!A) { if (axeWarm > 0 && --axeWarm === 0) axe.visible = false; return; }
    A.t += dt;
    if (A.phase === 'swing') {
      const u = clamp(A.t / SWING_T, 0, 1), k = (1 - u) * (1 - u);
      axePose(A.yaw + lerp(0.44, PSI_HIT, u), lerp(A_TOP, A_HIT, Math.pow(u, 2.4)), axe.quaternion);
      axe.position.copy(A.grip).addScaledVector(A.right, 0.5 * k).addScaledVector(A.back, 0.55 * k);
      axe.position.y += A.rise * k;
      if (u >= 1) { impact(A.plan); A.phase = 'out'; A.t = 0; }
    } else {
      const u = clamp(A.t / OUT_T, 0, 1);
      const drop = 1 - Math.pow(1 - clamp(A.t / 0.17, 0, 1), 2);                           // 穿过木头，越往下越慢
      const q = clamp((A.t - 0.07) / (OUT_T - 0.07), 0, 1), w = 1 - Math.pow(1 - q, 1.35); // 往身前收
      axePose(A.yaw + lerp(PSI_HIT, -0.3, u * u * (3 - 2 * u)), A_HIT - 0.1 * drop, axe.quaternion);
      tmpV.lerpVectors(A.hit, A.low, drop).addScaledVector(A.slide, w);
      axe.position.set(0, 0, AXE_REACH).applyQuaternion(axe.quaternion).add(tmpV);
      if (game.state === 'swing' && A.t > AXE_FREE) game.state = 'idle';
      if (u >= 1) { axe.visible = false; axeAnim = null; }
    }
  }

  function update(rdt) {
    const dt = rdt;
    time += rdt;

    stepPhysics(dt);
    if (game.state === 'drop' && performance.now() - game.dropAt > 550) game.state = 'idle';
    if (trip.view === 'yard' && log) prepNextLog(performance.now());
    warmStep();

    updateAxe(rdt);

    // 墩上一块立着的都没有了：等木块落稳，收柴、换新木头
    if (game.state === 'idle' && log && performance.now() - game.lastChop > 900 && !log.pieces.some((p) => p.standing)) advance();

    // 相机（院子里是环绕镜头；装车、开车、小屋里由 updateTrip 接管）
    if (trip.view === 'yard') {
    if (cam.turn) {
      cam.turn.t = Math.min(1, cam.turn.t + rdt / 0.45);
      const u = cam.turn.t;
      cam.azT = lerp(cam.turn.a0, cam.turn.a1, u * u * (3 - 2 * u));
      if (u >= 1) cam.turn = null;
    } else if (!ptr.down && Math.abs(cam.spin) > 0.0002) { cam.azT += cam.spin * rdt * 60; cam.spin *= Math.exp(-rdt * 8); }
    const k = 1 - Math.exp(-rdt * 18);
    cam.az = lerp(cam.az, cam.azT, k); cam.pitch = lerp(cam.pitch, cam.pitchT, k);
    shake *= Math.exp(-rdt * 12); cam.kick *= Math.exp(-rdt * 9);
    const cp = Math.cos(cam.pitch), d = cam.dist - cam.kick * 0.2;
    camera.position.set(cam.target.x + Math.sin(cam.az) * cp * d, cam.target.y + Math.sin(cam.pitch) * d, cam.target.z + Math.cos(cam.az) * cp * d);
    camera.position.x += (Math.random() - 0.5) * shake; camera.position.y += (Math.random() - 0.5) * shake;
    camera.lookAt(cam.target);
    cam.thump += rdt; camera.position.y -= 0.1 * Math.exp(-cam.thump * 13) * Math.cos(cam.thump * 34); // 砍中时镜头往下一沉再弹回
    }
    updateTrip(rdt);
    camera.updateMatrixWorld();
    dappleU.mat.value.multiplyMatrices(DAPPLE_P, camera.matrixWorld); dappleU.t.value = time; windU.value = time;

    // 瞄准线：鼠标悬停即预览；触屏按住预览、松手下斧
    if (canChop() && ptr.inside && !ptr.moved && (ptr.type === 'mouse' || ptr.down)) showGuide(aimAt(ptr.x, ptr.y));
    else guide.visible = false;
    if (guide.visible) guideMat.opacity = 0.75 + Math.sin(time * 7) * 0.2;

    // 飞向柴垛
    for (let i = flyers.length - 1; i >= 0; i--) {
      const f = flyers[i];
      f.t += rdt;
      if (f.t < 0) continue;
      const u = clamp(f.t / f.dur, 0, 1), e = u * u * (3 - 2 * u);
      f.mesh.position.lerpVectors(f.p0, f.p1, e);
      f.mesh.position.y += Math.sin(u * Math.PI) * (f.arc ?? 1.4);
      f.mesh.quaternion.slerpQuaternions(f.q0, f.q1, e);
      f.mesh.scale.setScalar(lerp(1, f.s1 ?? 0.4, e));
      if (u >= 1) {
        scene.remove(f.mesh); if (!f.keepGeo) f.mesh.geometry.dispose(); flyers.splice(i, 1);
        if (f.done) { f.done(); continue; }
        // 进柴垛；满了就不再往上码
        if (f.stack && pileCount < PILE_CAP) {
          const s = pileSlots[pileCount]; s.visible = true; s.userData.pop = 0;
          pileCount++;
          if (pileCount === PILE_CAP) { toast('柴垛满了 —— 开皮卡运去小屋'); sfx.chime(2); syncTripUi(); }
        }
        sfx.tok(); updateHud();
      }
    }
    for (const s of pileSlots) {
      if (s.visible && s.userData.pop < 1) {
        s.userData.pop = Math.min(1, s.userData.pop + rdt * 5);
        s.scale.setScalar(1 + Math.sin(s.userData.pop * Math.PI) * 0.22);
      }
    }

    // 木屑（落到墩面或雪地就停住）
    for (const c of chips) {
      if (!c.m.visible) continue;
      c.life -= rdt;
      if (!c.rest) {
        c.v.y -= 10 * dt;
        c.m.position.addScaledVector(c.v, dt);
        c.m.rotation.x += c.w.x * dt; c.m.rotation.y += c.w.y * dt; c.m.rotation.z += c.w.z * dt;
        const floor = Math.hypot(c.m.position.x, c.m.position.z) < STUMP_R ? STUMP_TOP + 0.008 : 0.008;
        if (c.m.position.y < floor && c.v.y < 0) { c.m.position.y = floor; c.rest = true; c.m.rotation.x = 0; c.m.rotation.z = 0; }
      }
      if (c.life <= 0) c.m.visible = false;
      else if (c.life < 0.4) c.m.scale.y = c.life / 0.4;
    }

    // 雪
    for (let i = 0; i < SNOW_N; i++) {
      const j = i * 3;
      snowPos[j + 1] -= (0.42 + (i % 7) * 0.05) * rdt;
      snowPos[j] += Math.sin(time * 0.6 + snowSeed[i]) * 0.12 * rdt;
      if (snowPos[j + 1] < 0) snowPos[j + 1] = 7.5;
    }
    snowGeo.attributes.position.needsUpdate = true;

    {
      let d = Math.abs(((cam.az - Math.atan2(LAMP.x, LAMP.z)) % TAU + TAU + Math.PI) % TAU - Math.PI);
      const o = clamp((d - 0.16) / 0.3, 0.08, 1);
      for (const m of lampFade) m.opacity = (m.userData.baseOpacity ?? 1) * o;
    }
    lamp.intensity = 24 + Math.sin(time * 9) * 0.5 + Math.sin(time * 23.7) * 0.35;
    camera.fov = cam.baseFov - cam.kick * 1.4 + trip.fovAdd;
    camera.updateProjectionMatrix();
  }

  // ── 预热 shader
  // 一个材质在每种"灯光配置"下都要单独编译一份 shader，第一次用到时当场编，手机上一个要几十毫秒：
  // 第一次开车、第一次进小屋要编几十个，画面会顿住一两秒。
  // 这里趁玩家劈柴，把以后会用到的提前编掉，每隔二十几帧编一个。没编完就上路也没事，剩下的照旧当场编。
  // plans：每项是 { lights, part }。
  //   lights：一种灯光配置，Map(灯 → { visible, castShadow })，没列出来的灯按它现在的样子；不给就全按现在的样子
  //   part：这种配置下只会画到哪一部分 —— 'outside' 小屋以外、'inside' 小屋里、不给就是全部。画不到的不用编
  const warm = { jobs: [], i: 0, wait: 0 };
  function warmPlan(plans) {
    const lights = [], objs = [], seen = new Set();
    scene.traverse((o) => {
      if (o.isLight) lights.push(o);
      if (!(o.isMesh || o.isPoints || o.isLine || o.isSprite) || !o.material) return;
      // 材质相同、画法也相同的物体，编出来是同一份，留一个代表就行
      const ms = Array.isArray(o.material) ? o.material : [o.material], g = o.geometry;
      const key = ms.map((m) => m.uuid).join() + (o.isInstancedMesh ? (o.instanceColor ? 'ic' : 'i') : '') + (g && g.attributes.color ? 'c' : '') + (g && g.attributes.tangent ? 't' : '') + o.type;
      if (!seen.has(key)) { seen.add(key); objs.push(o); }
    });
    warm.jobs = []; warm.i = 0; warm.wait = 90;
    const inCabin = (o) => { for (; o; o = o.parent) if (o === cabin) return true; return false; };
    for (const plan of plans) {
      // 一个只放灯的替身场景：灯的种类、数量、投不投影和那种配置下一样。编译只看这些，不看灯在哪、多亮
      const ps = new THREE.Scene();
      ps.environment = scene.environment; ps.fog = scene.fog;
      for (const l of lights) {
        const want = (plan.lights && plan.lights.get(l)) || {};
        if (!(want.visible !== undefined ? want.visible : l.visible)) continue;
        const p = new l.constructor();
        p.castShadow = want.castShadow !== undefined ? want.castShadow : l.castShadow;
        ps.add(p);
      }
      for (const o of objs) if (!plan.part || (plan.part === 'inside') === inCabin(o)) warm.jobs.push([o, ps]);
    }
  }
  const inScene = (o) => { while (o.parent) o = o.parent; return o === scene; };
  function warmStep() {
    const w = warm;
    if (w.i >= w.jobs.length) return;
    if (w.wait > 0) { w.wait--; return; }
    const t0 = performance.now(), n0 = renderer.info.programs.length, prev = renderer.getRenderTarget();
    // 和正式画的时候用同一张画布，编出来的才是同一份
    renderer.setRenderTarget(composer.readBuffer);
    try {
      while (w.i < w.jobs.length && performance.now() - t0 < 1) {
        const [o, ps] = w.jobs[w.i++];
        if (!inScene(o)) continue;   // 已经拿掉的（比如劈完的木头），别再碰它的材质
        renderer.compile(o, camera, ps);
        if (renderer.info.programs.length > n0) {
          // 真编了新的：让它当场编完、连接完（不然会拖到第一次用它画东西的那一帧），然后歇二十几帧
          for (const m of Array.isArray(o.material) ? o.material : [o.material]) { const p = renderer.properties.get(m).currentProgram; if (p) p.getUniforms(); }
          w.wait = 24;
          break;
        }
      }
    } catch (e) {
      w.i = w.jobs.length;
      console.warn('预热 shader 出错，不再预热', e);
    }
    renderer.setRenderTarget(prev);
  }

  function frame(now) {
    const rdt = Math.min(0.05, (now - last) / 1000);
    last = now;
    if (MINI) {
      // 顺手把“游戏逻辑”和“提交绘制”各花多久量出来，交给诊断面板
      try { const t0 = performance.now(); update(rdt); const t1 = performance.now(); composer.render(); MINI.afterRender(renderer, rdt, t1 - t0, performance.now() - t1); } catch (e) { MINI.fail(e); }
    } else {
      update(rdt);
      composer.render();
    }
    requestAnimationFrame(frame);
  }

  $('loading').classList.add('done');
  if (MINI) MINI.ready({ renderer, composer, bloom, scene, trip, lights: { moon, lamp, fire: fireLight }, setPixelRatio(v) { PR = v; renderer.setPixelRatio(v); resize(); }, warm: warmPlan });
  else warmPlan([{}]);   // 网页版灯光配置只有一种，预热的是还没露过面的东西（小屋、车斗里的柴…）
  newLog();
  syncTripUi();
  requestAnimationFrame(frame);

  // 调试 / 自动化测试入口
  window.__game = { warm, warmStep, game, get log() { return log; }, aimAt, advance, camera, cam, axe, world, get axeAnim() { return axeAnim; }, get pileCount() { return pileCount; }, trip, startHaul, enterHearth, leaveHearth, truck, cabin, scene, THREE,
    fillPile() { for (const s of pileSlots) s.visible = true; pileCount = pileIn = PILE_CAP; updateHud(); syncTripUi(); } };
}

main().catch((err) => {
  console.error(err);
  const l = $('loading');
  if (l) { l.classList.remove('done'); l.textContent = '加载失败：' + (err && err.message ? err.message : err); }
});
