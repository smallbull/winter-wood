// 纯数学的贴图：树皮、劈开的木茬、雪地法线。
// 这几张是一个像素一个像素用噪声算出来的，不碰画布，所以同一份代码既能在游戏里现算（网页版），
// 也能在构建时用 node 先算好、打进小游戏包里（手机上现算要好几秒）。

export const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
export const lerp = (a, b, t) => a + (b - a) * t;

// 可平铺的值噪声
export function hash2(ix, iy, seed) {
  let h = (Math.imul(ix, 374761393) + Math.imul(iy, 668265263) + Math.imul(seed, 1442695041)) | 0;
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  h ^= h >>> 16;
  return (h >>> 0) / 4294967296;
}
export function vnoise(x, y, px, py, seed) {
  const xi = Math.floor(x), yi = Math.floor(y);
  const fx = x - xi, fy = y - yi;
  const sx = fx * fx * (3 - 2 * fx), sy = fy * fy * (3 - 2 * fy);
  const i0 = ((xi % px) + px) % px, i1 = (i0 + 1) % px;
  const j0 = ((yi % py) + py) % py, j1 = (j0 + 1) % py;
  return lerp(
    lerp(hash2(i0, j0, seed), hash2(i1, j0, seed), sx),
    lerp(hash2(i0, j1, seed), hash2(i1, j1, seed), sx),
    sy
  );
}
export const ridge = (v) => 1 - Math.abs(2 * v - 1);
export const mix3 = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];

// 由高度场算出 颜色 + 法线 两张图的像素（RGBA，可平铺）。colorFn 为空就只出法线。
export function heightMapData(W, H, heightFn, colorFn, strength) {
  const hgt = new Float32Array(W * H);
  for (let j = 0; j < H; j++) for (let i = 0; i < W; i++) hgt[j * W + i] = heightFn(i / W, j / H);
  const cd = colorFn ? new Uint8ClampedArray(W * H * 4) : null, nd = new Uint8ClampedArray(W * H * 4);
  for (let j = 0; j < H; j++) {
    for (let i = 0; i < W; i++) {
      const k = j * W + i, o = k * 4, h = hgt[k];
      if (cd) {
        const col = colorFn(h, i / W, j / H);
        cd[o] = col[0]; cd[o + 1] = col[1]; cd[o + 2] = col[2]; cd[o + 3] = 255;
      }
      const hl = hgt[j * W + ((i - 1 + W) % W)], hr = hgt[j * W + ((i + 1) % W)];
      const hu = hgt[((j - 1 + H) % H) * W + i], hd = hgt[((j + 1) % H) * W + i];
      let nx = -(hr - hl) * strength, ny = -(hd - hu) * strength;
      const il = 1 / Math.hypot(nx, ny, 1);
      nx *= il; ny *= il;
      nd[o] = (nx * 0.5 + 0.5) * 255; nd[o + 1] = (ny * 0.5 + 0.5) * 255; nd[o + 2] = (il * 0.5 + 0.5) * 255; nd[o + 3] = 255;
    }
  }
  return { color: cd, normal: nd };
}

function barkData(seed) {
  return heightMapData(512, 512,
    (u, v) => {
      const uu = u + 0.035 * (vnoise(u * 4, v * 3, 4, 3, seed + 9) - 0.5);
      let h = 0.56 * ridge(vnoise(uu * 13, v * 2, 13, 2, seed))
        + 0.29 * ridge(vnoise(uu * 29, v * 5, 29, 5, seed + 1))
        + 0.15 * vnoise(u * 72, v * 18, 72, 18, seed + 2);
      return Math.pow(clamp(h, 0, 1), 1.5);
    },
    (h, u, v) => {
      let c = mix3([34, 22, 15], [146, 113, 86], Math.pow(h, 0.85));
      const lichen = vnoise(u * 5, v * 4, 5, 4, seed + 5);
      if (lichen > 0.62 && h > 0.35) c = mix3(c, [156, 152, 132], (lichen - 0.62) * 1.4);
      const g = (vnoise(u * 120, v * 120, 120, 120, seed + 6) - 0.5) * 16;
      return [c[0] + g, c[1] + g, c[2] + g];
    },
    7.5);
}
function splitData(seed) {
  return heightMapData(512, 256,
    (u, v) => 0.5 * vnoise(u * 70, v * 2, 70, 2, seed) + 0.3 * vnoise(u * 160, v * 4, 160, 4, seed + 1) + 0.2 * ridge(vnoise(u * 22, v * 1, 22, 1, seed + 2)),
    (h, u, v) => {
      const c = mix3([203, 158, 96], [247, 225, 180], clamp(h * 1.25, 0, 1));
      const warm = vnoise(u * 3, v * 2, 3, 2, seed + 4);
      return [c[0], c[1] - warm * 10, c[2] - warm * 22];
    },
    5.5);
}
function snowData(seed) {
  return heightMapData(256, 256,
    (u, v) => 0.6 * vnoise(u * 6, v * 6, 6, 6, seed) + 0.3 * vnoise(u * 17, v * 17, 17, 17, seed + 1) + 0.1 * vnoise(u * 64, v * 64, 64, 64, seed + 2),
    null, 3.2);
}

// 游戏里用到的三套。预先算好的文件就是按这个顺序把各张图的 RGBA 像素首尾相接：
// 有颜色图的先颜色后法线，没有的只有法线。
export const MAPS = {
  bark: { W: 512, H: 512, color: true, make: () => barkData(11) },
  split: { W: 512, H: 256, color: true, make: () => splitData(23) },
  snow: { W: 256, H: 256, color: false, make: () => snowData(41) },
};
export const PACKED_NAME = 'maps.bin.br';
export const packedSize = () => Object.values(MAPS).reduce((s, m) => s + m.W * m.H * 4 * (m.color ? 2 : 1), 0);

// 构建时用：全部算一遍，接成一个文件
export function packMaps() {
  const out = new Uint8Array(packedSize());
  let o = 0;
  for (const m of Object.values(MAPS)) {
    const d = m.make();
    if (m.color) { out.set(d.color, o); o += d.color.length; }
    out.set(d.normal, o); o += d.normal.length;
  }
  return out;
}
// 运行时用：从预先算好的文件里切出某一套；文件不在、大小对不上就返回 null（调用的人改成现算）
export function unpackMap(packed, key) {
  if (!packed || packed.byteLength !== packedSize()) return null;
  let o = 0;
  for (const [k, m] of Object.entries(MAPS)) {
    const n = m.W * m.H * 4;
    if (k === key) return { color: m.color ? new Uint8Array(packed, o, n) : null, normal: new Uint8Array(packed, o + (m.color ? n : 0), n) };
    o += n * (m.color ? 2 : 1);
  }
  return null;
}
