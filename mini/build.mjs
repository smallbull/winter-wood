// 构建微信小游戏工程到 ../minigame/（用微信开发者工具导入那个目录）
//   node mini/build.mjs [输出目录]
// 做三件事：
//   1. 把 Rapier 内嵌在 JS 里的 base64 WASM 拆出来，压成 rapier.wasm.br（小游戏只能从包内文件加载 WASM）
//   2. 用 inject 把 window / document 等浏览器全局对象换成 mini/src/platform.js 里的替身
//   3. 写 game.json / project.config.json
//   4. 把树皮、木茬、雪地这几张纯数学的贴图先算好，压成 maps.bin.br 放进包里（手机上现算要好几秒）
import * as esbuild from 'esbuild';
import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import { fileURLToPath } from 'node:url';
import { packMaps, PACKED_NAME } from '../src/maps.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, '..');
// 可以传一个输出目录：node mini/build.mjs ~/WeChatProjects/xxx
// 加 --release 出发布包：不跑自动对比测试，诊断面板只剩一行画质开关（调试时默认全开）
const args = process.argv.slice(2);
const release = args.includes('--release');
const outArg = args.find((a) => !a.startsWith('--'));
const out = outArg ? path.resolve(outArg) : path.join(root, 'minigame');
const WASM_NAME = 'rapier.wasm.br';
fs.mkdirSync(out, { recursive: true });

let wasm = null;
const rapierWasmFile = {
  name: 'rapier-wasm-file',
  setup(b) {
    b.onLoad({ filter: /rapier3d-compat[\\/]dist[\\/]rapier\.mjs$/ }, async (args) => {
      const src = await fs.promises.readFile(args.path, 'utf8');
      const re = /\w+\.toByteArray\("([A-Za-z0-9+/=]{100000,})"\)\.buffer/g;
      const hits = [...src.matchAll(re)];
      if (hits.length !== 1) throw new Error(`Rapier 的加载代码和预期对不上（匹配到 ${hits.length} 处），换了版本的话要重看这段`);
      wasm = Buffer.from(hits[0][1], 'base64');
      let code = src.replace(re, `{wasmPath:${JSON.stringify(WASM_NAME)}}`);
      // wasm-bindgen 只靠 byteLength===0 判断内存视图失效；有的环境内存增长后旧缓冲区不会被清空，
      // 视图就一直指着旧内存，传给 WASM 的数组全是错的。这里加一条“缓冲区还是不是同一个”的判断。
      const view = /null!==(\w+)&&0!==\1\.byteLength\|\|\(\1=new (\w+)\((\w+)\.memory\.buffer\)\)/g;
      const n = (code.match(view) || []).length;
      if (n !== 5) throw new Error(`Rapier 的内存视图缓存代码和预期对不上（匹配到 ${n} 处，应为 5）`);
      code = code.replace(view, 'null!==$1&&0!==$1.byteLength&&$1.buffer===$3.memory.buffer||($1=new $2($3.memory.buffer))');
      return { contents: code, loader: 'js' };
    });
  },
};

await esbuild.build({
  entryPoints: [path.join(here, 'src/entry.js')],
  bundle: true, minify: true, format: 'iife', target: 'es2017', legalComments: 'none',
  outfile: path.join(out, 'game.js'),
  inject: [path.join(here, 'src/platform.js')],
  define: { __WW_DEBUG__: release ? 'false' : 'true' },
  plugins: [rapierWasmFile],
});
if (!wasm) throw new Error('没有从 Rapier 里取到 WASM');
if (!WebAssembly.validate(wasm)) throw new Error('取出来的 WASM 不合法');

const br = zlib.brotliCompressSync(wasm, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 11, [zlib.constants.BROTLI_PARAM_SIZE_HINT]: wasm.length } });
fs.writeFileSync(path.join(out, WASM_NAME), br);
// 浏览器里的模拟测试用（不进小游戏包）：浏览器没法自己解 .br
fs.mkdirSync(path.join(here, 'test'), { recursive: true });
fs.writeFileSync(path.join(here, 'test/rapier.wasm'), wasm);

const maps = Buffer.from(packMaps().buffer);
fs.writeFileSync(path.join(out, PACKED_NAME), zlib.brotliCompressSync(maps, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 11, [zlib.constants.BROTLI_PARAM_LGWIN]: 24, [zlib.constants.BROTLI_PARAM_SIZE_HINT]: maps.length } }));
fs.writeFileSync(path.join(here, 'test/maps.bin'), maps);   // 同上，给浏览器里的模拟测试用

fs.writeFileSync(path.join(out, 'game.json'), JSON.stringify({
  deviceOrientation: 'portrait',
  showStatusBar: false,
  iOSHighPerformance: true,   // iOS 上只有高性能模式才有 WebGL2，three.js r170 必须要
}, null, 2) + '\n');

// 已经填过 AppID 的 project.config.json 不覆盖
const cfg = path.join(out, 'project.config.json');
if (!fs.existsSync(cfg)) {
  fs.writeFileSync(cfg, JSON.stringify({
    description: '冬柴 · 微信小游戏最小验证',
    compileType: 'game',
    appid: 'touristappid',
    projectname: 'dongchai-mini',
    setting: { es6: false, enhance: false, postcss: false, minified: false, urlCheck: false },
  }, null, 2) + '\n');
}

const size = (f) => fs.statSync(path.join(out, f)).size;
const js = size('game.js'), w = size(WASM_NAME), mp = size(PACKED_NAME), total = js + w + mp + size('game.json');
const mb = (n) => (n / 1048576).toFixed(2) + 'MB';
console.log(`game.js ${mb(js)} · ${WASM_NAME} ${mb(w)}（原始 ${mb(wasm.length)}）· ${PACKED_NAME} ${mb(mp)}（原始 ${mb(maps.length)}）· 主包合计 ${mb(total)} / 上限 4MB`);
if (total > 4 * 1048576) { console.error('主包超过 4MB'); process.exit(1); }
