// Usage: npm ci && node vectors.mjs > ../noble.vec (Node 22)
import { keccakP } from "@noble/hashes/sha3.js";
import { turboshake128, turboshake256, kt128, kt256, HopMAC128, HopMAC256 } from "@noble/hashes/sha3-addons.js";

const hex = (b) => "x" + Buffer.from(b).toString("hex");
const ptn = (n) => Uint8Array.from({ length: n }, (_, i) => i % 251);
const bytes = (seed, n) => turboshake128(Buffer.from(seed), { dkLen: n + 1 }).slice(1);
const both = (line) => console.log(line + "\nA." + line);

for (let k = 1; k <= 12; k++) {
  const s = bytes("state" + k, 200), t = s.slice();
  keccakP(new Uint32Array(t.buffer), k);
  console.log(`A.Rounds ${k} ${hex(s)} => ${hex(t)}`);
  if (k == 12) both(`KP ${hex(s)} => ${hex(t)}`);
}
for (const [n, rate, turbo, kt, mac] of [[128, 168, turboshake128, kt128, HopMAC128], [256, 136, turboshake256, kt256, HopMAC256]]) {
  // Messages and outputs that end at or next to the end of a block.
  for (const m of [rate - 2, rate - 1, rate, 2 * rate - 1, 2 * rate])
    for (const L of [1, rate - 1, rate, rate + 1, 2 * rate, 2 * rate + 1])
      both(`TurboSHAKE${n} ${m} x7f ${L} => ${hex(turbo(ptn(m), { D: 0x7f, dkLen: L }))}`);
  for (const D of [0x00, 0x80, 0xff]) {
    try { turbo(ptn(1), { D }); } catch { both(`TurboSHAKE${n} 1 ${hex([D])} 32 => fail`); }
  }
  console.log(`TurboSHAKE${n}-default 5 40 => ${hex(turbo(ptn(5), { dkLen: 40 }))}`);
  console.log(`KT${n}-default 5 40 => ${hex(kt(ptn(5), { dkLen: 40 }))}`);
  console.log(`k12-${2 * n} 5 0 => ${hex(kt(ptn(5), { dkLen: n / 4 }))}`);
  // Strings S that end at or next to the end of a chunk, and lengths of C at which the encoding grows.
  for (const [m, c] of [[8190, 0], [8191, 0], [8192, 0], [16382, 0], [16383, 0], [16384, 0], [24575, 0],
                        [0, 255], [0, 256], [7935, 255], [7936, 255], [0, 8189], [0, 8190]])
    both(`KT${n} ${m} ${c} 40 => ${hex(kt(ptn(m), { personalization: ptn(c), dkLen: 40 }))}`);
  for (const [k, m, c, L] of [[16, 0, 0, 16], [32, 100, 7, 32], [69, 3, 0, 136], [70, 3, 1, 137], [133, 200, 300, 64],
                              [134, 9000, 5, 200], [8200, 1, 1, 32]]) {
    const key = bytes("key", k), C = bytes("C", c);
    console.log(`HopMAC${n} ${hex(key)} ${m} ${hex(C)} ${L} => ${hex(mac(key, ptn(m), C, L))}`);
    if (c == 0) console.log(`HopMAC${n}-default ${hex(key)} ${m} ${L} => ${hex(mac(key, ptn(m), C, L))}`);
  }
}
