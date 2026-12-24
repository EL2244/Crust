// Usage: npm ci && node noble.mjs > noble.vec (Node 22)
// Vectors from the package @noble/hashes, which also has KT256 and HopMAC.
import { kt128, kt256, turboshake128, turboshake256, HopMAC128, HopMAC256 } from "@noble/hashes/sha3-addons.js";
const x = s => "x" + Buffer.from(s).toString("hex");
const ptn = n => Uint8Array.from({ length: n }, (_, i) => i % 251);
const bytes = (n, seed) => turboshake128(Uint8Array.of(seed), { dkLen: n + 1 }).slice(1);
// Messages are ptn(n). With the encoded length of C, S ends at, before and after the end of a chunk.
for (const [name, kt] of [["KT128", kt128], ["KT256", kt256]])
  for (const c of [0, 1, 255, 256])
    for (const end of [8192, 16384, 24576])
      for (const d of [-1, 0, 1]) {
        const n = end + d - c - (c == 0 ? 1 : c < 256 ? 2 : 3), C = bytes(c, c & 255), L = 130 + c % 50;
        for (const v of ["", "A."])
          console.log(`second.${v}${name} ${n} ${x(C)} ${L} => ${x(kt(ptn(n), { personalization: C, dkLen: L }))}`);
      }
for (const [name, mac] of [["HopMAC128", HopMAC128], ["HopMAC256", HopMAC256]])
  for (const [k, n, c, L] of [[16, 0, 0, 16], [32, 17, 5, 32], [69, 300, 41, 64], [70, 8192, 0, 200], [134, 9000, 256, 1]])
    console.log(`second.${name} ${x(bytes(k, 1))} ${n} ${x(bytes(c, 2))} ${L} => ${x(mac(bytes(k, 1), ptn(n), bytes(c, 2), L))}`);
for (const [name, mac] of [["HopMAC128", HopMAC128], ["HopMAC256", HopMAC256]])
  console.log(`second.${name} 65280 3 x 32 => ${x(mac(ptn(65280), ptn(3), ptn(0), 32))}`);
for (const [n, L] of [[0, 1], [100, 40], [200, 170]]) {
  const M = bytes(n, 3), o = { dkLen: L };
  console.log(`second.defaults ${x(M)} ${L} =>`, ...[turboshake128(M, o), turboshake256(M, o), kt128(M, o), kt256(M, o),
    kt128(M, { dkLen: 32 }), kt256(M, { dkLen: 64 })].map(x));
}
