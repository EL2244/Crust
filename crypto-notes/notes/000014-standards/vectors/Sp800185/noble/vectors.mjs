// Usage: npm ci && node vectors.mjs > ../noble.vec (Node 22)
import * as sha3 from "@noble/hashes/sha3-addons.js";

const hex = (b) => "x" + Buffer.from(b).toString("hex");
const string = (b) => hex(b) + " " + 8 * b.length;
// The inputs are outputs of cSHAKE128 on a name.
const bytes = (seed, n) => sha3.cshake128(Buffer.from(seed), { dkLen: n + 1 }).slice(1);

for (const [k, rate] of [[128, 168], [256, 136]]) {
  // Strings whose padded encodings end at or next to the end of a block, and at which the encoding of a length grows.
  const lengths = [0, 1, 31, 32, rate - 12, rate - 11, rate - 8, rate - 7, rate - 6, rate - 5, rate - 4, rate, 2 * rate];
  lengths.forEach((n, i) => {
    const X = bytes("X", 7 * i), N = bytes("N", n), S = bytes("S", n), dkLen = [1, 31, 32, rate, rate + 1][i % 5];
    const line = (op, args, out) => console.log(`${op}${k} ${8 * dkLen} ${args.join(" ")} => ${hex(out)}`);
    const cshake = (N, S) => line("cSHAKE", [X, N, S].map(string), sha3["cshake" + k](X, { NISTfn: N, personalization: S, dkLen }));
    cshake(N, S.slice(0, 0)); cshake(N.slice(0, 0), S); cshake(N.slice(0, 1), S);
    for (const [xof, suffix] of [["", ""], ["XOF", "xof"]]) {
      for (const [K, C] of [[N, S.slice(0, 2)], [N.slice(0, 2), S]])
        line("KMAC" + xof, [K, X, C].map(string), sha3["kmac" + k + suffix](K, X, { personalization: C, dkLen }));
      const T = [N, X.slice(0, 0), X].slice(0, i % 4);
      line("TupleHash" + xof, [S, ...T].map(string), sha3["tuplehash" + k + suffix](T, { personalization: S, dkLen }));
      for (const blockLen of [1 + i, n + 1, 256])
        line("ParallelHash" + xof, [blockLen, string(N), string(X)],
          sha3["parallelhash" + k + suffix](N, { blockLen, personalization: X, dkLen }));
    }
  });
  // Numbers of blocks at which the encoding of n grows.
  for (const n of [255, 256]) for (const [xof, suffix] of [["", ""], ["XOF", "xof"]])
    console.log(`ParallelHash${xof}${k} 64 1 ${string(bytes("X", n))} x 0 => ` +
      hex(sha3["parallelhash" + k + suffix](bytes("X", n), { blockLen: 1, dkLen: 8 })));
}
