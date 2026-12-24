// Usage: npm ci && node vectors.mjs | awk '{print > (/^P/ ? "../noble-weierstrass.vec" : "../noble.vec")}' (Node 22)
// Runs of the three protocols, and changed messages, on inputs drawn from SHAKE256.
import { createHash } from 'node:crypto';
import { createOPRF } from '@noble/curves/abstract/oprf.js';
import { ristretto255, ristretto255_hasher, ristretto255_oprf } from '@noble/curves/ed25519.js';
import { decaf448, decaf448_hasher, decaf448_oprf } from '@noble/curves/ed448.js';
import { p256, p256_hasher, p256_oprf, p384, p384_hasher, p384_oprf, p521, p521_hasher, p521_oprf } from '@noble/curves/nist.js';

const stream = (seed) => { let i = 0; return (n) => new Uint8Array(createHash('shake256', { outputLength: n }).update(seed + ' ' + i++).digest()); };
const x = (b) => 'x' + Buffer.from(b).toString('hex'), ascii = (s) => new TextEncoder().encode(s);
const attempt = (f) => { try { return f(); } catch { return 'fail'; } };
// The suite with the hashes that reach the rare cases, as in lean/Run/Rfc9497.lean.
const rare = createOPRF({ name: 'ristretto255-SHA512', Point: ristretto255.Point,
  hash: (m) => new Uint8Array(createHash('sha512').update(m).digest()),
  hashToGroup: (m, o) => m[0] === 0xff ? ristretto255.Point.ZERO : ristretto255_hasher.hashToCurve(m, o),
  hashToScalar: (m, o) => o.DST[0] === 0x44 && m.at(-1) < m[0] + m[1] ? 0n : ristretto255_hasher.hashToScalar(m, o) });
const suites = { ristretto255: [ristretto255_oprf, ristretto255, ristretto255_hasher], decaf448: [decaf448_oprf, decaf448, decaf448_hasher],
  P256: [p256_oprf, p256, p256_hasher], P384: [p384_oprf, p384, p384_hasher], P521: [p521_oprf, p521, p521_hasher],
  rare: [rare, ristretto255, ristretto255_hasher] };
for (const [name, [O, { Point }, hasher]] of Object.entries(suites)) {
  const { Fn } = Point, random = stream(name), out = (s) => console.log(name + '-' + s);
  const other = (P) => Point.fromBytes(P).add(Point.BASE).toBytes(), encode = (P) => P.is0() && name[0] === 'P' ? 'fail' : x(P.toBytes());
  const bump = (p, i) => { const h = p.length / 2, s = [p.slice(0, h), p.slice(h)];
    s[i] = Fn.toBytes(Fn.add(Fn.fromBytes(s[i]), 1n)); return new Uint8Array([...s[0], ...s[1]]); };
  // The random scalar of the proof (c, s) for the key k.
  const nonce = (p, k) => Fn.add(Fn.fromBytes(p.slice(p.length / 2)), Fn.mul(Fn.fromBytes(p.slice(0, p.length / 2)), k));
  const context = (mode) => new Uint8Array([...ascii('OPRFV1-'), mode, ...ascii('-' + O.name)]);
  const scalar = (mode, m) => hasher.hashToScalar(m, { DST: new Uint8Array([...ascii('HashToScalar-'), ...context(mode)]) });
  const tweak = (info) => scalar(2, new Uint8Array([...ascii('Info'), info.length >> 8, info.length & 255, ...info]));
  const join = (L, f) => L.map((i) => x(i[f])).join(' ');
  const lists = (L) => ['input', 'blind', 'evaluated', 'blinded'].map((f) => join(L, f)).join(' ');
  const all = (f) => attempt(() => f().map(x).join(' '));
  const [A, B, k] = [Point.BASE.multiply(5n), hasher.hashToCurve(random(9), { DST: ascii('tag') }), Fn.fromBytes(O.oprf.blind(ascii('m'), random).blind)];
  for (const [P, Q] of [[A, B], [B, B], [B, B.negate()], [Point.ZERO, B]])
    out(`group ${P.is0() ? 0 : x(P.toBytes())} ${x(Q.toBytes())} ${k} => ${[P.add(Q), P.negate(), P.multiplyUnsafe(k), Point.BASE.multiply(k)].map(encode).join(' ')} ${+P.equals(Q)} 1`);
  for (let i = 0; i < 8; i++) {
    const buf = i ? random(Point.BASE.toBytes().length) : new Uint8Array(Point.BASE.toBytes().length);
    if (name[0] === 'P' && i > 1) buf.set(name === 'P521' ? [2 + i % 2, i % 3] : [2 + i % 2]); else if (i > 1) { buf[0] &= 0xfe; if (name !== 'decaf448') buf[31] &= 0x7f; }
    out(`element ${x(buf)} => ${attempt(() => x(Point.fromBytes(O.oprf.blindEvaluate(Fn.toBytes(1n), buf)).toBytes()))}`);
  }
  if (name === 'rare') {
    for (const [a, b] of [[0, 0], [1, 0], [0, 2], [254, 0], [200, 55], [255, 1], [255, 255]]) {
      const seed = random(32); seed.set([a, b]);
      out(`DeriveKeyPair 1 ${x(seed)} x6b => ${all(() => Object.values(O.voprf.deriveKeyPair(seed, ascii('k'))))}`);
    }
    const { secretKey, publicKey } = O.voprf.deriveKeyPair(new Uint8Array(32), ascii('k')), input = new Uint8Array([0xff, 1]);
    out(`Blind 0 ${x(input)} 2 => ${all(() => Object.values(O.oprf.blind(input, random)))}`);
    out(`Evaluate 0 ${x(secretKey)} ${x(input)} => ${attempt(() => x(O.oprf.evaluate(secretKey, input)))}`);
    out(`POPRF-Blind ${x(input)} x ${x(publicKey)} 2 => ${all(() => Object.values(O.poprf(ascii('')).blind(input, publicKey, random)))}`);
    out(`POPRF-Evaluate ${x(secretKey)} ${x(input)} x => ${attempt(() => x(O.poprf(ascii('')).evaluate(secretKey, input)))}`);
    continue;
  }
  for (const [m, length] of name[0] === 'P' ? [[name === 'P256' ? 3 : 1, 5]] : name[0] === 'r' ? [[1, 0], [1, 256], [2, 7]] : [[1, 2], [2, 1]]) {
    const info = random(length), modes = [O.oprf, O.voprf, O.poprf(info)];
    modes.forEach((M, mode) => {
      const seed = random(32), { secretKey: sk, publicKey: pk } = M.deriveKeyPair(seed, info), k = Fn.fromBytes(sk);
      out(`DeriveKeyPair ${mode} ${x(seed)} ${x(info)} => ${x(sk)} ${x(pk)}`);
      const L = Array.from({ length: m }, (_, i) => { const input = random(length + 3 * i);
        return { input, ...(mode === 2 ? M.blind(input, pk, random) : M.blind(input, random)) }; });
      const [a] = L, T = a.tweakedKey;
      out(mode === 2 ? `POPRF-Blind ${x(a.input)} ${x(info)} ${x(pk)} ${x(a.blind)} => ${x(a.blind)} ${x(a.blinded)} ${x(T)}`
        : `Blind ${mode} ${x(a.input)} ${x(a.blind)} => ${x(a.blind)} ${x(a.blinded)}`);
      if (mode === 0) {
        const B = M.blindEvaluate(sk, a.blinded), y = M.finalize(a.input, a.blind, B);
        out(`OPRF-BlindEvaluate ${x(sk)} ${x(a.blinded)} => ${x(B)}`);
        out(`OPRF-Finalize ${x(a.input)} ${x(a.blind)} ${x(B)} => ${x(y)}\n${name}-Evaluate 0 ${x(sk)} ${x(a.input)} => ${x(y)}`);
        return;
      }
      const blinded = L.map((i) => i.blinded);
      const { evaluated, proof } = mode === 1 ? M.blindEvaluateBatch(sk, pk, blinded, random) : M.blindEvaluateBatch(sk, blinded, random);
      L.forEach((i, j) => { i.evaluated = evaluated[j]; });
      const t = mode === 1 ? k : Fn.add(k, tweak(info)), r = nonce(proof, t), key = mode === 1 ? pk : T;
      const [C, D] = mode === 1 ? ['blinded', 'evaluated'] : ['evaluated', 'blinded'];
      out(`GenerateProof ${mode} ${t} ${x(Point.BASE.toBytes())} ${x(key)} ${r} ${join(L, C)} ${join(L, D)} => ${x(proof)}`);
      out(mode === 1 ? `VOPRF-Batch-BlindEvaluate ${x(sk)} ${x(pk)} ${r} ${join(L, 'blinded')} => ${join(L, 'evaluated')} ${x(proof)}`
        : `POPRF-Batch-BlindEvaluate ${x(sk)} ${x(info)} ${r} ${join(L, 'blinded')} => ${join(L, 'evaluated')} ${x(proof)}`);
      if (m === 1) out(mode === 1 ? `VOPRF-BlindEvaluate ${x(sk)} ${x(pk)} ${x(a.blinded)} ${r} => ${x(a.evaluated)} ${x(proof)}`
        : `POPRF-BlindEvaluate ${x(sk)} ${x(a.blinded)} ${x(info)} ${r} => ${x(a.evaluated)} ${x(proof)}`);
      const last = (f) => L.map((i, j) => j === m - 1 ? { ...i, [f]: other(i[f]) } : i);
      for (const [N, p, K] of [[L, proof, key], [L, bump(proof, 0), key], [L, bump(proof, 1), key], [L, proof, other(key)],
          [last('evaluated'), proof, key], [last('blinded'), proof, key], [[...L].reverse(), proof, key]].slice(0, name[0] === 'P' ? 2 : m > 1 ? 7 : 6)) {
        const y = all(() => mode === 1 ? M.finalizeBatch(N, K, p) : M.finalizeBatch(N, p, K)), [n] = N;
        out(`VerifyProof ${mode} ${x(Point.BASE.toBytes())} ${x(K)} ${x(p)} ${join(N, C)} ${join(N, D)} => ${+(y !== 'fail')}`);
        out(mode === 1 ? `VOPRF-Batch-Finalize ${x(K)} ${x(p)} ${lists(N)} => ${y}` : `POPRF-Batch-Finalize ${x(p)} ${x(info)} ${x(K)} ${lists(N)} => ${y}`);
        if (m === 1) out(mode === 1 ? `VOPRF-Finalize ${lists(N)} ${x(K)} ${x(p)} => ${y}` : `POPRF-Finalize ${lists(N)} ${x(p)} ${x(info)} ${x(K)} => ${y}`);
      }
      if (mode === 1) {
        // A proof with r = 0, in which t2 and t3 are the identity.
        const p = (b) => [b.length >> 8, b.length & 255, ...b], zero = name[0] === 'P' ? [0] : Point.ZERO.toBytes();
        const hash = { ristretto255: ['sha512'], decaf448: ['shake256', { outputLength: 64 }], P256: ['sha256'], P384: ['sha384'], P521: ['sha512'] }[name];
        const seed = createHash(...hash).update(new Uint8Array([...p(pk), ...p([...ascii('Seed-'), ...context(1)])])).digest();
        const d = scalar(1, new Uint8Array([...p(seed), 0, 0, ...p(a.blinded), ...p(a.evaluated), ...ascii('Composite')]));
        const [M0, Z0] = [a.blinded, a.evaluated].map((P) => Point.fromBytes(P).multiply(d).toBytes());
        out(`composites 1 ${k} ${x(pk)} ${x(a.blinded)} ${x(a.evaluated)} => ${x(M0)} ${x(Z0)} ${x(M0)} ${x(Z0)}`);
        const c = scalar(1, new Uint8Array([...[pk, M0, Z0, zero, zero].flatMap(p), ...ascii('Challenge')]));
        const weak = new Uint8Array([...Fn.toBytes(c), ...Fn.toBytes(Fn.neg(Fn.mul(c, k)))]);
        out(`VOPRF-Finalize ${lists([a])} ${x(pk)} ${x(weak)} => ${all(() => M.finalizeBatch([a], pk, weak))}`);
        return;
      }
      out(`POPRF-Evaluate ${x(sk)} ${x(a.input)} ${x(info)} => ${x(M.evaluate(sk, a.input))}`);
      // The private key to which this info maps.
      const bad = Fn.toBytes(Fn.neg(tweak(info))), badKey = Point.BASE.multiply(Fn.fromBytes(bad)).toBytes();
      out(`POPRF-Blind ${x(a.input)} ${x(info)} ${x(badKey)} 2 => ${all(() => Object.values(M.blind(a.input, badKey, random)))}`);
      out(`POPRF-BlindEvaluate ${x(bad)} ${x(a.blinded)} ${x(info)} 2 => ${all(() => Object.values(M.blindEvaluate(bad, a.blinded, random)))}`);
      out(`POPRF-Batch-BlindEvaluate ${x(bad)} ${x(info)} 2 ${x(a.blinded)} => ${all(() => Object.values(M.blindEvaluate(bad, a.blinded, random)))}`);
      out(`POPRF-Evaluate ${x(bad)} ${x(a.input)} ${x(info)} => ${attempt(() => x(M.evaluate(bad, a.input)))}`);
    });
  }
}
