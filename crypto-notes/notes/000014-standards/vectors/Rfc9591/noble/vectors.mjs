// Usage: npm ci && node vectors.mjs | awk '{print > (/^(P|secp)/ ? "../noble-weierstrass.vec" : "../noble.vec")}'
// (Node 22). The 15 signatures by F.sign are new in each run.
// Key generation, signing and verification on inputs drawn from SHAKE256.
import { createHash } from 'node:crypto';
import { ed25519, ed25519_FROST, ristretto255, ristretto255_FROST } from '@noble/curves/ed25519.js';
import { ed448, ed448_FROST } from '@noble/curves/ed448.js';
import { p256, p256_FROST } from '@noble/curves/nist.js';
import { secp256k1, secp256k1_FROST } from '@noble/curves/secp256k1.js';

const stream = (seed) => { let i = 0; return (n) => new Uint8Array(createHash('shake256', { outputLength: n }).update(seed + ' ' + i++).digest()); };
const x = (b) => 'x' + Buffer.from(b).toString('hex');
const attempt = (f, refused) => { try { return f(); } catch { return refused; } };
const suites = { 'Ed25519': [ed25519_FROST, ed25519], 'ristretto255': [ristretto255_FROST, ristretto255],
  'Ed448': [ed448_FROST, ed448], 'P-256': [p256_FROST, p256], 'secp256k1': [secp256k1_FROST, secp256k1] };
for (const [name, [F, { Point }]] of Object.entries(suites)) {
  const Fn = F.utils.Fn, number = (id) => Fn.fromBytes(Buffer.from(id, 'hex')), out = (s) => console.log(name + '-' + s);
  const encode = (P) => P.is0() ? 'fail' : x(P.toBytes());
  for (const [min, num, max, named] of [[2, 2, 2], [3, 4, 5], [3, 3, 4, true]]) {
    const seed = name + min + num + max, random = stream(seed), secret = F.utils.randomScalar(random);
    const names = named ? Array.from({ length: max }, (_, i) => F.Identifier.derive('participant ' + i)) : undefined;
    const { coefficients } = F.utils.generateSecretPolynomial({ min, max }, secret, undefined, stream(seed + 'f'));
    const deal = F.trustedDealer({ min, max }, names, secret, stream(seed + 'f'));
    const ids = Object.keys(deal.secretShares).sort((a, b) => number(a) < number(b) ? -1 : 1);
    const share = (id) => x(deal.secretShares[id].signingShare), C = deal.public.commitments.map(x), PK = C[0];
    if (!named) {
      out(`keygen ${max} ${min} ${coefficients.join(' ')} => ${ids.map((i) => number(i) + ' ' + share(i)).join(' ')} ${PK} ${C.join(' ')}`);
      out(`group-info ${max} ${C.join(' ')} => ${PK} ${ids.map((i) => x(deal.public.verifyingShares[i])).join(' ')}`);
    }
    const signers = ids.filter((_, i) => i >= max - num || i === 0).slice(0, num);
    const wrong = (b) => Fn.toBytes(Fn.add(Fn.fromBytes(b), 1n));
    for (const y of [deal.secretShares[ids[1]].signingShare, wrong(deal.secretShares[ids[1]].signingShare)])
      out(`vss-verify ${number(ids[1])} ${x(y)} ${C.join(' ')} => ${attempt(() => (F.validateSecret({ identifier: ids[1], signingShare: y }, deal.public), 1), 0)}`);
    for (const some of [signers, signers.slice(0, min), signers.slice(0, min - 1), [...signers].reverse()])
      out(`combine ${min} ${some.map((i) => number(i) + ' ' + share(i)).join(' ')} => ${attempt(() => x(F.combineSecret(some.map((i) => deal.secretShares[i]), { min, max })), 'fail')}`);
    const round = signers.map((i) => {
      const drawn = [], r = F.commit(deal.secretShares[i], (n) => (drawn.push(random(n)), drawn.at(-1)));
      out(`commit ${share(i)} ${drawn.map(x).join(' ')} => ${[r.nonces.hiding, r.nonces.binding, r.commitments.hiding, r.commitments.binding].map(x).join(' ')}`);
      return r;
    });
    const list = round.map((r) => r.commitments), msg = random(7 * num * min);
    const L = list.map((c) => `${number(c.identifier)} ${x(c.hiding)} ${x(c.binding)}`).join(' '), shares = {};
    signers.forEach((i, k) => {
      const nonces = x(round[k].nonces.hiding) + ' ' + x(round[k].nonces.binding);
      shares[i] = F.signShare(deal.secretShares[i], deal.public, round[k].nonces, list, msg);
      out(`sign ${number(i)} ${share(i)} ${PK} ${nonces} ${x(msg)} ${L} => ${x(shares[i])}`);
    });
    const last = signers.at(-1), c = list.at(-1);
    for (const z of [shares[last], wrong(shares[last])])
      out(`verify-share ${number(last)} ${x(deal.public.verifyingShares[last])} ${x(c.hiding)} ${x(c.binding)} ${x(z)} ${PK} ${x(msg)} ${L} => ${+F.verifyShare(deal.public, list, msg, last, z)}`);
    const sig = F.aggregate(deal.public, list, msg, shares), Ne = c.hiding.length;
    out(`aggregate ${PK} ${x(msg)} ${num} ${L} ${signers.map((i) => x(shares[i])).join(' ')} => ${x(sig.slice(0, Ne))} ${x(sig.slice(Ne))} ${x(sig)}`);
    for (const m of [msg, msg.slice(1)])
      out(`prime-order-verify ${x(m)} ${x(sig)} ${PK} => ${+F.verify(sig, m, deal.public.commitments[0])}`);
    const single = F.sign(msg, secret), [A, B] = [c.hiding, c.binding].map((b) => Point.fromBytes(b)), k = coefficients[1];
    out(`prime-order-verify ${x(msg)} ${x(single)} ${PK} => 1`);
    for (const Q of [B, A, A.negate()])
      out(`group ${encode(A)} ${encode(Q)} ${k} => ${[A.add(Q), A.subtract(Q), A.negate(), A.multiply(k), Point.BASE.multiply(k)].map(encode).join(' ')} ${+A.equals(Q)} 1`);
  }
}
