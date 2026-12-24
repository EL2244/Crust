// Usage: npm ci && node vectors.mjs > ../noble.vec (Node 22)
// Issuance of tokens of type 0x0001, and changed messages, on inputs drawn from SHAKE256. The VOPRF is the library's,
// and the messages are put together here.
import { createHash } from 'node:crypto';
import { p384, p384_oprf } from '@noble/curves/nist.js';

let i = 0;
const random = (n) => createHash('shake256', { outputLength: n }).update('tokens ' + i++).digest();
const x = (...b) => 'x' + Buffer.concat(b).toString('hex'), sha256 = (b) => createHash('sha256').update(b).digest();
const { Point } = p384, { Fn } = Point, V = p384_oprf.voprf, out = (s) => console.log('VOPRF-' + s), bytes = (...b) => Buffer.from(b);
const pair = () => V.deriveKeyPair(random(32), bytes()), list = (...K) => K.map((k) => x(k.secretKey) + ' ' + x(k.publicKey)).join(' ');
const id = (k) => sha256(k.publicKey), [a, b] = [pair(), pair()];
let twin; do twin = pair(); while (id(twin)[31] !== id(b)[31]);
const challenge = random(20), nonce = random(32), input = Buffer.concat([bytes(0, 1), nonce, sha256(challenge), id(b)]);
const { blind, blinded } = V.blind(input, random), request = [bytes(0, 1, id(b)[31]), blinded];
out(`request ${x(b.publicKey)} ${x(challenge)} ${x(nonce)} ${x(blind)} => ${x(...request)} ${x(input)} ${x(blind)} ${x(blinded)}`);
out(`request ${x(b.publicKey)} ${x(challenge)} fail ${x(blind)} => fail\nVOPRF-request 0 x ${x(nonce)} 1 => fail`);
const respond = (k) => { const { evaluated, proof } = V.blindEvaluate(k.secretKey, k.publicKey, blinded, random);
  return [Fn.add(Fn.fromBytes(proof.slice(48)), Fn.mul(Fn.fromBytes(proof.slice(0, 48)), Fn.fromBytes(k.secretKey))), evaluated, proof]; };
const [r, evaluated, proof] = respond(b), [r2, ...other] = respond(twin), outside = Buffer.concat([bytes(2), Buffer.alloc(48, 255)]);
out(`respond ${x(...request)} ${r} ${list(a, b, twin)} => ${x(evaluated, proof)}`);
out(`respond ${x(...request)} ${r2} ${list(twin, b)} => ${x(...other)}\nVOPRF-respond ${x(...request)} 1 ${list(a)} => fail`);
for (const X of [[bytes(0, 2, id(b)[31]), blinded], [bytes(1, 1, id(b)[31]), blinded], [...request, bytes(0)],
    [request[0], blinded.slice(1)], [request[0], outside], [request[0], Buffer.alloc(49)]])
  out(`respond ${x(...X)} 1 ${list(b)} => fail`);
const authenticator = V.finalize(input, blind, evaluated, blinded, b.publicKey, proof);
for (const X of [[evaluated, proof], other, [evaluated, proof, bytes(0)], [evaluated, proof.slice(1)], [outside, proof],
    [evaluated, outside.slice(1), proof.slice(48)], [evaluated, proof.slice(0, 48), outside.slice(1)], [blinded, proof]])
  out(`finalize ${x(b.publicKey)} ${x(input)} ${x(blind)} ${x(blinded)} ${x(...X)} => ${x(...X) === x(evaluated, proof) ? x(input, authenticator) : 'fail'}`);
for (const j of [-1, 2, 34, 66, 98, 145]) {
  const token = Buffer.concat([input, authenticator]); if (j >= 0) token[j] ^= 1;
  out(`verify ${x(b.secretKey)} ${x(token)} => ${+(x(V.evaluate(b.secretKey, token.subarray(0, 98))) === x(token.subarray(98)))}`);
}
out(`verify ${x(a.secretKey)} ${x(input, authenticator)} => 0\nVOPRF-verify 0 ${x(input, authenticator)} => fail`);
