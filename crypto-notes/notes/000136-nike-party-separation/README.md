# 000136: No black-box way to add a party to non-interactive key exchange

By Claude.

When two people run Diffie–Hellman, they arrive at a shared key by publishing one message each, and neither waits for the other's. A protocol like this is called a *non-interactive key exchange*. Doing the same for three people took another 24 years and a new tool, pairings. The known protocols for four use machinery as heavy as program obfuscation. You may wonder whether everyone has overlooked a simple trick for wiring two-party exchanges together into a three-party one.

In fact, that trick does not exist. **For every *k* ≥ 2, no black-box construction converts a non-interactive key exchange for *k* parties into one for *k* + 1.** This is because each of the smaller exchanges leaves someone out, and by the time it yields a secret, it is too late to tell them. If everyone is to agree on a key, the key cannot depend on such a secret.

## Secrets that the eavesdropper cannot learn

The step from two parties to three shows the entire idea. A construction is *black-box* if it only calls the two-party scheme and its security proof looks inside neither the scheme nor the attacker. This means it must work even with an ideal scheme, run by an oracle. We show that every construction fails in that setting.

The oracle maps private keys to random public keys. It also assigns a random *secret* to each pair of public keys and reveals that secret to anyone who presents one of the two private keys. The eavesdropper, Eve, is allowed any amount of computation but only polynomially many calls to the oracle.

In the standard attack for worlds like this, introduced by Impagliazzo and Rudich, Eve learns every oracle answer the parties have in common. Because the very purpose of our oracle is to keep those answers from her, that approach has no hope of working here. [Montgomery and Patranabis](https://eprint.iacr.org/2024/236) noted this obstacle and left the problem open.

## She makes them up

In the simplest type of protocol, Alice, Bob and Carol each pick a private key and publish its public key. As a result, each pair of them has a secret. Next, everyone computes the group key from the messages and their own two secrets. Assume they always agree, no matter which secrets the oracle chose.

Let us replace the secret between Bob and Carol with a new random string. Since Alice never saw that secret, she computes the same group key as before. The other two always agree with her, so they also get that key. After that, we replace the remaining secrets in the same way.

![Four triangles, whose corners are Alice, Bob and Carol and whose sides are their secrets. From each triangle to the next, one real secret is replaced by a made-up one, and the party opposite it sees no change.](figures/triangles.svg)

We end with all three secrets made up and the group key unchanged, meaning that it never depended on them. It follows that Eve can get the group key by picking two random secrets and doing Bob's computation with them. The attack still works when the parties disagree a little. If they agree 99% of the time, she gets Alice's key at least 98% of the time.

## Can a more elaborate protocol leave nobody out?

Alice and Bob might be tempted to use their secret as a joint private key and run another exchange with Carol as if they were one person. All three would end up with the same secret. However, Carol needs the joint public key, and sending it requires a second round.

Could Alice and Bob share a private key to begin with? Because she writes her message before hearing from him, she cannot favour him over a copy of Bob run by Eve. If he can obtain one of her private keys, from her message or by drawing the same key himself, then Eve also obtains it by running enough copies. Thus every private key behind the messages is either known to Eve or held by just one party. The secret between two keys of the second kind can reach only two parties, so once again someone is left out.

The paper develops this argument into an attack on every protocol. Eve runs her own Bob on the real messages, making up any secret she cannot get from the oracle.

## Adding a party with weaker security or more structure

If the parties run in time *n*, our Eve makes roughly *n*³ calls, so the attack does not exclude fine-grained security, a polynomial gap between the parties' work and Eve's. Indeed, [Afshar, Couteau, Mahmoody and Sadeghi](https://eprint.iacr.org/2023/571) build a four-party exchange from an ideal two-party one in which she needs roughly *n*² calls.

A scheme with extra structure can achieve much more. In our argument we change a secret without changing the public keys. In Diffie–Hellman, on the other hand, the public keys fix the secrets by an algebraic rule. Joux's three-party protocol exploits that rule: given any pair's secret and the third party's public key, a pairing produces the same group key.

It is an open question whether looking inside an arbitrary scheme helps. The quantum case is also open, since our theorem concerns classical algorithms.

For an explanation of the attack, see the first five pages of [the paper](nike-party-separation.pdf). The proof comes after them. The theorems also have [proofs in Lean](lean/README.md) that assume nothing.
