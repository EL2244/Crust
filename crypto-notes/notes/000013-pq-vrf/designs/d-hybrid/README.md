# Hedging with ECVRF, and migrating

The VRFs in this note are new, and a cautious deployer may want a second line of defence. Run ECVRF beside the post-quantum VRF, and hash the two results together. **For 147 B more, the output is pseudorandom if either VRF is.** Uniqueness still rests on the post-quantum VRF's own, and needs no hard problem on the curve. The curve adds 1 to 2 ms each to proving and verifying (*estimated* from OpenSSL's 0.4 ms for a multiplication on P-521).

| Post-quantum VRF | Proof alone, B | Hybrid proof, B | Hybrid public key, B |
|-|-:|-:|-:|
| [AES-sum](../d-symmetric/README.md#4-the-aes-sum-vrf) | 4,962 | 5,109 | 114 |
| [Ascon](../d-symmetric/README.md#3-the-ascon-vrf) | 3,464 | 3,611 | 122 |
| [Lattice](../d-lattice/README.md), on average | 886 | 1,033 | 323,394 |

We use the curve P-521. [NSA's December 2026 advisory](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF) (PP-26-4956) lists curves other than P-384 and P-521, in ECDH and ECDSA, among the algorithms that NSA's suites do not approve. It does not discuss VRFs, and its own interim suite specifies P-384. Applying it here, with the larger of the two curves, is our choice. The hybrid aims at category 1, and does not meet NSA's suites.

## The construction

Let G generate P-521, whose order is a prime ℓ. The owner makes a post-quantum key, and an independent nonzero scalar s. The public key is the post-quantum one together with Y = sG, and id is a 64-byte hash of both. Each hash below has its own domain. On input x, put m = (id, x).

1. Run the post-quantum VRF on m, to get its 32-byte output y and its proof.
2. Hash m to a point P other than the identity, and set Γ = sP.
3. Draw a fresh uniform scalar r. Hash (m, Y, P, Γ, rG, rP) to a 128-bit challenge c, and set z = r + cs modulo ℓ.
4. Send Γ, c, z and the post-quantum proof. **The output is H(m, y, Γ).**

The verifier checks that Y and Γ are points of the curve other than the identity, and that z < ℓ. It recomputes c, with zG − cY and zP − cΓ in place of rG and rP. It also checks the post-quantum proof, which gives it y. Both proofs must pass.

Steps 2 and 3 are the equations of ECVRF (RFC 9381). That RFC has no suite for P-521, and the hashes, encodings and random r are ours. Γ, c and z take 522, 128 and 521 bits, which pack into 147 B.

Neither secret key may be derived from the other, or one break would reveal both. Hashing each separately from a 32-byte master seed is fine. Use neither key elsewhere. A repeated or biased r reveals s, so without reliable randomness, hash r from s and m.

## Why it works

Treat the hashes as random oracles, to which the attacker makes q classical queries. We leave out collisions in id, which add q²/2^512.

**Pseudorandomness needs only one of the two.** The attacker sees proofs for inputs of its choice, and must tell the output for another input from random. To do so it must query H at both the right y and the right Γ.

Suppose that the post-quantum VRF is pseudorandom. A reduction picks s itself, and replaces the target's y by a random string. The attacker then finds y with probability at most q/2^256, on top of its advantage against that VRF. This holds even if it is given s.

Suppose instead that the decisional Diffie–Hellman problem is hard on P-521. A reduction makes the post-quantum key itself. It simulates the curve's proofs by choosing c and z, and programming the challenge hash. It rerandomises its one instance into a pair (P, Γ) for every input, so the attacker cannot tell the true Γ from independent random points. A random target is found with probability about q/ℓ. This holds even if the attacker is given the post-quantum secret key. ∎

**Uniqueness holds under a malicious key.** Two outputs for one input need two values of y or two of Γ. The first would break the post-quantum VRF's uniqueness. For the second, any accepted Y is sG for exactly one s. Suppose that Γ = s′P with s′ ≠ s, and write the last two points of a challenge query as rG and r′P. Acceptance needs

> z = r + cs = r′ + cs′,

which holds for at most one c. So a false Γ passes with probability at most (q + 1)/2^128, even for an attacker who can take discrete logarithms. This adds to the post-quantum VRF's own error. ∎

**So does unbiasability.** Under the assumptions of each of the three VRFs, any public key that an owner can produce fixes at most one acceptable y for each input. For AES-sum, those include that nobody can name a public key with two secrets. We have just seen that Y fixes Γ. Neither depends on the final hash H, and m gives each pair of key and input its own point of H. So, up to the errors in uniqueness, the acceptable outputs are independent and uniform, even for keys that share a half. An owner can only try many keys, or withhold a proof. If keys are fixed before an input with γ bits of min-entropy, trying keys helps with probability at most q/2^γ. ∎

## What Lean covers

[Vrf/Combiner](../../lean/Vrf/Combiner/Statement.lean) models the combiner for any two VRFs that evaluate and verify deterministically and have a value at every input, and steps 2 and 3 over any group of prime order, on typed values. H and the challenge hash are random oracles. The hash to the group and id are arbitrary functions, and collisions in id stay as terms. W is the attacker's *work*, which is q for q classical queries and 4qd for q quantum ones in d rounds.

- **Uniqueness is proved** under any key, against classical and quantum queries. A second output costs one for the post-quantum VRF, or has probability at most W/2^128, where W includes the verifier's two queries ([`unique`](../../lean/Vrf/Combiner/Main.lean)).
- **Unbiasability is proved** for inputs that come after the keys, up to those errors, and with √(W/2^γ) in place of q/2^γ (`unbiased`).
- **Pseudorandomness is proved from either VRF,** whatever the other one is, for classical queries and uncorrupted owners (`pseudorandom`). The advantage is at most the chance of naming a value of that VRF before it is shown. That chance is at most δ + q/2^256, if the VRF is within δ of an ideal game with uniform 32-byte outputs and simulated proofs. From pseudorandomness alone, Lean's reduction loses a factor of q, which the proof above avoids.
- **Not in Lean:** the step from Diffie–Hellman to the secrecy of Γ, pseudorandomness against quantum queries, counts of the reductions' own queries, the instances at our three VRFs and at P-521, the encodings, keys from a master seed, a hashed r, the migration, and combiner.py.

## Limits

- **Only pseudorandomness is hedged.** If the post-quantum VRF's uniqueness fails, the owner can choose among values of y, and so bias the output. ECVRF alone does not have that risk.
- **The hedge assumes that Diffie–Hellman is hard.** Without that assumption, past and future outputs rest on the post-quantum VRF alone.
- **The target is still category 1.** The 128-bit challenge caps uniqueness there, whatever the curve.
- **The proofs above count classical queries.** All but the Diffie–Hellman case carry over to quantum ones, by the search and hiding bounds in [the lattice VRF's proofs](../d-lattice/proofs.md#10-the-search-and-hiding-bounds) (*proved* in Lean for uniqueness and unbiasability, *sketched* for pseudorandomness). The two cipher VRFs are unique against quantum queries, but their [quantum bounds on pseudorandomness](../d-symmetric/proofs.md#8-quantum-queries) are weak, or need a prover that differs from our programs.
- **It covers only these plain VRFs.** In the ring VRF, the curve's proof would reveal whose key was used. In key transparency, the rotation proof would not cover the combined labels.

## Migrating from an existing VRF

Moving to one of these VRFs, hybrid or not, changes every output. An owner who already knows some future inputs could try new keys until it likes the results. Provably deriving the new key from the old scalar would remove that choice, but then the new key would be only as secure as the old one. So we let the owner choose, and make the choice worthless: *commit, then salt*.

1. Each owner registers a hash of one new public key, over an authenticated channel. Fix any stake with it, and refuse duplicate keys and second registrations.
2. Close the list, and then take a salt from a beacon round that was named beforehand. **The salt must be unpredictable without relying on the old VRF.** So the beacon should be post-quantum, and the old VRF must not choose who contributes to it.
3. For inputs that first arise after a date fixed beforehand, the result is a hash of the salt and the new VRF's output. Latecomers have no result on these until a later salt.
4. Older inputs keep the old function, or are retired. Accepting both functions on one input would give an owner two lottery tickets, or two nullifiers for one coin.

Each key fixes its outputs before the salt is known. So all keys give the same distribution of results, unless the attacker guesses the salt. Any choice left after that still counts: n options multiply the chance of an outcome by at most n (*sketched*). Withholding from the beacon is such a choice, and so is moving stake to a luckier key. Moved stake should therefore wait for a later salt too.

Migration does not protect old outputs, which stay only as secret as the old VRF. If they are private labels, replace them without revealing which new label matches which old one.

## The code

[combiner.py](combiner.py) runs the hybrid at full size on the Python references of all three VRFs, with hashed seed trees in the two cipher designs. For each it accepts three honest proofs, and refuses eleven false, altered or spliced ones ([combiner.out](combiner.out)). It also checks its curve arithmetic against OpenSSL. It is slow and not constant-time, and does not implement the migration.
