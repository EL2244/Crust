# Note 000008

Key-only forgery is VCVio's experiment. The game with presignatures and the threshold game both contain existential forgery. The random oracles and the ideal cipher are standard. Programs and probabilities are those of [note 000006](../N000006/README.md). The [overview](../../README.md) explains the layer, programs with dice and what it means for a game to contain another.

| The note | Standard counterpart | Relation |
|---|---|---|
| `probWith` | a fixed function | equal |
| `probROM` | VCVio's random oracle for the hashes, with the other functions fixed | equal |
| `idealCipher`, `icm` | Mathlib's uniform law on families of permutations | equal |
| `nmaGame` | VCVio's forgery without signing queries | equal, and every forger of VCVio is one of the note's; hash calls of the note's forgers are kept, a budget that is stated in the layer |
| `preGame` | VCVio's existential forgery | contains it, for a scheme that signs with either sampler, `pre` of the ideal MPC or `preOwner` of an owner, who knows the whole key; a signing query costs one presignature, `d + c` calls of the hashes and one run of `enc` |
| `Protocol.game` | existential forgery against an owner who signs alone | contains it |
| `deployed` | existential forgery against the owner | contains it, with budgets |
| `advMqUniform` | VCVio's hard relation | equal |
| `Protocol.advPrf` | VCVio's two experiments for a PRF | each distinguisher of VCVio is one of the note's, for masks under one name; for the distinguisher in the bounds, with fixed functions or random hashes, the term is a sum of `n q_p` advantages for coins and `n (n - 1) / 2` for masks, each under one key, with at most `n q_p` and `n q₁` queries (`prf_keys`) |
| `Seeds.advPrf` | none | a fresh key for each output and a public salt, with challenges named in advance |
| `crGame` | none | a collision of either digest, for a public key that the adversary names |
| `zkGame`, `askGame`, `advZkIdeal`, `Unpredictable` | none | properties of the simulator of presignatures |
| `pgowGame`, `advPgowUniform`, `mqGame`, the game on trees of seeds, `boxGame` | none | assumptions and games of the note |
| `nmaMsgGame`, `probMsgROM` | none | joined to the games above by theorems of the note |

Here `d` counts the calls before the last hash and `c` the counters; `n`, `q_p` and `q₁` are as for [note 000006](../N000006/README.md#assumptions).

## Bounds restated

Theorem 2 of the note's paper is restated with the functions other than the hashes fixed. Its part (b) holds for VCVio's advantage if the two samplers are the same (`pre_bound`), and in the layer for two samplers (`euf_bound_kinds`).

The bounds over an ideal cipher for the full protocol are restated for a standard forger against the owner that calls the cipher (`mqom_bound`, `mqomOne_bound`, `sdith_bound`). The forger's chance is VCVio's advantage averaged over a uniform family of permutations (`cipherGame_mean`). The single-signer bounds are restated for two forms of MQOM, with correlated trees and with one tree and the compact table (`mqom_signer`, `mqomOne_signer`), but not for SDitH. As in the note, the bounds for MQOM are for its fast parameters, and all are for at most 2^64 signatures.
