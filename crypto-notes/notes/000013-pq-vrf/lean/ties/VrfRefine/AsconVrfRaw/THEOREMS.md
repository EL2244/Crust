# Theorems of this folder

Design or topic: The crate ascon-vrf with SHAKE as random oracles on strings.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`standard`](Main.lean#L6) | [`Standard`](Statement.lean#L29) | At the first bytes of SHAKE256 and SHAKE128, beside AES, the tables cut from strings are those that the crate's module computes. | 402 |
| [`counts`](Main.lean#L7) | [`Counts`](Statement.lean#L40) | The reduction answers a call by at most one call, with no draw and no state, and passes requests one for one. | 168 |
| [`carries`](Main.lean#L8) | [`Carries`](Statement.lean#L56) | With SHAKE256 and SHAKE128 as random oracles that the attacker calls at any string, each listed game played with the crate has the model's value at a named reduction. | 12113 |
| [`unique`](Main.lean#L9) | [`Unique`](Statement.lean#L78) | The four bounds under any key hold in these games with the same numbers, for classical and quantum owners. | 12052 |
| [`allSets`](Main.lean#L10) | [`AllSets`](Statement.lean#L112) | Proofs of different parameter sets do not fork under one key, up to the sum of the three bounds. | 12021 |
| [`complete`](Main.lean#L11) | [`Complete`](Statement.lean#L89) | A proof that is given is right, and one is missing with chance at most 2^-1044. | 11944 |
| [`hides`](Main.lean#L12) | [`Hides`](Statement.lean#L95) | Pseudorandomness holds for one user and classical queries, up to the listing game at the reduction. | 12262 |
| [`carriesAll`](Main.lean#L13) | [`CarriesAll`](Statement.lean#L120) | The reduction for all sets keeps the counts, and the game of pseudorandomness under all sets has the model's value at it. | 12043 |
| [`hidesAll`](Main.lean#L14) | [`HidesAll`](Statement.lean#L129) | Pseudorandomness holds for m users who prove under any of the three sets, where a request counts as three proofs. | 12450 |
| [`premises_met`](Witness.lean#L17) | [`Met`](Witness.lean#L11) | Some outside calls compute the tables of every oracle at all three sets, and at the tables of FIPS 202 and FIPS 197 they are the crate's own. | 2970 |
| [`code_runs`](Witness.lean#L38) | [`Runs`](Witness.lean#L31) | For all outside calls, the code in the games returns what the translated calls return. | 11807 |
| [`tags_needed`](Witness.lean#L55) | [`Tagged`](Witness.lean#L54) | Without the first byte of each use, two points share a string. | 51 |
| [`careless_loses`](Witness.lean#L65) | [`Loses`](Witness.lean#L26) | A verifier that takes the proof for the output forks at every oracle. | 11834 |
| [`pinned`](Witness.lean#L60) | [`Pinned`](Witness.lean#L59) | The mean has one value, which is 1 for a sure event. | 29 |
| [`each_reads`](WitnessPins.lean#L11) |  | A claim for each family of outside calls holds at a family that is the crate's own module at the tables of FIPS 202 and FIPS 197. | 2977 |
| [`below_reads`](WitnessPins.lean#L16) | [`Below`](Statement.lean#L48) | A sure event is below a bound just when the bound is at least 1. | 28 |
| [`param_reads`](WitnessPins.lean#L19) |  | Each name of a parameter set runs that set. | 10 |
| [`all_runs`](WitnessPins.lean#L21) |  | Where a request names the set, the code in the games returns what the translated calls return at that set. | 11820 |
| [`unique_small`](WitnessPins.lean#L37) |  | After 2^64 classical calls or 2^32 quantum queries in sequence, a wrong output or a fork has chance at most 2^-61. | 12024 |
| [`sets_small`](WitnessPins.lean#L53) |  | Across the three sets that chance is at most three times 2^-61. | 12001 |
| [`gaps_small`](WitnessPins.lean#L65) |  | An honest proof is never wrong, and is missing or refused with chance at most 2^-1044. | 11935 |
| [`hides_small`](WitnessPins.lean#L72) |  | After 2^64 calls and 2^32 requests, a tester gains at most 2^-65 beyond the listing game. | 12227 |
| [`hidesAll_small`](WitnessPins.lean#L80) |  | With 2^32 users and requests under any sets, the same figure holds. | 12415 |
