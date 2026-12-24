# Note 000010

The reductions of note 000010 end in single-party games. If no coin of the scheme stops the run, the games for forgery under chosen messages and from the key only are those of VCVio, and every adversary of the note against IND-CCA or one-time IND-CPA is a VCVio adversary with the same advantage. The note's systems of resources are handlers of VCVio in which a stop is a failure. The threshold games, which run on these systems, have no counterpart. The [overview](../../README.md) explains the layer, programs with dice and what it means for a game to contain another.

A coin of the note may stop the run. When a coin of a scheme or a challenger can do so, the standard side continues with a fixed key, answer or state, and the inequalities below concern that scheme.

## Single-party games

| Game of the note | Standard game | Relation |
|---|---|---|
| `Frm.cma` | EUF-CMA | A forger of the note wins the standard game at least as often (`cma_toVCVio`). For every adversary of VCVio the two are equal if no coin of the scheme stops the run under any key (`cma_ofVCVio`; instance `sigma_total`). The note's reduction from the threshold scheme to the single-party one is restated, for presignatures without a public part, with the standard game on its right (`engine_euf`). |
| `Frm.Sig.ko` | EUF-NMA | The same inequality (`ko_toVCVio`), and equality if no coin stops the run (`ko_ofVCVio`; instance `ko_total`). |
| `Frm.Sig.koBy`, `Frm.Ev.weak` | EUF-NMA | At most the game of the layer for another verifier, or for a key that comes with signatures on fixed messages (`koBy_le_nma`, `weak_le_nma`). |
| `Frm.Sec.cca` | IND-CCA | If no coin stops the run, the advantage of an adversary of the note is the advantage of an adversary of VCVio (`cca_toVCVio`; instance `elgamal_total` for encryption and decryption), whose two phases together keep the budgets (`cca_cost`). The note also voids a challenge that was decrypted before it was drawn, which VCVio allows. |
| `Frm.Sec.cpa` | one-time IND-CPA | The same equality of advantages (`cpa_toVCVio`, `cpa_cost`). |
| `Frm.Sec.prf` | PRF | One real or random value, where the standard game has all values real or random ([below](#the-prf-game)). |
| `Frm.forge` | none | On the single-party scheme with approvals it contains EUF-CMA (`forge_contains`) and, by the note, reduces to it. |
| `Frm.Pre.preEuf` | none | EUF-CMA with the signer split into a call before the message and one after it. |
| `Frm.Pre.Lms.euf` | none | EUF-CMA of a signer with state, where the adversary names the leaf. It is not set against the signers with state of the layer. |

`preEuf`, `Lms.euf` and `Sec.single` have the form `play`, in which a stateful challenger answers commands and judges the output (`preEuf_eq`, `lms_eq`, `single_eq`). Its programs, probabilities and random oracle are those of note 000005 (`play_ofDice`, `play_toDice`). `Frm.Sec.real`, `forgeA`, `forgeTf`, the games with related keys or all keys of a pool, and forgery against one FROST2 machine have no counterpart and are not treated.

## Signers that stop under some keys

If only key generation is sure to finish, `Frm.cma` and EUF-CMA differ, for every adversary of VCVio, by at most the probability of a key under which a coin can stop the run (`cma_nearVCVio`).

This probability is 0 for ECDSA at the sizes of P-256 and secp256k1 (`ecdsa_stops`) and for the full scheme of Boneh and Boyen (`bb_stops`), whose signers draw until the nonce or randomizer is usable. For UOV and MAYO it is at most the probability of a key without a vinegar value of full rank (`oil_stops`). UOV has such keys (`uov_not_total`). For uniform keys the probability is at most 2^-270 for 68 vinegar variables and 44 equations over 256 elements, and 2^-187 for 96 and 64 over 16 elements (`uov_stops`). No bound is proved for MAYO. The signer of UOV or MAYO that gives up after a fixed number of draws can stop under every key, since the vinegar value 0 never gives full rank, so the upper bound says nothing about it.

## Answers of the random oracle

VCVio's random oracle is uniform on a finite type. The note draws answers from a list; the theorems above are stated for a list naming each value of such a type once. `Frm.cma` with any other list is the game of the scheme that reads the positions of the list (`cma_along`), with the same budgets (`along_budget`). This covers RSA-FDH, whose answers the note types as natural numbers (`rsa_eq`, `rsa_toVCVio`, and `rsa_ofVCVio` for distinct numbers). As in the note, the list is independent of the key, and signer and verifier reduce the answers modulo N.

## The PRF game

`Frm.Sec.prf` is first compared with the game in which all values are real or random, with a public key and a random oracle. If no coin of the scheme stops the run, the advantage in the note's game is a difference of two advantages in that game (`prf_eq`; instance `bls_premises`). If, in addition, evaluation tosses no coin, the advantage in that game with n evaluations is a sum of n advantages in the note's (`prf_back`; instance `bls_coinless`). With coins this can fail (`coins_matter`). Hash queries are kept, and the challenge counts as an evaluation (`solver_cost`, `back_budget`).

VCVio's PRF has neither a public key nor a random oracle. Its evaluation is a function of key and input; its ideal values are uniform on a single finite type. Without key and oracle the game with all values is VCVio's as it stands (`withKey_eq`, `withTable_eq`). With them it is VCVio's for the function that returns the public key, a hash value or a value of the PRF, under a key that holds the oracle's table (`flat_real`, `flat_ideal`). This requires an evaluation without coins and one finite type for public key, hash values and outputs, which the note wraps in `some`. Dice draw the table on a finite set of inputs only, outside of which the oracle is constant. For each adversary every large enough set gives the equality. If the oracle has finitely many inputs, the set of all of them serves every adversary; otherwise the set depends on the adversary.

For the function x · H(m) in one group both relations hold with VCVio's experiments (`bls_toVCVio`, `bls_ofVCVio`; instance `bls_uniform`), for signed advantages (`abs_gap`). The ideal games agree if the public key is uniform on the entire type, the identity of the group included. `bls_ofVCVio` assumes this. `bls_toVCVio` does not, and its two advantages then include the distance of the public key from uniform.

## Composition

| In the note | In VCVio | Relation |
|---|---|---|
| `Sys`, `SysClose`, `Realizes` | handlers with a state | A system is a handler of VCVio in which a stop is a failure, with the same chances (`against_eq`). `SysClose` and `Realizes` compare the chance of true of each program of VCVio, in one direction (`sysClose_iff`, `realizes_iff`). |
| `via`, `inL`, `inR`, `Simu.id`, `comp`, `left`, `right`, `absorb` | `simulateQ`, `Stateful.id`, `link`, `parSum`, `shiftLeft` | Programs and steps are equal as programs (`via_eq`, `inL_eq`, `inR_eq`, `id_eq`, `comp_eq`, `left_eq`, `right_eq`, `absorb_eq`). A budget is a query bound of VCVio (`prog_budget`). |
| `wrap`, `Res.sys`, `Res.par`, `Simu.on`, `Proto.on` | `link`, `+`, `parSum` | Equal in law for each query from each state, and for the initial state of the last three (`wrap_eq`, `sys_eq`, `par_eq`, `simu_eq`, `proto_eq`). These laws have the note's chances (`out_eq`, `draw_eq`, `steps_iff`). |

Here coins are dice. A stop is a query without answers and counts as failure. Because VCVio's equivalence of handlers has no stop, laws are compared query by query. The equalities include maps that set and read the tags with which the note types the answers of two interfaces, pass on dice and stops, merge the two sources of dice of `parSum`, drop a unit state and regroup three interfaces ([Compose.lean](../VCVio/Compose.lean)). Initial states are drawn outside the handlers.
