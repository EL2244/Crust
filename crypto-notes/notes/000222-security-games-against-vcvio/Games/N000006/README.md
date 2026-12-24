# Note 000006

The forgery games of FAEST on bit strings are the standard games, the games with presignatures contain both for FAEST′, and the existential threshold games contain existential forgery, for FAEST or FAEST′. In the main quantum games, a forger with complex amplitudes in the model of note 000005 has a form with rational amplitudes, as the note's programs have, that wins as often up to any `ε`, and a form with orthogonal gates that wins at least as often up to `ε`. The [overview](../../README.md) explains the layer, programs with dice and what it means for a game to contain another.

FAEST′ is the note's variant that hashes the message into the last challenge, `ρ` is the signer's randomness, and an *owner* is a party that shared out a key of its own.

## Programs and oracles

| The note | Standard counterpart | Relation |
|---|---|---|
| `Prog`, `prob`, `AtMost` | VCVio's programs, probabilities and query bounds | the same |
| `expect` | expectation of note 000005 | equal for functions that are not negative |
| `probROM`, `probWith` | VCVio's random oracle, a fixed function | equal |
| `partly`, `probMixed`, `prob5` | the random oracle, with some hashes fixed | equal |
| `idealCipher`, `icm` | Mathlib's uniform law on families of permutations | equal |

## Forgery by a single signer

| The note | Standard counterpart | Relation |
|---|---|---|
| `advEUFWire` | VCVio's existential forgery | equal, forgers and budgets mapped both ways; a failed signature is `none` |
| `advSUFWire` | VCVio's strong forgery | equal in the same way |
| `advEUF`, `advSUF` | none | stronger: the forger chooses `ρ`; the note's `adapt` embeds the two games above |
| `advIdeal` | both games over a uniform family of permutations | equal, with budgets for hashes, signatures and cipher calls, and the note's bound carries over; only the PRG uses the family |
| `preGame` | both games for FAEST′ | contains them, and the note's bound carries over |
| `Checks.cmaGame` | both games for FAEST′ | equal; with some hashes fixed, each forger of the note is one of VCVio (`ordinary`); `rmaGame` is a case by the note's `RandomIsChosen` |
| `wideSufGame` | strong forgery | each forger of the note is a standard one with the same chance, for randomised FAEST whose verifier reads more counter bits, which the signer sets to zero |
| `Binding.game` | none | one signature that verifies on two messages under any key, stated in the layer (`binding_eq`) |

## Threshold games

`Group` and `Static` are Potluck over an ideal MPC with adaptive and with static corruptions, `Unmodified` runs the FAEST signer in the MPC, and `Rep3` and `Shamir` put MPC protocols in place of the ideal one. The existential games contain existential forgery, with budgets. No bound is restated for them.

| The note | Standard counterpart | Relation |
|---|---|---|
| `Group.game`, `Static.game`, existential | existential forgery for FAEST′ | contain it through the oracle for ordinary signatures, under the random oracle, and `Static.game` also for each fixed hash function |
| the same, strong | none | won by more distinct signatures on a message than were signed for it, failed runs counted; this does not contain strong forgery when issued signatures repeat or fail |
| `Unmodified.game`, existential | existential forgery | contains it through the owner, for randomised signing, for each fixed hash function and under the random oracle |
| `advantage` in `Rep3` and `Shamir`, existential, static | existential forgery for FAEST | contains it through the owner, if the key is dealt and a party is honest, for each fixed hash function |

## Assumptions

| The note | Standard counterpart | Relation |
|---|---|---|
| `advOW` | VCVio's hard relation | equal |
| `collisionGame` | VCVio's collision resistance | equal for a fixed hash function; under the random oracle it is not tied to VCVio's game, which has one untruncated oracle and no coins |
| `prpReal`, `prpIdeal` | VCVio's real game for a PRF, Mathlib's uniform permutation | equal; `advPRP` is one-sided and has a factor `1 + η` |
| `Static.advPrf` | VCVio's two experiments for a PRF | for the distinguisher in the bounds, with a fixed hash function or four random hashes, a sum of `n q_p` advantages for coins and `n q₁` for masks, each under one key and with at most that many queries (`prf_keys`) |
| `Unmodified.advPrf` | the same | for a fixed hash function and `q` calls, each under a fresh key, a sum of `q` advantages under one key, with the other sign (`fresh`) |
| `advTree`, `advMU`, `advInj`, `advSPR`, `Unguessable` | none | assumptions of the note |

Here `n` counts parties, `q_p` presigning calls and `q₁` calls of round one.

## Quantum games

| The note | Standard counterpart | Relation |
|---|---|---|
| `QProg`, `probQROM` | quantum programs of note 000005 | in a game that draws keys, serves and judges, a program with a register is one of those with the same chance, where an abort loses (`complex_eq`); each of those has a rational form within any `ε` (`approx_near`) |
| `advQEUF`, `advQEUFDet 0`, `advQSUF`, `advQSUFDet 0` | the standard games for the meaning of a quantum forger | within any `ε` one way and equal the other; `q` hash queries in all give `q` for each hash, and budgets for each hash add up; the six bounds carry over |
| `qPreGame`, `Group.quantumGame`, `Static.quantumGame` | the same games for the meaning of a quantum forger | one way, within any `ε` under the random oracle, with budgets; no bound is restated outside `Tight`, the note's bounds for unitary forgers |
| `Unitary` and the bounds of `Tight` | the same | every program has a unitary form on twice the register with the same queries (`unitary_atMost`) that wins at least as often up to `ε` (`probQROM_unitary`); bounds and figures for a single signer and for static corruptions carry over up to `ε` (`tight_unforgeable`, `tight_signing`, `tight_sign_numbers`, `tight_sign_ideal`, `tight_threshold`) |
| `QIForger.avg` for the four games of the second row | the same over a uniform family of permutations, which the forger calls classically or in superposition | within any `ε`, one way, with one rational form for all ciphers and with budgets; the figures of `QLevelsIdeal` for randomised signing with repeated messages and for deterministic signing with `ρ = 0` carry over (`qIdeal_rows`) |

The rational form needs fair dice as coins, a bound on the number of outcomes of an instrument, and queries that are involutions, as the standard query is. It is compared in games that serve the program without overriding the oracle. Because its gates shrink the state (`approx_not_unitary`), the theorems of `Tight` use the unitary form.

The reductions in a bound belong to the rational form, and the assumptions of `Tight` concern the reductions of the unitary form. No theorem relates the reductions of either form to reductions of the forger with complex amplitudes. Budgets of such forgers count all hash queries together.

## Games that are not treated

The strong form of `Unmodified.game`, `advPRG`, `advCtr`, `advPerm`, the other games of `Rep3` and `Shamir`, `predGame` and `keyGame` are not set against standard games. They are programs of the note, to which the first three rows of the first table apply.

`advQEUFSecret`, `advQSUFSecret`, `advQEUFDet ρ` for other `ρ`, `qProbWith` and the quantum assumptions, those in the quantum ideal-cipher model among them, are not treated either.
