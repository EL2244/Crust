# Note 000001, machine part

The [machine part](../../../000001-threshold-ml-dsa/machine/README.md) of the note proves forgery bounds for binaries of threshold signers. Its programs, probabilities and random oracle agree with those of note 000005. MLWE and SelfTargetMSIS are cases of VCVio's generic forms, with the note's ring, laws and tests of validity on both sides. The game of forgery has no established counterpart; it bounds existential forgery against a committee behind an honest network, up to one term that is not bounded. The [overview](../../README.md) explains programs with dice.

| Game of the note | Standard game | Relation |
|---|---|---|
| `advMLWE` | noisy learning | equal up to the sign (`mlwe_eq`, `mlwe_toVCVio`) |
| `succSTM` | SelfTargetMSIS | at most the standard game, with the table of SampleInBall in the instance and one more query (`stm_toVCVio`) |
| `Moulin.succ` | existential forgery against a signer with a state | [below](#forgery) |
| `QP.den` | the quantum model of note 000005 | [below](#quantum-programs) |
| `Processor.wins` | none | has the form `play`, in which a challenger with a state answers commands and judges the output (`wins_eq`); the steps of the game are not shown to run to the end, so `play_toDice` gives an inequality |
| `advKem` | IND-CCA of a KEM | compared by reading: many keys and many challenges, and a challenge is decapsulated to its key; VCVio has one key and one challenge |

SelfTargetMSIS with one oracle, `succSIS` and the games over the sponge are not related to a standard game here.

## Forgery

The link runs through the note's [common threshold game](../../../000001-threshold-ml-dsa/machine/bridge/README.md#the-common-game). A standard forger with dice against the parties behind an [honest network](README.md#the-threshold-game) whose draws are rational, for committees that satisfy `Fit`, wins at most as often as the note's reduction wins `Moulin.succ`, plus the chance that a party answers a command that names another key than the one its batch holds. That chance is not bounded here. The counts of moves carry over (`parties_le`, `plays_rational`). It is not shown that any network of the machine part reaches a signature.

The table compares the clauses of EUF-CMA and of `Moulin.won` by reading.

| Clause of EUF-CMA | Clause of `Moulin.won` |
|---|---|
| the challenger makes the key | a key generation has reported the key at an honest party (`Born`) |
| the message was not asked for | no quorum has all its honest parties begin a phase on the message (`Signed`) |
| the verifier accepts | `Fips.verify` accepts or runs out of its bounded streams |
| | the adversary also wins by a fault or a call out of order, and loses if it has cloned all honest parties of a session (`NoGood`) |

## Quantum programs

In the model of note 000005, a distinguisher against the oracle alone has the chance of its program; a solver has at most that (`den_alone`, `den_solver`). The same holds for `advMLWEq` and `succSTMq` (`mlweq_eq`, `stmq_le`).

In the other direction, consider a program with complex amplitudes that rolls dice and calls the oracle in one fixed way. Up to any `ε`, it wins the game under `SecureQ`, the note's quantum bound, at most as often as a form with rational amplitudes on twice the register, and that form meets the premises of `SecureQ` with the same budgets (`quantumGame_le`).
