# No black-box way to add a party, in Lean

This project proves the theorems of the paper: the oracle separation of *k* parties from *k* + 1, the bound (ρ/s)^(k/d), the attack with O(N³) queries, and the protocols that meet the bound. The oracle is the paper's: almost every ideal key exchange, beside any PSPACE-complete language. "Efficient" means polynomial time on an oracle Turing machine, and all three of the paper's models are covered. It is written in Lean 4.34.1 with Mathlib, and it assumes nothing except Lean's three standard axioms.

## What to read

[Definitions](NikeParties/Definitions.lean) and [Statements](NikeParties/Statements.lean), about 420 lines together. They rest on Mathlib, and on the shared library's definitions of finite distributions, polynomial time with an oracle, PSPACE and query algorithms. [Main](NikeParties/Main.lean) collects the proofs. [Sanity](NikeParties/Sanity.lean) tests the definitions: Protocol 5.4 is a key exchange and a protocol that publishes its key is not, a black-box construction can *remove* a party, a key exchange can fail when keys are used again, the attack of Theorem 6.1 has no counterpart against *k* parties, the measures are probability measures, and the hypotheses about PSPACE, queries and prescribed values can be met.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 1.1 | `Separation` | Oracle/Separation |
| The title: no black-box construction | `NoBlackBoxConstruction` | BlackBox |
| Sections 2 and 4: the triangle, with success ρ² | `Triangle` | Triangle |
| Theorem 5.3 | `GeneralBound` | Oracle/Separation |
| Theorem 6.1 | `QueryAttack` | Attack/Eavesdropper |
| Section 7: almost every oracle will do | `AlmostEveryOracle` | Oracle/Separation |
| Remark 7.4: an additional random oracle | `SeparationWithRandomOracle`, `NoBlackBoxConstructionWithRandomOracle` | Oracle/RandomOracle |
| Remark 7.5: keys that are used again | `SeparationWithReuse`, `NoBlackBoxConstructionFromReusable` | Oracle/Reuse |
| Proposition 8.1 | `Tightness` | Tight/Tightness |
| The exponent is the best possible | `ExponentOptimal` | Tight/Exponent |

## The proof

Attack/ follows the four steps of the paper, and `exists_eavesdroppers` puts them together. Fixed/ passes from an average oracle to all but a tiny fraction, and Oracle/ from there to one oracle and to machines. Space/ has what is computed in polynomial space.

| Paper | Lean |
|-|-|
| Step 1, rehearsing: Algorithm 6.2, Lemma 6.3 | `learn`, `pr_intersect_le`, `pr_collide_le`, `pr_guess_le` |
| Step 2, making up secrets: Definition 6.4, Lemmas 6.5 and 6.6 | `hidden`, `finner`, `φ_le_madeUp`, `φ_le_madeUpSuccess` |
| Step 3, showing no personal key: Algorithm 6.7, Lemma 6.8 | `simulate`, `simulate_avoids`, `run_simulate` |
| Step 4, inventing the view: Lemma 6.9 | `exists_invented_view` |
| Lemma 7.1 | `concentration` |
| Protocol 5.4, inequality (7.1), Proposition 7.2 | `baseProtocol`, `pr_real_le_pr_uniform`, `pr_sessionGap_ge`, `ae_abs_gap_lt` |
| Proposition 7.3 | `pr_fallsShort_le`, `BestAttack.nonempty`, `ae_eve_succeeds`, `efficient_eve` |

## Where Lean and paper differ

- **Lemma 6.9 has a shorter proof,** without mutual information: Eve takes the view that fits best instead of sampling one. So `QueryAttack` counts only the protocol's queries, where the paper counts bits.
- **In Proposition 7.3 the PSPACE oracle finds the best attack** with a given number of queries, by solving a game against nature. In the paper, the oracle carries out the attack of Theorem 6.1. That theorem shows that the best attack is good enough.
- **In the proof of Remark 7.4** the random oracle is found in the table by asking which of the private keys 0*w* and 1*w* has the greater public key, where the paper takes the public keys of odd length.
- **In Remark 7.5** a group is a set of messages. The last paragraph of the remark, on identities, is not formalized.
- In Algorithm 6.2 Eve holds a fixed number of rehearsals instead of a random one, and inequality (7.1) has a further term *k*/2ⁿ.
- Some statements are stronger in small ways: they cover the case *k* = 1, they require the *k*-party scheme to have no reference string and no error, they do not ask for the list size to be computable, and the Eve of Theorem 6.1 has her best coins fixed.
- Non-uniform algorithms are machines with polynomial advice, not circuits. For this reason, the descriptions in Propositions 7.2 and 7.3 are of machines with advice and a bound on their time. In Proposition 8.1, *q* is computed without oracle or advice.

To check these proofs, run `python3 check.py nike-party-separation` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
