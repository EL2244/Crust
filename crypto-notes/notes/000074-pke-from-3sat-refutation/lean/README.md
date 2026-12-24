# Public-key encryption if random 3-SAT is hard to refute, in Lean

If small circuits cannot refute random 3-SAT formulas with *n*<sup>1.499</sup> clauses, then public-key encryption exists, and with subexponential hardness so does obfuscation. If circuits of size 2<sup>*n*<sup>0.51</sup></sup> cannot refute much sparser formulas, then LPN is hard, and again encryption exists. In Lean, where the `model` says whether a clause may repeat a variable:

    def EncryptionFromDenseFormulas : Prop :=
      ∀ model, (∀ c : ℕ, RefutationIsHard model 3 dense fun n => n ^ c) → CCAEncryptionExists Polynomially

    def LPNFromSparseFormulas : Prop :=
      ∀ model, ∀ a > (1 / 2 : ℝ), ∀ σ > (1 / 2 : ℝ), RefutationIsHard model 3 (sparse a) (fun n => 2 ^ n ^ σ) →
        ConstantNoiseLPNIsHard ∧ EncryptionExists Polynomially

The attackers are circuits. The schemes of these theorems are Turing machines without advice, so no forged formula can hide in them. The proofs use Lean 4.34.1 and Mathlib. They assume nothing from the literature, and need only Lean's three standard axioms.

The large theorems that the paper cites from our other papers are imported with their proofs. They are the security theorem of *Three XORs* and its lemma that supplies the condition (Pads) of our Definition 7.6, Corollary 9.20 and Lemma 9.21(a) of the paper on shallow ciphers (note 000023), and the reductions of *Encryption from plain MinRank* and *MinRank implies LPN*.

**To know what is claimed,** read [Definitions.lean](RefutingSat/Definitions.lean) and [Statements.lean](RefutingSat/Statements.lean), about 100 lines together, and the shared library's definitions of circuits, encryption, obfuscation and LPN. The finer theorems are in [Statements/PartTwo.lean](RefutingSat/Statements/PartTwo.lean), and [Definitions/PartTwo.lean](RefutingSat/Definitions/PartTwo.lean) defines *k*-partite formulas and the hint problem for them. They also use a format for circuits, a kind of obfuscator and the general construction from *Three XORs*, and the problem and the scheme of the paper on plain MinRank. [Statements/Sanity.lean](RefutingSat/Statements/Sanity.lean) tests the hypotheses: for example, exhaustive search refutes, tiny circuits do not, a good way of planting would make refutation hard, and the hint problem is solved by a search through all secrets but not by tiny circuits.

**To follow the proof,** start at [Main.lean](RefutingSat/Main.lean) for dense formulas and at [Sparse.lean](RefutingSat/Sparse.lean) for sparse ones.

| Paper | Lean | Where |
|:-|:-|:-|
| Theorem 1.1 | `encryption_from_dense_formulas`, `obfuscation_from_dense_formulas` | `Main` |
| Theorem 7.2, whose obfuscator is correct in a stronger sense | `encryption_from_dense_formulas`, `subexponential_from_dense_formulas` | `Main` |
| Section 3: the hypothesis of Definition 7.6 holds, so the scheme of *Three XORs* is secure | `hypothesis_from_dense_formulas`, `scheme_from_dense_formulas` | `Scheme` |
| Theorem 1.2; its scheme (Section 5.2) | `lpn_from_sparse_formulas`; `scheme_from_sparse_formulas` | `Sparse` |
| Lemma 8.3, the forger, with a polynomial loss in size of unstated degree | `forger_exists` | `Forger` |
| Lemma 8.4, the cipher; 8.6, the tree, grown from a cipher that doubles its key | `PartiteHard.isCipher`; `hasGenerator_of_cipher` | `Forger/` |
| Theorem 9.1(a), (b); (c) | `encryption_from_refutation_and_hints`; `encryption_from_any_width` | `Encryption`; `AnyWidth` |
| Lemma 8.8 | `hasJuntaCipher_chain`, `JuntaCipher.shallowWeakPrf` | `Encryption/` |
| Lemma 9.2; Proposition 9.3 | `mask_deal`, `monomCoeff_mask`; `JuntaCipher.lookupMatrix` | `Encryption/` |
| Proposition 9.4 | `exists_setting` | `Encryption` |
| Theorem 10.1, its half on hints; Proposition 10.2 | `hints_from_dense_formulas`; `hints_at_each_length` | `Dense` |
| Lemma 10.4; Feige's test | `ex_trace_pow_le`; `exists_parity_test` | `Spectral/` |
| Lemma 10.5 | `exists_certifiable` | `Dense/Tests/` |
| Lemmas 10.7; 10.8; 10.9; 10.10 | `exists_solutionSpace`; `exists_better`; `added_isolates`; `walk_correct`, `walk_hides` | `Dense/Walks/` |
| Lemma 10.11, the votes; the form that the main proof uses | `ballots_force_in_eighty_rounds`; `ballots_force` | `Dense/Votes/Falling`; `Dense/Votes` |
| Construction 10.12; Lemma 10.13, the locks | `lock`, `unlock`; `lock_opens`, `lock_hides` | `Dense/Locks/FromWalks` |
| Lemma 10.14; the refutation circuit of Section 10.6 | `exists_locks`, `exists_finder`; `hintIsHard_of_hardToTell`, `Certifiable.hardToTell` | `Dense/Locks`, `Hints/Finding`; `Dense/Solver`, `Dense/Tests/Refuter` |
| Theorem 11.2 | `minRank_from_sparse_formulas` | `Sparse` |
| 11.9, 11.11, 11.16, 11.17, 11.18 | `hasParities_of_hard`, `exists_systems`, `exists_packing`, `exists_pads`, `exists_hintingCircuits` | `Sparse/` |
| Proposition 11.19; Section 5.1 | `Stretches.hints`; `hints_from_sparse_formulas` | `Hints/FromHardness` |

## Where Lean and the paper differ

Theorems 1.1 and 1.2 assume hardness only when *n* is a power of two, as in Part II. Theorem 9.1 is proved at once for *k*-partite formulas, as printed, and for the usual ones, so the reduction of Remark 8.2 is not needed. It has *n*<sup>1+ε</sup> clauses where the paper rounds to a power of two, and the printed form follows by taking ε < 1/*d* and ignoring clauses. Lean proves that clauses may be ignored (`rounding_is_harmless`). The sizes in Theorems 9.1 and 11.2 are also rounded differently. The exponents have open ranges, so changing them slightly compensates for this. Theorems 1.1, 7.2 and 9.1 say that a scheme exists, as they do in print. For dense formulas and polynomial size, `scheme_from_dense_formulas` adds that any family of schemes with the security theorem of *Three XORs* will do. The obfuscator takes circuits with *t* inputs, gates and outputs, as in Theorem 7.2, and other circuits have to be padded to this shape. Keys and programs may have any polynomial length in *t*, so security at size 2<sup>*t*</sup> is subexponential security. The published results that the paper cites as background, such as refutation at *n*<sup>3/2</sup> clauses, are not formalized.

Proposition 10.2 is proved as printed. The other lemmas are variants of the printed ones, so most of the paper's own constants are not checked. The plan is the same, but several steps are simpler.

- **Walks.** A variable is read through a walk and not through an unfolding, and the clauses are first sorted into exactly regular layers.
- **Votes.** The walks that hide a coin are longer, and leave fewer variables unreliable. So the main proof lets the share of wrong ballots grow by a constant factor in each round, and takes 402 rounds. Lemma 10.11, with its falling share and 80 rounds, is proved on the side, from the mixing property and the two densities that its printed proof starts with.
- **Sparse formulas.** The forger's parities have negligible advantage from the start, so the XOR lemma (11.13) is not used. The pads take an independent system for each position in a block, in place of Lemma 11.12, and the tree of Lemma 8.6 is the generator of Section 11.7. A test by traces, of quasi-polynomial size and for random triples, replaces the semidefinite program of Lemma 11.6.
- **Circuit sizes.** Each reduction is a circuit, and its size is proved. `Circuits/` collects the few rules used to show "of size *n*<sup>O(1)</sup>".

To check these proofs, run `python3 check.py pke-from-3sat-refutation` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
