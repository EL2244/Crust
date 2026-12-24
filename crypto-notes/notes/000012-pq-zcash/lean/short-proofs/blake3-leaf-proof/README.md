# Lean for the BLAKE3 wallet proof

These files prove parts of [the BLAKE3 wallet proof](../../../notes/short-proofs/blake3-leaf-proof.md): the round errors and completeness of its interactive protocol, the classical bound for Fiat–Shamir, the accumulation of matrix claims, and what the prototype's circuit gadgets compute. Section I of that page matches them to its results.

They build on two other folders. [The one for correlated agreement](../johnson-correlated-agreement) has the model of the interactive protocol and its soundness. [A shared one](../../shared/recursive-ledger) has `Block.hash_sound`, `Block.sel_sound` and `Block.alu_sound`, which prove that the block matrices compute BLAKE3's compression function when the constant bit is set, the selector and the adder.

## The protocol

The theorems on shapes are in the namespace `CorrAgreeCount`, and the others in `LeafProofGame`.

- **The game.** The verifier is a tree of rounds, each of which states its error, and `val` is the largest probability with which an interactive prover is accepted. If every accepted transcript has a bad challenge, `val_le_rounds` in `GameValue.lean` bounds it by the number of rounds times the largest round error.
- **Round errors.** In `RoundErrors.lean`, `shape_sound_zk` and `shape_sound_plain` are Theorem 1 without its extractor. They take a shape that passes the check `ShapeOK` at level λ, a well-formed relation of the prototype's sizes (`Rel.Good`, `Sized`), a field of $2^{192}$ elements, and distinct evaluation points at each level. A subfield whose elements have 64 bits must hold the points of level 0 and the committed rows of the witness. Every round then has error at most $2^{-\lambda}$, and if a transcript is accepted with no bad challenge, the list of the first commitment holds a valid witness. `shape_value_zk` and `shape_value_plain` give the resulting bound on `val` when that list holds none. For a hiding shape the list is taken over the rows of the witness and the mask row together.
- **Certificates.** In `WrapCertificates.lean`, the kernel evaluates `ShapeOK` for the two wraps, merges with a single child that end the tree over proofs with 148-bit round errors (`wrap1` and `wrap2`, at 130 bits), the two-to-one merge at the higher rate (`pair`, at 128) and the proof of a payment (`payment`, at 132). The other shapes are in the folder for correlated agreement, where `shape9` is the main shape.
- **Completeness.** In `VerifierCompleteness.lean`, `iopZK_complete` and `iop0_complete` show that the encoding of a valid witness, whose rows are messages of the code with entries that their bits determine, is accepted with probability at least $2^{-g}$, where $g$ is the sum of the grinding bits. The game treats grinding as check bits that the verifier draws, with one nonce in each query round. The same factor is in the errors of those rounds.
- **An instance.** `MainShapeInstance.lean` defines `blockRel`, the relation of the main shape with the prototype's block matrices, the statement $(1,0,\ldots,0)$, and no lane constraints. The zone is the first 64 blocks. The linear constraints set word 167 of each block outside it to that of a hash call, with length 64, flags 27 and the constant bit, and they do not tie the calls to each other. Every block of a valid table satisfies the block relation (`blockRel_sat`), and blocks that satisfy it and hold that word and the statement make a valid table (`blockRel_table`); both come from `Block.bits_iff_sat` in `BlockRelation.lean`. With `Block.hash_sound`, each block of a valid table outside the zone holds a BLAKE3 compression (`blockRel_hash`).
- **What holds for it.** The theorem `main_shape_instance` meets the hypotheses above for `blockRel`, over an abstract pair of fields of $2^{64}$ and $2^{192}$ elements. One commitment is accepted with probability at least $2^{-37}$, and the zero commitment with at most $62\cdot 2^{-128}$. Under one particular mask row, which is far from the code, the second bound holds for all rows over the smaller field. In `HonestAcceptance.lean`, `true_statement` concludes that, for `blockRel` over such fields, some commitment reaches an accepted transcript with no bad challenge, and that the zero commitment does not. For the same data, `cert_hypotheses` meets all hypotheses of `mca_soundness_zk`, `mca_soundness_plain` and their certified forms.
- **Accumulation.** In `MultilinearAccumulation.lean`, `accumulate_doomed` is Lemma 9(a), `accumulate_value` the probability that follows from it, and `accumulate_complete` shows that true claims pass.
- **Fiat–Shamir.** In `LazySampling.lean`, `flip_in` and `flip_out` bound the effect of one query on the oracle's database. `lazy_bound` and `compile_bound_classical` bound the probability that the database ends up bad. If it does not, `compile_bound_det`, `Reach.unique` and `Reach.restrict` show that what lies below each of the verifier's calls can be read in only one way. These results cover classical queries, and reading rules in which each tweak feeds at most one slot of one parent. `two_call_instance` applies them to a parent and a child with 256-bit digests, and shows databases that are bad and databases that are not.

## The circuit

The files in `CircuitGadgets` work on matrices, constants and witnesses [exported from the prototype](../../../code/short-proofs/blake3-leaf-proof). The program that exports them is trusted. `All.lean` prints the axioms of each theorem.

`Block.unique` and `Block.complete` show that a block's inputs determine its derived words, and that any inputs that meet the selector's condition extend to a solution. The matrices are read with a bound of 128 entries on a row, and `Block.row_cols` shows that it cuts none. `Moore.moore_ok`, `Glue.cantor_ok`, `Glue.lagr_ok`, `Glue.fixedR_ok` and `Glue.dotW_ok` prove the defining equations of field constants, and `Glue.iK_surj`, `Glue.s6_ok`, `Glue.dot_lane` and `Glue.hilo_inj` identities that the verifier uses. `Glue.hvec_ok` and `Glue.fvec_ok` test the models of BLAKE3 and of the fields on six outputs of the `blake3` crate and 24 vectors from the prototype.

The other theorems in `Glue` say what a satisfied gadget computes. Siblings, messages and preimages in them are named words of the witness.

| Theorem | Gadget | What the caller must ensure |
|---|---|---|
| `hw_ok`, `cmp_ok` | A hash call, and a general compression | For the second, bit 56 of the length-and-flags word is 0 |
| `node_ok`, `node2_ok`, `node4_ok` | A Merkle step with three, two or four children | The selectors are bits, and in `node_ok` not both 1 (`node_both` shows that case) |
| `opn_ok` | An opening of one symbol, in a small stratum of depth 4 | The four index words are bits |
| `round_ok` | A sumcheck round, with its transcript | |
| `alu_ok`, `less_ok` | The 64-bit adder and AND, and a 256-bit comparison | The carry into the adder is a bit |
| `bit_ok`, `bitsA_ok` to `bitsC_ok`, `selk_ok`, `eqd_ok`, `mulk_ok` | Bits, decompositions, selection, equality and products of words | The selector is a bit |
| `mul_ok`, `dot9_ok`, `dot11_ok` | Products, quotients and inner products in the large field. A quotient is checked only by multiplying it by the divisor, so it is free when numerator and divisor are both 0 | |
| `eqt_ok`, `eqp_ok`, `fld_ok`, `mle_ok`, `slot_ok` | Tables of eq, folds, multilinear extensions and the coefficients of matrix claims, at small sizes | |
| `pub_ok`, `pop_ok` | Publishing the statement, the second with the branch for the simulation trapdoor (`publish_eq`: the call `publish` builds the same rows) | |

`gadgets_satisfiable` shows that each gadget has a valid witness, with all inputs zero where the table lists conditions, which meets them. It rests on `guarded_chk` and `unguarded_chk`, which check the prototype's witness on constant inputs. Each gadget is treated on its own, called on fresh words, and the theorems do not cover the verifier or merge circuits as wholes.
