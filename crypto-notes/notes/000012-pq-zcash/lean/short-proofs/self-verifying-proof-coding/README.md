# A self-verifying proof at three decoding radii

This is the Lean for [the page on the three radii](../../../notes/short-proofs/self-verifying-proof-coding.md). The page's Lemmas 1 and 4(i) are `Cube.line` and `Cube.cube`, in [the shared library](../../shared/unseeded-recursion/TowerProofs/CubeRootAgreement.lean). Bits are round errors for uniform challenges, with the ground bits of each test counted, and the 8 ground bits of the history proof's folds.

The three subfolders build separately, as [builds.txt](../../builds.txt) lists. The first two build on `shared/unseeded-recursion`, which is written once for two radii: its macro `rung(a, b)` stands for `a` at the Johnson radius and for `b` at the cube-root radius. The shared library selects `b`, and `cube-root` is built with that setting, so a theorem there of the form `rung(True, P)` proves `P`. The folder `johnson` has its own `Radius.lean`, which selects `a`. Each of the two has a folder `run`, with [the programs of the mechanical checks](../../systems/recursive-machine-checks/tools) at its radius. For unique decoding, `tools/unique_overlay.py` writes the inner verifiers at their sizes, for those programs only.

In names, *unseeded* and *unpinned* describe a level that does not use the polynomial-multiplier test. The namespace `HiddenFolds` holds Fact M (`MCA`) and the levels of the history proof.

Two tests in the mechanical check of the circuits, [`shOk` and `txOk`](../../shared/unseeded-recursion/LedgerRules/RegistryTests.lean), are written for a seeded last level, and are true by definition on the circuits of both radii. `rec_chainP` does not need them. The shapes are still checked by `shB`, `fileOk` and `fitB`, and the verifier's constraints by `nodeOk`.

## cube-root

- Built with this setting, `know_sound` and `child_know` of [recursive-ledger](../../shared/recursive-ledger/README.md) hold for the history and service proofs at their cube-root sizes.
- `Cube.rows_ok` checks the arithmetic of the folds and tests at each cube-root level: 132 bits for the cycle, 160 for the history proof and 140 for the service proof. It is a statement about integers. `Cube.rows_count` shows that each row's count bounds the bad challenges, `rows_levels` matches the 11 rows of the cycle to the lengths and dimensions of the four shapes' levels, `targets` matches all rows to the three levels of security, and `Cube.spoiled` shows that n − A + 1 challenges can be bad.
- `Cube.levels_ok` shows that the 17 levels of the four shapes and the two inner proofs meet `Cube.Cert`, the integer form of the condition in Lemma 4(i), and that the four shapes pass `shB`. It uses the thresholds that the check finds by search, which are a little above those of Appendix A.
- `Cube.unseeded`, `RecursiveGate.Gt.cube` and `RecursiveGate.mix_cube` show that if the mechanical check of the circuits passes, then every level of every circuit of the cycle is unseeded and meets `Cube.Cert`.
- `CodingReach/LemmaClosure.lean` prints which coding lemmas the proof of each main theorem uses.

## johnson

With the Johnson setting, the shared library proves the same theorems (`RecursiveGate.Gt.good`, `CompiledCircuits.Cfg.rec_chainP`) under the same assumptions, which [its README](../../shared/unseeded-recursion/README.md) lists. They use the count of `CorrAgreeCount.bad_count` at 132 bits per round, and take no credit for ground folds. The tables in their conclusions are those to which the log decodes, named by relations and not by a program. `JohnsonEnds.lean` and `JohnsonPremises.lean` import these theorems, so that they are compiled with this setting.

- `RecursiveVerifier.knowM`, `RecursiveGate.know_shape` and `RecursiveVerifier.know_K` are a separate route to round-by-round knowledge soundness. They assume Fact M at the exponent-7 count of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), source (d), and a check of the shapes, and they credit ground folds. Their extractor is a relation that names one table. They do not cover the inner proofs or completeness, or show that the Seal's verifier is the one that they model.
- `JohnsonShapes.know` is the instance at the four shapes of Appendix A, with no hypothesis left on the code or the shape (three range conditions on the circuit's data remain): `JohnsonShapes.pass` and `gate_pool` to `gate_mid` are the checks, and `row_fact` derives the exponent-7 count from the proved one. `seal_needs_16` shows that the Seal fails the check with 15 ground bits. A `#guard` runs `countK` itself, as compiled code.
- `chG_isSome` and `chG_onto` say which coins a ground fold accepts, and that every challenge can occur.
- `width` is the second half of Lemma 2, in characteristic 2: Fact M for one row over all finite extensions gives it for any number of rows.

## levels

These files check the inequalities that Theorem 1 of [the analysis of folded openings](../../../notes/short-proofs/folded-tower-openings.md) asks of each level, using the counts of that page. The names are in the namespace `FoldTowerTests`.

- `rowsJohnson_hold` gives the Johnson levels 134 bits, two more than the ledger theorems use, and `rowsSeal_hold` does the same for the Seal of 63,984 bytes.
- `rowsHistory_hold` and `rowsService_hold` give the history and service proofs 159 and 143 bits at their Johnson sizes.
- `rowsCube_hold` and `rowsUnique_hold` give the cube-root and unique-decoding levels 132 bits.
- `mutual_agree_tuples` restates that count, the page's source (b), as Fact M for many rows.
- `johnson_realised` shows that protocols with the Johnson levels exist, on points of $\mathrm{GF}(2^{32})$. They have no masks, grinding or strata, and their total error is at most $2^{-100}$.
- `johnson_link`, `cube_link` and `unique_link` check what a single row leaves free: the numbers of merged claims and of roots, targets of at least 132 bits, and that consecutive levels agree on list sizes and on dimensions, where the second level of an inner proof fills 13 or 15 of its 16 rows. `realised_rows` shows that the realized levels are those listed for the four shapes and the two inner proofs at their Johnson sizes.

The lists hold the shapes in Appendix A of the page, and the Seal of 63,984 bytes. An entry is labeled by its shape and its level $(\kappa,d,t,\mathsf{g})$, and the first level of Pool counts one more fold, for the mask. The entries are numbers, and no proof ties them to a program. Only the mechanical check ties levels to circuits, at the thresholds that it finds.
