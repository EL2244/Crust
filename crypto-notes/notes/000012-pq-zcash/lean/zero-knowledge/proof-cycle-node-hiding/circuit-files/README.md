# Hiding for the circuit files

This folder goes with [What one recursive step of a hash-based proof hides](../../../../notes/zero-knowledge/proof-cycle-node-hiding.md). For classical attackers, it proves Lemma 8, Theorem 9, Corollary 10, the bounds of Theorem 11, Theorem 12(b), the seeded form of Theorem 12(c) and a variant of Theorem 13, for circuit files such as those that [the prototype](../../../../code/shared/recursive-proof/) writes. Mechanical checks of the files take the place of (Z), (S) and the first half of (C).

## Inputs, tables and checks

An *input* (`Input`) consists of children, the root of the statement, the root that the app gives, the branch bit with the trapdoor, and values for the app's statements. It is valid (`Input.Valid`) if each child has an id that its slot allows and passes Check, the app's statements hold and agree at their ports, and the two roots agree or, on the branch, the trapdoor hashes to $\tau$. Check is the Lean program of [the soundness theorems](../../../systems/recursive-machine-checks/), with BLAKE3. It tests the proof, its two claims and the accumulator.

The prover starts from the table of its input (`Input.table`). A *plan* names the words that hold the fold draws and the fold's messages, and orders the words that depend on draws or enter the header. `Plan.prog` is the program that this order defines: it rewrites those words from the table and the draws. A table is valid (`Plan.Valid`) if it meets every constraint that reads none of the rewritten words, and the children's claims, with the weights that the circuit computes, are true.

| Check | What it tests |
|-|-|
| `okFile` | The zone is unread, and each constraint on a rewritten word defines a word, or is the fold's last assertion. The pads' commitment, the challenges and the header read only what Lemma 8 and Theorem 9 allow, and the weights are multilinear in the point |
| `okInput` | Every other constraint follows from Check's own tests, the frame and the app's statements, and the circuit's weights and claims are Check's |
| `okHeader` | The words that the plan calls statement, accumulator and branch bit are those that the soundness check reads |
| `okApp` | The circuit enforces the app's statements and the agreement of their ports |
| `okFold` | The fold's challenges and weights read only the draws and words that the id and the children fix |
| `Gt.ok` | The soundness check of the registry's key, files, frames and verifiers |

`Family.ok` is all six, for a list of ids. The checks do not trust their advice.

## Theorems

| Theorem in `CircuitFiles/` | What it says |
|-|-|
| `file_zone` | (Z) holds for the matrices as stored in the file |
| `file_input` | A valid input gives a valid table, which holds the statement, the branch bit and the children's headers |
| `table_input` | Conversely, a table that satisfies the circuit, with children that pass Check and have the headers that it holds, gives a valid input |
| `file_sat`, `input_public` | Lemma 8. For all draws the program's table satisfies the circuit, its public input hashes the id, rank, key, root and accumulator, and the accumulator is true. The point is within $\delta$ of uniform |
| `input_wi`, `input_unlink`, `input_remask` | Theorem 9, and the bounds $\varepsilon(Q)+P_0+P_1$ and $8(n_0+1)\delta$ of Corollary 10. A record holds the point, the words of the accumulator and the record of the proof |
| `steps_point`, `steps_accumulator` | The point is a function of the id, the children and the fold draws, so the fold ignores the branch secret. Valid inputs with the same statement, children and fold draws share the accumulator. With `seeded_point_fn` this gives Theorem 11(c) and the shared accumulator of 11(b) |
| `input_swap`, `input_share`, `input_ops` | The bounds of Theorem 11(a), (b) and (d), in the games of `seeded_swap_sided`, `seeded_share_sided` and `seeded_ops_sided` from the folder above |
| `input_sim`, `input_zk` | Theorem 12(b), for files whose $\tau$ has a preimage, which the prototype's almost surely lacks, and Theorem 12(c) for seeded randomness, where Sim repeats true draws as the pattern says |
| `input_ledger` | The variant of Theorem 13 in `ledger_priv` |
| `file_wi` | Theorem 9 for any two valid tables with one statement, from `okFile` alone, with the figures $2^{-116.7}$ and $2^{-96.7}$ |
| `file_unique` | The program's table is the only one that satisfies the circuit, extends the valid table, holds the draws, the fold's true messages and value, and has 0 in word 167 of the first block, which the circuit leaves open |
| `file_rows`, `file_valid` | The tables that satisfy the circuit here are those of the soundness theorems (`RowsW`), and they are valid if their claims are true |
| `built_sized`, `layout_fits`, `claims_fit`, `layout_needed` | In this order: the registry of the folder above takes the slots, ranks and sizes of the registry that the checks run on; each id then folds on the table that these theorems use, and a child's weights keep their row, block, word and selector; if $V^{\circ}$ leaves the weights of the soundness theorems, a child's three claims enter the fold with those theorems' weights, in their order; and the table of 42 bits is not laid out as an initial segment of the table of 54 |

`setup_files` gives a setup for the fields of the files. In `file_instance`, a toy file with two products, no slot and no bit constraint passes `okFile` in the kernel and has two valid tables for one statement. The proof's hashes and its tail are arbitrary functions.

The theorems are about a caller that tests children with this Check, and a prover that runs `Plan.prog` and computes the messages of the proof as the page states. By `file_wi` and `file_unique`, Theorem 9 also covers a prover that fixes any valid table before it draws, and completes it to a table with the properties listed there. In `input_zk` and `input_ledger` the circuits depend on $\tau$. A planted $\tau$ at which the checks fail counts as a failure to make Sim's bases, and in `input_ledger` a uniform one counts as a last step without a valid input. We run the checks at the prototype's $\tau$ and at one planted $\tau$. The theorems on seeded randomness take the seeding as a model with the properties in (D).

Two of the bounds on steps inside the checks are proved here to suffice. The test of keyed BLAKE3 calls reads at most 2,048 words, and the height 4 of its tree holds them (`xof_height` in `StepBounds.lean`). The test that rows follow from op lists substitutes as often as it has solved columns, which leaves nothing to substitute (`twin_count` in `SubstitutionCount.lean`).

## Running the checks

    sh tools/run.sh DIR

This lays out the circuits in the new folder `DIR`, and writes their plans with `plan.py`. [The prototype's tests](../../../../code/zero-knowledge/proof-cycle-node-hiding/prototype/) then write one step of each masked circuit. They also lay the circuits out again around a planted $\tau$, with steps that take the branch to random roots. The three runs of the checks take about an hour of core time.

The app's statements are those of the soundness check. Where two of them hash the same digest, or read the same word of an inner proof's verifier, `InputAdvice.lean` adds a port, and `imp` gets a statement that hands on its child's root.

[The output of `RunInputs`](tools/RunInputs.out) shows all checks true on the twelve masked circuits, and [again at the planted constant](tools/RunInputs-planted.out). In both folders each step of the prototype satisfies its circuit. A test that evaluates the clauses of `Input.Valid` finds its input valid, and its table agrees with the input's on all the words that the program leaves alone. A changed bit in a child's proof makes the input invalid, and each of sixteen changes to a circuit, the registry, the app, the plan or the advice fails a check. [The output of `RunCheck`](tools/RunCheck.out) shows that `okFile` refuses eleven changed copies of `rl` (id 11), and names the part that refuses for ten of them. No part refuses a copy with another $\tau$. The checks run as compiled code, so what the theorems say of these files trusts Lean's compiler and the programs that read the files.
