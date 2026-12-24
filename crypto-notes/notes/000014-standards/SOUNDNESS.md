# Soundness

The library's claims are of two kinds. The first is that each definition in [lean/Standards](lean/Standards/) says what its clause says, apart from the departures in the clause table. Being a claim about reading, it is tested and argued rather than proved. Claims of the second kind are theorems about the definitions, namely what the documents assert of them and their equality with other renderings. Lean's kernel accepts these from its three standard axioms. [con-leche and nanoda](../../tools/lean/README.md#other-kernels), two other implementations of that kernel, accept the theorems that the clause tables name, with three exceptions for con-leche ([T3](#trusted-base)). No proof uses `sorry`, `native_decide` or an axiom of ours, and no definition has fuel, a limit on steps that takes the place of termination.

The main risk is a misreading that no outside source reaches. It is smallest on the inputs that the proofs of equality cover, in the documents of [rank A](DOCUMENTS.md#evidence). It is largest for error paths, limits on lengths, strings that end within a byte, and the documents of ranks C and D. The likeliest remaining faults are conditions and cases in the prose of a clause that the Lean leaves out without a row saying so, [an estimated 80 to 170 of them](#testing-the-tests). Gaps in the copies of the texts and in the errata that were read are a further risk (T1).

## Claims

| Word | Meaning |
|---|---|
| proved | a named theorem that Lean's kernel accepts from `propext`, `Classical.choice` and `Quot.sound` |
| tested | run on some inputs |
| argued | in words, in a row of a table |
| trusted | a text, tool or program whose fault would void a claim (T1 to T6, [below](#trusted-base)) |

`DOC` denotes a document, such as `Fips203`, and `DOC/` its folder in `lean/Standards`. Statements about `DOC.lean` apply equally to `DOC/Requirements.lean`. A *twin* is a faster function called by compiled code in place of a definition; a *second text* is another transcription of a document; a *mutant* is a definition altered in a single place. In `DOC/`, `Lemmas` holds proofs, `Kernel` evaluations in the kernel and `Fast` the twins.

| Claim | Status | Where | Rests on |
|---|---|---|---|
| Each clause in the outline, the list of numbered clauses and steps, has a row. Each step of an algorithm has a comment. Each definition in `DOC.lean` and each theorem under `theorems/` is in a row. | tested by [clauses.py](tools/clauses.py) | `DOC/outline.tsv`, `DOC/clauses.tsv` | T1, T2 |
| A definition says what its clause says | argued, and tested by all that follows | `DOC.lean` | T1 |
| Truncated subtraction, division, default values and the cutting of lists (`take`, `drop`) do no harm | argued, in a row that [Audit.lean](tools/Audit.lean) demands where it finds one | `DOC/clauses.tsv` | |
| The statements in rows of kind *proved* | proved | `DOC/Lemmas`, `DOC/Kernel`, [theorems](theorems/Theorems/) | T3 |
| The fields are Mathlib's. The group laws are those of its Weierstrass curves, by isomorphisms for Montgomery and complete Edwards curves. | proved | [Field](theorems/Theorems/Field.lean), [BinaryField](theorems/Theorems/BinaryField.lean), [Curve](theorems/Theorems/Curve/), [Domain](theorems/Theorems/Domain.lean) | T3 |
| Each twin equals its definition | proved | `DOC/Fast` | T3 |
| The definitions give the expected results of the vectors | tested | [vectors](vectors/) | T4, T5 |
| Equality with verified-garbage, SymCrypt and wychelean, on named inputs | proved | [references](references/) | T3, T6 |
| Agreement with the specifications in Cryptol and F\*, on [the operations listed](references/README.md#specifications-in-other-languages) | tested | [references/run](references/run/) | T5, T6 |
| Equality with second texts, on the inputs that both take | proved | [second](second/) | T3 |
| Each mutant is caught or explained | tested, and argued for the rest | `DOC/survivors.tsv` | T3 to T5 |

Hashes in `DOC/claims.lock` fix the definitions and the statements of the theorems that the tables name, so that a change to either is visible.

## Kinds of evidence

| Kind | What is done | What it is worth |
|---|---|---|
| Published vectors | The examples in the documents, NIST's validation sets (ACVP and the older CAVP), Wycheproof and others run on the compiled definitions. The longest run on the twins, and a few in the kernel. Each folder of [vectors](vectors/) lists its sources and the cases that are left out or adapted. | Strong on the inputs that they reach. They rarely reach limits on lengths, strings that end within a byte, or every error path. |
| Outside implementations | Stored outputs of libraries and, where Python packages or OpenSSL have the algorithm, fresh random inputs at each run. | Wide coverage of ordinary inputs. A library shows common practice, which can be narrower or wider than the text. |
| Outside specifications | [Proofs of equality](references/) with the Lean specifications of verified-garbage, SymCrypt and wychelean. Those in Cryptol and F\* are run on the vectors. | On the inputs that a theorem names, mostly whole bytes and common parameters, a misreading survives only if both sides made it. |
| Theorems | What the text asserts, proved of the definitions. | A misread constant, sign or step tends to falsify an inverse, a group law or a printed table. A reading that is wrong in a consistent way passes. |
| Mutation testing | The type checker, a vector or a proof has to catch each mutant, or a row in the document's `survivors.tsv` explains why none does. | It measures the tests, not the reading. |
| Reading | Rows of the clause tables, the sentences of the texts that state conditions, and whole clauses are read beside the Lean, with planted faults among them. | It estimates what is still wrong, and finds wrong values far more surely than missing conditions. |
| Second texts and models | A [second transcription](second/) is proved equal to the first, and Python models of the text give vectors where no library does. | They catch slips and dropped steps, but are weak evidence against a misreading, which both renderings can share. Many second texts take the same readings of unclear places, and some are [alike in form](DOCUMENTS.md#texts-and-gaps). |

## Trusted base

- **T1, the texts.** The copies and errata in [DOCUMENTS.md](DOCUMENTS.md#texts-and-gaps). All of NIST's 31 publications were compared with their printed pages. For three documents, none of them an RFC, no full list of errata was read.
- **T2, the outlines.** [clauses.py](tools/clauses.py) drafts the outline from the text, and what it misses is added by reading. The check finds gaps in the numbering, but not a clause missing at the end of a sequence, or a sentence within a clause that the Lean passes over.
- **T3, Lean.** One of three kernels (that of Lean 4.34.1, con-leche or nanoda) must be sound. The definitions from Lean's library and Mathlib that the statements name must mean what they should. The two other kernels check every declaration of the modules that the named theorems import. They read an export, in pieces, and so they also rely on [the programs that make it](../../tools/lean/README.md#other-kernels), among them Lean's exporter with a few lines edited. Two evaluations of ML-DSA and a theorem that rests on them, with their lemmas, are too slow for con-leche ([basis.txt](lean/Standards/Fips204/basis.txt)). Lean's kernel alone checks the other modules, such as twins that no theorem imports. One constant that the kernel cannot unfold, `String.Internal.append`, lies under some statements; it occurs only in panic messages.
- **T4, compiled code.** Vectors run through Lean's compiler, its runtime and a C compiler. Twins replace definitions by the attribute `csimp`, which demands a proof of equality. Of the three sets of vectors in `vectors/DOC/sources.tsv`, `short` and `long` also run on the document's plain definitions, with twins used only by imported documents. `fast` runs with the twins only.
- **T5, the runners and converters.** [lean/Run](lean/Run/) maps a line of a vector file to a call and a failed precondition to the result `fail`. The [converters](tools/convert/) read the published files and supply what those files leave to their documentation, for instance Monte Carlo procedures, object identifiers and the place of the bits in a partial byte.
- **T6, outside specifications.** The pinned files, with the edits in `cuts.tsv` and as Lean 4.34.1 reads them, and, for SymCrypt, the Lean library of the Aeneas toolchain, which they import. The bounds on loops and the `while` loops under these theorems are listed [with the references](references/README.md#what-the-theorems-rest-on).

**Loops.** `partial_fixpoint` yields a definition that the kernel treats like any other. Every recursion on a number that the [shared tools](../../tools/lean/README.md#basistxt) find is classified in `DOC/basis.txt` as a count named by the text or as proved to terminate. Two bounds in second texts come with a theorem that they suffice. The limits on sampling and signing that FIPS 203 and 204 permit are separate definitions, related by theorems to the unbounded loops.

## Limitations

- **A common reading.** The definitions, second texts, Python models, converters and theorem statements all originate in this note and can share a misreading. Published vectors, outside implementations, outside specifications and Mathlib are the sources from elsewhere.
- **Added preconditions.** Many texts set no limit on inputs they pass to a hash function or count in a field of fixed width. The definitions then take the limit as a hypothesis, in places slightly stronger than necessary.
- **What is not modelled.** Timing, erasure of secrets, concurrency and most names of errors fall outside the model. State is passed by value. Limits on the use of a key are predicates rather than preconditions of the functions.
- **Termination.** For rejection samplers and searches, the theorems state when the loop ends and what it returns. Neither termination on all inputs nor its probability under real hash functions is proved.
- **Assertions that are not proved.** They include security claims and failure rates, the minimality of the coefficient $A$ of Curve25519 and Curve448, Hasse's bound in general (the orders are proved one curve at a time), and the uniformity of element derivation in RFC 9496.
- **Values from other sources.** The orders and cofactors of BLS12-381, absent from RFC 9380, are proved. P-192, K-163 and B-163 are taken from FIPS 186-4 and secp256k1 from SEC 2.
- **Vectors in the kernel.** They are few and small, since the kernel evaluates strings of bits slowly. Most testing relies on compiled runs.
- **Large cases.** Messages of gigabytes are not hashed; entire LMS and XMSS trees are built up to height 10; limits like $2^{36}$ bytes or $2^{64}$ bits are reached only through types and theorems.

## Testing the tests

**Mutation testing.** [mutate.py](tools/mutate.py) makes one change to `DOC.lean` at a time. It swaps an operator, a short name, a function of like type or a byte order, shifts a constant, drops an operand, a check or an assignment, or fixes a condition. Next it compiles the file and its module in `lean/Run`, runs the short vectors and one set of random ones, and finally builds the proofs. The table counts each mutant under the first step that fails.

<!-- changes -->

| Verdict | Mutants | Share |
| --- | --: | --: |
| type | 109,434 | 55.7% |
| bound | 23,340 | 11.9% |
| vectors | 61,655 | 31.4% |
| theorem | 765 | 0.4% |
| explained | 1,365 | 0.7% |

<!-- end -->

*Type* means that the mutant does not compile, and *bound* that a proof within the definitions fails, as a rule that of an index or a length. These two reveal much about the types and little about the tests. *Theorem* means that the vectors pass and a proof fails, because the change makes its statement false. *Explained* counts the mutants with a row in `survivors.tsv`. Most of these are equivalent to the original, even when a proof script breaks on them. Others time out, for instance because the changed loop fails to terminate, and the row names the theorem that also fails, if there is one. Some narrow a limit that no vector reaches, leaving that limit untested. [changes.tsv](results/changes.tsv) gives the counts per file.

**NIST's ACVP files.** [acvp.sh](tools/acvp.sh) also runs these in full and case by case, so that what the converters skip is counted.

<!-- acvp -->

Of the 136,565 cases in 157 complete files, 129,633 are run and pass.

<!-- end -->

Most of the other cases call for what the library does not provide (TDEA, ANSI X9.31, the randomized hashing of SP 800-106, key confirmation by AES-CCM) or hash gigabytes. The README in each folder of vectors names the rest, along with the cases that run on a part of a function because the file follows a convention of its own. The counts are in [acvp.tsv](results/acvp.tsv). In the total, a file that several documents use is counted once, under the document that runs most of it.

**Reading.** The Lean was read against the texts in three ways, by rows of the clause tables, by sentences and by whole clauses, with faults planted in it each time. The faults found in these readings are corrected in the definitions and tables.

The outcomes for rows are in [reading.tsv](results/reading.tsv). [reading.py](tools/reading.py) draws the rows on the first two lines of the table below at random. As the last line shows, missing conditions are hard to catch this way.

| Rows | Read | Planted faults found | Other faults |
|---|--:|---|---|
| of kind *defined* | 300 | 40 of 40 | no wrong value; 20 rows silent on a condition of the text that the Lean lacked; 37 inexact on the departure |
| of kinds *guidance* and *omitted* | 100 | none planted | 2 inexact |
| that define requirements | 223 | 20 of 20 | one definition wrong in one case; 13 rows inexact, misnamed or lacking a condition |
| with a condition of the clause taken out | 84 | 43 of 84 | |

The sentences are the 13,629 that contain a word like "shall", "should" or "at most", or a range. Looking each up in the Lean ([sentences.tsv](results/sentences.tsv)) showed no wrong value. Of these sentences, 6,049 put no condition on values, 5,208 were enforced, 1,971 were declared in a row as left out or left to the caller, and 401 were missing. Apart from planted ones, the missing sentences fell into 183 groups, each settled by one correction: 119 are defined and 64 stated in their rows. Of the 82 conditions taken out before this reading, 53 were found; of the 67 whose names stood nowhere else in the Lean or the tables, 38.

Last, each text was read twice, clause by clause, next to the Lean and the rows ([clauses.tsv](results/clauses.tsv)). Besides conditions on values, these readings count optional cases, constants, registries, alternative procedures, and preconditions wider or narrower than the text's. They listed 1,616 and 1,776 items; 1,250 of the second list were also in the first. Counted once, with 87 items of the first list merged into others, 737 are defined, 974 stated in their rows, 209 were present and 133 were no gap. Two were wrong values, in a recommendation of RFC 8439 and in the parent hash at the root in RFC 9420. Of 57 items removed in advance, the readings found 49 and 48, 52 between them, and 23 of the 28 among these that the reading of sentences had missed.

An estimated 80 to 170 such items are neither defined nor stated in a row. The lower figure is taken from the overlap of the two lists and undercounts where both readings miss alike; the higher is taken from the planted items. The estimate covers what these readings count. The rates of the reading of sentences suggested 100 to 140 further groups; counting more, the clause readings found over ten times as many items.

**Witnesses.** Hypotheses of the main theorems are shown to be satisfiable, for example by [a key pair and ciphertext of ML-KEM-512](theorems/Theorems/Fips203.lean) within the error bound, [an RSA key with three primes](theorems/Theorems/Rfc8017/Keys.lean), and [keys of HSS](theorems/Theorems/Rfc8554/Hierarchy.lean) for all registered parameters.

**Planted faults.** [controls.sh](tools/controls.sh) plants faults that the audit, the clause check and the runner of vectors must catch. Small changes to the outside specifications (`references/*/mutants`) must each break a proof of equality. The Cryptol and F\* runs start with wrong answers, none of which may pass.

## Reading guide

To judge one document, read [Basic.lean](lean/Standards/Basic.lean) and the modules that the document imports, then `DOC.lean` and, if it exists, `DOC/Requirements.lean` alongside the text, keeping the departures in `clauses.tsv` at hand. Rows of kind *guidance* or *omitted* mark what has no counterpart in Lean. The README in `vectors/DOC` shows what outside sources reach, `lean/Run/DOC.lean` how they are applied, and `survivors.tsv` what every test misses. Also read the statements named in the clause table and the definitions they add. Proofs, twins and lemmas can be skipped.

## Running the checks

| Command | Stages |
|---|---|
| `./check.sh quick [DOC…]` | a search for words such as `sorry` and `axiom`; the build of `lean/`; an audit of axioms and of constants that are partial, opaque, unsafe or compiled to other code without proof; the clause tables; short and random vectors |
| `./check.sh one [DOC…]` | also the vectors for the kernel, the theorems, planted faults, loops against `basis.txt`, statements against `claims.lock`, all vectors, the second text, and a second pass of Lean's kernel over the compiled files |
| `./check.sh full [DOC…]` | the same from a clean build without warnings, the definitions under Lean 4.33.1, and con-leche and nanoda. Without `DOC`, also a check of imports, notation and instances against [the list of those allowed](lean/basis.txt), Forms and references |
| `./check.sh mutants [DOC…]` | mutation testing |
| `references/mutants.sh`, `references/run/run.sh` | changes to the outside specifications, and the runs of Cryptol and F\* |
| `tools/acvp.sh FOLDER [DOC…]` | NIST's ACVP files, case by case; `FOLDER` is `gen-val/json-files` under `VECTORS/sources` |

Without `DOC`, `one` runs on FIPS 202 and the other levels on all documents, and the links and tables of these pages are also checked. `check.sh` follows [the repository's form](../../tools/check/README.md), printing one line per stage and ending with PASS, FAIL or INCOMPLETE. [check-full.txt](results/check-full.txt) is the record of `full` on all documents. It was run in parts, and the other kernels skipped each export identical, by its hash, to one that they had already accepted (`PASSED` names the folder for [`--passed`](../../tools/lean/README.md#other-kernels)).

The note keeps samples of the large files of vectors. [fetch-vectors.py](tools/fetch-vectors.py) fetches the complete files from their public sources into a folder; a run includes them if `VECTORS` names that folder. The counts in the tables come from such runs. The checks on proofs are the repository's [shared tools](../../tools/lean/README.md), whose page states what they do not show.
