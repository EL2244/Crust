# Lean for the test of the tower's circuits

These files state the theorems of [A verified test of what a proof tower's circuits say](../../../notes/systems/proof-tower-machine-checks.md), and derive them from the modules in `lean/shared`. The test, `imageBase`, is a Boolean function of the tower's circuit files (one byte string `m`), their digest and untrusted advice. The theorems say what follows when it returns true.

| On the page | Lean names | File in `TowerChecks` |
|-|-|-|
| What the Assumption implies | `tests`, `has_top`; `pin_eq` | `ImageTest.lean`; `CoinFreeTower.lean` |
| Theorem 1(a), (b): tables of block and batch proofs decode to lower proofs that pass | `top_decodes`, `batch_decodes`; `item_hash` | `CoinFreeTower.lean`; `LeafCircuits.lean` |
| Theorem 1(c) to (e): tables of wallet and history proofs decode to witnesses | `rowsS`, `rowsV`, `fill_own`, `rowsH`; `joined`, `fin_nf` | `LeafCircuits.lean`; `PlainFromModel.lean` |
| Theorem 2: the checks run protocols that are sound round by round | `top_verifier`, `batch_verifier`, `leaf_verifier`; `leaf_long` | `VerifierChecks.lean`; `CoinFreeTower.lean` |
| Theorem 3: the history proof | `rowsB`; `safeH` | `LeafCircuits.lean`; `HistoryProof.lean` |
| Proposition: statements that pass the circuits' own checks have tables | `fullS`, `fullV`; `fullH` | `LeafCircuits.lean`; `HistoryProof.lean` |
| Members of the statements and of the history relation | `member`, `memberS`, `memberRd` | `HistoryProof.lean` |
| The tests of levels, which bound the error of the spot checks, in the kernel for the listed block and batch formats | `tops_pass`, `batch_passes`; `top_test`, `batch_listed` | `Levels.lean` |
| Appendix B: the statements | `SOk`, `VOut`, `Reads` | `PlainStatements.lean` |

[PlainStatements.lean](TowerChecks/PlainStatements.lean) is the place to start. It has definitions only.

Except in `rowsH`, `joined`, `fin_nf` and `HistoryProof.lean`, the theorems assume that the test returns true at the ledger parameters `c4`. In addition, `top_verifier` assumes a flag in the block proof's format. [The programs that run the test](../../../code/systems/proof-tower-machine-checks/) produce circuit files and advice satisfying both, as evaluated by compiled code. Decoded proofs come in the long form that the circuit above takes as input, extractors are defined using choice and carry no bound on running time, and the digests of files and formats are constants. These limits are explained in Section 5 of the page.

## Names

| In Lean | On the page |
|-|-|
| image; pin | circuit files; circuit digest |
| top; leaf | block proof; wallet proof |
| child | a proof that another proof verifies |
| the namespaces `HiddenChild`, `HiddenVerifierText`, `HiddenFolds` and `ChildWeights` | the history proof, which is hidden in the witness of the wallet proof that verifies it |
| client; row | copy; constraint |
| coin, as in `CoinFreeTower` | a verifier's challenge, never a note |
| text; tree | routine; protocol |

The side test `tie` of Section 7 is defined in [the shared library](../../shared/recursive-ledger/TowerBytes/ReleaseTest.lean).

## Listing the trusted text

[TextListing/Closure.lean](TextListing/Closure.lean) prints the definitions that the theorems' statements unfold to, which is the text that a reader has to check. Its arguments are the source roots joined by colons, the top module (`TowerChecks.HistoryProof`), an output file, and then the lines of [tools/groups.txt](tools/groups.txt).

Run these commands from the `lean` folder:

    U=systems/proof-tower-machine-checks
    python3 build.py $U
    python3 build.py --run $U/TextListing/Closure.lean $(grep "^$U " builds.txt | tr -d '|' | tr -s ' ' :) \
        TowerChecks.HistoryProof trusted.txt $(cat $U/tools/groups.txt)

Each of those lines has the form `label=names-stops`. The tool starts from the names, and does not unfold the stops, which are optional. A group whose label begins with `#` is counted but not written out.
