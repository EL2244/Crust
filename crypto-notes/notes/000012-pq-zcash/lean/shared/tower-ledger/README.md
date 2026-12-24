# The top of the tower

In [the proof tower](../../../notes/recursion/short-proof-tower.md), batch proofs verify wallet proofs, and a top proof verifies the batches against a public list of statements. Here the top matches that list as a multiset in two *lanes*, one for value and one for spend authority. A value statement may use any listed anchor (a digest of a past ledger state). Each module has a namesake in [recursive-ledger](../recursive-ledger/README.md), for a top that reads each statement's lane from the list and bounds the index of its anchor. A build takes the module from the first folder that [builds.txt](../../builds.txt) lists for it.

- `msort_safe`, `safeMS`: the multiset match, and the top built on it, are round-by-round sound.
- `clientL`, `lift_law`: the top's constraints make the batch verifier accept, and tie each value statement to a listed anchor.
- `finBytes`: top, batch and wallet proofs each extract against classical attackers with $Q\le 2^{129}$ queries, when that level's hash is ideal, except with probability of order $Q/2^{132}+Q^2/2^{256}$. The bounds reach 1 near $2^{128}$ queries. The largest is for wallet proofs, about $2Q/2^{132}+\frac{3}{2}Q^2/2^{256}$ when the two lanes are charged separately, as on the main circuit file; `FTwoLanes.Fin` lowers its second term to $\frac{5}{6}Q^2/2^{256}$. `Im.ok_all` derives from the mechanical check the conditions on the formats that this uses. `chainTop` only composes the three steps, assuming that each succeeds on the real calls.
- `hideS`, `bdS`: up to the first commitment level, two honest witnesses for one list give each released transcript of the top the same probability.

The circuit files enter through [mechanical checks](../../../notes/systems/proof-tower-machine-checks.md), which the theorems take as hypotheses, and which [compiled code](../../../code/systems/proof-tower-machine-checks/) evaluates on our files. Extractors are defined by choice, with no bound on their running time.
