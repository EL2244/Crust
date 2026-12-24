import QuantumIdealCipher.Chains.Universe
import QuantumIdealCipher.Chains.Recovery
import QuantumIdealCipher.Chains.Rank

/-! # Databases on formal variables

This folder corresponds to Sections 10 and 11, on adding and removing entries, and to Lemma 14.1. It treats both
constructions at once (Appendix A). No amplitudes and no circuits occur in it.

The setting is fixed round functions `F` on a space of formal sums, generic apart from finitely many entries. While the
attacker knows the subspace `K`, the real world keeps the table `F.held K` and the simulator keeps `ideal F K`. Both are
functions of `K`, which is the paper's rule that the memory must not show how she came to know it.

| Files | What they show |
|-|-|
| `Network`, `Cycles`, `Arcs`, `Subspaces` | The vocabulary: coordinates, cycles, arcs, windows, generated sets. |
| `Presentations` | What it means for a database to account for `F`, and the definition of `ideal`. |
| `Freeness` | Everything beyond a database is fresh. |
| `Windows`, `Extensions`, `Closure` | With the threshold four, completing chains stops. |
| `Unravel`, `FreeCoordinates` | With thirteen rounds, two ways of undoing a completion agree. |
| `Descent`, `Reductions`, `Stripping` | Normal forms exist, and lie in every closed presentation. |
| `LeastMembers` | So each world has a least database: `Generic.exists_real`, `Generic.exists_ideal`. |
| `Universe` | Every real table arises from some generic `F`: `exists_generic`. |
| `Fresh` | The simulator may draw what it does not find: `Generic.chain_fresh`. |
| `Probes`, `Leaves`, `Detaching`, `Recovery` | It can find its old table again: `Generic.recover`. |
| `Good`, `Counting`, `Waves`, `Size` | Its table stays small: `Generic.fitsIn`. |
| `Rank` | It does so whatever is asked of the cipher: `Generic.rank_of_learn`. | -/
