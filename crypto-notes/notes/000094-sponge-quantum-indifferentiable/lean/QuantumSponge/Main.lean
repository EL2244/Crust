import QuantumSponge.Hashing.Paths
import QuantumSponge.Hashing.Functions
import QuantumSponge.Attack.Tightness
import QuantumSponge.Games.Composition
import QuantumSponge.Games.EfficientComposition
import QuantumSponge.Games.Numbers
import QuantumSponge.Sanity
import Shared.Quantum.Permutation.Families

/-! # The sponge is a random oracle up to the quantum collision attack

This module gathers the proofs of everything in Statements.lean. The main theorem takes five steps.

1. **Write the permutation as databases.** Kim's embedding turns the uniform superposition of all permutations, after `t` queries,
   into a superposition of databases with at most `t` entries (`IdealOracle.exists_permutation_embedding`, in the shared library).
2. **File each state under its path.** In a database a state is written twice, as an output and inside the next input. Filed by
   paths it is written once, and the table is the database of a random oracle (`Setting.file`). This gives a map Γ from the real
   world to the ideal one, which does not increase norms (`Setting.norm_Γ_le`).
3. **Read off the simulator.** It finds the inner part of a query in the table, and answers from a neighboring path
   (`Setting.simulator`). Γ matches its answers with the permutation's unless two inner parts agree by accident, which has an
   amplitude of about √(q / 2^c) (`Setting.tracks_call`, and `Setting.ReadsPath.tracks` for hash queries).
4. **Add up the errors** over the `q` queries (`World.hybrid`). This is the theorem without padding, `Setting.withinBounds` and Hashing/Paths.lean.
5. **Pad.** A hash function shows only some bits of some paths, and the simulator samples the rest (`Scheme.simulates`).

Steps 2 to 5 are carried out once, for any iterated construction over a permutation or a function. So the sponge (Hashing/Sponge.lean),
the functions of SHA-3 (Hashing/MultiRate.lean) and Merkle–Damgård (Hashing/Functions.lean) are short instances.

The collision attack is in Attack/, the composition theorem in Games/, and the simulator's circuit in Circuit/. -/

namespace QuantumSponge

theorem table : Table := table_of_sponge sponge_is_indifferentiable

end QuantumSponge
