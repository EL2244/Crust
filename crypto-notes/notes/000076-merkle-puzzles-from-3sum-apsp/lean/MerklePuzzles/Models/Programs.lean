import MerklePuzzles.Models.Programs.ToMachine
import MerklePuzzles.Models.Programs.FromMachine

/-!
# The model `programs` measures time on the word RAM

A routine of the model is a machine (`ToMachine`), and a machine is a routine of the model (`FromMachine`).
-/

namespace MerklePuzzles
open Programs

variable [Scale]

theorem KnownLength.limit {m : ℕ → ℕ} {a : ℝ} (h : @KnownLength _ programs m a) : Limit m a :=
  letI := programs
  RunsAsProgram.limit h.runs h.grows

/-- Cost in the model and time on the word RAM agree up to `n ^ o(1)`. -/
theorem programs_measures : @Measures _ programs (InTime scale) :=
  letI := programs
  { cost := fun hX hY ⟨_, _, hr, hF, realizes⟩ lt =>
      inTime_of_routine hX.limit hY.limit hr.limit (RunsAsProgram.timed hF) lt realizes
    realized := fun hX _ h ht late =>
      let ⟨r, F, hr, hF, realizes⟩ := exists_routine hX.limit ht.limit h late
      ⟨r, F, ⟨RunsAsProgram.of_number hr.timed, hr.grows⟩, hF, realizes⟩ }

end MerklePuzzles
