import DegreeFalls.Guessing.Certificate.Tables

/-!
# The kernel repeats the runs with small groups

Each run is a theorem of its own, since the kernel keeps all intermediate results until a theorem ends.
-/

namespace DegreeFalls.MinRank.Certificate

theorem check_small₀ : smallRuns[0].check := by decide +kernel
theorem check_small₁ : smallRuns[1].check := by decide +kernel
theorem check_small₂ : smallRuns[2].check := by decide +kernel
theorem check_small₃ : smallRuns[3].check := by decide +kernel
theorem check_small₄ : smallRuns[4].check := by decide +kernel
theorem check_small₅ : smallRuns[5].check := by decide +kernel
theorem check_small₆ : smallRuns[6].check := by decide +kernel
theorem check_small₇ : smallRuns[7].check := by decide +kernel
theorem check_small₈ : smallRuns[8].check := by decide +kernel

theorem check_smallRuns : ∀ run ∈ smallRuns, run.check :=
  List.forall_iff_forall_mem.1 ⟨check_small₀, check_small₁, check_small₂, check_small₃, check_small₄,
    check_small₅, check_small₆, check_small₇, check_small₈⟩

end DegreeFalls.MinRank.Certificate
