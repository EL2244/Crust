import DegreeFalls.Guessing.Certificate.Tables

/-!
# The kernel repeats the runs with large groups

Each run is a theorem of its own, since the kernel keeps all intermediate results until a theorem ends.
-/

namespace DegreeFalls.MinRank.Certificate

theorem check_large₀ : largeRuns[0].check := by decide +kernel
theorem check_large₁ : largeRuns[1].check := by decide +kernel
theorem check_large₂ : largeRuns[2].check := by decide +kernel
theorem check_large₃ : largeRuns[3].check := by decide +kernel
theorem check_large₄ : largeRuns[4].check := by decide +kernel
theorem check_large₅ : largeRuns[5].check := by decide +kernel
theorem check_large₆ : largeRuns[6].check := by decide +kernel

theorem check_largeRuns : ∀ run ∈ largeRuns, run.check :=
  List.forall_iff_forall_mem.1 ⟨check_large₀, check_large₁, check_large₂, check_large₃, check_large₄,
    check_large₅, check_large₆⟩

end DegreeFalls.MinRank.Certificate
