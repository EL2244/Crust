import LinearLength.Attacks.Tests
import LinearLength.Lists

/-! # The attacks on the scheme's lists keep one equation from each block, always in the same three parts -/

noncomputable section

namespace LinearLength
open Complexity Real

variable {η : ℝ} {θ : Directions η} {H : ℕ → Triples}

/-- Either list contains the triples of some three parts. -/
theorem exists_parts (mem : H ∈ schemeLists θ) : ∃ p, ∀ m, IsSubsystem ((blocks θ m).select p) (H m) := by
  obtain rfl | rfl := mem
  · exact ⟨_, fun m => (blocks θ m).isSubsystem_select (pattern := cornerTriple) _ 0⟩
  · exact ⟨_, fun m => (blocks θ m).isSubsystem_select (pattern := lineTriple) _ (.inl 0)⟩

/-- So tests for any three parts make the problem easy on both lists. -/
theorem easy_of_select {K : Type} [Field K] [Finite K] [Bits K] {κ : Law K} (mem : H ∈ schemeLists θ) {c : ℕ} {a : ℝ}
    (pos : 0 < a)
    (tests : ∀ p m, HasTest ((blocks θ m).select p) κ η (((blocks θ m).M + 2) ^ c) (exp (-(a * (blocks θ m).M)))) :
    Easy H κ η :=
  let ⟨p, subsystem⟩ := exists_parts mem
  .of_tests (Blocks.tendsto_M θ) (M_schemeLists mem) pos fun m => (tests p m).of_subsystem (subsystem m)

end LinearLength
