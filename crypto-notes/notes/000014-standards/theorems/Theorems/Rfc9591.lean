import Standards.Rfc9591.Kernel
import Theorems.Rfc9591.Random
import Theorems.Rfc9591.Weierstrass

/-! RFC 9591: the hypotheses of the theorems on the protocol can be met. -/
namespace Standards.Rfc9591
open Ed25519

/-- E.1 is a run with two of three participants. -/
theorem Run.witness : ∃ s a ht L msg z₁ z₃, Run suite (MIN := 2) (MAX := 3) s a ht L msg [z₁, z₃] := by
  have := Kernel.example_E1.2
  simp only [Kernel.E1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.dite_none_left_eq_some] at this
  obtain ⟨s, -, a, -, ⟨n₁, c₁⟩, e₁, ⟨n₃, c₃⟩, e₃, asc, z₁, s₁, z₃, s₃, -⟩ := this
  rw [← Kernel.example_E1.1]
  exact ⟨s, #v[a], by decide +kernel, ⟨_, not_not.1 asc⟩, _, z₁, z₃, ⟨le_rfl, Nat.le_succ 2⟩,
    .cons ⟨_, _, _, n₁, Vector.getElem_mem _, e₁, s₁⟩ (.cons ⟨_, _, _, n₃, Vector.getElem_mem _, e₃, s₃⟩ .nil)⟩

end Standards.Rfc9591
