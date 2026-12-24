import Shared.Probability.Uniform

/-! # Splitting a secret into random shares -/

noncomputable section

namespace KRW

open Finset

variable {κ A : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [AddCommGroup A] [Finite A]

/-- The tuples whose sum is zero. -/
abbrev ZeroSum (κ A : Type) [Fintype κ] [AddCommGroup A] : Type := {σ : κ → A // ∑ i, σ i = 0}

instance {κ A : Type} [Fintype κ] [AddCommGroup A] : Nonempty (ZeroSum κ A) := ⟨0, by simp⟩

/-- The uniform law on the tuples whose sum is `s`. -/
def sharing (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (s : A) : Law (κ → A) :=
  law fun σ : ZeroSum κ A => σ.1 + Pi.single (Classical.arbitrary κ) s

theorem sum_of_mem_sharing {s : A} {σ : κ → A} (h : σ ∈ (sharing κ s).support) : ∑ i, σ i = s := by
  obtain ⟨σ, rfl⟩ := mem_support_law.1 h
  simp [sum_add_distrib, σ.2]

/-- The secret can be put into any one share, so that all the others are chosen without knowing it. -/
theorem sharing_eq (j : κ) (s : A) : sharing κ s = law fun σ : ZeroSum κ A => σ.1 + Pi.single j s := by
  let move : κ → A := Pi.single j s - Pi.single (Classical.arbitrary κ) s
  have zero : ∑ i, move i = 0 := by simp [move, sum_sub_distrib]
  let e : ZeroSum κ A ≃ ZeroSum κ A := (Equiv.addRight move).subtypeEquiv fun σ => by
    change _ ↔ ∑ i, (σ i + move i) = 0
    rw [sum_add_distrib, zero, add_zero]
  refine (law_equiv e _).symm.trans (law_congr fun σ => ?_)
  change σ.1 + (Pi.single j s - Pi.single (Classical.arbitrary κ) s) + _ = _
  abel

end KRW
