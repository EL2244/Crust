import Shared.Algebra.Codes.Dual
import Shared.LinearAlgebra.Subspaces

/-!
# Two bounds on the dimension of a code

The linear algebra of Lemmas 6.3 and 6.5, for any field and any finite set `Ω` of positions.
-/

namespace HyperbolicNonsofic

open Finset LinearCode

variable {F Ω : Type} [Field F] [Fintype Ω]

/-- **Lemma 6.3**, Euler's formula as a fact about three self-dual codes: if they meet in large spaces two at a time,
then all three have a large intersection. -/
theorem euler_inequality {A B C : LinearCode F Ω} (hA : A.dual = A) (hB : B.dual = B) (hC : C.dual = C) :
    2 * (dim (A ⊓ B) + dim (B ⊓ C) + dim (C ⊓ A)) ≤ 4 * dim (A ⊓ B ⊓ C) + Fintype.card Ω := by
  have modular (S T : LinearCode F Ω) : dim (S ⊔ T) + dim (S ⊓ T) = dim S + dim T :=
    Submodule.finrank_sup_add_finrank_inf_eq S T
  have half {S : LinearCode F Ω} (h : S.dual = S) : 2 * dim S = Fintype.card Ω := by
    rw [← dim_add_dim_dual S, h, two_mul]
  -- The part of `C` inside `A + B` contains both `B ∩ C` and `C ∩ A`.
  have inside : dim (B ⊓ C) + dim (C ⊓ A) ≤ dim ((A ⊔ B) ⊓ C) + dim (A ⊓ B ⊓ C) := by
    rw [← modular]
    exact add_le_add
      (Submodule.finrank_mono (sup_le (inf_le_inf_right _ le_sup_right) (le_inf (inf_le_right.trans le_sup_left)
        inf_le_left)))
      (Submodule.finrank_mono fun _ h => ⟨⟨h.2.2, h.1.1⟩, h.1.2⟩)
  -- The sum of the three codes is the orthogonal complement of their intersection.
  have duality : dim (A ⊔ B ⊔ C) + dim (A ⊓ B ⊓ C) = Fintype.card Ω := by
    rw [← dim_add_dim_dual (A ⊔ B ⊔ C), dual_sup, dual_sup, hA, hB, hC]
  linarith [modular A B, modular (A ⊔ B) C, half hA, half hB, half hC]

/-- Suppose that a codeword is determined by its values on `S`, and that the codewords that vanish on `D` are in the
radical of the dot product over `S`. Then the code has at most half the dimension of `F^S`, up to `#D / 2`. -/
theorem two_mul_dim_le_of_radical {C : LinearCode F Ω} {S D : Finset Ω}
    (determined : ∀ f ∈ C, (∀ ω ∈ S, f ω = 0) → f = 0)
    (radical : ∀ f ∈ C, ∀ f' ∈ C, (∀ ω ∈ D, f' ω = 0) → ∑ ω ∈ S, f ω * f' ω = 0) : 2 * dim C ≤ #S + #D := by
  have faithful {R : LinearCode F Ω} (hR : R ≤ C) : dim (R.restrict (Subtype.val : S → Ω)) = dim R := by
    have : dim (R.vanishingOn (Set.range (Subtype.val : S → Ω))) = 0 :=
      Submodule.finrank_eq_zero.2 <| (Submodule.eq_bot_iff _).2 fun f hf =>
        determined f (hR hf.1) fun ω hω => hf.2 ω ⟨⟨ω, hω⟩, rfl⟩
    rw [← dim_restrict_add_dim_vanishingOn R (Subtype.val : S → Ω), this, add_zero]
  have orthogonal : dim ((C.vanishingOn D).restrict (Subtype.val : S → Ω)) ≤
      dim (C.restrict (Subtype.val : S → Ω)).dual := Submodule.finrank_mono <| by
    rintro _ ⟨f', hf', rfl⟩ _ ⟨f, hf, rfl⟩
    exact (sum_coe_sort S fun ω => f ω * f' ω).trans (radical f hf f' hf'.1 hf'.2)
  linarith [dim_add_dim_dual (C.restrict (Subtype.val : S → Ω)), Fintype.card_coe S, faithful le_rfl,
    faithful (C.vanishingOn_le D), dim_le_dim_vanishingOn_add C D]

end HyperbolicNonsofic
