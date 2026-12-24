import LowDegreeSharing.Definitions
import LowDegreeSharing.Tightness.Encodings
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# From encodings to perfect schemes
-/

namespace LowDegreeSharing

open Function Real

section
variable {S G V : Type} [Finite G] [Nonempty G] {view : S → G → V}

theorem Reveals.of_determined [Nonempty S] (h : ∀ s r s' r', view s r = view s' r' → s = s') : Reveals view 0 := by
  refine ⟨fun v => (invFun (uncurry view) v).1, fun s => ?_⟩
  rw [sub_zero, Law.pr_eq_one _ fun r => h _ _ s r (invFun_eq (f := uncurry view) ⟨(s, r), rfl⟩)]

theorem Hides.of_permutation (h : ∀ s s', ∃ σ : G → G, Injective σ ∧ ∀ r, view s' (σ r) = view s r) : Hides view 0 := by
  intro s s'
  obtain ⟨σ, injective, same⟩ := h s s'
  rw [← law_congr same, law_comp (law_bijective (Finite.injective_iff_bijective.1 injective)), statDist_self]

end

/-- Give each party all the wires, with zeros in place of those that belong to others. -/
theorem Separable.exists_scheme {n d size : ℕ} {Γ : AccessStructure n}
    (h : Separable d {A | Γ.Authorizes A} {B | ¬Γ.Authorizes B} size) :
    ∃ P : Scheme n, P.IsJointlyPolynomial Bit d ∧ P.Realizes Γ 0 0 ∧ P.size ≤ n * size := by
  classical
  obtain ⟨W, _, E, owner, short, yes, no⟩ := h
  let P : Scheme n :=
    { Secret := Bit
      Randomness := E.Var → Bit
      Share _ := W → Bit
      deal s r i w := if ∀ j ∈ owner w, j = i then E.wire w s r else 0 }
  refine ⟨P, ?_, ⟨fun A hA => .of_determined fun s r s' r' same => ?_, fun B hB => .of_permutation fun s s' => ?_⟩, ?_⟩
  · obtain ⟨m, ⟨vars⟩⟩ := Finite.exists_equiv_fin E.Var
    obtain ⟨ℓ, ⟨wires⟩⟩ := Finite.exists_equiv_fin W
    refine ⟨.refl _, ⟨m, fun _ => ℓ, vars.symm.arrowCongr (.refl Bit), fun _ => wires.arrowCongr (.refl Bit)⟩, fun i j => ?_⟩
    show HasDegreeLE (fun x : Option (Fin m) → Bit =>
      if ∀ k ∈ owner (wires.symm j), k = i then E.wire (wires.symm j) (x none) fun k => x (some (vars k)) else 0) d
    split_ifs
    · exact (E.degree _).comp_affine (g := fun (x : Option (Fin m) → Bit) k => x (k.map vars)) fun _ => hasDegreeLE_apply _
    · exact .const 0
  · refine yes A hA s r s' r' fun w hw => ?_
    -- An authorized coalition is not empty, so it also has the public wires.
    obtain ⟨i, hi, holds⟩ : ∃ i ∈ A, ∀ j ∈ owner w, j = i := by
      cases own : owner w with
      | none => simpa [Finset.Nonempty] using Finset.nonempty_iff_ne_empty.2 fun empty : A = ∅ => Γ.not_empty (empty ▸ hA)
      | some i => exact ⟨i, hw i own, by simp⟩
    exact (ite_eq_left holds).symm.trans ((congrFun (congrFun same ⟨i, hi⟩) w).trans (ite_eq_left holds))
  · obtain ⟨σ, injective, same⟩ := no B hB s s'
    refine ⟨σ, injective, fun r => funext fun i => funext fun w => ?_⟩
    exact ite_congr rfl (fun holds => same r w fun j hj => holds j hj ▸ i.2) fun _ => rfl
  · have each (i) : logb 2 (Nat.card (P.Share i)) ≤ size := by
      rw [show Nat.card (P.Share i) = 2 ^ Nat.card W from Nat.card_fun.trans (by rw [Nat.card_zmod])]
      simpa [logb_two_two_pow] using short
    exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => each i).trans_eq (by simp)

end LowDegreeSharing
