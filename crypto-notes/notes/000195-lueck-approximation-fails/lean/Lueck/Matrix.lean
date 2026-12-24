import Lueck.Background.PolynomialFunctions
import Lueck.Groups.Walks
import Lueck.Nullity.Basic

/-!
# Lemma 3.1: the solutions are the kernel of the matrix

A vector in the kernel lists the coefficients of a polynomial on every line of the cover, and the equations say that
every point gets the same value from its column as from its row.
-/

noncomputable section

open Module

namespace Lueck.Setting

variable {S : Setting}

/-- The polynomial that the unknowns `Z` put on the copy `g` of the line `l`. -/
abbrev line {Q : Type} (Z : S.Unknown → Q → S.F) (l : S.F ⊕ S.F) (g : Q) : S.F → S.F := ofCoeffs fun k => Z (l, k) g

theorem eq_zero_of_line {Q : Type} {Z : S.Unknown → Q → S.F} (h : ∀ l g t, line Z l g t = 0) : Z = 0 :=
  funext₂ fun (l, k) g => congrFun (eq_zero_of_ofCoeffs d_lt_card fun t _ => h l g t) k

/-- The equations (3.1). -/
theorem mem_kernel_M {N : Subgroup S.H} [N.Normal] {Z : S.Unknown → S.H ⧸ N → S.F} :
    Z ∈ kernel S.M N ↔ ∀ a b g, line Z (.inr a) g b = line Z (.inl b) (g * S.γ a b) a := by
  rw [mem_kernel, Prod.forall]
  refine forall₃_congr fun a b g => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_eq_single b fun b' h => by simp [M, h],
    Fintype.sum_eq_single a fun a' h => by simp [M, h], eq_comm (a := line ..)]
  simp [M, ofCoeffs_apply, neg_add_eq_zero]

variable (N : Subgroup S.G) [N.Normal]

/-- The sheets of the cover `G ⧸ N`, identified with its points above the origin. -/
def sheet : S.H ⧸ N.subgroupOf S.H →* S.G ⧸ N := QuotientGroup.map _ N S.H.subtype le_rfl

theorem sheet_mk (g : S.H) : sheet N g = g.val := rfl

theorem sheet_mul_γ (g : S.H ⧸ N.subgroupOf S.H) (a b : S.F) :
    sheet N (g * S.γ a b) * S.u₂ b * S.u₁ a = sheet N g * S.u₁ a * S.u₂ b := by
  simp only [map_mul, sheet_mk, mul_assoc (sheet N g), ← QuotientGroup.mk_mul, γ_mul]

variable {N}

/-- Every point is reached from exactly one sheet by a step along a row and then a step along a column. -/
theorem bijective_point (hN : N ≤ S.H) :
    Function.Bijective fun (z : (S.H ⧸ N.subgroupOf S.H) × S.F × S.F) => sheet N z.1 * S.u₁ z.2.1 * S.u₂ z.2.2 := by
  refine ⟨fun (g, a, b) (g', a', b') e => ?_, QuotientGroup.forall_mk.2 fun g => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g'
    have closed := mem_H.1 (hN (QuotientGroup.eq (a := g.val * S.u₁ a * S.u₂ b) (b := g'.val * S.u₁ a' * S.u₂ b').1 e))
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa [neg_add_eq_zero] using closed
    have same : (g.val : S.G ⧸ N) = g'.val := mul_right_cancel (mul_right_cancel e)
    exact Prod.ext (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1 same))) rfl
  · exact ⟨((⟨g * (S.u₂ (y g))⁻¹ * (S.u₁ (x g))⁻¹, by simp [mem_H]⟩ : S.H), x g, y g), by simp [sheet_mk]⟩

theorem finrank_solutions (hN : N ≤ S.H) : finrank S.F (S.solutions N) = nullity S.M (N.subgroupOf S.H) := by
  let point := Equiv.ofBijective _ (bijective_point hN)
  let value : kernel S.M (N.subgroupOf S.H) →ₗ[S.F] S.G ⧸ N → S.F :=
    { toFun Z z := line Z.1 (.inr (point.symm z).2.1) (point.symm z).1 (point.symm z).2.2
      map_add' _ _ := funext fun _ => congrFun (ofCoeffs.map_add _ _) _
      map_smul' _ _ := funext fun _ => congrFun (ofCoeffs.map_smul _ _) _ }
  have column (Z g a b) : value Z (sheet N g * S.u₁ a * S.u₂ b) = line Z.1 (.inr a) g b :=
    congrArg (fun z => line Z.1 (.inr z.2.1) z.1 z.2.2) (point.symm_apply_apply (g, a, b))
  have row (Z g a b) : value Z (sheet N g * S.u₂ b * S.u₁ a) = line Z.1 (.inl b) g a := by
    rw [← inv_mul_cancel_right g (S.γ a b), sheet_mul_γ, column, mem_kernel_M.1 Z.2]
  have injective : Function.Injective value := by
    refine (injective_iff_map_eq_zero _).2 fun Z hZ => Subtype.ext (eq_zero_of_line ?_)
    rintro (b | a) g t
    · rw [← row, hZ]; rfl
    · rw [← column, hZ]; rfl
  suffices S.solutions N = LinearMap.range value by rw [this]; exact LinearMap.finrank_range_of_inj injective
  refine le_antisymm (fun f hf => ?_) ?_
  · choose X hX using fun g => degreeAtMost.exists_coeffs (hf g).1
    choose Y hY using fun g => degreeAtMost.exists_coeffs (hf g).2
    let Z : S.Unknown → S.H ⧸ N.subgroupOf S.H → S.F
      | (.inl b, k), g => X (sheet N g * S.u₂ b) k
      | (.inr a, k), g => Y (sheet N g * S.u₁ a) k
    refine ⟨⟨Z, mem_kernel_M.2 fun a b g => ?_⟩, funext (point.surjective.forall.2 fun (g, a, b) => ?_)⟩
    · show ofCoeffs (Y _) b = ofCoeffs (X _) a
      simp only [hX, hY, sheet_mul_γ]
    · exact (column _ g a b).trans (congrFun (hY _) b)
  · rintro _ ⟨Z, rfl⟩ z
    obtain ⟨⟨g, a, b⟩, rfl⟩ := (bijective_point hN).2 z
    constructor
    · simpa only [← row, u₁_add, QuotientGroup.mk_mul, ← mul_assoc, sheet_mul_γ] using
        degreeAtMost.translate (f := line Z.1 (.inl b) (g * S.γ a b)) (ofCoeffs_mem _) a
    · simpa only [← column, u₂_add, QuotientGroup.mk_mul, ← mul_assoc] using
        degreeAtMost.translate (f := line Z.1 (.inr a) g) (ofCoeffs_mem _) b

/-- **Lemma 3.1.** -/
theorem ν_eq (hN : N ≤ S.H) : S.ν N = normalizedNullity S.M (N.subgroupOf S.H) := by
  rw [ν, finrank_solutions hN]; rfl

end Lueck.Setting
