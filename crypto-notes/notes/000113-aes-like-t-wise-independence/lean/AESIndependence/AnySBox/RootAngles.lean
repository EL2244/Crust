import AESIndependence.AnySBox.Roots
import AESIndependence.Angles.Families
import AESIndependence.Word.OppositeRoots

/-!
# The root subgroups and the linear maps of the words

The three groups `X₊`, `X₋` and `K` are pairwise almost at right angles, and they generate the linear group of the
column. So a vector that `K` fixes, and that the linear group averages to zero, is far from being fixed by
`X = ⟨X₊, X₋⟩`. This is Lemma 11.2(c), and we deduce part (b) from it.

The bounds are written in terms of any `r ≤ √q`, so that they hold for all larger words as well.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv

variable {ι F E : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Covers.cosLE {B : Set ((ι → F) → ι → F)} {I : Set ι} {p : ℝ} (h : Covers B (across F I) (1 - p))
    (inside : adding B ≤ adding (across F I)) (hp : 0 ≤ p) :
    CosLE (wordwise ι F ⊔ adding B) (wordwise ι F) (adding B) √p := by
  refine .of_sq_norm_avg_le le_sup_left le_sup_right (Real.sqrt_nonneg p) fun ρ f hf h0 => ?_
  have zero : ρ.avg (adding (across F I)) f = 0 := by
    rw [← hf.avg_eq, ← ρ.avg_sup wordwise_normalizes,
      ← ρ.avg_avg_of_ge (sup_le le_sup_right (inside.trans le_sup_left)), h0, map_zero]
  have far := h ρ f hf
  rw [zero, sub_zero, (ρ.isProjection _).sq_norm_sub] at far
  rw [Real.sq_sqrt hp]
  linarith

namespace Roots

variable [CharP F 2] (R : Roots ι F)

/-- **Lemma 11.1(a).** If `ψ v ≠ 0`, the two root subgroups generate `SL₂`. Otherwise they are the two steps of the
toy. -/
theorem cos_plus_minus : CosLE (R.plus ⊔ R.minus) R.plus R.minus (√(Fintype.card F : ℝ))⁻¹ := by
  have v_zero : LinearMap.proj (R := F) (φ := fun _ => F) R.o R.v = 0 := R.v_zero
  obtain flat | ne := eq_or_ne (R.ψ R.v) 0
  swap
  · exact cos_opposite_roots (by simp) v_zero R.ψ_zero ne
      (fun g => (mem_adding_multiples R.ψ_zero).trans (exists_congr fun c => eq_comm.trans Equiv.ext_iff))
      fun g => (mem_adding_multiples v_zero).trans (exists_congr fun c => eq_comm.trans Equiv.ext_iff)
  let N : Involutions (F × F) (Perm (ι → F)) :=
    ⟨fun c => root (c.1 • Pi.single R.o 1 + c.2 • R.v) R.ψ (by simp [R.ψ_zero, flat]) 1,
      fun c d => by ext x i; simp [root_apply, R.ψ_zero, flat]; ring,
      fun c => Prod.ext (CharTwo.add_self_eq_zero c.1) (CharTwo.add_self_eq_zero c.2)⟩
  rw [← Real.sqrt_inv, ← one_div, ← Nat.card_eq_fintype_card]
  refine Spreads.cosLE <| .of_characters N (unif F) (root _ _ R.ψ_zero) (root _ _ v_zero) (fun s t => (t, -s * t))
    (fun _ => mem_adding_multiples _) (fun _ => mem_adding_multiples _) (fun s t => ?_) fun χ ⟨s₀, t₀, ne⟩ => ?_
  · ext x i
    simp [N, root_apply, flat, R.v_zero]
    ring
  -- A character of the plane that vanishes on two of its lines is trivial.
  refine pr_le_of_translates Equiv.addRight fun z s s' (h : ∀ t, χ (t, -(z + s) * t) = 0)
    (h' : ∀ t, χ (t, -(z + s') * t) = 0) => by_contra fun different => ne ?_
  obtain ⟨t, ht⟩ : ∃ t, t * (s - s') = (s₀ - (z + s')) * t₀ := ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 different)⟩
  rw [show (t₀, -s₀ * t₀) = (t, -(z + s) * t) + (t₀ - t, -(z + s') * (t₀ - t)) by
    rw [Prod.mk_add_mk, Prod.mk.injEq]; exact ⟨by ring, by linear_combination ht⟩, map_add, h, h', add_zero]

variable {r : ℝ} (two : 2 ≤ r) (hr : r ^ 2 ≤ Fintype.card F)
include two hr

theorem cos_plus_minus_le : CosLE (R.plus ⊔ R.minus) R.plus R.minus r⁻¹ :=
  R.cos_plus_minus.mono (inv_anti₀ (by linarith) (Real.le_sqrt_of_sq_le hr))

variable [DecidableEq F] [Nontrivial ι]

/-- **Lemma 11.2(c).** -/
theorem cos_wordwise : CosLE (linearGroup (ι → F)) (wordwise ι F) (R.plus ⊔ R.minus) √(4 / (r * (r - 1))) := by
  let _ := ZMod.algebra F 2
  have one : 1 < r := by linarith
  have r0 : 0 < r := one_pos.trans one
  have rare : 1 - 2 / r ^ 2 ≤ (1 - 2 / Fintype.card F : ℝ) := by gcongr
  have generate (four : (2 : ℝ) < Fintype.card F) : wordwise ι F ⊔ (R.plus ⊔ R.minus) = linearGroup (ι → F) := by
    have pos : (0 : ℝ) < 1 - 2 / Fintype.card F := sub_pos.2 ((div_lt_one (by linarith)).2 four)
    refine le_antisymm (sup_le wordwise_le_linearGroup (sup_le ?_ ?_))
      ((linearGroup_le_across R.o).trans (sup_le ?_ ?_))
    exacts [R.plus_le.trans adding_across_le, R.minus_le.trans adding_across_le,
      (R.covers_plus.le_sup pos).trans (sup_le_sup_left le_sup_left _),
      (R.covers_minus.le_sup pos).trans (sup_le_sup_left le_sup_right _)]
  have angle := CosLE.sup (X₁ := R.plus) (X₂ := R.minus) ((R.covers_plus.mono rare).cosLE R.plus_le (by positivity))
    ((R.covers_minus.mono rare).cosLE R.minus_le (by positivity)) (R.cos_plus_minus_le two hr)
    (inv_lt_one_of_one_lt₀ one)
  rw [generate (by nlinarith), mul_assoc 2, ← sq, Real.sq_sqrt (by positivity)] at angle
  refine angle.mono (Real.sqrt_le_sqrt (le_of_eq ?_))
  have gap : 0 < 1 - r⁻¹ ^ 2 := sub_pos.2 (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one) two_ne_zero)
  rw [div_eq_div_iff gap.ne' (mul_pos r0 (sub_pos.2 one)).ne']
  field_simp
  ring

variable (ρ : OrthRep (Perm (ι → F)) E) {f : E} (fixed : ρ.Fixed (wordwise ι F) f)
  (h0 : ρ.avg (linearGroup (ι → F)) f = 0)
include fixed h0

theorem far_from_roots : (1 - 4 / (r * (r - 1))) * ‖f‖ ^ 2 ≤ ‖f - ρ.avg (R.plus ⊔ R.minus) f‖ ^ 2 := by
  have bound := (R.cos_wordwise two hr).sq_norm_avg_le ρ fixed
  rw [h0, norm_zero, Real.sq_sqrt (div_nonneg (by norm_num) (by nlinarith))] at bound
  rw [(ρ.isProjection _).sq_norm_sub]
  linarith

/-- **Lemma 11.2(b).** -/
theorem far_from_across : (1 - r⁻¹) * (1 - 4 / (r * (r - 1))) * ‖f‖ ^ 2 ≤
    ‖f - ρ.avg (adding (across F {R.o})) f‖ ^ 2 + ‖f - ρ.avg (adding (across F {R.o}ᶜ)) f‖ ^ 2 := by
  have far := mul_le_mul_of_nonneg_left (R.far_from_roots two hr ρ fixed h0)
    (sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le two))).le
  have either := (R.cos_plus_minus_le two hr).almost_fixed ρ f
  simp only [(ρ.isProjection _).sq_norm_sub] at far either ⊢
  linarith [ρ.sq_norm_avg_anti R.plus_le f, ρ.sq_norm_avg_anti R.minus_le f]

end Roots
end AESIndependence.AnySBox
