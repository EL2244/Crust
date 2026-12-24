import DeterminantPCP.Statements
import DeterminantPCP.Directions.Degree
import Shared.Algebra.Polynomial.Lagrange
import Shared.Probability.Basic
import Shared.Probability.Birthday

/-!
# Interpolation on a line

A polynomial of degree at most `d` is determined by any `d + 1` of its values, so it is predicted correctly from any
distinct offsets. The second half of the file describes the random offsets of the low-degree test.
-/

noncomputable section

namespace DeterminantPCP

open Finset Function

variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {d : ℕ} {P : F → Y}

/-- Lagrange's formula, for a polynomial with coefficients in a vector space. -/
theorem eq_lagrange (hP : P ∈ polynomials F Y d) {v : Fin (d + 1) → F} (hv : Injective v) (τ : F) :
    P τ = ∑ i, (∏ j ∈ univ.erase i, (τ - v j) / (v i - v j)) • P (v i) := by
  obtain ⟨y, hy⟩ := mem_polynomials.1 hP
  simp only [hy, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have monomial := Lagrange.eval_eq_sum (s := univ) (f := Polynomial.X ^ k.val) hv.injOn
    (by rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast k.2) τ
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at monomial
  rw [monomial, sum_smul]
  simp only [mul_comm]

/-- Any `d + 1` values fit a polynomial of degree at most `d`. -/
theorem exists_interpolant {v : Fin (d + 1) → F} (hv : Injective v) (φ : F → Y) :
    ∃ P ∈ polynomials F Y d, ∀ i, P (v i) = φ (v i) := by
  refine ⟨fun τ => ∑ i, (Lagrange.basis univ v i).eval τ • φ (v i), sum_mem_polynomials _ fun i _ => ?_, fun i => ?_⟩
  · simp only [Polynomial.eval_eq_sum_range, sum_smul, mul_comm (Polynomial.coeff _ _), mul_smul]
    refine sum_mem_polynomials _ fun k hk => monomial_mem_polynomials ?_ _
    rw [mem_range, Lagrange.natDegree_basis hv.injOn (mem_univ i), card_univ, Fintype.card_fin] at hk
    omega
  · beta_reduce
    rw [sum_eq_single i (fun j _ ne => by rw [Lagrange.eval_basis_of_ne ne (mem_univ i), zero_smul]) (by simp),
      Lagrange.eval_basis_self hv.injOn (mem_univ i), one_smul]

/-- The Lagrange coefficients `κᵢ` of a tuple of offsets. -/
def lagrangeCoeff (t : Fin (d + 1) → F) (i : Fin (d + 1)) : F := (Lagrange.basis univ t i).eval 0

/-- A polynomial of degree at most `d` is predicted correctly. -/
theorem sum_lagrangeCoeff_smul (hP : P ∈ polynomials F Y d) {t : Fin (d + 1) → F} (ht : Injective t) (τ : F) :
    ∑ i, lagrangeCoeff t i • P (τ + t i) = P τ := by
  rw [eq_lagrange hP (v := fun i => τ + t i) (fun _ _ h => ht (add_left_cancel h)) τ]
  simp [lagrangeCoeff, Lagrange.eval_basis]

theorem localRecovery : LocalRecovery := fun F X Y _ _ _ _ _ d f h t hf ht => funext fun x => by
  simpa only [zero_add, zero_smul, add_zero, lagrangeCoeff, predict] using
    sum_lagrangeCoeff_smul (degreeAlong_iff.1 hf x) ht 0

/-- A nonzero polynomial of degree at most `d` has at most `d` roots. -/
theorem pr_root_le [Fintype F] (hP : P ∈ polynomials F Y d) {τ : F} (ne : P τ ≠ 0) :
    (unif F).pr (P · = 0) ≤ d / Fintype.card F := by
  classical
  rw [pr_unif]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (not_lt.1 fun many => ne ?_)) (Nat.cast_nonneg _)
  obtain ⟨v, roots⟩ := Embedding.exists_of_card_le_finset ((Fintype.card_fin (d + 1)).trans_le many)
  rw [eq_lagrange hP v.injective τ]
  exact sum_eq_zero fun i _ => by rw [(mem_filter.1 (roots ⟨i, rfl⟩)).2, smul_zero]

/-! ## Random offsets -/

/-- The offsets that a rule may use: distinct and nonzero. -/
abbrev IsOffsets (t : Fin (d + 1) → F) : Prop := Function.Injective t ∧ ∀ i, t i ≠ 0

theorem IsOffsets.lagrangeCoeff_ne_zero {t : Fin (d + 1) → F} (ht : IsOffsets t) (i : Fin (d + 1)) :
    lagrangeCoeff t i ≠ 0 := by
  rw [lagrangeCoeff, Lagrange.eval_basis, prod_ne_zero_iff]
  exact fun j hj => div_ne_zero (sub_ne_zero.2 (ht.2 j).symm) (sub_ne_zero.2 (ht.1.ne (ne_of_mem_erase hj).symm))

variable [Fintype F]

theorem exists_offsets (hd : d + 2 ≤ Fintype.card F) : ∃ t : Fin (d + 1) → F, IsOffsets t := by
  classical
  obtain ⟨t⟩ := Embedding.nonempty_of_card_le (α := Fin (d + 1)) (β := Fˣ) (by rw [Fintype.card_units, Fintype.card_fin]; omega)
  exact ⟨fun i => t i, Units.val_injective.comp t.injective, fun i => (t i).ne_zero⟩

theorem mem_support_offsets (hd : d + 2 ≤ Fintype.card F) {t : Fin (d + 1) → F} :
    t ∈ (offsets F d).support ↔ IsOffsets t :=
  (Law.mem_support_cond (pr_unif_pos (exists_offsets hd))).trans (and_iff_right (mem_support_unif t))

/-- The test never rejects a function that has low degree along all its directions. -/
theorem rejection_eq_zero {X : Type} [AddCommGroup X] [Module F X] [Finite X] {H : Law X} {f : X → Y}
    (hd : d + 2 ≤ Fintype.card F) (low : ∀ h ∈ H.support, DegreeAlong F f d h) : rejection F H d f = 0 := by
  refine Law.pr_eq_zero_iff.2 fun ((h, t), x) possible rejects => ?_
  obtain ⟨hh, ht⟩ := Law.mem_support_prod.1 (Law.mem_support_prod.1 possible).1
  exact rejects (congrFun (localRecovery F X Y d f h t (low h hh) ((mem_support_offsets hd).1 ht).1) x).symm

theorem mass_offset_zero (hd : d + 2 ≤ Fintype.card F) (i : Fin (d + 1)) : ((offsets F d).map (· i)).mass 0 = 0 :=
  (Law.mass_map ..).trans (Law.pr_eq_zero_iff.2 fun _ ht => ((mem_support_offsets hd).1 ht).2 i)

/-- Each offset is a uniform nonzero element, because scaling all the offsets does not change their distribution. -/
theorem mass_offset (hd : d + 2 ≤ Fintype.card F) (i : Fin (d + 1)) (a : F) (ha : a ≠ 0) :
    ((offsets F d).map (· i)).mass a = 1 / (Fintype.card F - 1) := by
  classical
  have scale (b : F) (hb : b ≠ 0) : ((offsets F d).map (· i)).mass b = ((offsets F d).map (· i)).mass 1 := by
    have bijective : Bijective fun (t : Fin (d + 1) → F) j => b * t j :=
      Finite.injective_iff_bijective.1 fun t t' h => funext fun j => mul_left_cancel₀ hb (congrFun h j)
    rw [Law.mass_map, Law.mass_map, offsets, Law.pr_cond (pr_unif_pos (exists_offsets hd)),
      Law.pr_cond (pr_unif_pos (exists_offsets hd))]
    congr 1
    rw [← pr_unif_comp (law_bijective bijective)]
    exact Law.pr_congr _ fun t => by simp [IsOffsets, Injective, hb, mul_eq_left₀ hb]
  have total := ((offsets F d).map (· i)).sum_mass
  rw [← add_sum_erase _ _ (mem_univ 0), mass_offset_zero hd, sum_congr rfl fun b hb => scale b (ne_of_mem_erase hb),
    sum_erase_eq_sub (mem_univ 0), sum_const, card_univ, nsmul_eq_mul] at total
  rw [scale a ha]
  exact eq_one_div_of_mul_eq_one_left (by linarith)

/-- In a large field, nearly all tuples are distinct and nonzero. -/
theorem pr_not_isOffsets_le : (unif (Fin (d + 1) → F)).pr (¬ IsOffsets ·) ≤ (d + 2) ^ 2 / Fintype.card F := calc
  _ ≤ (unif (Fin (d + 1) → F)).pr (¬ Injective ·) + (unif (Fin (d + 1) → F)).pr fun t => ∃ i, t i = 0 :=
    Law.pr_le_add _ fun t ht => by simpa only [IsOffsets, not_and_or, not_forall, ne_eq, not_not] using ht
  _ ≤ Fintype.card (Fin (d + 1)) ^ 2 / Fintype.card F + Fintype.card (Fin (d + 1)) * (1 / Fintype.card F : ℝ) :=
    add_le_add pr_not_injective <| Law.pr_exists_le_card_mul_const _ fun i => by
      rw [unif_fun, Law.pr_pi_apply (fun _ => unif F) i (· = 0), pr_unif_eq]
  _ ≤ _ := by
    rw [mul_one_div, ← add_div, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]) (Nat.cast_nonneg _)

end DeterminantPCP
