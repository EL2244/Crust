import OptimalRounds.Sparse.Masks
import OptimalRounds.Sparse.MaximalCorrelation
import OptimalRounds.Sparse.SetsOfWords

/-!
# A few input words say little about a few output words

A function of the words in `A` is a combination of the characters of the masks on `A`. So the maximal correlation
between the input words `A` and the output words `B` of a permutation is at most the sum of the correlations of all such
masks. By tensorisation, the same bound holds for those words of `t` states together.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open scoped RealInnerProductSpace

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t : ℕ} {A B : Finset Pos} {α : State Pos b}

/-- The masks on `A` other than zero. -/
def masksOn (b : ℕ) (A : Finset Pos) : Finset (State Pos b) := (statesOn b A).erase 0

theorem card_masksOn_le (b : ℕ) {d : ℕ} (few : #A ≤ d) : (#(masksOn b A) : ℝ) ≤ (2 ^ b) ^ d := by
  exact_mod_cast card_erase_le.trans ((card_statesOn b A).trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos b) few))

theorem maskCoeff_keep_eq_zero (f : State Pos b → ℝ) (outside : α ∉ statesOn b A) :
    maskCoeff (fun x => f (keep A x)) α = 0 := by
  simp only [mem_statesOn, not_forall] at outside
  obtain ⟨i, hi, active⟩ := outside
  obtain ⟨w, hw⟩ := exists_dotProduct_eq_one active
  have unseen (x : State Pos b) : keep A (x + Pi.single i w) = keep A x := funext fun j => by
    by_cases hj : j = i <;> simp [keep, piecewise, hj, hi]
  have flip := ex_unif_comp (law_add_right (Pi.single i w : State Pos b)) fun x => character α x * f (keep A x)
  simp only [unseen, character_add_right, character_single, hw, bitSign_one, mul_neg, mul_one, neg_mul,
    Law.ex_neg] at flip
  rw [maskCoeff]
  linarith

theorem maskCoeff_zero (f : State Pos b → ℝ) : maskCoeff f 0 = (unif (State Pos b)).ex f := by
  simp only [maskCoeff, character_zero_left, one_mul]

theorem sub_mean_eq_sum_masksOn (f : State Pos b → ℝ) (x : State Pos b) :
    f (keep A x) - (unif (State Pos b)).ex (fun x => f (keep A x)) =
      ∑ α ∈ masksOn b A, maskCoeff (fun x => f (keep A x)) α * character α x := by
  rw [masksOn, sum_erase_eq_sub ((mem_statesOn (x := 0)).2 fun _ _ => rfl),
    sum_subset (subset_univ _) fun α _ outside => by rw [maskCoeff_keep_eq_zero f outside, zero_mul],
    sum_maskCoeff_mul_character, maskCoeff_zero, character_zero_left, mul_one]

theorem maskCoeff_sq_le_variance (f : State Pos b → ℝ) (nonzero : α ≠ 0) :
    maskCoeff f α ^ 2 ≤ (unif (State Pos b)).variance f := by
  rw [Law.variance_eq, ← sum_maskCoeff_sq, ← maskCoeff_zero,
    ← sum_erase_eq_sub (f := fun α => maskCoeff f α ^ 2) (mem_univ 0)]
  exact single_le_sum (f := fun α => maskCoeff f α ^ 2) (fun _ _ => sq_nonneg _) (mem_erase.2 ⟨nonzero, mem_univ α⟩)

/-- The sum of the correlations between the input masks on `A` and the output masks on `B`. -/
def totalCorrelation (e : State Pos b → State Pos b) (A B : Finset Pos) : ℝ :=
  ∑ α ∈ masksOn b A, ∑ β ∈ masksOn b B, |correlation e α β|

theorem ex_totalCorrelation_le {E : Law (State Pos b → State Pos b)} {y : ℝ} {d : ℕ}
    (h : ∀ α, ∀ β ∈ masksOn b B, elp E α β ≤ y ^ 2) (hy : 0 ≤ y) (hA : #A ≤ d) (hB : #B ≤ d) :
    (E.ex fun e => totalCorrelation e A B) ≤ ((2 ^ b) ^ d) ^ 2 * y :=
  calc (E.ex fun e => totalCorrelation e A B)
    _ ≤ ∑ _α ∈ masksOn b A, ∑ _β ∈ masksOn b B, y := by
      simp only [totalCorrelation, Law.ex_sum]
      refine sum_le_sum fun α _ => sum_le_sum fun β hβ => le_of_pow_le_pow_left₀ two_ne_zero hy ?_
      exact (E.ex_sq_le _).trans (by simpa only [sq_abs, elp] using h α β hβ)
    _ ≤ (2 ^ b) ^ d * ((2 ^ b) ^ d * y) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      exacts [card_masksOn_le b hA, card_masksOn_le b hB]
    _ = ((2 ^ b) ^ d) ^ 2 * y := by ring

theorem correlationAtMost_keep (e : Perm (State Pos b)) (A B : Finset Pos) :
    CorrelationAtMost (unif (State Pos b)) (keep A) (fun x => keep B (e x)) (totalCorrelation e A B) := by
  intro f g
  have same_variance : (unif (State Pos b)).variance (fun x => g (keep B (e x))) =
      (unif (State Pos b)).variance fun y => g (keep B y) :=
    congrArg (·.variance fun y => g (keep B y)) (law_bijective e.bijective)
  rw [Law.covariance, ex_unif_equiv e fun y => g (keep B y), same_variance, totalCorrelation]
  have term (p q : ℝ) (α β : State Pos b) :
      ((unif (State Pos b)).ex fun x => p * character α x * (q * character β (e x))) = p * q * correlation e α β := by
    rw [correlation, ← Law.ex_const_mul]
    exact Law.ex_congr _ fun x => mul_mul_mul_comm p _ q _
  simp only [sub_mean_eq_sum_masksOn, sum_mul_sum, Law.ex_sum, term]
  simp only [mul_sum, sum_mul]
  refine sum_le_sum fun α hα => sum_le_sum fun β hβ => ?_
  have mean {p q c v w : ℝ} (hp : p ^ 2 ≤ v) (hq : q ^ 2 ≤ w) : 2 * (p * q * c) ≤ |c| * (v + w) := by
    have : |2 * (p * q)| ≤ v + w := abs_le.2 ⟨by nlinarith [sq_nonneg (p + q)], by nlinarith [sq_nonneg (p - q)]⟩
    calc 2 * (p * q * c) = c * (2 * (p * q)) := by ring
      _ ≤ |c| * |2 * (p * q)| := abs_mul c _ ▸ le_abs_self _
      _ ≤ |c| * (v + w) := by gcongr
  exact mean (maskCoeff_sq_le_variance _ (ne_of_mem_erase hα)) (maskCoeff_sq_le_variance _ (ne_of_mem_erase hβ))

theorem Ignores.apply_keep {K : Finset Pos} {u : TupleSpace (State Pos b) t} (hu : Ignores K u)
    (x : Fin t → State Pos b) : (u fun j => keep Kᶜ (x j)) = u x :=
  hu _ _ fun _ _ hi => ite_eq_left (mem_compl.2 hi)

/-- The same bound for functions of `t` states. The first term comes from their means. -/
theorem inner_tuples_le {K K' : Finset Pos} {u u' : TupleSpace (State Pos b) t} (hu : Ignores K u) (hu' : Ignores K' u')
    (e : Perm (State Pos b)) :
    ⟪u', tuples _ t e u⟫ ≤ (∑ x, u x) * (∑ x, u' x) / Fintype.card (Fin t → State Pos b) +
      totalCorrelation e Kᶜ K'ᶜ * ((‖u‖ ^ 2 + ‖u'‖ ^ 2) / 2) := by
  have nonneg : 0 ≤ totalCorrelation e Kᶜ K'ᶜ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have bound := ((correlationAtMost_keep e Kᶜ K'ᶜ).iid t (fun x => u x) fun y => u' y).trans
    (mul_le_mul_of_nonneg_left (add_le_add (Law.variance_le_ex_sq _ _) (Law.variance_le_ex_sq _ _)) nonneg)
  have pulled (x : Fin t → State Pos b) : (u' fun j => e (x j)) = tuples _ t e⁻¹ u' x := rfl
  simp only [comp_def, hu.apply_keep, hu'.apply_keep] at bound
  simp only [pulled, ← unif_fun, Law.covariance_eq, ex_unif, ← EuclideanSpace.real_norm_sq_eq, ← inner_eq_sum,
    sum_tuples, OrthRep.norm_map, ← OrthRep.inner_map_left] at bound
  have pos : (0 : ℝ) < Fintype.card (Fin t → State Pos b) := Nat.cast_pos.2 Fintype.card_pos
  rw [real_inner_comm, ← div_le_div_iff_of_pos_right pos]
  linear_combination bound / 2

end OptimalRounds.Sparse
