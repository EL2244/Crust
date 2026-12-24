import LatticeGap.Gaussian.Mass
import LatticeGap.Definitions.Scheme
import Shared.LinearAlgebra.GrowthTactic
/-!
# The mass of the spanning tuples (Lemma 10.2)

If the width `T` smooths a lattice of rank `j`, its `m`-tuples have mass about `(T ^ j / det) ^ m`. Each direction in
which the lattice is too sparse for this costs a bounded factor, because a spanning tuple must take a long step in that
direction. Each such direction also makes the determinant huge, so a smaller power of the determinant covers the cost.

In place of the paper's successive minima and union bound, the long steps are paid for by widening the Gaussian
slightly.
-/
noncomputable section
namespace LatticeGap.Smoothing
open Filter Matrix Module Real

variable {ι μ : Type} [Fintype ι] [Fintype μ] {j n : ℕ}

/-- The Gaussian function at a tuple of lattice vectors. -/
def tupleWeight (S : Matrix ι ι ℝ) (Y : μ → ι → ℤ) : ℝ := ∏ a, pointWeight S (Y a)

/-- The tuples that span a lattice of rank `j` over the reals. -/
def spanning (μ : Type) (j : ℕ) : Set (μ → Fin j → ℤ) := {Y | finrank ℝ (spanOf ℝ Y) = j}

/-- The span of the lattice vectors of length at most `T / 1000`. -/
def shortSpan (S : Matrix (Fin j) (Fin j) ℝ) (T : ℝ) : Submodule ℝ (Fin j → ℝ) :=
  spanOf ℝ fun y : {y : Fin j → ℤ // quad S (ofInt y) ≤ (T / 1000) ^ 2} => y.val

variable {S : Matrix (Fin j) (Fin j) ℝ} {T D s : ℝ}

theorem isWeight_tupleWeight (hS : S.PosDef) (hT : 0 < T) : IsWeight (tupleWeight (μ := μ) (atWidth S T)) :=
  (isWeight_pointWeight (posDef_atWidth hS hT)).tuples μ

private theorem exists_outside {κ : Type} {i : ℕ} {B : Fin i → Fin j → ℤ} {Y : κ → Fin j → ℤ}
    (h : finrank ℝ (spanOf ℝ B) < finrank ℝ (spanOf ℝ Y)) : ∃ a, Y a ∉ pointsOf (spanOf ℝ B) :=
  not_forall.1 fun all => h.not_ge (Submodule.finrank_mono (spanOf_le.2 all))

private theorem one_add_sqrt_le (hD : 2 ≤ D) {x : ℝ} (hx : 0 ≤ x) : 1 + √x ≤ D * exp (x / D ^ 2) := by
  have pos : 0 < D := two_pos.trans_le hD
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) pos.le)
  rw [show D * (x / D ^ 2 + 1) = (x + D ^ 2) / D by field_simp, le_div_iff₀ pos]
  linarith [sq_sqrt hx, sq_nonneg (√x - D), mul_le_mul_of_nonneg_left hD pos.le]

omit [Fintype μ] in
/-- Independent vectors are chosen among the short vectors for as long as possible, and then from the tuple. -/
private theorem exists_independent (hS : S.PosDef) (hT : 0 < T) (hs : T ≤ s) (hD : 2 ≤ D) {Y : μ → Fin j → ℤ}
    (hY : Y ∈ spanning μ j) (i : ℕ) (hi : i ≤ j) :
    ∃ (B : Fin i → Fin j → ℤ) (used : Finset μ), finrank ℝ (spanOf ℝ B) = i ∧
      (∀ a ∈ used, Y a ∈ pointsOf (spanOf ℝ B)) ∧ ∏ l, (1 + √(quad (atWidth S s) (ofInt (B l)))) ≤
        1.001 ^ i * D ^ (i - finrank ℝ (shortSpan S T)) *
          exp (∑ a ∈ used, quad (atWidth S s) (ofInt (Y a)) / D ^ 2) := by
  classical
  have pos : 0 < D := two_pos.trans_le hD
  have wide : 0 < s := hT.trans_le hs
  induction i with
  | zero => exact ⟨0, ∅, independentRows_iff.1 linearIndependent_empty_type, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨B, used, rank, inside, bound⟩ := ih (by omega)
    have old (y : Fin j → ℤ) (a) (ha : a ∈ used) :
        Y a ∈ pointsOf (spanOf ℝ (Fin.cons y B : Fin (i + 1) → Fin j → ℤ)) := by
      rw [spanOf_cons]
      exact Submodule.mem_sup_left (inside a ha)
    have nonneg : 0 ≤ ∏ l, (1 + √(quad (atWidth S s) (ofInt (B l)))) := Finset.prod_nonneg fun _ _ => by positivity
    rcases lt_or_ge i (finrank ℝ (shortSpan S T)) with short | long
    · obtain ⟨⟨y, hy⟩, new⟩ := exists_outside (rank.trans_lt short)
      refine ⟨Fin.cons y B, used, by rw [finrank_spanOf_cons new, rank], old y, ?_⟩
      have small : √(quad (atWidth S s) (ofInt y)) ≤ 0.001 := sqrt_le_iff.2 ⟨by norm_num, by
        rw [quad_atWidth, div_le_iff₀ (by positivity)]
        linarith only [hy, pow_le_pow_left₀ hT.le hs 2]⟩
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine (mul_le_mul (add_le_add le_rfl small) bound nonneg (by norm_num)).trans_eq ?_
      rw [Nat.sub_eq_zero_of_le short.le, Nat.sub_eq_zero_of_le short]
      ring
    · obtain ⟨a, new⟩ := exists_outside (rank.trans_lt (Nat.lt_of_lt_of_eq hi (Eq.symm hY)))
      refine ⟨Fin.cons (Y a) B, insert a used, by rw [finrank_spanOf_cons new, rank], fun b hb => ?_, ?_⟩
      · obtain rfl | hb := Finset.mem_insert.1 hb
        exacts [spanOf_le.1 (le_refl (spanOf ℝ (Fin.cons (Y b) B : Fin (i + 1) → Fin j → ℤ))) 0, old _ b hb]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine ((mul_le_mul (one_add_sqrt_le hD (quad_nonneg (posDef_atWidth hS wide) _)) bound nonneg
        (by positivity)).trans (le_mul_of_one_le_right (by positivity) (by norm_num : (1 : ℝ) ≤ 1.001))).trans_eq ?_
      rw [Finset.sum_insert (mt (inside a) new), exp_add, Nat.sub_add_comm long]
      ring

/-- Step 1: each sparse direction costs a factor `D ^ m`, where `D` is of the order of `√m`. -/
theorem spanning_mass_le_sparse (hS : S.PosDef) (hT : 0 < T) (hD : 2 ≤ D) (hm : Fintype.card μ ≤ 0.004 * D ^ 2) :
    sumOn (tupleWeight (atWidth S T)) (spanning μ j) ≤
      ((1.001 ^ 2 * T) ^ j * D ^ (j - finrank ℝ (shortSpan S T)) / √S.det) ^ Fintype.card μ := by
  have pos : 0 < D := two_pos.trans_le hD
  have wide : 0 < 1.001 * T := by positivity
  have hP := posDef_atWidth hS wide
  have det := sqrt_det_atWidth S wide
  have narrow (v : Fin j → ℝ) : quad (atWidth S T) v = 1.001 ^ 2 * quad (atWidth S (1.001 * T)) v := by
    rw [quad_atWidth, quad_atWidth, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  have flag (Y) (hY : Y ∈ spanning μ j) := exists_independent hS hT (s := 1.001 * T) (by linarith) hD hY j le_rfl
  generalize atWidth S (1.001 * T) = P at hP det narrow flag
  obtain ⟨K, hK⟩ : ∃ K, K = (1.001 ^ 2 * T) ^ j * D ^ (j - finrank ℝ (shortSpan S T)) / √S.det := ⟨_, rfl⟩
  have nonneg : 0 ≤ K := by rw [hK]; positivity
  have mass := one_pos.trans_le (one_le_theta hP)
  have long (Y) (hY : Y ∈ spanning μ j) : theta P ≤ K * exp ((∑ a, quad P (ofInt (Y a))) / D ^ 2) := by
    obtain ⟨B, used, rank, -, bound⟩ := flag Y hY
    have all := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ used)
      fun a _ _ => div_nonneg (quad_nonneg hP (ofInt (Y a))) (sq_nonneg D)
    refine (theta_le_of_independent hP (independentRows_iff.2 rank)).trans ((div_le_div_of_nonneg_right
      (bound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 all) (by positivity))) (sqrt_nonneg _)).trans_eq ?_)
    rw [det, hK, Finset.sum_div, Fintype.card_fin, div_div_eq_mul_div, sq (1.001 : ℝ), mul_pow, mul_pow, mul_pow]
    generalize (1.001 : ℝ) = c
    ring
  rw [← hK]
  refine ((isWeight_tupleWeight hS hT).sumOn_le_mul ((isWeight_pointWeight hP).tuples μ) (Y := Set.univ)
    (c := (K / theta P) ^ Fintype.card μ) (by positivity) fun Y hY => ⟨trivial, ?_⟩).trans_eq ?_
  · have length : 0 ≤ ∑ a, quad P (ofInt (Y a)) := Finset.sum_nonneg fun _ _ => quad_nonneg hP _
    have ratio : exp (-((∑ a, quad P (ofInt (Y a))) / D ^ 2)) ≤ K / theta P := by
      rw [le_div_iff₀ mass, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm]
      exact long Y hY
    simp only [tupleWeight, pointWeight, weight, narrow, ← exp_sum, ← Finset.mul_sum]
    generalize ∑ a, quad P (ofInt (Y a)) = x at length ratio
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le ratio _) (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have cost := mul_le_mul_of_nonneg_right hm (div_nonneg length (sq_nonneg D))
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)] at cost
    linarith only [cost, length, mul_le_mul_of_nonneg_right two_le_pi length]
  · rw [sumOn_univ, (isWeight_pointWeight hP).tsum_tuples, ← mul_pow]
    exact congrArg (· ^ _) (div_mul_cancel₀ K mass.ne')

/-- Step 2: each sparse direction contributes a factor `s` to the determinant, where `s` is of the order of `T / √n`. -/
theorem sparse_le_det (hS : S.PosDef) (light : theta S ≤ 2) (hn : n ≠ 0) (hj : j ≤ n) (hs : 1 ≤ s)
    (hT : n * s ^ 2 ≤ (T / 1000) ^ 2) : s ^ (j - finrank ℝ (shortSpan S T)) ≤ 4 * √S.det := by
  have pos := one_pos.trans_le hs
  have hP := posDef_atWidth hS pos
  have tail := tail_mass_le hP ((Fintype.card_fin j).trans_le hj) (X := pointsOf (shortSpan S T)) fun y hy => by
    rw [quad_atWidth, le_div_iff₀ (by positivity)]
    exact hT.trans (le_of_not_ge fun short => hy (spanOf_le.1 (le_refl (shortSpan S T)) ⟨y, short⟩))
  have third := div_le_div_of_nonneg_left (zero_le_one.trans (one_le_theta hP)) three_pos
    (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 3) hn)
  have upper := (subspace_mass_le hS hs (le_refl (finrank ℝ (shortSpan S T)))).trans
    (mul_le_mul_of_nonneg_left (((isWeight_pointWeight hS).le_tsum _).trans light) (by positivity))
  have rank : finrank ℝ (shortSpan S T) ≤ j := by simpa using Submodule.finrank_le (shortSpan S T)
  have both : s ^ j / √S.det ≤ 4 * s ^ finrank ℝ (shortSpan S T) := by
    have lower := le_theta_atWidth hS pos
    rw [Fintype.card_fin] at lower
    linarith only [lower, tail, third, upper, pow_pos pos (finrank ℝ (shortSpan S T))]
  rw [div_le_iff₀ (sqrt_pos.2 hS.det_pos), ← pow_sub_mul_pow s rank, mul_right_comm] at both
  exact le_of_mul_le_mul_right both (by positivity)

/-- The excess `k - n` of the side of the matrix over the rank. -/
private theorem exists_excess (hn : 1 ≤ n) : ∃ d, side n = n + d ∧ (n : ℝ) ^ 3 ≤ 2 ^ d ∧ (2 : ℝ) ^ d ≤ 2 * n ^ 3 := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have cube : (n : ℝ) ^ 3 = 2 ^ (3 * logb 2 n) := by
    rw [mul_comm, rpow_mul two_pos.le, two_rpow_logb (one_pos.trans_le one)]
    exact_mod_cast (rpow_natCast (n : ℝ) 3).symm
  refine ⟨_, rfl, ?_, ?_⟩ <;> rw [cube, ← rpow_natCast]
  · exact rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  · rw [mul_comm (2 : ℝ), ← rpow_add_one two_ne_zero]
    exact rpow_le_rpow_of_exponent_le one_le_two
      (Nat.ceil_lt_add_one (mul_nonneg three_pos.le (logb_nonneg one_lt_two one))).le

/-- With `3 log n` spare dimensions, the gain of Step 2 covers the cost of Step 1. -/
private theorem exists_gain : ∀ᶠ n : ℕ in atTop, ∃ (d : ℕ) (s : ℝ), side n = n + d ∧ (4 : ℝ) ^ d ≤ 4 * n ^ 6 ∧ 1 ≤ s ∧
    2000000 * n * s ^ 2 = 2 ^ n ∧ (500 * side n : ℝ) ^ side n ≤ s ^ d := by
  have large : ∀ᶠ n : ℕ in atTop, (2 * n ^ 3 : ℝ) ≤ 2 ^ n ∧ (2000000 * n : ℝ) ≤ 2 ^ n ∧
      (2 * n ^ 3 : ℝ) ^ 4 * (2000000 * n) ^ 5 ≤ 2 ^ n ∧ (1000 * n : ℝ) ^ 10 ≤ (n ^ 3) ^ 4 := by growth
  filter_upwards [large, eventually_ge_atTop 1] with n ⟨h₁, h₂, h₃, h₄⟩ hn
  obtain ⟨d, hd, lower, upper⟩ := exists_excess hn
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have small : (d : ℝ) ≤ n := Nat.cast_le.2 ((pow_le_pow_iff_right₀ one_lt_two).1 (upper.trans h₁))
  have square : √(2 ^ n / (2000000 * n)) ^ 2 = 2 ^ n / (2000000 * n) := sq_sqrt (by positivity)
  refine ⟨d, √(2 ^ n / (2000000 * n)), hd, ?_, one_le_sqrt.2 ((one_le_div (by positivity)).2 h₂), ?_, ?_⟩
  · rw [show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [pow_right_comm]; norm_num]
    exact (pow_le_pow_left₀ (by positivity) upper 2).trans_eq (by ring)
  · rw [square, mul_div_cancel₀ _ (by positivity)]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10 ≠ 0)).1 ?_
  calc ((500 * side n : ℝ) ^ side n) ^ 10 = ((500 * side n) ^ 10) ^ side n := pow_right_comm ..
    _ ≤ ((2 ^ d) ^ 4) ^ side n := by
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (h₄.trans (pow_le_pow_left₀ (by positivity) lower 4))) _
      exact pow_le_pow_left₀ (by positivity) (by rw [hd, Nat.cast_add]; linarith only [small]) _
    _ = ((2 ^ n) ^ 4 * (2 ^ d) ^ 4) ^ d := by rw [hd]; ring
    _ ≤ ((2 ^ n / (2000000 * n)) ^ 5) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_pow, le_div_iff₀ (by positivity), pow_succ ((2 : ℝ) ^ n) 4, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans (by gcongr) h₃) (by positivity)
    _ = _ := by rw [pow_right_comm _ d, pow_mul _ 2 5, square]

/-- **Lemma 10.2,** with a looser bound. -/
theorem spanning_mass_le : ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T → 2 ^ n ≤ 2 * T ^ 2 → ∀ j ≤ n,
    ∀ S : Matrix (Fin j) (Fin j) ℝ, S.PosDef → theta S ≤ 2 →
      sumOn (tupleWeight (atWidth S T)) (spanning (Fin (side n) ⊕ Fin (side n)) j) ≤
        4 * n ^ 6 * ((1.001 ^ 2 * T) ^ 2) ^ (side n * j) / √S.det ^ (side n + n) := by
  filter_upwards [exists_gain, eventually_ge_atTop 1] with n ⟨d, s, hd, four, hs, square, covers⟩ hn
    T hT wide j hj S hS light
  have one : (1 : ℝ) ≤ side n := Nat.one_le_cast.2 (by omega)
  have det : 0 < √S.det := sqrt_pos.2 hS.det_pos
  have root : √(500 * side n) ^ 2 = 500 * side n := sq_sqrt (by positivity)
  have gain := sparse_le_det (T := T) hS light (by omega) hj hs (by linarith only [square, wide])
  have card : Fintype.card (Fin (side n) ⊕ Fin (side n)) = 2 * side n := by simp [two_mul]
  refine (spanning_mass_le_sparse hS hT (D := √(500 * side n)) (le_sqrt_of_sq_le (by linarith only [one]))
    (by rw [root, card]; push_cast; linarith only [one])).trans ?_
  generalize j - finrank ℝ (shortSpan S T) = f, √S.det = Δ, 1.001 ^ 2 * T = U at gain det
  have cost : (√(500 * side n) ^ f) ^ (2 * side n) ≤ 4 * n ^ 6 * Δ ^ d :=
    calc (√(500 * side n) ^ f) ^ (2 * side n) = ((500 * side n : ℝ) ^ side n) ^ f := by
          rw [pow_right_comm, pow_mul, root]
      _ ≤ (s ^ f) ^ d := (pow_le_pow_left₀ (by positivity) covers f).trans_eq (pow_right_comm ..)
      _ ≤ 4 ^ d * Δ ^ d := (pow_le_pow_left₀ (by positivity) gain d).trans_eq (mul_pow ..)
      _ ≤ _ := mul_le_mul_of_nonneg_right four (by positivity)
  rw [card, div_pow, mul_pow, show (U ^ j) ^ (2 * side n) = (U ^ 2) ^ (side n * j) by ring]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by positivity)) (by positivity)).trans_eq ?_
  rw [show 2 * side n = side n + n + d by omega, pow_add Δ _ d, ← mul_assoc, mul_div_mul_right _ _ (by positivity),
    mul_comm]

end LatticeGap.Smoothing
