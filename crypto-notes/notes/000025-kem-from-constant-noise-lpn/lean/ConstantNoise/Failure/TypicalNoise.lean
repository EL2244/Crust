import ConstantNoise.Background.Parameters
import ConstantNoise.Failure.Fluctuation
import ConstantNoise.Failure.Rounding
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.SubGaussian
import Shared.Probability.Fourier.Cube

/-!
# The noise that all blocks share

E' is the noise in the first n rows. For a set I of columns, the sum of the entries in I has a bias over the rows of
E' that is close to (7/8)^|I|. The noise is *typical* if none of these biases is off by more than 16.5 standard
deviations. That is too crude for single columns and for pairs, so we also bound a weighted sum of their deviations.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real Parameters

abbrev noiseRow : Law (Str 64) := bernoulliBits (Fin 64) (1 / 16)

abbrev SharedNoise : Type := Fin n → Str 64

def sharedNoise : Law SharedNoise := noiseRow.iid (Fin n)

theorem ex_noiseBit : (bernoulliBit (1 / 16)).ex bitSign = 7 / 8 := by
  rw [ex_bernoulliBit (by norm_num) (by norm_num), bitSign_one, bitSign_zero]; norm_num

theorem ex_chi_noiseRow (I : Finset (Fin 64)) : noiseRow.ex (Cube.chi I) = (7 / 8) ^ #I :=
  (Law.ex_pi_prod_finset (fun _ => bernoulliBit (1 / 16)) I fun _ => bitSign).trans (by rw [ex_noiseBit, prod_const])

/-- The sign of the sum of the entries in `I`, minus its mean. -/
def centred (I : Finset (Fin 64)) (z : Str 64) : ℝ := Cube.chi I z - (7 / 8) ^ #I

theorem ex_centred (I : Finset (Fin 64)) : noiseRow.ex (centred I) = 0 := by
  unfold centred
  rw [Law.ex_sub, ex_chi_noiseRow, Law.ex_const, sub_self]

theorem ex_centred_sq (I : Finset (Fin 64)) : (noiseRow.ex fun z => centred I z ^ 2) = 1 - ((7 / 8) ^ #I) ^ 2 := by
  simpa only [Law.variance, ex_chi_noiseRow, Cube.chi_sq, Law.ex_const, centred] using noiseRow.variance_eq (Cube.chi I)

theorem abs_centred_le (I : Finset (Fin 64)) (z : Str 64) : |centred I z| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [Cube.abs_chi, abs_of_nonneg (by positivity)]
  linarith [pow_le_one₀ (n := #I) (a := (7 / 8 : ℝ)) (by norm_num) (by norm_num)]

theorem exp_le_quadratic {x : ℝ} (hx : |x| ≤ 0.058) : exp x ≤ 1 + x + 0.51 * x ^ 2 := by
  have series := (abs_le.1 (exp_bound (x := x) (by linarith) (n := 4) (by norm_num))).2
  have square : x ^ 2 ≤ 0.058 ^ 2 := sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [show |x| ^ 4 = x ^ 2 * x ^ 2 by rw [← sq_abs x]; ring] at series
  norm_num [sum_range_succ, Nat.factorial] at series
  linarith [mul_le_mul_of_nonneg_right square (sq_nonneg x), mul_le_mul_of_nonneg_right (abs_le.1 hx).2 (sq_nonneg x),
    sq_nonneg x]

/-- A sum of small independent terms is nearly Gaussian. -/
theorem ex_exp_sum_le {f : Str 64 → ℝ} {v : ℝ} (mean : noiseRow.ex f = 0) (small : ∀ z, |f z| ≤ 0.058)
    (variance : (noiseRow.ex fun z => f z ^ 2) ≤ v) :
    (sharedNoise.ex fun E => exp (∑ i, f (E i))) ≤ exp (1371904 * (0.51 * v)) := by
  have row : (noiseRow.ex fun z => exp (f z)) ≤ exp (0.51 * v) := by
    refine (Law.ex_mono _ fun z => exp_le_quadratic (small z)).trans ?_
    rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, mean]
    linarith [add_one_le_exp (0.51 * v)]
  simp only [exp_sum]
  rw [sharedNoise, Law.ex_pi_prod (fun _ => noiseRow) fun _ z => exp (f z), prod_const, card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => (exp_pos _).le) row n).trans_eq ?_
  rw [← exp_nat_mul, n_eq, Nat.cast_ofNat]

/-- How far the bias of the sum of the columns `I` is from its mean. -/
def deviation (E : SharedNoise) (I : Finset (Fin 64)) : ℝ := (∑ i, centred I (E i)) / 1371904

/-- A bound on the standard deviation of the sign of a sum of `u` noise bits. -/
def spread (u : ℕ) : ℝ := if u = 1 then 0.4842 else if u = 2 then 0.6433 else 1

/-- No bias is off by more than 0.0141 √n, or about 16.5, standard deviations. -/
def Typical (E : SharedNoise) : Prop := ∀ I, |deviation E I| ≤ 0.0141 * spread #I

theorem spread_bounds (u : ℕ) : 0.4842 ≤ spread u ∧ spread u ≤ 1 ∧ 1 - ((7 / 8) ^ u) ^ 2 ≤ spread u ^ 2 := by
  unfold spread
  split_ifs with h h
  · norm_num [h]
  · norm_num [h]
  · exact ⟨by norm_num, le_rfl, by linarith [sq_nonneg ((7 / 8 : ℝ) ^ u)]⟩

/-- Chernoff's bound, for one set of columns and one direction. -/
theorem pr_deviation_le (I : Finset (Fin 64)) {sign : ℝ} (hsign : |sign| = 1) :
    (sharedNoise.pr fun E => 0.0141 * spread #I ≤ sign * deviation E I) ≤ 1 / 2 ^ 190 := by
  obtain ⟨lower, -, variance⟩ := spread_bounds #I
  generalize spread #I = σ at lower variance ⊢
  have σ0 : 0 < σ := by linarith
  obtain ⟨t, t0, ht⟩ : ∃ t, 0 < t ∧ t * σ = 0.0138 := ⟨0.0138 / σ, by positivity, div_mul_cancel₀ _ σ0.ne'⟩
  have mean := ex_exp_sum_le (f := fun z => t * (sign * centred I z)) (v := 0.0138 ^ 2)
    (by rw [Law.ex_const_mul, Law.ex_const_mul, ex_centred]; ring)
    (fun z => by
      rw [abs_mul, abs_mul, hsign, abs_of_pos t0]
      linarith [mul_le_mul_of_nonneg_left (abs_centred_le I z) t0.le, mul_le_mul_of_nonneg_left lower t0.le])
    (by
      simp only [mul_pow, ← sq_abs sign, hsign, one_pow, one_mul, ← ht]
      rw [Law.ex_const_mul, ex_centred_sq]
      exact mul_le_mul_of_nonneg_left variance (sq_nonneg t))
  simp only [← mul_sum] at mean
  refine ((Law.pr_mono _ fun E hE => ?_).trans (Law.pr_ge_le_of_ex_exp_le t0.le mean (1371904 * 0.0141 * σ))).trans
    (exp_le_inv_two_pow (by push_cast; linarith))
  rw [deviation] at hE
  linarith

/-- The union bound over the 2^64 sets of columns. -/
theorem pr_not_typical : (sharedNoise.pr fun E => ¬ Typical E) ≤ 1 / 2 ^ 125 := by
  have each (I : Finset (Fin 64)) :
      (sharedNoise.pr fun E => ¬ |deviation E I| ≤ 0.0141 * spread #I) ≤ 1 / 2 ^ 190 + 1 / 2 ^ 190 :=
    (Law.pr_le_add _ fun E hE => by simpa only [one_mul, neg_mul] using le_abs.1 (not_le.1 hE).le).trans
      (add_le_add (pr_deviation_le I abs_one) (pr_deviation_le I (sign := -1) (by simp)))
  refine ((Law.pr_mono _ fun E hE => not_forall.1 hE).trans (Law.pr_exists_le_card_mul_const _ each)).trans ?_
  rw [Fintype.card_finset, Fintype.card_fin]
  norm_num

/-- The effect of the shared noise on the exponent of the true score: weak columns and strong pairs both do harm. -/
def drift (a b : ℝ) (E : SharedNoise) : ℝ := b * ∑ I ∈ univ.powersetCard 2, deviation E I - a * ∑ r, deviation E {r}

theorem card_pairs : #((univ : Finset (Fin 64)).powersetCard 2) = 2016 := by
  rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_two_right]

/-- The drift is a sum of n small independent terms, so averaging over it costs only a little variance. -/
theorem tame_drift {m : ℕ} (hm : m ≤ 6) {α a b : ℝ} (α1 : α ≤ 0.02) (a0 : 0 ≤ a) (a1 : a ≤ 2620 * α) (b0 : 0 ≤ b)
    (b1 : b ≤ 1.47 * α) : Tame sharedNoise m fun E => drift a b E - 55 * m * α ^ 2 := by
  obtain ⟨pairs, hpairs⟩ : ∃ pairs, (univ : Finset (Fin 64)).powersetCard 2 = pairs := ⟨_, rfl⟩
  have count : #pairs = 2016 := hpairs ▸ card_pairs
  -- Each of the n rows enters with the weight t = m / n.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, m = 1371904 * t := ⟨m / 1371904, by ring⟩
  have t0 : 0 ≤ t := by linarith [m.cast_nonneg (α := ℝ)]
  have m6 : (m : ℝ) ≤ 6 := mod_cast hm
  have t1 : t ≤ 6 / 1371904 := by linarith
  have size {κ : Type} (s : Finset κ) (I : κ → Finset (Fin 64)) (z) : |∑ i ∈ s, centred (I i) z| ≤ #s * 2 :=
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_centred_le _ z)).trans_eq (by simp)
  -- The single columns are independent. For the pairs, Cauchy–Schwarz is enough.
  have columns : (noiseRow.ex fun z => (∑ r, centred {r} z) ^ 2) = 15 := by
    have h := Law.variance_pi_sum (fun _ : Fin 64 => bernoulliBit (1 / 16)) univ fun _ e => bitSign e - 7 / 8
    rw [Law.variance, Law.ex_pi_sum (fun _ => bernoulliBit (1 / 16)) univ fun _ e => bitSign e - 7 / 8] at h
    simp only [Law.variance, ex_bernoulliBit (p := 1 / 16) (by norm_num) (by norm_num), bitSign_one, bitSign_zero] at h
    norm_num [centred] at h ⊢
    exact h
  have twos : (noiseRow.ex fun z => (∑ I ∈ pairs, centred I z) ^ 2) ≤ 1682000 := by
    refine (Law.ex_mono _ fun z => sq_sum_le_card_mul_sum_sq).trans ?_
    rw [Law.ex_const_mul, Law.ex_sum, sum_congr rfl (g := fun _ => 1 - ((7 / 8) ^ 2) ^ 2) fun I hI => by
      rw [ex_centred_sq, mem_powersetCard_univ.1 (hpairs ▸ hI)], sum_const, count]
    norm_num
  -- The term of one row has mean zero, is small, and has a variance of at most v. This bounds the exponential moment of the sum.
  have mean := ex_exp_sum_le (f := fun z => t * (b * ∑ I ∈ pairs, centred I z - a * ∑ r, centred {r} z))
    (v := t ^ 2 * (6 * (1.47 * α) ^ 2 * 1682000 + 1.2 * (2620 * α) ^ 2 * 15))
    (by simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_sum, ex_centred]; simp)
    (fun z => by
      rw [abs_mul, abs_of_nonneg t0]
      calc _ ≤ t * (b * |∑ I ∈ pairs, centred I z| + a * |∑ r, centred {r} z|) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0])) t0
        _ ≤ 6 / 1371904 * (0.03 * (#pairs * 2) + 53 * (#(univ : Finset (Fin 64)) * 2)) :=
            mul_le_mul t1 (add_le_add (mul_le_mul (by linarith) (size pairs id z) (abs_nonneg _) (by norm_num))
              (mul_le_mul (by linarith) (size _ _ z) (abs_nonneg _) (by norm_num))) (by positivity) (by norm_num)
        _ ≤ _ := by rw [count, card_univ, Fintype.card_fin]; norm_num)
    (by
      have split (x y : ℝ) : (t * (b * x - a * y)) ^ 2 ≤ t ^ 2 * (6 * b ^ 2 * x ^ 2 + 1.2 * a ^ 2 * y ^ 2) := by
        linarith only [sq_nonneg (t * (5 * b * x + a * y))]
      refine (Law.ex_mono _ fun z => split _ _).trans ?_
      rw [Law.ex_const_mul, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, columns]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      linarith only [mul_le_mul_of_nonneg_left twos (sq_nonneg b), pow_le_pow_left₀ a0 a1 2, pow_le_pow_left₀ b0 b1 2])
  -- And that sum is m times the drift.
  have rows (E : SharedNoise) : m * drift a b E = ∑ i, t * (b * ∑ I ∈ pairs, centred I (E i) - a * ∑ r, centred {r} (E i)) := by
    simp only [drift, deviation, hpairs, ← sum_div, ← mul_sum, sum_sub_distrib, ht]
    rw [sum_comm (s := pairs), sum_comm (s := (univ : Finset (Fin 64)))]
    ring
  simp only [Tame, mul_sub (m : ℝ), exp_sub, rows]
  rw [Law.ex_div_const, div_le_one (exp_pos _), ht]
  exact mean.trans (exp_le_exp.2 (by linarith only [sq_nonneg (t * α)]))

end ConstantNoise.Failure
