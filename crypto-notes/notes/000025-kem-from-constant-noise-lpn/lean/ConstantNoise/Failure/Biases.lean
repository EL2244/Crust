import ConstantNoise.Failure.Krawtchouk
import ConstantNoise.Failure.Scores
import ConstantNoise.Failure.TypicalNoise

/-!
# The biases of a row, given the shared noise

A row of the error pattern is the sum of a uniform set of 27 rows of E', plus fresh noise. So the bias of the sum of its
entries in I is about (7/8)^|I| times the 27th power of the corresponding bias of E'. On typical noise we bound this
power by its tangent for single columns, by its chord for pairs, and by its largest value for all larger sets.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real Parameters
variable {E : SharedNoise} {I : Finset (Fin 64)}

/-- The law of x E', for a uniform set x of `w` rows. -/
def syndromeNoise (E : SharedNoise) : Law (Str 64) := (uniformSet n w).map fun x => syndrome x E

/-- A bias of x E' is close to the 27th power of the corresponding bias of E'. -/
theorem bias_near_power {B : ℝ} (hx : |(7 / 8) ^ #I + deviation E I| ≤ B) (hB : 1 / 4 ≤ B) (B1 : B ≤ 1) :
    |(syndromeNoise E).ex (Cube.chi I) - ((7 / 8) ^ #I + deviation E I) ^ 27| ≤
      364.5 * (1 - ((7 / 8) ^ #I + deviation E I) ^ 2) * B ^ 25 / 1371904 := by
  have size : (n : ℝ) = 1371904 := by rw [n_eq, Nat.cast_ofNat]
  have product (x : Finset (Fin n)) : Cube.chi I (syndrome x E) = bitSign (∑ i ∈ x, ∑ r ∈ I, E i r) := by
    simp only [Cube.chi_eq_bitSign_sum, syndrome, Finset.sum_apply, sum_comm (s := I)]
  rw [syndromeNoise, Law.ex_map, Law.ex_congr _ product, w_eq, ← size]
  refine abs_ex_bitSign_sum_sub_pow_le (by rw [n_eq]; norm_num) _ ?_ hx hB B1
  simp only [deviation, centred, Cube.chi_eq_bitSign_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    size]
  ring

/-- The bias of one column is at least 0.023778, which is about (7/8)^28, plus a linear term. -/
theorem Typical.single (h : Typical E) (r : Fin 64) :
    0.023778 + 27 * (7 / 8) ^ 27 * deviation E {r} ≤ rowBias (syndromeNoise E) {r} ∧
      0 ≤ rowBias (syndromeNoise E) {r} ∧ rowBias (syndromeNoise E) {r} ≤ 0.02935 := by
  have small := h {r}
  have near := bias_near_power (E := E) (I := {r}) (B := 0.88183)
  rw [card_singleton, spread, ite_eq_left rfl] at small
  rw [card_singleton, pow_one] at near
  rw [rowBias, card_singleton, pow_one]
  generalize deviation E {r} = z at *
  obtain ⟨lo, hi⟩ := abs_le.1 small
  obtain ⟨above, below⟩ := abs_le.1 (near (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
  have square : 0.868 ^ 2 ≤ (7 / 8 + z) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [lo]) 2
  have tangent := pow_add_mul_le_add_pow (a := 7 / 8) (b := z) (by norm_num) (by linarith only [lo]) 27
  have largest : (7 / 8 + z) ^ 27 ≤ 0.88183 ^ 27 := pow_le_pow_left₀ (by linarith only [lo]) (by linarith only [hi]) 27
  generalize (7 / 8 + z) ^ 27 = power at above below tangent largest
  push_cast at tangent
  exact ⟨by linarith only [above, square, tangent], by linarith only [above, square, tangent, lo],
    by linarith only [below, square, largest]⟩

/-- The bias of a pair of columns is at most 0.0005942, which is a little more than (7/8)^56, plus a linear term. -/
theorem Typical.pair (h : Typical E) (two : #I = 2) :
    |rowBias (syndromeNoise E) I| ≤ 0.0005942 + 0.0202485 * deviation E I := by
  have small := h I
  have near := bias_near_power (E := E) (I := I) (B := 0.775)
  rw [two, spread, ite_eq_right (by decide), ite_eq_left rfl] at small
  rw [two] at near
  rw [rowBias, two, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (7 / 8) ^ 2)]
  generalize deviation E I = z at *
  generalize (syndromeNoise E).ex (Cube.chi I) = K at near ⊢
  obtain ⟨lo, hi⟩ := abs_le.1 small
  obtain ⟨above, below⟩ := abs_le.1 (near (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num))
  have square := sq_nonneg ((7 / 8) ^ 2 + z)
  have chord := (convexOn_pow 27).mul_le_chord (x := (7 / 8) ^ 2 - 0.00908) (y := (7 / 8) ^ 2 + z) (z := (7 / 8) ^ 2 + 0.00908)
    (by norm_num) (by norm_num) (by linarith only [lo]) (by linarith only [hi])
  have nonneg : 0 ≤ ((7 / 8) ^ 2 + z) ^ 27 := pow_nonneg (by linarith only [lo]) 27
  generalize ((7 / 8) ^ 2 + z) ^ 27 = power at above below chord nonneg
  rcases abs_choice K with e | e <;> rw [e] <;> linarith only [above, below, square, chord, nonneg, lo, hi]

/-- The largest contribution of a set of `u ≥ 3` columns to the correlation. -/
def cap (u : ℕ) : ℚ := (7 / 8) ^ u * (201 / 200 * max ((7 / 8) ^ u + 141 / 10000) (1 / 4) ^ 27) * (322 / 10000) ^ (u - 2)

theorem Typical.larger (h : Typical E) (three : 3 ≤ #I) : |rowBias (syndromeNoise E) I| * 0.0322 ^ (#I - 2) ≤ cap #I := by
  have mean0 : (0 : ℝ) ≤ (7 / 8) ^ #I := by positivity
  have mean1 : (7 / 8 : ℝ) ^ #I ≤ (7 / 8) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) three
  rw [rowBias, abs_mul, abs_of_nonneg mean0, cap, show (0.0322 : ℝ) = 322 / 10000 by norm_num]
  push_cast
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ mean0) (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, max ((7 / 8) ^ #I + 141 / 10000) (1 / 4) = B := ⟨_, rfl⟩
  obtain ⟨above, quarter⟩ := max_le_iff.1 hB.le
  have B0 : 0 ≤ B := by linarith
  have hx : |(7 / 8) ^ #I + deviation E I| ≤ B :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg mean0]; linarith [h I, (spread_bounds #I).2.1])
  have near := (abs_sub_abs_le_abs_sub _ _).trans (bias_near_power hx quarter (hB ▸ max_le (by linarith) (by norm_num)))
  generalize (7 / 8) ^ #I + deviation E I = x at hx near
  rw [abs_pow] at near
  rw [hB]
  linarith only [near, pow_le_pow_left₀ (abs_nonneg x) hx 27, mul_nonneg (sq_nonneg x) (pow_nonneg B0 25),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) quarter 2) (pow_nonneg B0 25), pow_nonneg B0 25]

theorem sum_caps : (∑ I : Finset (Fin 64), if 3 ≤ #I then cap #I else 0) ≤ 323 / 10000 := by
  rw [← powerset_univ, sum_powerset_apply_card fun u => if 3 ≤ u then cap u else 0, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem Typical.correlation_le (h : Typical E) :
    correlation (syndromeNoise E) ≤ 1.2303 + 0.0202485 * ∑ I ∈ univ.powersetCard 2, deviation E I := by
  have each (I : Finset (Fin 64)) : (if 2 ≤ #I then |rowBias (syndromeNoise E) I| * 0.0322 ^ (#I - 2) else 0) ≤
      (if #I = 2 then 0.0005942 + 0.0202485 * deviation E I else 0) + ((if 3 ≤ #I then cap #I else 0 : ℚ) : ℝ) := by
    obtain small | two | three := lt_trichotomy #I 2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · simpa [two] using h.pair two
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), zero_add]; exact h.larger three
  refine (sum_le_sum fun I _ => each I).trans ?_
  rw [sum_add_distrib, ← Rat.cast_sum]
  refine (add_le_add le_rfl (Rat.cast_le.2 sum_caps)).trans ?_
  rw [← sum_filter, univ_filter_card_eq, sum_add_distrib, sum_const, card_pairs, ← mul_sum, nsmul_eq_mul]
  generalize ∑ I ∈ univ.powersetCard 2, deviation E I = Z
  push_cast
  linarith

/-- On typical noise the bounds of `RowTransform.lean` apply. -/
theorem Typical.mild (h : Typical E) : Mild (syndromeNoise E) where
  signal_nonneg := sum_nonneg fun r _ => (h.single r).2.1
  signal_le := (sum_le_sum fun r _ => (h.single r).2.2).trans (by norm_num)
  correlation_le := by
    have total : ∑ I ∈ univ.powersetCard 2, deviation E I ≤ ∑ _I ∈ (univ : Finset (Fin 64)).powersetCard 2, (0.0091 : ℝ) :=
      sum_le_sum fun I hI => (le_abs_self _).trans ((h I).trans (by norm_num [mem_powersetCard_univ.1 hI, spread]))
    have bound := h.correlation_le
    rw [sum_const, card_pairs, nsmul_eq_mul] at total
    generalize ∑ I ∈ univ.powersetCard 2, deviation E I = Z at total bound
    push_cast at total
    linarith

/-- Up to a tame factor, the true score is no worse than a Gaussian of mean 5259 and variance 2 (111140 + 55 m). If the
bits were independent, the mean would be 5259.9 and the variance 2 · 110529. -/
theorem exists_tame_exponent {m : ℕ} (hm : m ≤ 6) {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 0.02) :
    ∃ Λ, Tame sharedNoise m Λ ∧
      ∀ E, Typical E → exponent (syndromeNoise E) α ≤ (111140 + 55 * m) * α ^ 2 - 5259 * α + Λ E := by
  have square := mul_le_mul_of_nonneg_left α1 α0
  refine ⟨_, tame_drift (a := 3456 * (27 * (7 / 8) ^ 27) * α * (1 + 1.521792 * α)) (b := 3456 * 1.042 * 0.0202485 * α ^ 2)
    hm α1 (by positivity) (by linarith) (by positivity) (by linarith), fun E h => ?_⟩
  have signal_ge : _ ≤ signal (syndromeNoise E) := sum_le_sum fun r _ => (h.single r).1
  have correlation_le := h.correlation_le
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← mul_sum, nsmul_eq_mul] at signal_ge
  simp only [exponent, drift]
  generalize ∑ I ∈ univ.powersetCard 2, deviation E I = pairs at correlation_le ⊢
  generalize ∑ r, deviation E {r} = columns at signal_ge ⊢
  generalize signal (syndromeNoise E) = γ at signal_ge ⊢
  generalize correlation (syndromeNoise E) = R at correlation_le ⊢
  push_cast at signal_ge
  linarith only [mul_le_mul_of_nonneg_right signal_ge α0, mul_le_mul_of_nonneg_right signal_ge (sq_nonneg α),
    mul_le_mul_of_nonneg_right correlation_le (sq_nonneg α), sq_nonneg ((γ - 1.521792) * α), sq_nonneg α, α0]

end ConstantNoise.Failure
