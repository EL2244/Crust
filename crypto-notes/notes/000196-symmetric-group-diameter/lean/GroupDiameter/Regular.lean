import GroupDiameter.AddingEntries
import GroupDiameter.Background.Binomials
import GroupDiameter.Levels
import GroupDiameter.Sign
import Shared.Algebra.Representations.Young.Dimensions
import Shared.LinearAlgebra.GrowthTactic

/-! # The regular representation (Section 7.2)

From `n / 3` points, forty applications of Proposition 5.1 reach the `n`-tuples, which are the regular representation,
with the trace still subexponential (Lemma 7.2). After one more doubling, next to nothing is left outside the trivial
and sign representations (Lemma 7.4). The paper's `t⋆` is `n / 3`, rounded down. Lemma 7.3 is in the shared library. -/

noncomputable section

open Equiv Filter Finset Real UnitaryRep YoungDiagram

namespace GroupDiameter

variable {n : ℕ} {ν : Law (Perm (Fin n))}

/-! ## A weak bound -/

/-- Each doubling adds `n / 50` entries, at the price of squaring the bound on the trace. -/
theorem adding_entries_repeatedly (hν : PositiveDefinite ν) (mixes : fixedTuples (n / 3) ν ≤ 2) (hn : 50 ≤ n)
    (few : (n / 50 : ℕ) ≤ (n / 3 : ℕ) * log (n / 3 : ℕ) / (16 * log n)) (i : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ n)
    (reach : ℓ ≤ n / 3 + i * (n / 50)) : entryCost n n * fixedTuples ℓ (ν ^ 2 ^ i) ≤ (entryCost n n * 2) ^ 2 ^ i := by
  have cost_nonneg : 0 ≤ entryCost n n := by unfold entryCost; positivity
  induction i generalizing ℓ with
  | zero =>
    simpa only [pow_zero, pow_one] using
      mul_le_mul_of_nonneg_left ((hν.fixedTuples_mono (t := ℓ) (by omega) (by omega)).trans mixes) cost_nonneg
  | succ i ih =>
    rw [Nat.succ_mul] at reach
    obtain ⟨t, ht⟩ : ∃ t, t = max (n / 3) (ℓ - n / 50) := ⟨_, rfl⟩
    have one_le : (1 : ℝ) ≤ (n / 3 : ℕ) := Nat.one_le_cast.2 (by omega)
    have t_large : ((n / 3 : ℕ) : ℝ) ≤ t := Nat.cast_le.2 (by omega)
    have t_small : (t : ℝ) ≤ n := Nat.cast_le.2 (by omega)
    have step := adding_entries (hν.pow (2 ^ i)) (t := t) (j := n / 50) (by omega) (by omega) (by omega)
      (few.trans (by gcongr))
    have cost : entryCost n t ≤ entryCost n n := by
      have : 1 ≤ exp 1 * n := one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one) (by linarith)
      calc n ^ 2 * (exp 1 * t) ^ (t : ℝ) ^ (1 / 4 : ℝ) ≤ n ^ 2 * (exp 1 * n) ^ (t : ℝ) ^ (1 / 4 : ℝ) := by gcongr
        _ ≤ n ^ 2 * (exp 1 * n) ^ (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    rw [pow_succ 2, pow_mul, pow_mul]
    calc entryCost n n * fixedTuples ℓ ((ν ^ 2 ^ i) ^ 2)
        ≤ entryCost n n * (entryCost n n * fixedTuples t (ν ^ 2 ^ i) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ cost_nonneg
          exact (((hν.pow _).pow 2).fixedTuples_mono (by omega) (by omega)).trans (step.trans (by gcongr))
      _ = (entryCost n n * fixedTuples t (ν ^ 2 ^ i)) ^ 2 := by ring
      _ ≤ ((entryCost n n * 2) ^ 2 ^ i) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg cost_nonneg fixedTuples_nonneg) (ih (by omega) (by omega)) 2

/-- **Lemma 7.2.** The power `K = 2⁴⁰` has a subexponential trace on the regular representation. -/
theorem weak_bound : ∀ᶠ n : ℕ in atTop, ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν →
    fixedTuples (n / 3) ν ≤ 2 → fixedTuples n (ν ^ 2 ^ 40) ≤ exp ((n : ℝ) ^ (1 / 3 : ℝ)) := by
  have few : ∀ᶠ n : ℕ in atTop, (n / 50 : ℕ) ≤ (n / 3 : ℕ) * log (n / 3 : ℕ) / (16 * log n) := by growth
  have cheap (K : ℕ) :
      ∀ᶠ n : ℕ in atTop, 1 ≤ entryCost n n ∧ (entryCost n n * 2) ^ K ≤ exp ((n : ℝ) ^ (1 / 3 : ℝ)) := by
    unfold entryCost; growth
  filter_upwards [eventually_ge_atTop 1000, few, cheap (2 ^ 40)] with n hn few cheap ν hν mixes
  exact (le_mul_of_one_le_left fixedTuples_nonneg cheap.1).trans
    ((adding_entries_repeatedly hν mixes (by omega) few 40 le_rfl (by omega)).trans cheap.2)

/-! ## A strong bound -/

/-- The paper's `tr ρ°(ν)`: the trace on the regular representation without its trivial and sign constituents. -/
def remainder (ν : Law (Perm (Fin n))) : ℝ :=
  ∑ Y ∈ ofCard n with level Y ≠ 0 ∧ level Y.transpose ≠ 0, Y.numTableaux * tr (specht n Y) ν

theorem sum_transpose (F : YoungDiagram → ℝ) : ∑ Y ∈ ofCard n, F Y.transpose = ∑ Y ∈ ofCard n, F Y :=
  sum_nbij' transpose transpose (by simp) (by simp) (by simp) (by simp) fun _ _ => rfl

/-- **Far from a row and from a column.** These representations have exponential dimension, and each occurs that many
times in the regular representation. So their eigenvalues are tiny, and a squaring wipes them out. -/
theorem sum_high_levels_le (hν : PositiveDefinite ν) :
    ∑ Y ∈ ofCard n with n / 3 < 4 * level Y ∧ n / 3 < 4 * level Y.transpose, Y.numTableaux * tr (specht n Y) (ν ^ 2) ≤
      fixedTuples n ν ^ 2 / 2 ^ (n / 12) := by
  have regular : fixedTuples n ν = ∑ Y ∈ ofCard n, Y.numTableaux * tr (specht n Y) ν := by
    rw [fixedTuples_eq_tr, tr_eq_sum_specht]
    exact sum_congr rfl fun Y hY => by simp [multiplicity_specht_tuples (mem_ofCard.1 hY) le_rfl]
  rw [le_div_iff₀ (by positivity), sum_mul, regular]
  refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg fun Y _ => mul_nonneg (Nat.cast_nonneg _) (hν.tr_nonneg _))
  refine le_trans (sum_le_sum fun Y hY => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
  simp only [mem_filter, mem_ofCard, level] at hY
  have row := Y.card_tail_add_rowLen
  have column := Y.transpose.card_tail_add_rowLen
  rw [rowLen_transpose, card_transpose] at column
  have large : (2 : ℝ) ^ (n / 12) ≤ Y.numTableaux := by
    exact_mod_cast two_pow_le_numTableaux (μ := Y) (m := n / 12) (by omega) (by omega) (by omega)
  calc Y.numTableaux * tr (specht n Y) (ν ^ 2) * 2 ^ (n / 12)
      ≤ Y.numTableaux * tr (specht n Y) ν ^ 2 * Y.numTableaux := by
        gcongr; exact hν.tr_pow_le _ one_le_two
    _ = (Y.numTableaux * tr (specht n Y) ν) ^ 2 := by ring

/-- **Near a row or a column.** These representations occur so often on the `n / 3`-tuples that the bound there is
enough. The number `a Y` will be the trace on `Y`, or on its transpose. -/
theorem sum_low_levels_le (hn : 24 ≤ n) {a : YoungDiagram → ℝ} (nonneg : ∀ Y, 0 ≤ a Y)
    (total : ∑ Y ∈ ofCard n, multiplicity (specht n Y) (tuples n (n / 3)) * a Y ≤ 2) {p : ℕ} (hp : 3 ≤ p) :
    ∑ Y ∈ ofCard n with 1 ≤ level Y ∧ 4 * level Y ≤ n / 3, Y.numTableaux * a Y ^ p ≤ 8 / (n / 3 : ℕ) := by
  have t_large : (8 : ℝ) ≤ (n / 3 : ℕ) := by exact_mod_cast (by omega : 8 ≤ n / 3)
  have share_nonneg (Y) : 0 ≤ multiplicity (specht n Y) (tuples n (n / 3)) * a Y :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg Y)
  rw [le_div_iff₀ (by linarith), sum_mul]
  suffices each : ∀ Y ∈ ofCard n, 1 ≤ level Y → 4 * level Y ≤ n / 3 →
      Y.numTableaux * a Y ^ p * (n / 3 : ℕ) ≤ 4 * (multiplicity (specht n Y) (tuples n (n / 3)) * a Y) by
    refine (sum_le_sum fun Y hY => (mem_filter.1 hY).2.elim (each Y (mem_filter.1 hY).1)).trans ?_
    rw [← mul_sum, show (8 : ℝ) = 4 * 2 by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y _ _ => share_nonneg Y).trans total) (by norm_num)
  intro Y hY pos low
  have share := (single_le_sum (fun Y _ => share_nonneg Y) hY).trans total
  rw [multiplicity_specht_tuples_of_le (mem_ofCard.1 hY) (by omega), Nat.cast_mul] at share ⊢
  have dim : Y.numTableaux ≤ (n / 3).choose (level Y) ^ 2 * Y.tail.numTableaux := Y.numTableaux_le_choose_mul.trans
    (Nat.mul_le_mul_right _ (by rw [mem_ofCard.1 hY]; exact choose_le_choose_third_sq hn pos low))
  have many := self_le_choose pos low
  -- There are `c = C(t⋆, k)` copies of the level of `Y`, so `a Y ≤ 2 / c`.
  generalize (n / 3).choose Y.tail.card = c at dim many share ⊢
  replace many : ((n / 3 : ℕ) : ℝ) ≤ c := Nat.cast_le.2 many
  have a_nonneg := nonneg Y
  have small : c * a Y ≤ 2 := le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right c.cast_nonneg (Nat.one_le_cast.2 Y.tail.numTableaux_pos)) a_nonneg) share
  have cube : a Y ^ p ≤ a Y ^ 3 :=
    pow_le_pow_of_le_one a_nonneg (by linarith [mul_le_mul_of_nonneg_right (t_large.trans many) a_nonneg]) hp
  calc Y.numTableaux * a Y ^ p * (n / 3 : ℕ) ≤ c ^ 2 * Y.tail.numTableaux * a Y ^ 3 * c :=
        mul_le_mul (mul_le_mul (by exact_mod_cast dim) cube (by positivity) (by positivity)) many
          (by linarith) (by positivity)
    _ = (c * a Y) ^ 2 * (c * Y.tail.numTableaux * a Y) := by ring
    _ ≤ 2 ^ 2 * (c * Y.tail.numTableaux * a Y) := by gcongr
    _ = 4 * (c * Y.tail.numTableaux * a Y) := by norm_num

/-- Tensoring with the sign, which transposes every diagram, cannot raise the trace on tuples. -/
theorem sum_tr_transpose_le (ℓ : ℕ) :
    ∑ Y ∈ ofCard n, multiplicity (specht n Y) (tuples n ℓ) * tr (specht n Y.transpose) ν ≤ fixedTuples ℓ ν := by
  simp only [tr_eq_ex, ← Law.ex_const_mul, ← Law.ex_sum]
  refine ν.ex_mono fun σ => ?_
  have twist : ∑ Y ∈ ofCard n, multiplicity (specht n Y) (tuples n ℓ) * (specht n Y.transpose).character σ =
      (Perm.sign σ : ℤ) * (tuples n ℓ).character σ := by
    rw [character_eq_sum_specht (tuples n ℓ), mul_sum]
    exact sum_congr rfl fun Y hY => by rw [character_specht_transpose (mem_ofCard.1 hY), mul_left_comm]
  calc _ = sgn σ * #{x : Tuple n ℓ | σ • x = x} := by simpa [character_ofMulAction, sgn] using congrArg Complex.re twist
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) (le_of_abs_le (abs_sgn σ).le)

/-- **Lemma 7.4.** If `ν` is positive definite and `T_{n/3}(ν) ≤ 2`, then its power `2 K`, with `K = 2⁴⁰`, has
`tr ρ° = O(1/n)`. -/
theorem strong_bound : ∀ᶠ n : ℕ in atTop, ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν →
    fixedTuples (n / 3) ν ≤ 2 → remainder (ν ^ (2 * 2 ^ 40)) ≤ 50 / n := by
  have weak := weak_bound
  have hK : 2 ≤ 2 ^ 40 := by norm_num
  generalize 2 ^ 40 = K at weak hK ⊢
  have small : ∀ᶠ n : ℕ in atTop, exp ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / 2 ^ (n / 12) + 2 * (8 / (n / 3 : ℕ)) ≤ 50 / n := by
    growth
  filter_upwards [weak, small, eventually_ge_atTop 24] with n weak small hn ν hν mixes
  have far := (sum_high_levels_le (hν.pow K)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ fixedTuples_nonneg (weak ν hν mixes) 2) (by positivity))
  have near_row := sum_low_levels_le hn (p := 2 * K) (fun Y => hν.tr_nonneg (specht n Y))
    (by rwa [← tr_eq_sum_specht, ← fixedTuples_eq_tr]) (by omega)
  have near_column := sum_low_levels_le hn (p := 2 * K) (fun Y => hν.tr_nonneg (specht n Y.transpose))
    ((sum_tr_transpose_le _).trans mixes) (by omega)
  rw [sum_filter] at far near_row near_column
  rw [← sum_transpose] at near_column
  refine le_trans ?_ ((add_le_add far (add_le_add near_row near_column)).trans (by linarith))
  -- Every diagram in the remainder is of one of the three kinds.
  rw [remainder, sum_filter, ← sum_add_distrib, ← sum_add_distrib, ← pow_mul']
  refine sum_le_sum fun Y _ => ?_
  rw [transpose_transpose, numTableaux_transpose]
  have nonneg := mul_nonneg Y.numTableaux.cast_nonneg ((hν.pow (2 * K)).tr_nonneg (specht n Y))
  have power := mul_le_mul_of_nonneg_left (hν.tr_pow_le (specht n Y) (k := 2 * K) (by omega)) Y.numTableaux.cast_nonneg
  split_ifs <;> first | omega | linarith only [nonneg, power]

end GroupDiameter
