import PermutedCodes.Counterexample
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.Binary

/-!
# The size of the linear system (Sections 2.4 and 7.3)

There are about `6.75 ^ T` unknowns, where `2 ^ T` is about `N ^ 7`, and `6.75 ^ 7` lies between `2 ^ 19` and `2 ^ 20`.
Each of the `N` columns has `O(N)` candidates, and each candidate imposes at most `4 ^ T = O(N ^ 14)` equations.
-/

noncomputable section

namespace PermutedCodes

open Finset Filter MvPolynomial

variable {K : Type} [Field K] [Fintype K] {N T : ℕ}

namespace Algorithm

theorem rows_pos (two : 2 ≤ N) : 0 < rows N := rows_eq N ▸ height_pos (by norm_num) two

theorem two_pow_rows_le (pos : 0 < N) : 2 ^ rows N ≤ 2 * N ^ 7 :=
  rows_eq N ▸ (Nat.pow_clog_lt_mul one_lt_two (pow_pos pos 7)).le

/-- The number of unknowns, `3 T` choose `T`, is roughly `6.75 ^ T`. -/
theorem card_unknowns (pos : 0 < T) :
    (27 / 4 : ℝ) ^ T / (3 * T + 1) ≤ #(unknowns T) ∧ #(unknowns T) ≤ (27 / 4 : ℝ) ^ T := by
  have count : #(unknowns T) = (3 * T).choose T := by
    rw [unknowns, card_monomialsUpToDegree, Fintype.card_fin, ← Nat.choose_symm_add]
    congr 1; omega
  have hT : (0 : ℝ) < T := mod_cast pos
  have entropy : (2 : ℝ) ^ (3 * T * binaryEntropy (T / (3 * T))) = (27 / 4) ^ T := by
    have third := binaryEntropy_mul_log_two (1 / 3)
    rw [show (T / (3 * T) : ℝ) = 1 / 3 by field_simp, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos,
      Real.rpow_def_of_pos (by norm_num), show (27 / 4 : ℝ) = (1 / 3 * (1 - 1 / 3) ^ 2)⁻¹ by norm_num, Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    exact congrArg _ (by push_cast; linear_combination 3 * T * third)
  have lower := two_rpow_binaryEntropy_div_le_choose (k := T) (n := 3 * T) (by omega)
  have upper := choose_le_two_rpow_binaryEntropy (k := T) (n := 3 * T) (by omega)
  push_cast [entropy] at lower upper
  exact count ▸ ⟨lower, upper⟩

/-- There are at least `N ^ 19` unknowns, because `2 ^ 19 < 6.75 ^ 7`. -/
theorem eventually_le_card_unknowns : ∀ᶠ N : ℕ in atTop, N ^ 19 ≤ #(unknowns (rows N)) := by
  have room : ∀ᶠ T : ℕ in atTop, (2 ^ 19 : ℝ) ^ T ≤ ((27 / 4 : ℝ) ^ T / (3 * T + 1)) ^ 7 := by
    filter_upwards [show ∀ᶠ T : ℕ in atTop, (3 * T + 1 : ℝ) ^ 7 ≤ ((27 / 4 : ℝ) ^ 7 / 2 ^ 19) ^ T by growth] with T h
    rw [div_pow, le_div_iff₀ (by positivity)] at h ⊢
    rwa [mul_comm, pow_right_comm (27 / 4 : ℝ)]
  filter_upwards [(tendsto_height (k := 7) (by norm_num)).eventually room, eventually_ge_atTop 2] with N room two
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (Nat.zero_le _) ?_
  calc (N ^ 19) ^ 7 = (N ^ 7) ^ 19 := pow_right_comm ..
    _ ≤ (2 ^ rows N) ^ 19 := Nat.pow_le_pow_left (rows_eq N ▸ pow_le_two_pow_height 7 N) _
    _ = (2 ^ 19) ^ rows N := pow_right_comm ..
    _ ≤ _ := by
      rw [← rows_eq] at room
      exact_mod_cast room.trans (pow_le_pow_left₀ (by positivity) (card_unknowns (rows_pos two)).1 7)

/-- There are `O(N ^ 20)` unknowns, because `6.75 ^ 7 < 2 ^ 20`. -/
theorem card_unknowns_le (two : 2 ≤ N) : #(unknowns (rows N)) ≤ 8 * N ^ 20 := by
  have few : (27 / 4 : ℝ) ^ rows N ≤ 8 * N ^ 20 := le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity) <|
    calc _ = ((27 / 4 : ℝ) ^ 7) ^ rows N := pow_right_comm ..
      _ ≤ (2 ^ 20) ^ rows N := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 ^ rows N) ^ 20 := pow_right_comm ..
      _ ≤ (2 * N ^ 7) ^ 20 := pow_le_pow_left₀ (by positivity) (mod_cast two_pow_rows_le (by omega)) _
      _ ≤ _ := by rw [mul_pow, mul_pow, pow_right_comm (N : ℝ)]; gcongr ?_ * _; norm_num
  exact_mod_cast (card_unknowns (rows_pos two)).2.trans few

/-- A list has `O(N)` candidates, because `1.103 ^ 7 < 2`. -/
theorem card_list_le (hK : Fintype.card K = 64) (pos : 0 < N) (y : Fin (rows N) → K) :
    #(list y) ≤ (Fintype.card K).factorial * (2 * N) := by
  classical
  have patterns : (1103 / 1000 : ℝ) ^ rows N ≤ 2 * N := le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity) <|
    calc _ = ((1103 / 1000 : ℝ) ^ 7) ^ rows N := pow_right_comm ..
      _ ≤ 2 ^ rows N := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 2 * N ^ 7 := mod_cast two_pow_rows_le pos
      _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
  rw [list_eq]
  exact card_image_le.trans (mod_cast (F64.lists hK).trans (mul_le_mul_of_nonneg_left patterns (Nat.cast_nonneg _)))

/-- A candidate imposes at most `4 ^ T` equations. -/
theorem card_coefficients_le (T : ℕ) : #{s ∈ unknowns T | s.degree < T} ≤ 2 ^ T * 2 ^ T :=
  calc _ ≤ #(monomialsUpToDegree (Fin T) T) :=
        card_le_card fun s hs => by simpa [mem_monomialsUpToDegree, Finsupp.degree_eq_sum] using (mem_filter.1 hs).2.le
    _ ≤ _ := by rw [card_monomialsUpToDegree, Fintype.card_fin, ← pow_add]; exact Nat.choose_le_two_pow ..

theorem card_equations_le (hK : Fintype.card K = 64) (y : Fin N → Fin (rows N) → K) :
    #(equations y) ≤ 8 * (Fintype.card K).factorial * N ^ 16 := by
  classical
  obtain rfl | pos := N.eq_zero_or_pos
  · simp [equations]
  calc #(equations y) ≤ (2 * N ^ 7) * (2 * N ^ 7) * (N * ((Fintype.card K).factorial * (2 * N))) := by
        rw [equations, card_product]
        refine Nat.mul_le_mul ((card_coefficients_le _).trans (Nat.mul_self_le_mul_self (two_pow_rows_le pos))) ?_
        exact (card_biUnion_le_card_mul _ _ _ fun i _ => card_list_le hK pos (y i)).trans <|
          Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin N))
    _ = _ := by ring

end Algorithm

theorem size_of_the_system : SizeOfTheSystem :=
  ⟨Algorithm.eventually_le_card_unknowns, ⟨8, (eventually_ge_atTop 2).mono fun _ => Algorithm.card_unknowns_le⟩,
    8 * Nat.factorial 64, fun _ _ _ hK _ y => hK ▸ Algorithm.card_equations_le hK y⟩

end PermutedCodes
