import OilAndVinegar.Background.Powers
import OilAndVinegar.Mosaic.Counts
import Shared.LinearAlgebra.Binomial

/-!
# Parameters (Section 7.4)

The side `M` of the box is a large constant, so that the number of colors is a tiny power of the side of the grid. The
dimension of the box is a small multiple of `log ℓ`, so that the operators have few inputs.

The paper lets the side `Q` of Behrend's box grow. Here it is a large constant too, and `z = 128 M D`. Then all sizes
are exponential in the one variable `D`, and it is enough to compare their bases.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity Filter

/-- Parameters for `T` rounds with tiles of side `ℓ`. The noise of each round has relative rank about `ℓ ^ (-c₁)`. -/
structure Parameters (γ : ℝ) where
  (M Q T : ℕ)
  (D z : ℕ → ℕ)
  c₁ : ℝ
  two_le_M : 2 ≤ M
  Q_pos : 0 < Q
  c₁_pos : 0 < c₁
  D_computable : PTime enc D
  z_computable : PTime enc z
  D_logarithmic : PBound enc fun ℓ => 2 ^ D ℓ
  z_logarithmic : PBound enc fun ℓ => 2 ^ z ℓ
  /-- The code has a word for every cell. -/
  enough_words : ∀ ℓ, (Q : ℝ) ^ (2 * D ℓ) ≤ Real.exp (M * z ℓ / 8)
  /-- The final grid is large enough for Bob, and polynomial. -/
  large_grid : ∀ᶠ ℓ : ℕ in atTop,
    let m := tileBlocks M (z ℓ) * gridSide M Q (D ℓ) (z ℓ) ^ T
    2 * (ℓ : ℝ) ^ 2 ≤ (m : ℝ) ^ γ ∧ m ≤ (ℓ : ℝ) ^ (3 / γ)
  /-- This bounds the number of inputs of each operator, and also the final number of colors. -/
  few_inputs : ∀ᶠ ℓ : ℕ in atTop, (colorCount M Q (D ℓ) (z ℓ) ^ T * (M ^ (M * z ℓ)) ^ 2 : ℕ) ≤ (ℓ : ℝ) ^ γ
  low_rank : ∀ᶠ ℓ : ℕ in atTop, rankLoss M Q (D ℓ) (z ℓ) ≤ (ℓ : ℝ) ^ (-c₁)

/-! ## The sizes of one round -/

variable {M Q D z : ℕ}

theorem choose_mul_pos (hM : 2 ≤ M) : 0 < (M * z).choose z := Nat.choose_pos (Nat.le_mul_of_pos_left z (by omega))

theorem gridSide_pos (hM : 2 ≤ M) (hQ : 0 < Q) : 0 < gridSide M Q D z := Nat.mul_pos (Nat.pow_pos hQ) (choose_mul_pos hM)

theorem choose_le_colorCount : (M * z).choose z ≤ colorCount M Q D z := calc
  _ ≤ (M * z).choose z * 2 ^ z := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos z)
  _ ≤ ((M * z).choose z * 2 ^ z) ^ 2 := Nat.le_self_pow two_ne_zero _
  _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem tileBlocks_pos (hM : 2 ≤ M) : 0 < tileBlocks M z := Nat.pow_pos (by omega)

theorem tileBlocks_le (hM : 2 ≤ M) : tileBlocks M z ≤ M ^ (M * z) :=
  (Nat.pow_le_pow_left (M.sub_le 1) _).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right z (M.sub_le 1)))

theorem choose_mul_le (M z : ℕ) : (M * z).choose z ≤ (4 * M) ^ z := by
  rcases z.eq_zero_or_pos with rfl | positive
  · simp
  have : ((M * z).choose z : ℝ) ≤ (4 * M) ^ z := calc
    _ ≤ (Real.exp 1 * (M * z : ℕ) / z) ^ z := Nat.choose_le_exp_mul_div_pow ..
    _ = (Real.exp 1 * M) ^ z := by rw [Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
  exact_mod_cast this

/-- The number of colors is at most the `D`-th power of this base, which is `M ^ O(M)`. -/
def colorBase (M : ℕ) : ℕ := 2 * ((8 * M) ^ (128 * M)) ^ 2

theorem colorCount_le (M Q : ℕ) : ∀ᶠ D in atTop, colorCount M Q D (128 * M * D) ≤ colorBase M ^ D := by
  have few_grades : ∀ᶠ D in atTop, D * Q ^ 2 + 1 ≤ 2 ^ D := by growth
  filter_upwards [few_grades] with D few_grades
  calc _ ≤ 2 ^ D * ((4 * M) ^ (128 * M * D) * 2 ^ (128 * M * D)) ^ 2 :=
        Nat.mul_le_mul few_grades (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (choose_mul_le ..)) 2)
    _ = _ := by
      rw [colorBase, ← mul_pow, show 4 * M * 2 = 8 * M by omega, mul_pow 2, pow_right_comm _ 2 D, ← pow_mul _ (128 * M) D]

theorem box_le (M D : ℕ) : M ^ (M * (128 * M * D)) ≤ (colorBase M ^ D) ^ M := by
  rw [mul_comm M, pow_mul _ _ M, pow_mul _ _ D]
  refine Nat.pow_le_pow_left (Nat.pow_le_pow_left ?_ D) M
  calc M ^ (128 * M) ≤ (8 * M) ^ (128 * M) := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((8 * M) ^ (128 * M)) ^ 2 := Nat.le_self_pow two_ne_zero _
    _ ≤ _ := Nat.le_mul_of_pos_left _ two_pos

/-- The low and high rows are a fraction `2 exp (-4 D)` of the box, which outweighs the loss `2 ^ D` of Behrend's
construction. -/
theorem rankLoss_le (hM : 2 ≤ M) (Q : ℕ) : ∀ᶠ D in atTop, rankLoss M Q D (128 * M * D) ≤ 1 / 2 ^ D := by
  have exponent (D : ℕ) : -(128 * M * D : ℕ) / (32 * M : ℝ) = -4 * D := by
    rw [div_eq_iff (by positivity)]
    push_cast
    ring
  have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  simp only [rankLoss, exponent, le_div_iff₀ (pow_pos (two_pos (α := ℝ)) _)]
  growth

/-! ## The constants -/

/-- For large `M`, and `M` rounds, all sizes are powers of one unit `U ^ D`: the final grid is about its `N`-th power,
while the inputs and colors are at most its cube. -/
theorem exists_constants (N : ℕ) : ∃ M Q U : ℕ, 2 ≤ M ∧ 0 < Q ∧ 2 ≤ U ∧ (Q : ℝ) ^ 2 ≤ Real.exp (16 * M ^ 2) ∧
    ∀ᶠ D in atTop,
      let z := 128 * M * D
      let m := tileBlocks M z * gridSide M Q D z ^ M
      (U ^ D) ^ N ≤ m ∧ m ≤ (U ^ D) ^ (N + 2) ∧ colorCount M Q D z ^ M * (M ^ (M * z)) ^ 2 ≤ (U ^ D) ^ 3 := by
  have large : ∀ᶠ M : ℕ in atTop,
      2 ≤ M ∧ 2 ≤ colorBase M ∧ ((colorBase M ^ N : ℕ) : ℝ) ^ 2 ≤ Real.exp (16 * M ^ 2) := by growth
  obtain ⟨M, hM, base, enough_words⟩ := large.exists
  refine ⟨M, colorBase M ^ N, colorBase M ^ M, hM, Nat.pow_pos (by omega), base.trans (Nat.le_self_pow (by omega) _),
    enough_words, ?_⟩
  filter_upwards [colorCount_le M (colorBase M ^ N)] with D colors
  have box := box_le M D
  simp only [gridSide, pow_right_comm (colorBase M) _ D]
  generalize colorBase M ^ D = x at *
  generalize 128 * M * D = z at *
  refine ⟨?_, ?_, ?_⟩
  · calc (x ^ M) ^ N = 1 * (x ^ N * 1) ^ M := by ring
      _ ≤ _ := by gcongr; exacts [tileBlocks_pos hM, choose_mul_pos hM]
  · calc _ ≤ x ^ M * (x ^ N * x) ^ M := by
          gcongr
          exacts [(tileBlocks_le hM).trans box, choose_le_colorCount.trans colors]
      _ = _ := by ring
  · calc _ ≤ x ^ M * (x ^ M) ^ 2 := by gcongr
      _ = _ := by ring

/-- A unit between `ℓ ^ a` and `ℓ ^ b` meets all demands, if `N` is large. -/
theorem exists_exponents {γ : ℝ} (γ_pos : 0 < γ) (γ_le : γ ≤ 1) :
    ∃ (N : ℕ) (a b : ℝ), 0 < a ∧ a < b ∧ 2 < a * N * γ ∧ b * (N + 2 : ℕ) ≤ 3 / γ ∧ b * (3 : ℕ) ≤ γ := by
  obtain ⟨N, large⟩ := exists_nat_gt (8 / γ ^ 2)
  have N_pos : (0 : ℝ) < N := lt_trans (by positivity) large
  rw [div_lt_iff₀ (by positivity)] at large
  have eight : (8 : ℝ) < N := large.trans_le (mul_le_of_le_one_right N_pos.le (pow_le_one₀ γ_pos.le γ_le))
  refine ⟨N, 2.2 / (N * γ), 2.4 / (N * γ), by positivity, by gcongr; norm_num, ?_, ?_, ?_⟩
  all_goals
    push_cast
    field_simp
    linarith

theorem exists_parameters {γ : ℝ} (γ_pos : 0 < γ) (γ_le : γ ≤ 1) : Nonempty (Parameters γ) := by
  obtain ⟨N, a, b, a_pos, a_lt_b, bob, polynomial, alice⟩ := exists_exponents γ_pos γ_le
  obtain ⟨M, Q, U, hM, hQ, hU, enough_words, sizes⟩ := exists_constants N
  obtain ⟨D, computable, logarithmic, grows, unit⟩ := exists_ptime_exponent hU a_pos.le a_lt_b
  have one_lt_U : (1 : ℝ) < U := by exact_mod_cast hU
  have θ_pos : 0 < Real.logb U 2 := Real.logb_pos one_lt_U one_lt_two
  -- A bound by a power of the unit is a bound by a power of `ℓ`.
  have upper : ∀ᶠ ℓ : ℕ in atTop, ∀ {x i : ℕ} {c : ℝ}, x ≤ (U ^ D ℓ) ^ i → b * i ≤ c → x ≤ (ℓ : ℝ) ^ c := by
    filter_upwards [unit, eventually_ge_atTop 1] with ℓ ⟨_, below⟩ one x i c le exponent
    calc (x : ℝ) ≤ ((U ^ D ℓ : ℕ) : ℝ) ^ i := by exact_mod_cast le
      _ ≤ ((ℓ : ℝ) ^ b) ^ i := by gcongr
      _ = (ℓ : ℝ) ^ (b * i) := (Real.rpow_mul_natCast ℓ.cast_nonneg b i).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) exponent
  refine ⟨{ M, Q, T := M, D, z := fun ℓ => 128 * M * D ℓ, c₁ := a * Real.logb U 2, two_le_M := hM, Q_pos := hQ
            c₁_pos := mul_pos a_pos θ_pos, D_computable := computable, z_computable := by polytime
            D_logarithmic := logarithmic, z_logarithmic := logarithmic.two_pow_of_le_mul _ fun _ => le_rfl
            enough_words := fun ℓ => ?words, large_grid := ?grid, few_inputs := ?inputs, low_rank := ?rank }⟩
  case words =>
    calc (Q : ℝ) ^ (2 * D ℓ) ≤ Real.exp (16 * M ^ 2) ^ D ℓ := by rw [pow_mul]; gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  case grid =>
    have slack : ∀ᶠ ℓ : ℕ in atTop, 2 * (ℓ : ℝ) ^ 2 ≤ (((ℓ : ℝ) ^ a) ^ N) ^ γ := by growth
    filter_upwards [grows.eventually sizes, unit, upper, slack] with ℓ ⟨large, small, _⟩ ⟨above, _⟩ upper slack
    refine ⟨slack.trans (Real.rpow_le_rpow (by positivity) ?_ γ_pos.le), upper small polynomial⟩
    exact (pow_le_pow_left₀ (by positivity) above N).trans (by exact_mod_cast large)
  case inputs =>
    filter_upwards [grows.eventually sizes, upper] with ℓ ⟨_, _, few⟩ upper using upper few alice
  case rank =>
    filter_upwards [grows.eventually (rankLoss_le hM Q), unit, eventually_gt_atTop 0] with ℓ low ⟨above, _⟩ positive
    have : (ℓ : ℝ) ^ (a * Real.logb U 2) ≤ 2 ^ D ℓ := calc
      _ ≤ ((U ^ D ℓ : ℕ) : ℝ) ^ Real.logb U 2 := by rw [Real.rpow_mul ℓ.cast_nonneg]; gcongr
      _ = ((U : ℝ) ^ Real.logb U 2) ^ D ℓ := by rw [Nat.cast_pow, Real.rpow_pow_comm U.cast_nonneg]
      _ = _ := by rw [Real.rpow_logb (by positivity) one_lt_U.ne' two_pos]
    rw [Real.rpow_neg ℓ.cast_nonneg, ← one_div]
    exact low.trans (one_div_le_one_div_of_le (by positivity) this)

end OilAndVinegar.Mosaic
