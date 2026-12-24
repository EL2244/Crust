import WorstCaseCodes.Cost
import WorstCaseCodes.Reduction.Parameters
import WorstCaseCodes.Reduction.Practice
import WorstCaseCodes.Statements

/-!
# Theorem 3.1: a decoder from a solver

The algorithm is in `Decoder`, and `Cost` shows that it runs in polynomial time. The argument that it decodes is:

* `Reduction/GoodPairs`: in every valid state, the sums of a random pair are not too noisy, and few positions are skipped.
* `Reduction/Failure`: on such a pair the solver either succeeds, or its failure points at a position and a steady layer.
* `Reduction/PartialDetector`: using the unknown error as that layer gives a partial detector for the position.
* `Reduction/Majority`: `K` partial detectors give a detector of the next level.
* `Reduction/Practice`: there is room for only `n h K` partial detectors, so the failures run out.

It remains to see that one of the values that the decoder tries for its parameters is right.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter Real

/-- Rounding the rate of the errors down to the grid hardly changes their distribution. -/
theorem exists_rate {n m T : ℕ} {w : ℝ} (hm : 0 < m) (hT : 0 < T) (two : 2 ≤ w) (le : w ≤ n) :
    ∃ rate : Fin (grid n m T + 1), rate.val / grid n m T * n ≤ w ∧ w ≤ 2 * (rate.val / grid n m T * n) ∧
      Close (1 / n) (bernoulliBits (Fin n) (w / n)) (bernoulliBits (Fin n) (rate.val / grid n m T)) := by
  have n_pos : (0 : ℝ) < n := by linarith
  have fine : (n : ℝ) ^ 2 ≤ grid n m T := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8 * m * T)).trans (Nat.le_pow_clog one_lt_two _)
  have pos : (0 : ℝ) < grid n m T := (pow_pos n_pos 2).trans_le fine
  have below : (⌊w / n * grid n m T⌋₊ / grid n m T : ℝ) ≤ w / n :=
    (div_le_iff₀ pos).2 (Nat.floor_le (mul_nonneg (div_nonneg (by linarith) n_pos.le) pos.le))
  have near : n * (w / n - ⌊w / n * grid n m T⌋₊ / grid n m T) ≤ 1 / n :=
    calc _ ≤ (n * (1 / grid n m T) : ℝ) := mul_le_mul_of_nonneg_left (by
          rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ pos]; exact (Nat.lt_floor_add_one _).le) n_pos.le
      _ ≤ (n * (1 / n ^ 2) : ℝ) := by gcongr
      _ = _ := by field_simp
  refine ⟨⟨⌊w / n * grid n m T⌋₊,
    Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_left pos.le ((div_le_one n_pos).2 le)))⟩,
    (le_div_iff₀ n_pos).1 below, ?_, (Noise.close_bernoulli _ _ _).mono ?_⟩
  · rw [mul_sub, mul_div_cancel₀ _ n_pos.ne'] at near
    linarith [(div_le_one n_pos).2 (by linarith : (1 : ℝ) ≤ n)]
  · rwa [Fintype.card_fin, abs_of_nonneg (sub_nonneg.2 below)]

/-- The decoder fails with probability `O(1 / X)`. As in `Params.inRange_of_large`, `u ^ h` stands for `w ^ (γ / 6)`. -/
theorem failureProb_decoder_le {h n k m T : ℕ} {X w u τ : ℝ} {C : BinaryCode n} {G : Matrix (Fin k) (Fin n) F2}
    {pad : Matrix (Fin k) (Fin k) F2} {solver : Solver k m} (h_pos : 0 < h) (m_pos : 0 < m) (T_pos : 0 < T)
    (X_large : 196 * 2 ^ K h ≤ X) (X_large' : (2 ^ h) ^ 2 ≤ X) (X_le : X ≤ u) (u_le : u ^ 3 ≤ w)
    (levels : w ^ 2 ≤ ((u ^ h) ^ 6) ^ h) (half : τ ≤ 1 / 2)
    (condition : X * (w ^ 2 * (u ^ h) ^ 6) * (Nat.log 2 (4 * m * n * T) + 1 : ℕ) ≤ τ * n)
    (solves : 1 / T ≤ solveProb τ solver) (presents : Presents G pad C) (orthogonal : SelfOrthogonal C)
    (distance : C.DistanceAtLeast (n / (u ^ h) ^ 2)) :
    failureProb C w (decoder h T G pad solver) ≤ failureConstant h / X := by
  have X_ge : 196 ≤ X := le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one_le_two)) X_large
  have u_one : 1 ≤ u := by linarith
  have cube : X ≤ u ^ 3 := X_le.trans (le_self_pow₀ u_one (by norm_num))
  have w_le : w ≤ n :=
    calc w ≤ 1 * (w ^ 2 * 1) * (1 : ℕ) := by push_cast; nlinarith
      _ ≤ X * (w ^ 2 * (u ^ h) ^ 6) * (Nat.log 2 (4 * m * n * T) + 1 : ℕ) := by
        have : 0 < X := by linarith
        gcongr
        exacts [by linarith, one_le_pow₀ (one_le_pow₀ u_one), by omega]
      _ ≤ n := condition.trans (mul_le_of_le_one_left n.cast_nonneg (by linarith))
  -- The right guess.
  obtain ⟨rate, w_above, w_below, close⟩ := exists_rate m_pos T_pos (by linarith) w_le
  let b : Fin (n + 1) := ⟨⌈u ^ 3⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.2 (u_le.trans w_le))⟩
  let P : Params h := ⟨n, k, m, T, rate, b, G, pad⟩
  have b_below : u ^ 3 ≤ P.b := Nat.le_ceil _
  have b_above : P.b ≤ 2 * u ^ 3 := Nat.ceil_le_two_mul (by linarith)
  obtain ⟨inRange, far, τ_pos, small⟩ := P.inRange_of_large (g := u ^ h) h_pos m_pos T_pos X_large X_large' (cube.trans u_le)
    (X_le.trans (le_self_pow₀ u_one h_pos.ne')) (cube.trans b_below) w_above w_below
    (by rw [pow_right_comm, ← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) b_above h)
    (by rw [pow_right_comm]; exact pow_le_pow_left₀ (by linarith) b_below h) levels half condition
  have suit : P.Suitable solver C τ _ := ⟨inRange, presents, orthogonal, distance, far, τ_pos, half, solves⟩
  -- The other guesses do no harm, and neither does the rounding.
  refine Law.ex_le_const _ fun c => le_trans ?_ small
  have rounded : (P.noise.ex fun e => (decoder h T G pad solver (c + e)).pr (· ≠ e)) ≤
      P.badProb τ (P.n / (u ^ h) ^ 2) + 3 / P.n + 1 / P.w + 1 / P.w :=
    (ex_lightest_ne_le distance c.2 P.noise far
      (attempts := fun x (guess : Fin (grid n m T + 1) × Fin (n + 1)) =>
        Params.decode (h := h) ⟨n, k, m, T, guess.1, guess.2, G, pad⟩ solver x)
      (fun x guess => Params.inCoset_decode (P := ⟨n, k, m, T, guess.1, guess.2, G, pad⟩) presents x) (rate, b)).trans
      (add_le_add (suit.decode_fails_le c.2) (pr_heavy_le inRange))
  have rounding := (abs_le.1 (close.abs_ex_sub_le (φ := fun e => (decoder h T G pad solver (c + e)).pr (· ≠ e))
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _)).2
  exact (sub_le_iff_le_add.1 rounding).trans ((add_le_add le_rfl rounded).trans_eq (by ring))

/-- **Theorem 3.1.** -/
theorem decoder_from_solver : DecoderFromSolver := by
  intro γ γ_pos γ_le
  obtain ⟨h, hh⟩ := exists_nat_ge (2 / γ)
  have h_pos : (0 : ℝ) < h := (div_pos two_pos γ_pos).trans_le hh
  rw [div_le_iff₀ γ_pos] at hh
  obtain ⟨algorithm, polyTime, runs⟩ := exists_algorithm h
  refine ⟨algorithm, polyTime, fun δ δ_pos => ?_⟩
  obtain ⟨X, X_large, X_large', X_enough⟩ := ((eventually_ge_atTop (196 * 2 ^ K h : ℝ)).and
    ((eventually_ge_atTop ((2 ^ h) ^ 2 : ℝ)).and (eventually_ge_atTop (failureConstant h / δ)))).exists
  have X_one : 1 ≤ X := (one_le_pow₀ (one_le_pow₀ one_le_two)).trans X_large'
  obtain ⟨w₀, large⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by positivity : 0 < γ / (6 * h))).eventually_ge_atTop X)
  refine ⟨max w₀ (4 * X), ?_⟩
  intro n m w τ ε n_pos m_pos w_large half ε_pos condition solver solves G orthogonal distance
  have w_one : 1 ≤ w := by linarith [le_max_right w₀ (4 * X)]
  have w_pos : 0 < w := by linarith
  have ε_le : ε ≤ 1 := solves.trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
  have power (x : ℝ) (j : ℕ) : (w ^ x) ^ j = w ^ (x * j) := by rw [rpow_mul w_pos.le, rpow_natCast]
  have sixth : (w ^ (γ / (6 * h))) ^ h = w ^ (γ / 6) := by rw [power]; congr 1; field_simp
  simp only [runs]
  refine (failureProb_decoder_le (u := w ^ (γ / (6 * h))) (τ := τ) (Nat.cast_pos.1 h_pos) m_pos
    (Nat.ceil_pos.2 (one_div_pos.2 ε_pos)) X_large X_large' (large w ((le_max_left _ _).trans w_large)) ?_ ?_ half ?_
    (((one_div_le (by positivity) ε_pos).2 (Nat.le_ceil _)).trans solves) (presents_basis orthogonal) orthogonal ?_).trans
    ((div_le_comm₀ (by linarith) δ_pos).2 X_enough)
  · rw [power]
    refine (rpow_le_rpow_of_exponent_le w_one ?_).trans_eq (rpow_one w)
    rw [div_mul_eq_mul_div, div_le_one (by positivity), Nat.cast_ofNat]
    nlinarith
  · rw [sixth, power, power, ← rpow_natCast w 2]
    exact rpow_le_rpow_of_exponent_le w_one (by push_cast; linarith)
  · have logarithm := natLog_le_log n_pos m_pos ε_pos ε_le
    have nonneg : 0 ≤ log (4 * m * n / ε) := by linarith [(Nat.cast_nonneg _).trans logarithm]
    rw [sixth, power, ← rpow_natCast w 2, ← rpow_add w_pos, show ((2 : ℕ) + γ / 6 * (6 : ℕ) : ℝ) = 2 + γ by push_cast; ring]
    calc _ ≤ X * w ^ (2 + γ) * (4 * log (4 * m * n / ε)) := mul_le_mul_of_nonneg_left logarithm (by positivity)
      _ = 4 * X * w ^ (2 + γ) * log (4 * m * n / ε) := by ring
      _ ≤ _ := le_trans (by gcongr; exact le_max_right _ _) condition
  · rwa [sixth, power, div_eq_mul_inv, ← rpow_neg w_pos.le, show (-(γ / 6 * (2 : ℕ)) : ℝ) = -γ / 3 by push_cast; ring]

end WorstCaseCodes
