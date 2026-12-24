import Shared.LinearAlgebra.Numerical
import ShannonKEM.BasicScheme.HashTable
import ShannonKEM.BasicScheme.NoiseBits
import ShannonKEM.BasicScheme.SolverProgram
/-!
# Count a rare event

The paper's Section 3. An attacker with advantage ε hashes the message with probability ε
(`advantage_le_hitRate`), and almost never does so if the transcript is uniform (`hitRate_uniform`). One
syndrome accounts for a share 1/ℓ of this distance between the square roots (`hybrid_argument`).

The solver asks of each block of columns whether it holds an error, by replacing the block and seeing
whether the syndrome still looks like one (`rate_without_error`, `rate_with_error`). Telling ε from 0 takes
about 1/ε runs, where telling 1/2 + ε from 1/2 would take 1/ε² (`counting`). This is why no square root
is lost.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
variable {D : Dimensions} {W d : ℝ} {G T : ℕ}

private theorem two_le_log (hD : D.Admissible) : (1 : ℝ) ≤ D.t ∧ 2 ≤ Real.log (8 * D.t) := by
  have t1 : (1 : ℝ) ≤ D.t := by exact_mod_cast hD.positive.1
  have := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 3 ≤ 8 * D.t by linarith)
  rw [Real.log_pow] at this
  have two := Real.log_two_gt_d9
  norm_num at this two
  exact ⟨t1, by linarith⟩

/-- **The solver.** A distinguisher that moves the square root by more than `d` finds the errors in `N`
runs for each of `2 t` blocks. -/
theorem solver_succeeds (hD : D.Admissible) {c N : ℕ} {ψ : D.Sample → ℝ} (cost : HasCost c ψ)
    (d0 : 0 < d) (moves : √(D.p₀ ψ) + d < √(D.p₁ ψ)) (hN : 0 < N ∧ N < 2 ^ D.n)
    (runs : Real.log (8 * D.t) ≤ 9 / 32 * N * d ^ 2) (checks : 2 ^ 12 * D.t ≤ 2 ^ D.c * d ^ 2)
    (budget : ((2 * D.t * N * (c + 50 * D.n ^ 3) + 2 : ℕ) : ℝ) ≤ W) : ¬ SD.IsHard ⟨D.n, D.r, D.t⟩ W := by
  obtain ⟨μ, rate⟩ := cost
  have t0 : (0 : ℝ) < 8 * D.t := by linarith [two_le_log hD]
  have one : √(D.p₁ ψ) ≤ 1 := Real.sqrt_le_one.2 <| D.secretVector.ex_le_const fun _ =>
    (unif _).ex_le_const fun _ => (rate _).trans_le (μ.pr_le_one _)
  -- The one matrix may move each rate by `d / 8`, which leaves `3 d / 4` for the count.
  obtain ⟨θ, hθ, separates⟩ := counting (a := √(D.p₀ ψ) + d / 8) (b := √(D.p₁ ψ) - d / 8)
    (by positivity) (by linarith) (by linarith) N
  obtain ⟨block, half⟩ := exists_blocks hD.positive.1
  refine not_hard hD ((coins D μ).iid (Fin N)) (solver := solver block θ)
    (fun ω _ _ _ _ hH hs => solver_cost hD hH hs block ω hθ hN) budget fun e weight => ?_
  refine le_trans (by norm_num) <| (kept_columns_determine D.gauss block ?_ rate d0 separates weight
    (Real.exp_pos _).le hD (half e weight) ?_ checks).trans <| (unif _).ex_mono fun H =>
      ((coins D μ).iid _).pr_mono fun ω kept => solve_eq kept.1 kept.2
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by simp))
  · rw [← Real.exp_log t0, ← Real.exp_add, Real.exp_le_one_iff]
    have gap : 3 / 4 * d ≤ √(D.p₁ ψ) - d / 8 - (√(D.p₀ ψ) + d / 8) := by linarith
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) gap 2) (Nat.cast_nonneg N)]

/-- If decoding is hard, one syndrome moves the square root by `d = √(8 t ln (8 t) (T + G) / W)`. -/
theorem hides_one_syndrome (hD : D.Admissible) (assumption : D.Assumption W G) (range : 0 < d ∧ d ≤ 1 / 2)
    (hd : d ^ 2 * W = 8 * D.t * Real.log (8 * D.t) * (T + G)) :
    D.HidesOneSyndrome (12 * D.n ^ 3 + T) d := by
  refine fun ψ cost => not_lt.1 fun moves => ?_
  obtain ⟨hard, ⟨W0, enough⟩, overhead⟩ := assumption
  obtain ⟨⟨t1, L2⟩, d0, half⟩ := And.intro (two_le_log hD) range
  have cube : 1 ≤ D.n ^ 3 := Nat.pow_pos (by have := hD.sizes; omega)
  have G0 : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  have square := pow_pos d0 2
  have small := pow_le_pow_left₀ d0.le half 2
  obtain ⟨N, low, high⟩ : ∃ N : ℕ, N * d ^ 2 ≤ 4 * Real.log (8 * D.t) ∧
      4 * Real.log (8 * D.t) < (N + 1) * d ^ 2 :=
    ⟨⌊4 * Real.log (8 * D.t) / d ^ 2⌋₊, (le_div_iff₀ square).1 (Nat.floor_le (by positivity)),
      (div_lt_iff₀ square).1 (Nat.lt_floor_add_one _)⟩
  have N0 : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h, Nat.cast_zero] at high; linarith
  have checks : 2 ^ 11 * D.t * Real.log (8 * D.t) ≤ 2 ^ D.c * d ^ 2 := le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left enough square.le,
      show 0 ≤ D.t * Real.log (8 * D.t) * T by positivity]) G0
  have few : (N : ℝ) < 2 ^ D.c := lt_of_mul_lt_mul_right (by
    linarith [mul_le_mul_of_nonneg_right t1 (zero_le_two.trans L2)]) square.le
  have budget : (2 * D.t * N * (T + G) : ℝ) ≤ W := le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ D.t * (T + G) by positivity)]) square
  refine solver_succeeds hD cost d0 moves ⟨N0, lt_of_lt_of_le (b := 2 ^ D.c) (by exact_mod_cast few)
    (Nat.pow_le_pow_right two_pos (by have := hD.sizes; omega))⟩ (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left L2 (zero_le_one.trans t1)]) (le_trans ?_ budget) hard
  have trials : 1 ≤ D.t * N := Nat.mul_pos hD.positive.1 N0
  exact_mod_cast show 2 * D.t * N * (12 * D.n ^ 3 + T + 50 * D.n ^ 3) + 2 ≤ 2 * D.t * N * (T + G) by
    linarith [Nat.mul_le_mul_left (D.t * N) overhead, Nat.mul_le_mul trials cube]

/-- The square-root bound, for any test. -/
theorem sqrt_real_le (hD : D.Admissible) (assumption : D.Assumption W G) {test : Bits D.Transcript → ℝ}
    (cost : IsTest T (vec id) unused test) :
    √(D.realTranscript.ex test) ≤ √((unif _).ex test) + √(D.Φ₀ * (T + G) / W) := by
  obtain ⟨t1, L2⟩ := two_le_log hD
  have W0 := assumption.range.1
  have G0 : 0 < G := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by have := hD.sizes; omega)))
    assumption.overhead
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ d ^ 2 = 8 * D.t * Real.log (8 * D.t) * (T + G) / W :=
    ⟨_, Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  rw [show D.Φ₀ * (T + G) / W = ((D.ℓA + D.ℓB) * d) ^ 2 by rw [mul_pow, hd, Dimensions.Φ₀]; ring,
    Real.sqrt_sq (by positivity)]
  rcases le_total d (1 / 2) with small | large
  · exact hybrid_argument hD (hides_one_syndrome hD assumption ⟨d0, small⟩ ((eq_div_iff W0.ne').1 hd)) cost
  -- Otherwise the bound is at least 1.
  obtain ⟨μ, rate⟩ := cost
  have two : (2 : ℝ) ≤ D.ℓA + D.ℓB := by exact_mod_cast Nat.add_le_add hD.positive.2.1 hD.positive.2.2
  linarith [Real.sqrt_le_one.2 (D.realTranscript.ex_le_const fun x => (rate x).trans_le (μ.pr_le_one _)),
    Real.sqrt_nonneg ((unif _).ex test), mul_le_mul_of_nonneg_right two d0.le]

theorem square_root_bound : SquareRootBound :=
  fun _ _ _ hD assumption test _ cheap => sqrt_real_le hD assumption (.of_programs test cheap)

theorem passive_security : PassiveSecurity := by
  intro D W G hD assumption m ℓK h price enc E
  have test : IsTest (E.cost + G) (vec id) unused (hitRate enc E) :=
    (isTest_hitRate hD price enc E).imp fun _ f => f.le (by have := assumption.overhead; omega)
  calc _ ≤ √(D.realTranscript.ex (hitRate enc E)) := Real.sqrt_le_sqrt (advantage_le_hitRate enc E)
    _ ≤ √((unif _).ex (hitRate enc E)) + √(D.Φ₀ * ((E.cost + G : ℕ) + G) / W) :=
        sqrt_real_le hD assumption test
    _ ≤ _ := add_le_add (Real.sqrt_le_sqrt (hitRate_uniform enc E))
        (Real.sqrt_le_sqrt (le_of_eq (by push_cast; ring)))

theorem loss_at_level1 : LossAtLevel1 := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, fun hard => ⟨hard, by norm_num [dimensions1], by decide⟩⟩
  have bits := Real.log_le_log (by norm_num) (show (8 * 248 : ℝ) ≤ 2 ^ 11 by norm_num)
  have two : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  simp only [Dimensions.Φ₀, dimensions1, Real.log_pow, Nat.cast_ofNat] at bits ⊢
  generalize Real.log (8 * 248) = log at bits ⊢
  linarith

end ShannonKEM.KEM.Basic
