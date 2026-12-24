import LatticeGap.Decoder.Efficient
import LatticeGap.Simulation.Cipher
import LatticeGap.Simulation.Key
import Shared.LinearAlgebra.GrowthTactic
/-!
# A distinguisher gives a decoder (Theorem 1.1)

The distinguisher notices some step of the hybrid argument (`advantage_view_le`). Every step has a simulator
(`simulator_simulates`). So the decoder finds the closest point (`Input.le_pr_decode`), and it can be run in polynomial
time with fair coins (`exists_reduction_decode`).
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter

/-- Every step of the hybrid argument has a simulator. -/
theorem simulator_simulates : ∀ᶠ n : ℕ in atTop, ∀ (P : PrimeChoice) (ℓ j : ℕ) (s : Step n),
    Simulates (2 ^ (-n / 60 : ℝ)) (simulator P ℓ j s) (hybrid P ℓ j s) := by
  filter_upwards [keySimulator_simulates, cipherSimulator_simulates] with n key cipher P ℓ j s Q y normal hτ
  refine .bind _ fun q => .bind_left ?_ _
  obtain _ | ⟨μ, h⟩ := s
  exacts [cipher q Q y normal hτ, (key q h Q y normal hτ).bind_left _]

/-- A distinguisher with the promised advantage notices some step. -/
theorem Input.exists_noticed_step {P : PrimeChoice} (x : Input) {D : View x.n x.ℓ → Law F2} (hℓ : x.ℓ ≤ x.n)
    (large : (side x.n / 2 ^ x.n : ℝ) ≤ 1 / x.accuracy)
    (far : 1 / (x.inverseAdvantage + 1) < advantage D (view P x.n x.ℓ 0) (view P x.n x.ℓ 1)) :
    ∃ j < x.ℓ, ∃ s, 10 * (1 / x.accuracy) < advantage D (hybrid P x.ℓ j s 0 1) (hybrid P x.ℓ j s 1 1) := by
  by_contra! unnoticed
  refine far.not_ge ((advantage_view_le P D unnoticed).trans ?_)
  have hℓ : (x.ℓ : ℝ) ≤ x.n + 1 := mod_cast hℓ.trans (Nat.le_succ _)
  have nonneg : (0 : ℝ) ≤ 1 / x.accuracy := by positivity
  calc _ ≤ (x.n + 1) * (41 * (x.n + 1) * (1 / x.accuracy) : ℝ) :=
        mul_le_mul hℓ (by linarith [mul_nonneg x.n.cast_nonneg nonneg]) (by positivity) (by positivity)
    _ = _ := by rw [Input.accuracy]; push_cast; field_simp

/-- **Theorem 1.1, security.** -/
theorem distinguisher_decodes : DistinguisherDecodes := fun P => by
  obtain ⟨R, polyTime, close⟩ := exists_reduction_decode P
  refine ⟨R, polyTime, ?_⟩
  have blurring : ∀ᶠ n : ℕ in atTop, (side n : ℝ) ≤ 2 ^ (-n / 60 : ℝ) * 2 ^ n := by unfold side; growth
  have room : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-n / 60 : ℝ) * (41 * (n + 1) ^ 2 * (2 ^ (n / 100 : ℝ) + 2)) ≤ 1 := by growth
  filter_upwards [simulator_simulates, blurring, room, eventually_ge_atTop 1]
    with n simulates blurring room hn ℓ hℓ ε hε D far t d bdd
  let x : Input := ⟨n, ℓ, ⌈1 / ε⌉₊, t, ⟨d⟩⟩
  have pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  -- The errors of the simulators are below the accuracy, since the advantage is not too small.
  have accurate : (2 : ℝ) ^ (-n / 60 : ℝ) ≤ 1 / x.accuracy := by
    have : 1 / ε ≤ 2 ^ (n / 100 : ℝ) := by
      rwa [one_div_le pos (by positivity), one_div, ← Real.rpow_neg zero_le_two, ← neg_div]
    rw [le_div_iff₀ (mod_cast x.accuracy_pos), Input.accuracy]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) room
    linarith [Nat.ceil_lt_add_one (one_div_pos.2 pos).le]
  have notices := x.exists_noticed_step (P := P) (D := D) hℓ (((div_le_iff₀ (by positivity)).2 blurring).trans accurate)
    (((one_div_lt (by positivity) pos).2 ((Nat.le_ceil _).trans_lt (lt_add_one _))).trans_le far)
  have decodes := Input.le_pr_decode (x := x) hn bdd
    (fun j s Q y normal hτ => (simulates P ℓ j s Q y normal hτ).mono accurate) notices
  have := decodes.trans ((close x D).symm.pr_le t.IsClosest)
  rw [pow_succ, ← div_div] at this
  linarith

/-- **Corollary 11.5, first half.** -/
theorem secure_unless_easy : SecureUnlessEasy := fun P => or_iff_not_imp_left.2 fun broken => by
  simp only [IsSecure, UniformlyIndistinguishable, negligible_def, not_forall, not_eventually, not_le] at broken
  obtain ⟨D, hD, c, often⟩ := broken
  obtain ⟨R, polyTime, decodes⟩ := distinguisher_decodes P
  let input (p : ℕ × Target × Binary ℚ) : Input := ⟨p.1, p.1, p.1 ^ c, p.2.1, p.2.2⟩
  have runs := (polyTime.comp (φ := input) (by polytime)).samplable (D := fun p => D p.1)
    (ppt_iff.2 (hD.call (n := fun p : Σ p : ℕ × Target × Binary ℚ, View p.1 p.1 => p.1.1) (by ptime) .var))
  have noticeable : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-n / 100 : ℝ) ≤ 1 / n ^ c := by growth
  have likely : ∀ᶠ n : ℕ in atTop, (2 / 3 : ℝ) ≤ 1 - 1 / 2 ^ n := by growth
  refine ⟨_, runs, (often.and_eventually (decodes.and (noticeable.and likely))).mono ?_⟩
  rintro n ⟨far, decodes, noticeable, likely⟩ ⟨t, ⟨d⟩⟩ bdd
  have success := decodes n le_rfl _ noticeable (D n) (far.le.trans_eq (abs_abs _)) t d bdd
  rw [one_div_one_div, ← Nat.cast_pow, Nat.ceil_natCast] at success
  rw [Reduction.run_comp]
  exact likely.trans success

end LatticeGap
