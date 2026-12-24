import LpnObfuscation.Conclusions.FixedSetting
import LpnObfuscation.Parameters.LowRate

/-! # LPN at an inverse-polynomial rate (Theorem 7.3) -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter

/-- **Theorems 7.3 and 7.6.** -/
theorem low_rate : LowRate := by
  intro V q hq
  -- Extra gates `G` stand in for the attackers, and LPN meets the three demands against them in one fixed setting.
  obtain ⟨G, c₀, loss, c, construction, stays_hard⟩ := V.exists_gates fun x => Set.Icc 0 (1 / 2 ^ (x / q))
  obtain ⟨W, j, C₀, extra, setting, demands⟩ := hypothesis_of_low_rate construction.large q
  filter_upwards [eventually_ge_atTop C₀] with C more μ rate
  have met {level : ℕ → ℕ} (monotone : Monotone level) (low : ∀ᶠ z in atTop, level z ≤ 2 ^ z)
      (hard : ∀ᶠ ζ in atTop, V.LpnHard (2 ^ (q * ζ)) (2 ^ (C * ζ)) (μ ζ) (c * (level ζ + (q + C₀ + extra + 1) * ζ))) :
      ∀ᶠ z in atTop, ∀ L ≤ level z, Quoted.Hypothesis G κ W j z L := by
    obtain ⟨N, hard⟩ := eventually_atTop.1 hard
    filter_upwards [demands, low, eventually_ge_atTop (N + 2)] with z demands low hz L hL
    refine demands G L (hL.trans low) fun ζ hζ => ?_
    have transfer := stays_hard (q * ζ) (C₀ * ζ) (L + extra * z)
    rw [Nat.mul_div_cancel_left ζ hq] at transfer
    refine transfer ⟨μ ζ, rate ζ (by omega),
      (hard ζ (by omega)).mono (two_pow_le (Nat.mul_le_mul_right ζ more)) (Nat.mul_le_mul_left c ?_)⟩
    linarith [monotone hζ, Nat.mul_le_mul_left extra hζ, Nat.zero_le N]
  constructor
  · refine fun hard => construction.polynomial setting fun i => met (fun _ _ => Nat.mul_le_mul_left i) (by growth) ?_
    exact (hard (c * (i + (q + C₀ + extra + 1)))).mono fun ζ h => h.mono le_rfl (le_of_eq (by ring))
  · refine fun r hr hard => construction.subexponential setting (r := 2 * r) (by omega) <|
      met (fun _ _ h => two_pow_le (Nat.div_le_div_right h)) (.of_forall fun z => two_pow_le (Nat.div_le_self ..)) ?_
    filter_upwards [hard, eventually_sqrt_level hr c (q + C₀ + extra + 1) 1] with ζ h room
    exact h.mono le_rfl (by simpa using room)

end LpnObfuscation
