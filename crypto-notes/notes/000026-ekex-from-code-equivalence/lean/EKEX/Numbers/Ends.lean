import EKEX.Ends
import EKEX.Run.HybridRules
import EKEX.Statements

/-! # The plans for the two ends of eKEX

The eligible vectors are the paper's. Each end has two plans: one for an observer who does slightly well on many codes, and one
for an observer who does very well on a few. -/

namespace EKEX.Ends

def blankPlans : List Plan := [
  { outer := ![0, 0, 0, 20], marked := ![0, 2, 0, 2], d := 0, t := 5, P := 300, L := 62, high := 128, r := 23, faint := 8,
    s := 17, w := 1490, usual := 1, ζ := 0.753, spread := 0.186, gap := 25.4, θ := 0.7, root := 0.006032, price := 1.286e-52 },
  { outer := ![0, 0, 0, 20], marked := ![0, 2, 0, 2], d := 0, t := 5, P := 300, L := 59, high := 124, r := 25, faint := 2,
    s := 17, w := 1490, usual := 1, ζ := 0.753, spread := 0.186, gap := 21.4, θ := 0.9, root := 0.06733, price := 8.807e-53 }]

def noisePlans : List Plan := [
  { outer := ![0, 0, 0, 20], marked := ![4, 0, 0, 0], d := 2, t := 7, P := 306, L := 61, high := 125, r := 21, faint := 4,
    s := 18, w := 888, usual := 0, ζ := 0.487, spread := 0.0902, gap := 24.8, θ := 0.8, root := 1.112e-5, price := 6.781e-57 },
  { outer := ![0, 0, 0, 20], marked := ![4, 0, 0, 0], d := 0, t := 5, P := 306, L := 61, high := 125, r := 21, faint := 4,
    s := 18, w := 888, usual := 0, ζ := 0.487, spread := 0.0902, gap := 24.8, θ := 0.7, root := 0.008381, price := 1.956e-58 }]

theorem blankPlans_valid : ∀ A ∈ blankPlans, A.Valid (blank 37 4 5181 1040) 1 ∧ A.root ≤ 1 ∧
    (A.N (blank 37 4 5181 1040), A.h (blank 37 4 5181 1040), A.P) ∈ triples ∧ 220 ≤ A.P := by decide +kernel

theorem noisePlans_valid : ∀ A ∈ noisePlans, A.Valid (noisy 37 4 3513 909 1186 12) (1 / (37 : ℕ) ^ 2) ∧ A.root ≤ 1 ∧
    (A.N (noisy 37 4 3513 909 1186 12), A.h (noisy 37 4 3513 909 1186 12), A.P) ∈ triples ∧ 220 ≤ A.P := by decide +kernel

variable {G : GateSet} {T scale : ℝ}

theorem apply_of_listed {C : Case 37} {a : ℚ} {plans : List Plan} (hard : Assumption G) (limit : scale ≤ 3600)
    (valid : ∀ A ∈ plans, A.Valid C a ∧ A.root ≤ 1 ∧ (A.N C, A.h C, A.P) ∈ triples ∧ 220 ≤ A.P) : Apply G C a (scale * 2 ^ 154) plans :=
  fun A m => let ⟨V, root, listed, large⟩ := valid A m
    ⟨V, root, hard _ _ _ listed, le_trans (by linarith only [limit]) (pow_le_pow_right₀ one_le_two large)⟩

variable (hard : Assumption G) (large : 2 ^ 135 ≤ T) (fits : T + 32 * overhead ≤ scale * 2 ^ 154) (limit : scale ≤ 3600)
include hard large fits limit

/-- The first message of eKEX. -/
theorem eKEX_hidesBlank : (observers G).HidesBlank 37 T 7.5e-5 (8.5e-5 * scale) 4 (eKEX.n 0) (eKEX.schedule.hullDim 0) := by
  rw [show eKEX.n 0 = 5181 by decide +kernel, show eKEX.schedule.hullDim 0 = 1040 by decide +kernel]
  have := Masks.overhead_nonneg
  exact Run.weaken (hidesBlank (apply_of_listed hard limit blankPlans_valid) large (by linarith only [fits, this])) le_rfl (by norm_num)
    (by norm_num [priceOf, rootOf]; linarith only [fits, this, large])

/-- A sample of eKEX. -/
theorem eKEX_hidesNoise : (observers G).HidesNoise 37 T 2.6e-10 (2.2e-10 * scale) 4 (eKEX.n 120) (eKEX.schedule.hullDim 120) 1186 12 := by
  rw [show eKEX.n 120 = 3513 by decide +kernel, show eKEX.schedule.hullDim 120 = 909 by decide +kernel]
  have := Masks.overhead_nonneg
  exact Run.weaken (hidesNoise (apply_of_listed hard limit noisePlans_valid) large (by linarith only [fits, this])) le_rfl (by norm_num)
    (by norm_num [priceOf, rootOf]; linarith only [fits, this, large])

end EKEX.Ends
