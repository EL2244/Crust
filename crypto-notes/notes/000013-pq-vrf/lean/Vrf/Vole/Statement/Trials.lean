import Vrf.Vole.Statement.Complete
/-! # Completeness at every parameter set

A counter is valid once in about d·2^(128 − b) trials. -/
noncomputable section
namespace Vrf.Vole
open Classical Common

/-- 2^32 counters hold s/1.44 times the expected number of trials. -/
def Trials (b d s : ℕ) : Prop := 104 ≤ b ∧ b ≤ 128 ∧ 0 < d ∧ d ≤ 64 ∧ 25 * s * (d * 2 ^ (128 - b)) ≤ 36 * 2 ^ 32
instance (b d s : ℕ) : Decidable (Trials b d s) := by unfold Trials; infer_instance
/-- Then all counters of one digest fail with chance at most 2^-s, with hashed trees and with AES trees. -/
def TrialFigures : Prop := ∀ b d s, Trials b d s →
  (∀ (G : Gadget) (z : Sizes) q, Nat.card G.Chal = 2 ^ b → z.counters = 2 ^ 32 → z.num = 2 ^ (b - 64) / d → z.den = 2 ^ 64 →
    stall z (valid G z fun _ => True) q ≤ (min (q + 1) (Fintype.card z.D) : ℕ) / 2 ^ s) ∧
  ∀ P : Cipher.Params, Nat.card P.G.Chal = 2 ^ b → P.thr = 2 ^ (b - 64) / d →
    (2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card P.G.Chal)) ^ 2 ^ 32 : ℝ) ≤ 2 ^ 256 / 2 ^ s
/-- The pairs (b, d) of the first four sets of params.json, and that of a bare key within 4 ms, reach s = 1300. Each set among which lean.price
chooses takes at most 2^25 trials, and reaches s = 184. -/
def TrialSets : Prop := (∀ y ∈ [(112, 9), (110, 2), (110, 15)], Trials y.1 y.2 1300) ∧
  ∀ b d, 104 ≤ b → b ≤ 128 → 0 < d → d ≤ 64 → d * 2 ^ (128 - b) ≤ 2 ^ 25 → Trials b d 184
end Vrf.Vole
