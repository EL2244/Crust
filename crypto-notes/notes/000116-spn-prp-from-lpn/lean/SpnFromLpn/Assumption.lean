import SpnFromLpn.Definitions
import Shared.Cryptography.Levels
import Shared.Cryptography.Indist
import Shared.LinearAlgebra.GrowthTactic

/-!
# The assumption (Definition 6.1)

The reductions use LPN in one dimension at a time. The stronger assumptions of Theorem 9.19 imply that of Theorem 1.1.
-/

noncomputable section
namespace SpnFromLpn
open Cryptography Filter

/-- What `DecisionLPN` asks in the dimension `K`: with `S` gates and as many samples, the advantage is at most `ε`. -/
def LPNHard (K : ℕ) (η : ℝ) (S : ℕ) (ε : ℝ) : Prop := ∀ m ≤ S, (lpn K m η).DecisionHard S ε

variable {K S S' : ℕ} {η ε ε' β : ℝ}

theorem LPNHard.nonneg (h : LPNHard K η S ε) : 0 ≤ ε := Indist.nonneg (h S le_rfl)

theorem LPNHard.mono (h : LPNHard K η S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : LPNHard K η S' ε' :=
  fun m few => Indist.mono (h m (few.trans hS)) hS hε

theorem LPNHard.of_le (h : LPNHard K η S (1 / S)) (pos : 0 < S') (le : S' ≤ S) : LPNHard K η S' (1 / S') :=
  h.mono le (one_div_natCast_le pos le)

theorem monotonic_lpnHard (η : ℕ → ℝ) : Monotonic fun K => LPNHard K (η K) := fun _ _ _ _ _ => LPNHard.mono

theorem Quasipolynomially.polynomially {P : ℕ → ℕ → ℝ → Prop} (h : Quasipolynomially P) (hP : Monotonic P) :
    Polynomially P := fun c =>
  (h 2).of_le hP (show ∀ᶠ N : ℕ in atTop, 0 < N ^ c ∧ N ^ c ≤ 2 ^ Nat.log 2 N ^ 2 by growth)

theorem lowNoise_of_le_rpow {η : ℕ → ℝ} (C : ℕ) (pos : 0 < β) (low : ∀ᶠ N : ℕ in atTop, η N ≤ (N : ℝ) ^ (-β)) :
    LowNoise C η := by
  have slower : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-β) ≤ 1 / Real.logb 2 N ^ C := by growth
  filter_upwards [low, slower] with N using le_trans

end SpnFromLpn
