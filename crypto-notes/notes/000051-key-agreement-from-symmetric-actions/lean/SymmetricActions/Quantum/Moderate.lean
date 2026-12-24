import Shared.Complexity.PolyTime.Calculus.Loop
import Shared.Cryptography.Levels

/-! # Costs of the order `n ^ O(√n)` -/

noncomputable section
namespace SymmetricActions.Quantum
open Filter Complexity Cryptography

/-- `f n ≤ n ^ O(√n)`. -/
def Moderate (f : ℕ → ℕ) : Prop := ∃ C, ∀ n, 2 ≤ n → f n ≤ n ^ (C * Nat.sqrt n)

namespace Moderate
variable {f g : ℕ → ℕ}

theorem of_le (h : Moderate f) (le : ∀ n, g n ≤ f n) : Moderate g := h.imp fun _ h n hn => (le n).trans (h n hn)

theorem mul : Moderate f → Moderate g → Moderate fun n => f n * g n
  | ⟨C, hf⟩, ⟨D, hg⟩ => ⟨C + D, fun n hn => (Nat.mul_le_mul (hf n hn) (hg n hn)).trans_eq (by rw [add_mul, pow_add])⟩

/-- A polynomial factor may be lost `O(√n)` times. -/
theorem pow (h : PBound enc f) (k : ℕ) : Moderate fun n => f n ^ (k * (Nat.sqrt n + 1)) := by
  obtain ⟨c, hc⟩ := PBound.exists_le_pow (n := fun a : {n : ℕ // 2 ≤ n} => a.1) (h.pull Subtype.val .self) (·.2)
  refine ⟨2 * c * k, fun n hn => (Nat.pow_le_pow_left (hc ⟨n, hn⟩) _).trans ?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega : 0 < n) (by nlinarith [Nat.mul_le_mul_left (c * k) (Nat.sqrt_pos.2 (by omega : 0 < n))])

theorem of_pbound (h : PBound enc f) : Moderate f := (pow h 1).of_le fun _ => Nat.le_self_pow (by omega) _

/-- Such a cost is less than exponential. -/
theorem le_two_pow (h : Moderate f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ 2 ^ (ε * n) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [eventually_exists_log 4 ⌈C / ε⌉₊, eventually_ge_atTop 2] with n ⟨l, large, le, short⟩ two
  have hC : (C : ℝ) ≤ l * ε := (div_le_iff₀ hε).1 (Nat.ceil_le.1 large)
  have small : l * l * Nat.sqrt n ≤ n := (Nat.mul_le_mul_right _ (Nat.le_sqrt.2 (by linarith))).trans (Nat.sqrt_le n)
  have bound : f n ≤ 2 ^ (l * (C * Nat.sqrt n)) := (h n two).trans ((Nat.pow_le_pow_left le _).trans_eq (pow_mul ..).symm)
  calc (f n : ℝ) ≤ 2 ^ ((l * (C * Nat.sqrt n) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast bound
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two <| calc
      _ ≤ (l : ℝ) * (l * ε * Nat.sqrt n) := by push_cast; gcongr
      _ = ε * (l * l * Nat.sqrt n : ℕ) := by push_cast; ring
      _ ≤ _ := by gcongr

end Moderate
end SymmetricActions.Quantum
