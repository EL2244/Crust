import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Noise.Alekhnovich
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sampling
import Shared.Cryptography.PublicKey.Repetition

/-!
# Alekhnovich's theorem

LPN with the noise rate `O(1 / √k)` gives public-key encryption. The scheme rounds the rate up to a power of two, so that
it can be sampled. One bit then gets through with a constant bias, and repetition removes the errors.

This file is also an example of how a scheme at one length becomes an asymptotic theorem.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Real Shared

namespace Alekhnovich
variable {L : Level} [L.IsStandard] {C k : ℕ} {η : ℕ → ℝ}

/-- A power of two between `√(C / k)` and `2 √(C / k)`. -/
def rate (C k : ℕ) : ℝ := 1 / 2 ^ ((k / C).log2 / 2)

theorem rate_pos : 0 < rate C k := by unfold rate; positivity

theorem rate_spec (hC : 0 < C) (large : 16 * C ≤ k) :
    rate C k ≤ 1 / 4 ∧ C ≤ k * rate C k ^ 2 ∧ k * rate C k ^ 2 ≤ 4 * C := by
  have quotient : 2 ^ 4 ≤ k / C := (Nat.le_div_iff_mul_le hC).2 large
  have four := (Nat.le_log2 (by omega)).2 quotient
  have small : 2 ^ 2 ≤ 2 ^ ((k / C).log2 / 2) := Nat.pow_le_pow_right two_pos (by omega)
  have below : 2 ^ ((k / C).log2 / 2 * 2) * C ≤ k :=
    (Nat.le_div_iff_mul_le hC).1 ((Nat.le_log2 (by omega)).1 (by omega))
  have above : k < 2 ^ ((k / C).log2 / 2 * 2 + 2) * C :=
    (Nat.div_lt_iff_lt_mul hC).1 ((Nat.log2_lt (by omega)).1 (by omega))
  rw [pow_add] at above
  rw [pow_mul] at below above
  rw [rate, one_div_pow, mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ _) ^ 2),
    div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ _) ^ 2)]
  exact ⟨one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast small), by norm_cast; linarith, by norm_cast; linarith⟩

theorem isEfficient (C : ℕ) : Encryption.IsEfficient fun k => alekhnovich (2 * k) (rate C k) := by
  unfold alekhnovich rate
  constructor <;> efficient

/-- The bias in favor of the message is a constant. -/
theorem correct_at_rate (hC : 0 < C) (large : 16 * C ≤ k) :
    (alekhnovich (2 * k) (rate C k)).Correct (1 / 2 - exp (-(64 * C)) / 4) := by
  obtain ⟨small, -, above⟩ := rate_spec hC large
  have pos := rate_pos (C := C) (k := k)
  generalize rate C k = r at *
  have factor : exp (-(4 * r ^ 2)) ≤ 1 - 2 * r ^ 2 := by
    have square : r ^ 2 ≤ 1 / 4 := by nlinarith
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    nlinarith [add_one_le_exp (4 * r ^ 2), sq_nonneg r]
  have bias : exp (-(64 * C)) ≤ (1 - 2 * r ^ 2) ^ (2 * (2 * k)) := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le factor _)
    rw [← exp_nat_mul, exp_le_exp]
    push_cast
    linarith
  exact fun m => (correct pos.le (by linarith) m).trans (by nlinarith [exp_pos (-(64 * C))])

theorem hides_at_rate (h : DecisionLPN L η) (hC : 0 < C) (low : ∀ᶠ k : ℕ in atTop, k * η k ^ 2 ≤ C) :
    L fun k => (alekhnovich (2 * k) (rate C k)).Hides := by
  have rounded : DecisionLPN L (rate C) := h.more_noise <| by
    filter_upwards [low, eventually_ge_atTop (16 * C)] with k low large
    obtain ⟨small, below, -⟩ := rate_spec hC large
    have square := le_of_mul_le_mul_left (low.trans below) (Nat.cast_pos.2 (by omega))
    exact ⟨by nlinarith [rate_pos (C := C) (k := k)], by linarith⟩
  have dimension : PolyBounded fun k => 2 * k + 1 := ((PolyBounded.const 2).mul .id).add (.const 1)
  exact Level.of_reduces (rounded.normalForm dimension) (.linear (by monotonic) (by monotonic) (.const 1)
    ((PolyBounded.const 2).mul (dimension.pow 2)) (.const 4) (.of_forall fun k S ε _ h =>
      (hides h (by rw [one_mul])).mono le_rfl (by norm_num)))

end Alekhnovich

variable {L : Level} [L.IsStandard] {C : ℝ} {η : ℕ → ℝ}

/-- **Alekhnovich's theorem.** -/
theorem DecisionLPN.encryptionExists (h : DecisionLPN L η) (low : ∀ᶠ k : ℕ in atTop, k * η k ^ 2 ≤ C) :
    EncryptionExists L := by
  obtain ⟨D, hD⟩ := exists_nat_gt (max 0 C)
  have pos : 0 < D := Nat.cast_pos.1 ((le_max_left _ _).trans_lt hD)
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (by positivity : 0 < exp (-(64 * D)) / 4)
  exact .of_noticeable (Alekhnovich.isEfficient D) (.const (q + 1))
    ((eventually_ge_atTop (16 * D)).mono fun k large =>
      ⟨q.succ_pos, fun m => (Alekhnovich.correct_at_rate pos large m).trans (by push_cast; linarith)⟩)
    (Alekhnovich.hides_at_rate h pos (low.mono fun _ le => le.trans ((le_max_right _ _).trans hD.le)))

theorem SearchLPN.encryptionExists (h : SearchLPN L η) (low : ∀ᶠ k : ℕ in atTop, k * η k ^ 2 ≤ C) : EncryptionExists L :=
  h.decision.encryptionExists low

end Cryptography
