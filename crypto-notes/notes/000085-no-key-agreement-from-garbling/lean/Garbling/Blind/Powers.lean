import Garbling.Blind.Parameters

/-!
# Arithmetic with powers of `n`

Every estimate of the attack comes down to comparing powers of `n`. These lemmas take the exponents as arguments and
check the relation between them, so that the powers themselves are never expanded.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

namespace Setting
variable {σ : Setting}

theorem inv_mul_inv (σ : Setting) (a b c : ℕ) (h : a + b = c := by omega) : σ.inv a * σ.inv b = σ.inv c := by
  simp only [inv, ← h, pow_add, div_mul_div_comm, one_mul]

namespace Tuned
variable (t : σ.Tuned)
include t

theorem n_pos : 0 < σ.n := lt_of_lt_of_le (by norm_num) t.large

theorem cast_large : (1000 : ℝ) ≤ σ.n := by exact_mod_cast t.large

theorem inv_pos (a : ℕ) : 0 < σ.inv a := one_div_pos.2 (pow_pos (by linarith [t.cast_large]) a)

theorem pow_mul_inv (a b c : ℕ) (h : a + c = b := by omega) : (σ.n : ℝ) ^ a * σ.inv b = σ.inv c := by
  rw [← σ.inv_mul_inv a c b h, ← mul_assoc, inv,
    mul_one_div_cancel (pow_pos (by linarith [t.cast_large]) a).ne', one_mul]

theorem n_mul_inv (b c : ℕ) (h : 1 + c = b := by omega) : σ.n * σ.inv b = σ.inv c := by
  rw [← t.pow_mul_inv 1 b c h, pow_one]

theorem inv_le (b a : ℕ) (h : a ≤ b := by omega) : σ.inv b ≤ σ.inv a :=
  one_div_le_one_div_of_le (pow_pos (by linarith [t.cast_large]) a) (pow_le_pow_right₀ (by linarith [t.cast_large]) h)

/-- One more factor of `n` absorbs any constant that we meet. -/
theorem inv_small (b a : ℕ) (h : a < b := by omega) : 1000 * σ.inv b ≤ σ.inv a :=
  (mul_le_mul t.cast_large (t.inv_le b (1 + a)) (t.inv_pos b).le (Nat.cast_nonneg _)).trans (t.n_mul_inv (1 + a) a).le

theorem pow_le (a b : ℕ) (h : a ≤ b := by omega) : σ.n ^ a ≤ σ.n ^ b := Nat.pow_le_pow_right t.n_pos h

theorem pow_small (a b : ℕ) (h : a < b := by omega) : 1000 * σ.n ^ a ≤ σ.n ^ b :=
  (Nat.mul_le_mul_right _ t.large).trans ((pow_succ' _ _).ge.trans (t.pow_le (a + 1) b))

theorem pow_pos (a : ℕ) : 0 < σ.n ^ a := Nat.pow_pos t.n_pos

/-- The probability of one guess. -/
theorem guess_eq : 1 / (σ.x : ℝ) ^ 18 = σ.inv 1800 := by rw [t.x_eq, Nat.cast_pow, ← pow_mul, inv]

/-- A union bound over at most `n ^ a` events. -/
theorem card_mul_inv {k : ℕ} {a : ℕ} (le : k ≤ σ.n ^ a) (b c : ℕ) (h : a + c = b := by omega) : k * σ.inv b ≤ σ.inv c :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (t.inv_pos b).le).trans (t.pow_mul_inv a b c h).le

theorem drift_nonneg : 0 ≤ σ.drift := mul_nonneg (mul_nonneg (sq_nonneg _) (t.inv_pos _).le) (t.inv_pos _).le

theorem d_pos : 0 < σ.d := t.pow_pos _

theorem div_ε₅_le {x y : ℝ} {a : ℕ} (le : x ≤ y + σ.inv a) (c : ℕ) (h : c + 4 = a := by omega) :
    x / σ.ε₅ ≤ y / σ.ε₅ + σ.inv c := by
  rwa [ε₅, div_le_iff₀ (t.inv_pos 4), add_mul, div_mul_cancel₀ _ (t.inv_pos 4).ne', σ.inv_mul_inv c 4 a h]

/-- A growth of `η` for each of the `d²` pairs and each party is within half of the drift. -/
theorem le_half_drift {η : ℝ} (h : 4 * η ≤ σ.inv 374) : 2 * ((σ.d : ℝ) ^ 2 * η) ≤ σ.drift / 2 := by
  have := t.n_pos
  rw [drift, mul_assoc, ε₄, σ.inv_mul_inv 363 11 374]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (σ.d : ℝ))]

end Tuned
end Setting

end Garbling.Blind
