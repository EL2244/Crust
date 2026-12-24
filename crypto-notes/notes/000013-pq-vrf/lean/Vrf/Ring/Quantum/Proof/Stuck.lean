import Vrf.Ring.Proof.Stuck
import Vrf.Ring.Cipher.Statement.Suite
/-! # The chance that no counter serves, at the code's tree -/
noncomputable section
namespace Vrf.Ring.Code
open Classical Vrf.Vole
theorem never_le (S : Setup) (X M : Type) (h1 : S.z.num = 2 ^ 7) (h2 : S.z.den = 2 ^ 16) (h3 : S.z.counters = 2 ^ 32)
    (a : 2 * 743 ^ 11 ≤ Nat.card {c : S.G.Chal // c ≠ 0 ∧ Fits S.G S.tree S.cap c}) (b : Nat.card S.G.Chal = 2 ^ 121) :
    (S.whole X M).faker.stuck ≤ 1 / 2 ^ 340 := by
  have e : (S.whole X M).faker.stuck = (1 - valid S.G S.z (Fits S.G S.tree S.cap)) ^ S.z.counters := hashedStuck ..
  have c : Nat.card {c : S.G.Chal // c ≠ 0 ∧ Fits S.G S.tree S.cap c} ≤ 2 ^ 121 :=
    b ▸ Nat.card_le_card_of_injective _ Subtype.val_injective
  have h : 240 / 2 ^ 32 ≤ valid S.G S.z (Fits S.G S.tree S.cap) ∧ valid S.G S.z (Fits S.G S.tree S.cap) ≤ 1 := by
    rw [valid, b, h1, h2]
    generalize Nat.card {c : S.G.Chal // c ≠ 0 ∧ Fits S.G S.tree S.cap c} = n at a c
    have a' : (2 * 743 ^ 11 : ℝ) ≤ n := by exact_mod_cast a
    have c' : (n : ℝ) ≤ 2 ^ 121 := by exact_mod_cast c
    norm_num; constructor <;> linarith
  rw [e]
  generalize valid S.G S.z (Fits S.G S.tree S.cap) = p at h
  have l2 := Real.log_two_lt_d9
  have n : (S.z.counters : ℝ) = 2 ^ 32 := by rw [h3]; norm_num
  calc (1 - p) ^ S.z.counters ≤ Real.exp (-p) ^ S.z.counters := pow_le_pow_left₀ (sub_nonneg.2 h.2) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (S.z.counters * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((340 : ℕ) * Real.log 2)) := Real.exp_le_exp.2 (by rw [n]; push_cast; nlinarith [h.1])
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
theorem salted_never (s : ℕ) (X M : Type) : ((salted s).whole X M).faker.stuck ≤ 1 / 2 ^ 340 := never_le _ X M rfl rfl rfl shortShare.1 shortShare.2
end Vrf.Ring.Code
