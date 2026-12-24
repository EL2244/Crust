import Vrf.Transparency.Statement.Figures
import Vrf.Transparency.Main.AesSystem
import Vrf.Transparency.Proof.Openings
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Openings
theorem all_fail {p : ℝ} {c k : ℕ} (hc : 2 ^ 20 ≤ c) (h : k * 0.6931471808 ≤ 2 ^ 20 * p) (h1 : p ≤ 1) :
    0 ≤ (1 - p) ^ c ∧ (1 - p) ^ c ≤ 1 / 2 ^ k := by
  have l2 := Real.log_two_lt_d9
  have : (2 : ℝ) ^ 20 ≤ c := by exact_mod_cast hc
  refine ⟨pow_nonneg (sub_nonneg.2 h1) _, ?_⟩
  calc (1 - p) ^ c ≤ Real.exp (-p) ^ c := pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (c * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(k * Real.log 2)) := Real.exp_le_exp.2 (by nlinarith [k.cast_nonneg (α := ℝ)])
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
theorem gives_up (dm g cap c t q k n : ℕ) (hc : 2 ^ 20 ≤ c) (v : n < top (2 ^ 128) % (2 ^ 128) ^ (cap + 1) % (2 ^ 128 - 1))
    (h : (k : ℝ) * 0.6931471808 ≤ 2 ^ 20 * (1 / 2 ^ g * (n / 2 ^ 121))) : let F := padded dm g cap c t
    F.faker.stuck ≤ 1 / 2 ^ k ∧ stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)) q ≤ (q + 1) / 2 ^ k := by
  intro F
  have lo : n ≤ Nat.card {x : F.G.Chal // x ≠ 0 ∧ Fits F.G F.tree F.cap x} := Nat.le_of_lt_succ (v.trans_le (fits cap))
  have hi : Nat.card {x : F.G.Chal // x ≠ 0 ∧ Fits F.G F.tree F.cap x} ≤ 2 ^ 121 := card_chal ▸ Finite.card_subtype_le _
  have e : valid F.G F.z (Fits F.G F.tree F.cap) =
      1 / 2 ^ g * (Nat.card {x : F.G.Chal // x ≠ 0 ∧ Fits F.G F.tree F.cap x} / 2 ^ 121) := by
    rw [valid, show Nat.card F.G.Chal = _ from card_chal, show F.z.num = 1 from rfl, show F.z.den = 2 ^ g from rfl,
      min_eq_left Nat.one_le_two_pow]; push_cast; norm_num
  rw [stuck F, stall, e, show F.z.counters = c from rfl]
  generalize Nat.card _ = m at lo hi
  obtain ⟨a, b⟩ := all_fail (p := 1 / 2 ^ g * (m / 2 ^ 121)) hc (h.trans (by gcongr)) (mul_le_one₀
    ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast hi)))
  exact ⟨b, (mul_le_mul (by exact_mod_cast min_le_left _ _) b a (by positivity)).trans_eq (mul_one_div ..)⟩
theorem givingUp : GivingUp := fun c t q hc =>
  have a := gives_up 8 9 106 c t q 160 _ hc values.1 (by norm_num)
  have b := gives_up 14 10 109 c t q 240 _ hc values.2 (by norm_num)
  ⟨a.1, a.2, b.1, b.2⟩
end Vrf.Transparency
