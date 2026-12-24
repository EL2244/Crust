import Vrf.Hash.Walk.Proof.Kernel
import Vrf.Hash.Walk.Proof.Loop
import Vrf.Hash.Walk.Statement
noncomputable section
namespace Vrf.Hash.Walk
open Check
theorem of_bound {b q : ℕ} {x : ℝ} (h : b ≤ 2 ^ 192) (hx : x ≤ b * q / one) : x ≤ q / 2 ^ 128 := by
  have : (b : ℝ) ≤ 2 ^ 192 := by exact_mod_cast h
  refine hx.trans ?_
  rw [one_cast, show 320 = 192 + 128 from rfl, pow_add, ← mul_div_mul_left (q : ℝ) (2 ^ 128) (c := 2 ^ 192) (by positivity)]
  gcongr
theorem numbers : Numbers := fun q =>
  ⟨of_bound bound_short (bound_sound (Q := 1024) (e := 10) (by norm_num) far_short 14 q),
   of_bound bound_long (bound_sound (Q := 1024) (e := 4) (by norm_num) far_long 35 q)⟩
theorem misses_of (n c : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : x = n) {N : ℕ} (hN : N = n * c) : (1 - 1 / x) ^ N ≤ 1 / 2 ^ c := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (1 - 1 / n : ℝ) ^ n ≤ 1 / 2 :=
    (Real.one_sub_div_pow_le_exp_neg h1).trans (Real.exp_neg_one_lt_d9.le.trans (by norm_num))
  rw [hx, hN, pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (by rw [sub_nonneg]; exact div_le_one_of_le₀ h1 (by linarith)) _) h c
theorem misses : (1 - 1 / 2 ^ 20 : ℝ) ^ 2 ^ 25 ≤ 1 / 2 ^ 32 := misses_of (2 ^ 20) 32 (by norm_num) (by norm_num) (by norm_num)
theorem scaled (N D n : ℕ) (hD : 0 < D) (h : N ≤ D) : (1 - (N : ℝ) / D) ^ n = ((D - N) ^ n : ℕ) / (D ^ n : ℕ) := by
  have : (D : ℝ) ≠ 0 := by positivity
  push_cast [Nat.cast_sub h]; rw [← div_pow]; congr 1; field_simp
theorem figures : Figures := by
  refine ⟨by have := misses; generalize (1 - 1 / 2 ^ 20 : ℝ) ^ 2 ^ 25 = x at this ⊢; norm_num at this ⊢; linarith, ?_⟩
  have e1 := scaled 1 (2 ^ 14) (2 ^ 11) (by norm_num) (by norm_num)
  have e2 := scaled ((2 ^ 14 - 1) ^ 2 ^ 11) ((2 ^ 14) ^ 2 ^ 11) 35 (by decide +kernel) (by decide +kernel)
  have a : ((2 ^ 14) ^ 2 ^ 11) ^ 35 < ((2 ^ 14) ^ 2 ^ 11 - (2 ^ 14 - 1) ^ 2 ^ 11) ^ 35 * 2 ^ 109 := by decide +kernel
  have b : ((2 ^ 14) ^ 2 ^ 11 - (2 ^ 14 - 1) ^ 2 ^ 11) ^ 35 * 2 ^ 108 < ((2 ^ 14) ^ 2 ^ 11) ^ 35 := by decide +kernel
  have d : 0 < ((2 ^ 14) ^ 2 ^ 11) ^ 35 := by decide +kernel
  rw [Nat.cast_one, Nat.cast_pow 2 14, Nat.cast_ofNat] at e1
  simp only [e1, e2]
  generalize ((2 ^ 14) ^ 2 ^ 11) ^ 35 = D at a b d
  generalize ((2 ^ 14) ^ 2 ^ 11 - (2 ^ 14 - 1) ^ 2 ^ 11) ^ 35 = N at a b
  have d' : (0 : ℝ) < D := Nat.cast_pos.2 d
  rw [div_lt_div_iff₀ (by positivity) d', div_lt_div_iff₀ d' (by positivity), one_mul]
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
end Vrf.Hash.Walk
