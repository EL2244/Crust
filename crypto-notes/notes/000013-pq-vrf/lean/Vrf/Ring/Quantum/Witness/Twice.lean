import Vrf.Ring.Quantum.Statement.Hide
import Vrf.Ring.Quantum.Statement.Ideal
/-! # Figures for pseudorandomness and left-or-right anonymity, which pay δ twice -/
noncomputable section
namespace Vrf.Ring.Owned.Witness
open Vrf.Core (work)

/-- δ with 24 bytes of salt after 2^64 requests: simulation at `c`·√(W/2^128) + 2^-41, and the split bound on ε_tell. -/
def saltedDelta (c : ℝ) (q d h : ℕ) : ℝ :=
  c * √(work q d (h + 2 ^ 22) / 2 ^ 128) + 1 / 2 ^ 41 + splitCost q d (h + 2 * 2 ^ 64) (2 ^ 64) (1 / 2 ^ 128) + 1 / 2 ^ 60
/-- With 24 bytes of salt, 2δ is below 1/2 up to 2^56 queries at any depth, on AES trees (6) and so on hashed trees (4). The split bound
alone puts it above 1/2 from 2^57 queries on. With 16 bytes it is at least 1 from 2^63.5 requests on, and once W n reaches 2^124. -/
def TwiceFigures : Prop :=
  (∀ (c : ℝ) (q d h : ℕ), 0 ≤ c → c ≤ 6 → q ≤ 2 ^ 56 → d ≤ 2 ^ 56 → h ≤ 2 ^ 64 → 2 * saltedDelta c q d h < 1 / 2) ∧
  (∀ q d h : ℕ, 2 ^ 57 ≤ q → 1 / 2 < 2 * splitCost q d h (2 ^ 64) (1 / 2 ^ 128)) ∧
  ∀ W n : ℝ, 2 ^ 127 ≤ n ^ 2 ∨ 2 ^ 124 ≤ W * n → 1 ≤ 2 * (2 * prefixes (2 ^ 128) W n)
theorem twiceFigures : TwiceFigures := by
  have le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
  refine ⟨fun c q d h c0 c6 hq hd hh => ?_, fun q d h hq => ?_, fun W n h => ?_⟩
  · have hq : (q : ℝ) ≤ 2 ^ 56 := by exact_mod_cast hq
    have hd : (d : ℝ) ≤ 2 ^ 56 := by exact_mod_cast hd
    have hh : (h : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hh
    have qd : (q : ℝ) * d ≤ 2 ^ 56 * 2 ^ 56 := mul_le_mul hq hd d.cast_nonneg (by positivity)
    have w : work q d (h + 2 ^ 22) ≤ (2 ^ 33 + 2 * 2 ^ 56) ^ 2 := pow_le_pow_left₀ (by positivity)
      (add_le_add (le (by positivity) (by linarith)) (mul_le_mul_of_nonneg_left (le (by positivity) (by linarith)) zero_le_two)) 2
    have a := le (x := work q d (h + 2 ^ 22) / 2 ^ 128) (y := 0.0079) (by norm_num) ((div_le_div_of_nonneg_right w (by positivity)).trans (by norm_num))
    have a' := mul_le_mul c6 a (Real.sqrt_nonneg _) (by norm_num)
    have b := le (x := 2 * (1 / 2 ^ 128) * (q : ℝ) * d) (y := 0.0056) (by norm_num) (by rw [mul_assoc]; linarith)
    have e := le (x := 8 * (1 / 2 ^ 128) * (q : ℝ) * (((2 ^ 64 : ℕ) : ℝ) + 1)) (y := 0.177) (by norm_num) (by push_cast; linarith)
    unfold saltedDelta splitCost
    push_cast at e ⊢; linarith
  · have hq : (2 : ℝ) ^ 57 ≤ q := by exact_mod_cast hq
    have e : 1 / 4 < √(8 * (1 / 2 ^ 128) * (q : ℝ) * (((2 ^ 64 : ℕ) : ℝ) + 1)) := (Real.lt_sqrt (by norm_num)).2 (by push_cast; linarith)
    have a := Real.sqrt_nonneg (2 * (1 / 2 ^ 128) * (q : ℝ) * d)
    have b : (0 : ℝ) ≤ 2 * (1 / 2 ^ 128) * h := by positivity
    unfold splitCost; linarith
  · unfold prefixes
    rcases h with h | h
    · have := Real.sqrt_nonneg (W * (n / 2 ^ 128)); linarith
    · have : 1 / 4 ≤ √(W * (n / 2 ^ 128)) := Real.le_sqrt_of_sq_le (by rw [← mul_div_assoc]; linarith)
      have := sq_nonneg n
      linarith
end Vrf.Ring.Owned.Witness
