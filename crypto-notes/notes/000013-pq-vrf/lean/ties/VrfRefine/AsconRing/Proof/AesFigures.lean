import VrfRefine.AsconRing.Statement.AesFigures
import VrfRefine.AsconRing.Proof.AesAnyKey
/-! # The figures, from those of the model -/
set_option exponentiation.threshold 1100
noncomputable section
namespace VrfRefine.AsconRing
open Vrf.Ring Vrf.Ring.Code Vrf.Core Vrf.Qrom Common
theorem root_le {x a : ℝ} (a0 : 0 ≤ a) (h : x ≤ a ^ 2) : √x ≤ a := Real.sqrt_le_iff.2 ⟨a0, h⟩
theorem prefixes_le {D W W₀ n n₀ a : ℝ} (hD : 0 < D) (w0 : 0 ≤ W) (n0 : 0 ≤ n) (w : W ≤ W₀) (l : n ≤ n₀) (a0 : 0 ≤ a)
    (h : W₀ * (n₀ / D) ≤ a ^ 2) : prefixes D W n ≤ a + n₀ ^ 2 / 2 / D :=
  add_le_add (root_le a0 (le_trans (by have := w0.trans w; gcongr) h)) (by gcongr)
theorem aes_hides : Hides fun q d h n => suite.hideErr (2 ^ 108) 3 (Vrf.Core.work q d h) n := by
  have k (q d h n : ℕ) (l : n ≤ 2 ^ 32) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (x : (n : ℝ) ≤ a ^ 2) (y : Vrf.Core.work q d h / 2 ^ 128 ≤ b ^ 2) :
      suite.hideErr (2 ^ 108) 3 (Vrf.Core.work q d h) n ≤ (3 + 2 * a) * b + 1 / 2 ^ 63 :=
    ((Top.codeHideFigure In Bytes _ (work_nonneg ..)).2.2 n l).trans (by have := root_le a0 x; have := root_le b0 y; gcongr)
  constructor <;> intro q d h n l w <;> rw [Nat.cast_zero, mul_zero, add_zero] at w
  · exact (k q d h n l (a := 2 ^ 16) (b := 1 / 2 ^ 24) (by positivity) (by positivity) (by exact_mod_cast l) (by linarith)).trans (by norm_num)
  · exact (k q d h n (by omega) (a := 2 ^ 10) (b := 1 / 2 ^ 32) (by positivity) (by positivity) (by exact_mod_cast l) (by linarith)).trans (by norm_num)
theorem shake_hides : Hides fun q d h n => let W := Vrf.Core.work q d h
    √(W / 2 ^ 128) + n / 2 ^ 1000 + 2 * prefixes (2 ^ 128) W n + 8 * prefixes (2 ^ 256) W n := by
  constructor <;> intro q d h n l w <;> rw [Nat.cast_zero, mul_zero, add_zero] at w <;> dsimp only <;>
    have w0 : 0 ≤ Vrf.Core.work q d h := work_nonneg .. <;> have n0 := n.cast_nonneg (α := ℝ)
  · have l' : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast l
    have := root_le (x := Vrf.Core.work q d h / 2 ^ 128) (a := 1 / 2 ^ 24) (by positivity) (by linarith)
    have := prefixes_le (D := 2 ^ 128) (a := 1 / 2 ^ 8) (by positivity) w0 n0 w l' (by positivity) (by norm_num)
    have := prefixes_le (D := 2 ^ 256) (a := 1 / 2 ^ 72) (by positivity) w0 n0 w l' (by positivity) (by norm_num)
    linarith
  · have l' : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast l
    have := root_le (x := Vrf.Core.work q d h / 2 ^ 128) (a := 1 / 2 ^ 32) (by positivity) (by linarith)
    have := prefixes_le (D := 2 ^ 128) (a := 1 / 2 ^ 22) (by positivity) w0 n0 w l' (by positivity) (by norm_num)
    have := prefixes_le (D := 2 ^ 256) (a := 1 / 2 ^ 86) (by positivity) w0 n0 w l' (by positivity) (by norm_num)
    linarith
theorem sim_le {f : ℝ → ℝ} {W W₀ b : ℝ} (w0 : 0 ≤ W) (w : W ≤ W₀) (m : f W ≤ f W₀) (e : f W₀ + W₀ ^ 2 / 2 ^ 256 ≤ b) :
    f W ≤ b ∧ f W + W ^ 2 / 2 ^ 256 ≤ b :=
  have t : f W + W ^ 2 / 2 ^ 256 ≤ b := (add_le_add m (by gcongr)).trans e
  ⟨(le_add_of_nonneg_right (by positivity)).trans t, t⟩
attribute [local irreducible] Setup.Aes.calls Vrf.Vole.nv
theorem aesFigured_of (any : AesAnyKey) (kept : AesHonest) (cb : CodeBinds) : AesFigured := fun ω F hF => by
  have num : suite.calls + setup.nv In Bytes < 2 ^ 21 := (cb 128 In Bytes).2.2.2.1
  have s {W : ℝ} (w0 : 0 ≤ W) (w : W ≤ 2 ^ 100) := sim_le w0 w (QHonest.aes_mono _ _ w0 w) Top.aesFigures.1
  refine ⟨⟨_, (any ω F hF).1, fun q d h n _ w => (s (work_nonneg ..) ((work_le q d ?_).trans w)).1⟩,
    ⟨_, _, _, kept ω F hF 3, aes_hides, fun q d h n _ w => (s (work_nonneg ..) ((work_le q d ?_).trans w)).2, by omega⟩,
    fun A h n a b => ((any ω F hF).1 0 0 h n).1 A a ((Counted.classical b).mono zero_le_one le_rfl le_rfl le_rfl) |>.1⟩
  · push_cast; linarith
  · have : (suite.calls : ℝ) ≤ (2 ^ 21 : ℕ) := by exact_mod_cast (by omega : suite.calls ≤ 2 ^ 21)
    gcongr
theorem shakeFigured_of (kept : ShakeHonest) : ShakeFigured := fun ω u F hF => by
  have s {W : ℝ} (w0 : 0 ≤ W) (w : W ≤ 2 ^ 100) := sim_le (f := soundErr 13) w0 w (soundErr_mono w0 w 13) Top.soundFigures.1
  refine ⟨⟨_, shakeAnyKey ω u F hF, fun q d h n _ w => (s (work_nonneg ..) ((work_le q d ?_).trans w)).1⟩,
    _, _, _, (kept ω u F hF).1, shake_hides, fun q d h n _ w => (s (work_nonneg ..) ((work_le q d ?_).trans w)).2, by simp [nv]⟩
  · push_cast; linarith
  · have := n.cast_nonneg (α := ℝ)
    simp only [nv]; push_cast; linarith
end VrfRefine.AsconRing
