import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
import Foundations.Bits.Blocks
import Foundations.Bits.Field
import Foundations.Circuit.Local
import Foundations.Circuit.MajoritySize
import Foundations.Math.Fold
import Foundations.Math.Loss
import Foundations.Math.MvPolyFun
import Foundations.Math.Rank
import Foundations.Notions.Obfuscation
import Foundations.PolyTime.Bits.Compare
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Bridge.Regime
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.Prob.Beside
import Foundations.Prob.Hash
import Foundations.Prob.Keeps
import Foundations.Prob.Plant
import Foundations.Prob.Queries
import Foundations.Prob.ShiftedCopies
import Foundations.Prob.Stream
import Foundations.Prob.Tree
import Foundations.Prob.XorLemma

/-! # A secure generator has a long key

The remark after Definition 12.26. A generator on n bits cannot have much more than n bits of security, since a test can
guess the key. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.BiasedNoise

open Pke.Keys

/-- If a generator that stretches n bits by one bit is (S, 1/S)-pseudorandom, where S ≥ 4(n + 1), then S ≤ 2^(n + 1).
The test compares its input with the output on the zero key. -/
theorem step_le_two_pow {n c S : ℕ} {G : V n → V n × F2} (h : Step n c S (1 / S) G) (large : 4 * (n + 1) ≤ S) :
    S ≤ 2 ^ (n + 1) := by
  classical
  have test := h.secure _ ((hasCirc_eq_const (G 0)).mono (by simp; omega))
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, pr_law] at test
  have seed : ((unif (V n)).pr (· = 0)) ≤ (unif (V n)).pr fun x => G x = G 0 := Law.pr_mono _ fun _ eq => eq ▸ rfl
  rw [pr_unif_eq] at test seed
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at test seed
  have half : (1 : ℝ) / 2 ^ n = 1 / (2 ^ n * 2) + 1 / (2 ^ n * 2) := by field_simp; ring
  have le : (1 : ℝ) / (2 ^ n * 2) ≤ 1 / S := by linarith [le_of_abs_le test]
  have pos : (0 : ℝ) < S := by exact_mod_cast lt_of_lt_of_le (by omega) large
  exact_mod_cast (one_div_le_one_div (by positivity) pos).1 le

end Pke.BiasedNoise
