import Superlinear.Oracles.Fourier

/-! # Generators of small bias (Section 18.1)

A generator stretches a short seed to a long string. It has small bias if every parity of its output is nearly a fair
coin. This file has the definition and its first consequences, and `Bilinear.lean` constructs such generators. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {X Y Seed : Type} [Strings X] [Fintype X] [Strings Y] [Fintype Y] [Strings Seed] [Fintype Seed] {δ : ℝ}

/-- No parity `ξ` tells the output of `G` on a uniform seed from a uniform string with an advantage above `δ`. The
library's `Law.SmallBias` is for vectors of bits, and here the output may be any type of strings. -/
def SmallBias (G : Seed → Y) (δ : ℝ) : Prop := ∀ ξ, |(unif Y).ex (character ξ) - (law G).ex (character ξ)| ≤ δ

theorem SmallBias.nonneg {G : Seed → Y} (bias : SmallBias G δ) : 0 ≤ δ := (abs_nonneg _).trans (bias (blank Y))

theorem ex_character_pair (ξ : X × Y) :
    (unif (X × Y)).ex (character ξ) = (unif X).ex (character ξ.1) * (unif Y).ex (character ξ.2) := by
  simp only [ex_unif_pair, character_pair, Law.ex_const_mul, Law.ex_mul_const]

/-- Uniform bits can be appended to the output. -/
theorem SmallBias.append {G : Seed → Y} (bias : SmallBias G δ) (Z : Type) [Strings Z] [Fintype Z] :
    SmallBias (fun s : Seed × Z => (G s.1, s.2)) δ := by
  intro ξ
  have first := bias ξ.1
  have second : |(unif Z).ex (character ξ.2)| ≤ 1 := Law.abs_ex_le_const _ fun _ => (abs_character _ _).le
  rw [ex_law] at first ⊢
  rw [ex_character_pair]
  simp only [ex_unif_pair, character_pair, Law.ex_const_mul, Law.ex_mul_const]
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) second).trans first

omit [Fintype X] in
@[simp] theorem zero_character [AddCommGroup X] [LinearBits X] : character (0 : X) = fun _ => 1 := funext fun y => by
  rw [character, show bits (0 : X) = 0 from funext bit_zero, zero_dotProduct, bitSign_zero]

/-- A part of the output can be dropped. -/
theorem SmallBias.snd [AddCommGroup X] [LinearBits X] {G : Seed → X × Y} (bias : SmallBias G δ) :
    SmallBias (fun s => (G s).2) δ := fun ξ => by
  simpa only [ex_character_pair, ex_law, character_pair, zero_character, Law.ex_const, one_mul] using bias (0, ξ)

/-- A generator of small bias is an averaging sampler: for a typical `u`, the mean of a bounded function over the few
points `u + G s` is close to its mean over all points. This is the remark after Lemma 18.1. -/
theorem SmallBias.sampler [AddCommGroup Y] [LinearBits Y] {G : Seed → Y} (bias : SmallBias G δ) (f : Y → ℝ)
    (bounded : ∀ u, |f u| ≤ 1) :
    (unif Y).ex (fun u => |(unif Seed).ex (fun s => f (u + G s)) - (unif Y).ex f|) ≤ δ := by
  have fools (ξ : Y) : |∑ y, (law G).mass y * character ξ y - (unif Y).ex (character ξ)| ≤ δ := by
    rw [← Law.ex_eq_sum_mass, abs_sub_comm]
    exact bias ξ
  have close := smoothing fools bounded
  simp only [← Law.ex_eq_sum_mass, ex_law] at close
  exact ex_abs_le_of_sq close bias.nonneg

end Superlinear.Recursion
