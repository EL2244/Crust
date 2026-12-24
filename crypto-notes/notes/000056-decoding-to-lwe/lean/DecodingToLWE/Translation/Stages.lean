import DecodingToLWE.Preliminaries.Reductions.Hardness

/-! # The four stages, against programs

The stages of Section 6.5 in the form in which the proof uses them. The constant ε is `1 / e`, and inequalities are raised to
integer powers, so `u ≤ w ^ e` means w ≥ u ^ ε. The exponent `a` bounds the attacker and all other polynomial quantities. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix

variable [Subroutines]

/-- **All-Rates-LPN.** LPN with `k` unknowns is hard at the noise rate `t / k`, for every t ≥ k ^ ε. -/
def AllRatesLPNForPrograms : Prop := ∀ e a : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t m : ℕ, k ≤ t ^ e → 2 * t ≤ k → m ≤ k ^ a →
  ProgramHard (LPN (Fin m) (Fin k) (ZMod 2) ((t : ℝ) / k)).adv (k ^ a)

/-- **Binary-Lists.** Sparse subset sum modulo 2 is hard with `u` rows and at least u ^ ε lists of length at least `u`. -/
def BinaryListsForPrograms : Prop :=
  ∀ e a : ℕ, ∃ u₀ : ℕ, ∀ u ≥ u₀, ∀ (w b : ℕ) [NeZero b], u ≤ w ^ e → u ≤ b → w * b ≤ u ^ a →
    ProgramHard (subsetSumIn (Fin u → ZMod 2) (Fin w) (ZMod b)).adv (u ^ a)

/-- **Long-Lists.** It is hard modulo every polynomial power of two, if the lists have length at least `u ^ C`. -/
def LongListsForPrograms (C : ℕ) : Prop :=
  ∀ e a : ℕ, ∃ u₀ : ℕ, ∀ u ≥ u₀, ∀ (J w b : ℕ) [NeZero b], 2 ^ J ≤ u ^ a → u ≤ w ^ e → u ^ C ≤ b →
    w * b ≤ u ^ a → ProgramHard (subsetSumMod J u w b).adv (u ^ a)

/-- **Short-Lists.** The same with lists of length at least u ^ (1 + ε). -/
def ShortListsForPrograms : Prop :=
  ∀ e a : ℕ, ∃ u₀ : ℕ, ∀ u ≥ u₀, ∀ (J w b : ℕ) [NeZero b], 2 ^ J ≤ u ^ a → u ≤ w ^ e → u ^ (e + 1) ≤ b ^ e →
    w * b ≤ u ^ a → ProgramHard (subsetSumMod J u w b).adv (u ^ a)

/-- Modulo 1 there is nothing to distinguish. -/
theorem subsetSumMod_zero_hard {u w b L : ℕ} [NeZero b] : ProgramHard (subsetSumMod 0 u w b).adv L := fun D _ => by
  have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.2 rfl
  rw [Decision.adv, Subsingleton.elim (subsetSumMod 0 u w b).real (subsetSumMod 0 u w b).random, sub_self, abs_zero]
  positivity

end DecodingToLWE
