import Vrf.Lattice.Witness.Secrecy
/-! # The work and the number of keys at which the terms beside the lattice problems reach 1 -/
noncomputable section
namespace Vrf.Lattice.Witness
open Vrf.Core Claims Claims.Step6

/-- At the work 2^level, seven bits below the exponent of the root as at categories 1 and 3, the terms pass 1 at 6 keys, and at 64
keys against classical attackers. -/
def VoidAtLevel : Prop := ∀ level last q d h N : ℕ, 2 ^ level ≤ work q d h →
  (q ≠ 0 → 1 ≤ (6 : ℕ) * (2 * rest (level + 7) last q d h N)) ∧ (q = 0 → 1 ≤ (64 : ℕ) * (2 * rest (level + 7) last q d h N))
/-- After 2^64 requests at categories 3 and 5 they pass 1 at 2^33 keys, and at 2^28 at the smaller moduli. -/
def VoidAbove : Prop := ∀ root q d h : ℕ,
  1 ≤ (2 ^ 33 : ℕ) * (2 * rest root 98 q d h (2 ^ 64)) ∧ 1 ≤ (2 ^ 28 : ℕ) * (2 * rest root 93 q d h (2 ^ 64))
/-- At category 5 they pass 1 for one key at the work 2^253, and at 2^254 against classical attackers. -/
def VoidAtFive : Prop := ∀ last q d h N : ℕ,
  (q ≠ 0 → 2 ^ 253 ≤ work q d h → 1 ≤ 2 * rest 255 last q d h N) ∧ (q = 0 → 2 ^ 254 ≤ work q d h → 1 ≤ 2 * rest 255 last q d h N)
/-- Taken once, as in Theorem 5, they pass 1 at the work 2^255. -/
def VoidOnce : Prop := ∀ last q d h N : ℕ, 2 ^ 255 ≤ work q d h → 1 ≤ rest 255 last q d h N
/-- These exponents are those of the theorems' rows. -/
def VoidRows : Prop := Moduli fun S _ root last => root = min (S.P.T + 7) 255 ∧ (S.P.T ≠ 128 → last = 98 ∨ last = 93)
def VoidPins : Prop := (VoidAtLevel ∧ VoidAbove ∧ VoidAtFive) ∧ VoidOnce ∧ VoidRows

theorem voidPins : VoidPins := by
  have z (N last : ℕ) : (0 : ℝ) ≤ (N + 1) / 2 ^ last := by positivity
  refine ⟨?_, fun last q d h N w => ?_, by unfold VoidRows Moduli; decide⟩
  swap
  · have e : (1 : ℝ) ≤ work q d h / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    have := z N last
    have : (1 : ℝ) ≤ √(work q d h / 2 ^ 255) := Real.le_sqrt_of_sq_le (by linarith)
    rw [rest]; split_ifs <;> linarith
  refine ⟨fun level last q d h N w => ?_, fun root q d h => ⟨?_, ?_⟩, fun last q d h N => ⟨fun hq w => ?_, fun hq w => ?_⟩⟩
  · have e : (1 / 128 : ℝ) ≤ work q d h / 2 ^ (level + 7) := by
      rw [le_div_iff₀ (by positivity), pow_add]; linarith
    have := z N last
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have : (1 / 12 : ℝ) ≤ √(work q d h / 2 ^ (level + 7)) := Real.le_sqrt_of_sq_le (by linarith)
      rw [rest, if_neg hq]; push_cast; linarith
    · rw [rest, if_pos hq]; push_cast; linarith
  · have := rest_ge root 98 q d h (2 ^ 64); norm_num at this ⊢; linarith
  · have := rest_ge root 93 q d h (2 ^ 64); norm_num at this ⊢; linarith
  · have : (1 / 2 : ℝ) ≤ √(work q d h / 2 ^ 255) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    have := z N last
    rw [rest, if_neg hq]; linarith
  · have : (1 / 2 : ℝ) ≤ work q d h / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    have := z N last
    rw [rest, if_pos hq]; linarith
end Vrf.Lattice.Witness
