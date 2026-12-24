import QuantumEvenMansour.Dependent.TwoSegments
import QuantumEvenMansour.Dependent.Cycle

/-! # Dependent round keys: the two arrangements are secure

In each arrangement we place the swap rounds as in Section 11.1, let cuckoo hashing pick the bad keys, and run the hybrid
argument. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset
open Fintype (card)
variable {X Key : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key] [Nonempty Key] {w n r q : ℕ}

/-! ## Two segments -/

/-- In a segment of 2w − 1 rounds, the swap rounds are 1, 2, w, w + 1 and 2w − 1. Here they are counted from 0. -/
def segmentVoters (w : ℕ) : Finset (Fin (2 * w - 1)) := {c | c.val ∈ [0, 1, w - 1, w, 2 * w - 2]}

theorem spaced_segmentVoters (hw : w = 3 ∨ w = 4 ∨ w = 6) : Spaced w (segmentVoters w) := by
  rcases hw with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide +kernel⟩

/-- The constant for two segments. They contain 2w intervals. -/
def segmentsConstant (w : ℕ) : ℝ := segmentsCost (2 * w - 1) * √(8000 * card (SegmentInterval (2 * w - 1) w))

theorem segmentsConstant_nonneg (w : ℕ) : 0 ≤ segmentsConstant w :=
  mul_nonneg (by unfold segmentsCost; positivity) (Real.sqrt_nonneg _)

/-- **Theorem 13.1** for two segments of 2w − 1 rounds. -/
theorem twoSegmentsSecure_of_suitable {k : Key → Bool → ℕ → X} (hw : w = 3 ∨ w = 4 ∨ w = 6) (size : card X = 2 ^ n)
    (hq : 1 ≤ q) (few : Few X (2 * q)) (suitable : ∀ b, ∀ a < w, Suitable w fun K i => k K b (a + i)) :
    TwoSegmentsSecure k (2 * w - 1) q (segmentsConstant w * q * √(eta w n (card Key) (2 * q))) := by
  have : NeZero (2 * w - 1) := ⟨by omega⟩
  have : Nonempty (SegmentInterval (2 * w - 1) w) := ⟨(false, ⟨0, by omega⟩)⟩
  have distinct (s : SegmentInterval (2 * w - 1) w) (i : ℕ) (hi : i < w) (j : ℕ) (hj : j < w)
      (same : (s.1, Fin.ofNat (2 * w - 1) (s.2 + i)) = (s.1, Fin.ofNat (2 * w - 1) (s.2 + j))) : i = j := by
    have same := congrArg (·.2.val) same
    have inside := s.2.2
    simp only [Fin.val_ofNat] at same
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same
    omega
  obtain ⟨good, setting⟩ := exists_setting (key := fun (s : SegmentInterval (2 * w - 1) w) K i => k K s.1 (s.2 + i))
    size (by omega) few distinct fun s => suitable s.1 s.2 (by have := s.2.2; omega)
  refine (segments_secure setting (spaced_segmentVoters hw)).weaken (le_of_eq ?_)
  rw [Real.sqrt_mul' _ (eta_nonneg _ _ _ _), segmentsConstant]
  ring

/-! ## The cycle -/

/-- In a cycle, the swap rounds are w − 2, w − 1 and w. Here they are counted from 0. -/
def cycleVoters (w r : ℕ) : Finset (Fin r) := {c | w ≤ c.val + 3 ∧ c.val < w}

theorem centered_cycleVoters (hw : 3 ≤ w) (hr : 2 * w ≤ r + 3) : Centered w (cycleVoters w r) := by
  refine ⟨card_eq_three.2 ⟨⟨w - 3, by omega⟩, ⟨w - 2, by omega⟩, ⟨w - 1, by omega⟩, ?_, ?_, ?_, Finset.ext fun c => ?_⟩,
    ⟨hw, hr⟩, fun c hc => (mem_filter.1 hc).2⟩ <;>
    simp only [cycleVoters, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ne_eq, Fin.ext_iff] <;> omega

/-- The constant for a cycle. It contains r + 1 intervals. -/
def cycleConstant (r : ℕ) : ℝ := cycleCost r * √(8000 * card (Fin (r + 1)))

theorem cycleConstant_nonneg (r : ℕ) : 0 ≤ cycleConstant r :=
  mul_nonneg (by unfold cycleCost; positivity) (Real.sqrt_nonneg _)

/-- **Theorem 13.1** for a cycle of at least 2w − 3 rounds besides round 0. -/
theorem cycleSecure_of_suitable {k : Key → ℕ → X} (hw : 3 ≤ w) (hr : 2 * w ≤ r + 3) (size : card X = 2 ^ n) (hq : 1 ≤ q)
    (few : Few X (2 * q)) (suitable : ∀ a, Suitable w fun K i => k K ((a + i) % (r + 1))) :
    CycleSecure k r q (cycleConstant r * q * √(eta w n (card Key) (2 * q))) := by
  have distinct (a : Fin (r + 1)) (i : ℕ) (hi : i < w) (j : ℕ) (hj : j < w)
      (same : Fin.ofNat (r + 1) (a + i) = Fin.ofNat (r + 1) (a + j)) : i = j := by
    have : i % (r + 1) = j % (r + 1) := Nat.ModEq.add_left_cancel' a.val (congrArg Fin.val same)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  obtain ⟨good, setting⟩ := exists_setting (key := fun (a : Fin (r + 1)) K i => k K ((a + i) % (r + 1)))
    size (by omega) few distinct fun a => suitable a
  refine (cycle_secure setting (centered_cycleVoters hw hr)).weaken (le_of_eq ?_)
  rw [Real.sqrt_mul' _ (eta_nonneg _ _ _ _), cycleConstant]
  ring

end QuantumEvenMansour.Dependent
