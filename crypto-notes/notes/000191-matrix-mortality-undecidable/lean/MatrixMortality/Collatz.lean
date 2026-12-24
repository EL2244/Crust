import MatrixMortality.Statements
import MatrixMortality.Background.Semigroups

/-!
# Three matrices for the Collatz iteration (Section 2.1)

The calculator has the buttons `x ↦ x/2` and `x ↦ (3x + 1)/2`. The wrong button puts a 2 into the denominator, and no
later button removes it.
-/

namespace MatrixMortality

open Matrix

namespace Collatz

/-- The two buttons. -/
def buttons : Set (Mat 2 ℤ) := {!![1, 0; 0, 2], !![3, 1; 0, 2]}

/-- The trace of a mistake: an odd numerator over an even denominator. -/
def Spoiled (w : Fin 2 → ℤ) : Prop := w 0 % 2 = 1 ∧ w 1 % 2 = 0

variable {A : Mat 2 ℤ}

theorem exists_button (m : ℕ) : ∃ A ∈ buttons, A *ᵥ ![(m : ℤ), 1] = (2 : ℤ) • ![(collatz m : ℤ), 1] := by
  simp [buttons, collatz, -mulVec_cons]
  split <;> omega

theorem right_or_spoiled (h : A ∈ buttons) (m : ℕ) :
    A *ᵥ ![(m : ℤ), 1] = (2 : ℤ) • ![(collatz m : ℤ), 1] ∨ Spoiled (A *ᵥ ![(m : ℤ), 1]) := by
  rcases h with rfl | rfl <;> simp [Spoiled, collatz, -mulVec_cons] <;> split <;> omega

theorem Spoiled.press {w : Fin 2 → ℤ} (spoiled : Spoiled w) (h : A ∈ buttons) : Spoiled (A *ᵥ w) := by
  obtain ⟨odd, even⟩ := spoiled
  rcases h with rfl | rfl <;> simp [Spoiled, vecHead, vecTail] <;> omega

/-- After any buttons, the calculator holds a Collatz iterate of `n` or shows a mistake. -/
theorem iterate_or_spoiled (n : ℕ) {W : Mat 2 ℤ} (mem : W ∈ Submonoid.closure buttons) : ∃ (c : ℤ) (w : Fin 2 → ℤ),
    c ≠ 0 ∧ W *ᵥ ![(n : ℤ), 1] = c • w ∧ ((∃ t, w = ![(collatz^[t] n : ℤ), 1]) ∨ Spoiled w) := by
  induction mem using Submonoid.closure_induction_left with
  | one => exact ⟨1, _, one_ne_zero, by rw [one_mulVec, one_smul]; rfl, .inl ⟨0, rfl⟩⟩
  | mul_left A hA W _ ih =>
    obtain ⟨c, w, hc, eq, h⟩ := ih
    rw [← mulVec_mulVec, eq, mulVec_smul]
    rcases h with ⟨t, rfl⟩ | spoiled
    · rcases right_or_spoiled hA (collatz^[t] n) with right | spoiled
      · exact ⟨c * 2, _, by omega, by rw [right, mul_smul], .inl ⟨t + 1, by rw [Function.iterate_succ_apply']⟩⟩
      · exact ⟨c, _, hc, rfl, .inr spoiled⟩
    · exact ⟨c, _, hc, rfl, .inr (spoiled.press hA)⟩

theorem exists_buttons (n t : ℕ) :
    ∃ W ∈ Submonoid.closure buttons, ∃ c : ℤ, W *ᵥ ![(n : ℤ), 1] = c • ![(collatz^[t] n : ℤ), 1] := by
  induction t with
  | zero => exact ⟨1, one_mem _, 1, by rw [one_mulVec, one_smul]; rfl⟩
  | succ t ih =>
    obtain ⟨W, mem, c, eq⟩ := ih
    obtain ⟨A, hA, right⟩ := exists_button (collatz^[t] n)
    refine ⟨A * W, mul_mem (Submonoid.subset_closure hA) mem, c * 2, ?_⟩
    rw [← mulVec_mulVec, eq, mulVec_smul, right, mul_smul, Function.iterate_succ_apply']

end Collatz

open Collatz in
/-- **Section 2.1.** -/
theorem collatzMortality : CollatzMortality := by
  intro n
  have three : {!![1, 0; 0, 2], !![3, 1; 0, 2], !![(n : ℤ), -n; 1, -1]} =
    buttons ∪ {vecMulVec ![(n : ℤ), 1] ![1, -1]} := by
    rw [buttons, Set.insert_union, Set.singleton_union, eta_fin_two (vecMulVec _ _)]
    simp [vecMulVec_apply, -cons_vecMulVec, -vecMulVec_cons]
  rw [three, mortal_iff_exists_product]
  constructor
  · rintro ⟨W, mem, zero⟩
    obtain ⟨c, w, hc, eq, h⟩ := iterate_or_spoiled n mem
    rw [eq, dotProduct_smul] at zero
    have one : w 0 = w 1 := by simpa [hc, vecHead, vecTail, add_neg_eq_zero] using zero
    rcases h with ⟨t, rfl⟩ | ⟨odd, even⟩
    · exact ⟨t, by simpa using one⟩
    · omega
  · rintro ⟨t, one⟩
    obtain ⟨W, mem, c, eq⟩ := exists_buttons n t
    exact ⟨W, mem, by rw [eq, one]; simp⟩

end MatrixMortality
