import Mathlib

/-!
# Finding a light residue class by binary search

Weights `w i` sit at natural numbers `x i`. Some class modulo `2 ^ j` has at most its share of the weight. We find one
bit by bit, so that the result can be verified from only `j + 1` sums.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {I : Type} [Fintype I] (x : I → ℕ) (w w' : I → ℝ)

/-- The weight of the class of `t` modulo `2 ^ k`. -/
def classWeight (k t : ℕ) : ℝ := ∑ i, if x i % 2 ^ k = t % 2 ^ k then w i else 0

/-- Go into the lighter half, `j` times. -/
def lightClass : ℕ → ℕ
  | 0 => 0
  | j + 1 => if 2 * classWeight x w (j + 1) (lightClass j) ≤ classWeight x w j (lightClass j) then lightClass j
      else lightClass j + 2 ^ j

theorem lightClass_lt (j : ℕ) : lightClass x w j < 2 ^ j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih => rw [lightClass]; split_ifs <;> omega

/-- A class modulo `2 ^ k` consists of two classes modulo `2 ^ (k + 1)`. -/
theorem classWeight_halves {k t : ℕ} (ht : t < 2 ^ k) :
    classWeight x w (k + 1) t + classWeight x w (k + 1) (t + 2 ^ k) = classWeight x w k t := by
  simp only [classWeight, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t + _) (by omega),
    Nat.mod_pow_succ]
  have := Nat.mod_lt (x i) (Nat.two_pow_pos k)
  obtain e | e := Nat.mod_two_eq_zero_or_one (x i / 2 ^ k) <;> rw [e] <;> split_ifs <;> first | omega | simp

/-- The class that the search finds has at most its share of the weight. -/
theorem classWeight_lightClass_le (j : ℕ) : 2 ^ j * classWeight x w j (lightClass x w j) ≤ ∑ i, w i := by
  induction j with
  | zero => simp [classWeight, Nat.mod_one]
  | succ j ih =>
    have := classWeight_halves x w (lightClass_lt x w j)
    rw [pow_succ, mul_assoc, lightClass]
    exact (mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (by positivity)).trans ih

/-- The search looks only at the classes on its path. -/
theorem lightClass_congr (j : ℕ)
    (h : ∀ k ≤ j, classWeight x w' k (lightClass x w j) = classWeight x w k (lightClass x w j)) :
    lightClass x w' j = lightClass x w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have old (k) (hk : k ≤ j) : classWeight x w' k (lightClass x w j) = classWeight x w k (lightClass x w j) := by
      have e : lightClass x w (j + 1) % 2 ^ k = lightClass x w j % 2 ^ k :=
        Nat.ModEq.of_dvd (pow_dvd_pow 2 hk) (by rw [lightClass]; split_ifs <;> simp [Nat.ModEq])
      simpa only [classWeight, e] using h k (by omega)
    have new := h (j + 1) le_rfl
    have h₁ := classWeight_halves x w (lightClass_lt x w j)
    have h₂ := classWeight_halves x w' (lightClass_lt x w j)
    have : classWeight x w' (j + 1) (lightClass x w j) = classWeight x w (j + 1) (lightClass x w j) := by
      rw [lightClass] at new
      split_ifs at new <;> linarith [old j le_rfl]
    simp only [lightClass, ih old, this, old j le_rfl]

/-- How many of the classes on the path to `t` contain `a`. -/
theorem exists_level (j t a : ℕ) : ∃ level : Fin (j + 1), ∀ k ≤ j, a % 2 ^ k = t % 2 ^ k ↔ k ≤ level := by
  induction j with
  | zero => exact ⟨0, by simp [Nat.mod_one]⟩
  | succ j ih =>
    by_cases h : a % 2 ^ (j + 1) = t % 2 ^ (j + 1)
    · exact ⟨Fin.last _, fun k hk => iff_of_true (Nat.ModEq.of_dvd (pow_dvd_pow 2 hk) h) hk⟩
    · obtain ⟨l, hl⟩ := ih
      refine ⟨l.castSucc, fun k hk => ?_⟩
      obtain rfl | hk := hk.eq_or_lt
      exacts [iff_of_false h (not_le.2 l.2), hl k (by omega)]

end ThresholdCircuits
