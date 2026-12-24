import Mathlib

/-! # Indicators and heights (Section 7.1 and Definition 10.1)

A *test* is a factor `𝟙[P]` with the value 0 or 1. The *height* of an integer is about its number of binary digits. -/

noncomputable section
namespace Superlinear
open Finset

open Classical in
/-- The number 1 if `P` holds, and 0 otherwise. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

@[inherit_doc] scoped notation "𝟙[" P "]" => ind P

variable {P Q : Prop} {ι : Type}

theorem ind_pos (h : P) : 𝟙[P] = 1 := ite_eq_left h

theorem ind_neg (h : ¬P) : 𝟙[P] = 0 := ite_eq_right h

@[simp] theorem ind_true : 𝟙[True] = 1 := ind_pos trivial

@[simp] theorem ind_false : 𝟙[False] = 0 := ind_neg id

theorem ind_eq_ite [Decidable P] : 𝟙[P] = if P then 1 else 0 := by by_cases h : P <;> simp [h]

theorem ind_congr (h : P ↔ Q) : 𝟙[P] = 𝟙[Q] := by rw [h]

theorem ind_nonneg (P : Prop) : 0 ≤ 𝟙[P] := by by_cases h : P <;> simp [h]

theorem ind_le_one (P : Prop) : 𝟙[P] ≤ 1 := by by_cases h : P <;> simp [h]

@[simp] theorem abs_ind (P : Prop) : |𝟙[P]| = 𝟙[P] := abs_of_nonneg (ind_nonneg P)

@[simp] theorem ind_eq_zero : 𝟙[P] = 0 ↔ ¬P := by by_cases h : P <;> simp [h]

theorem ind_and (P Q : Prop) : 𝟙[P ∧ Q] = 𝟙[P] * 𝟙[Q] := by by_cases h : P <;> simp [h]

theorem ind_add_ind_not (P : Prop) : 𝟙[P] + 𝟙[¬P] = 1 := by by_cases h : P <;> simp [h]

theorem ind_mul_congr {a b : ℝ} (h : P → a = b) : 𝟙[P] * a = 𝟙[P] * b := by by_cases p : P <;> simp [p, h]

theorem prod_ind [Fintype ι] (P : ι → Prop) : ∏ i, 𝟙[P i] = 𝟙[∀ i, P i] := by
  classical
  simp only [ind_eq_ite, Fintype.prod_boole]

/-- Guessing a value and checking it. -/
@[simp] theorem sum_ind_eq [Fintype ι] (a : ι) (f : ι → ℝ) : ∑ i, 𝟙[i = a] * f i = f a := by
  classical
  simp [ind_eq_ite]

@[simp] theorem sum_ind_eq' [Fintype ι] (a : ι) (f : ι → ℝ) : ∑ i, 𝟙[a = i] * f i = f a := by
  classical
  simp [ind_eq_ite]

/-- The number is an integer of absolute value at most `2 ^ h`. Height 0 means that it is 0, 1 or -1. -/
def HasHeight (h : ℕ) (t : ℝ) : Prop := (∃ z : ℤ, t = z) ∧ |t| ≤ 2 ^ h

namespace HasHeight
variable {h h' : ℕ} {a b : ℝ}

theorem mono (ha : HasHeight h a) (le : h ≤ h') : HasHeight h' a :=
  ⟨ha.1, ha.2.trans (pow_le_pow_right₀ (by norm_num) le)⟩

theorem zero : HasHeight h 0 := ⟨⟨0, by simp⟩, by simp⟩

theorem two_pow (h : ℕ) : HasHeight h (2 ^ h) := ⟨⟨2 ^ h, by simp⟩, by simp⟩

theorem one : HasHeight h 1 := by simpa using (two_pow 0).mono h.zero_le

protected theorem ind (P : Prop) : HasHeight h 𝟙[P] := by by_cases p : P <;> simp [p, one, zero]

theorem neg (ha : HasHeight h a) : HasHeight h (-a) := by
  obtain ⟨⟨z, rfl⟩, bound⟩ := ha
  exact ⟨⟨-z, by simp⟩, by rwa [abs_neg]⟩

theorem mul (ha : HasHeight h a) (hb : HasHeight h' b) : HasHeight (h + h') (a * b) := by
  obtain ⟨⟨y, rfl⟩, hy⟩ := ha
  obtain ⟨⟨z, rfl⟩, hz⟩ := hb
  exact ⟨⟨y * z, by simp⟩, by rw [abs_mul, pow_add]; gcongr⟩

theorem prod {S : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ S, HasHeight h (f i)) : HasHeight (S.card * h) (∏ i ∈ S, f i) := by
  choose! z hz using fun i hi => (hf i hi).1
  refine ⟨⟨∏ i ∈ S, z i, by rw [prod_congr rfl hz, Int.cast_prod]⟩, ?_⟩
  rw [abs_prod, pow_mul', ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => (hf i hi).2

/-- A sum of at most `2 ^ h'` terms has at most `h'` more digits. -/
theorem sum {S : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ S, HasHeight h (f i)) (few : S.card ≤ 2 ^ h') :
    HasHeight (h' + h) (∑ i ∈ S, f i) := by
  choose! z hz using fun i hi => (hf i hi).1
  refine ⟨⟨∑ i ∈ S, z i, by rw [sum_congr rfl hz, Int.cast_sum]⟩, ?_⟩
  calc |∑ i ∈ S, f i| ≤ ∑ _i ∈ S, (2 : ℝ) ^ h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (hf i hi).2)
    _ = S.card * 2 ^ h := by simp
    _ ≤ 2 ^ (h' + h) := by rw [pow_add]; gcongr; exact_mod_cast few

theorem zero_iff : HasHeight 0 a ↔ a = 0 ∨ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨⟨z, rfl⟩, bound⟩
    have small : |z| ≤ 1 := by exact_mod_cast bound
    rcases Int.abs_le_one_iff.1 small with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [zero, one, one.neg]

end HasHeight
end Superlinear
