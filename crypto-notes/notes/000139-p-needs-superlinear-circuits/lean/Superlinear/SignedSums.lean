import Superlinear.Gates.Numbers
import Superlinear.Indicator
import Shared.Probability.Fourier.Cube

/-! # What signed sums can do (Definition 7.5 and Lemma B.1)

A signed sum is like a randomized algorithm whose probabilities may be negative. It can run a circuit, multiply, guess a
string and check it, and average over coins exactly. -/

noncomputable section
namespace Superlinear
open Complexity Finset
variable {α β γ ι : Type} [Bits α] [Bits β] [Strings γ] [Fintype γ] {s t u k n : ℕ}

@[simp] theorem signedValue_zero (b : F2) : signedValue (0, b) = 0 := ite_eq_left rfl

@[simp] theorem signedValue_one (b : F2) : signedValue (1, b) = bitSign b := ite_eq_right (by decide : ¬(1 : F2) = 0)

theorem signedValue_test (P : Prop) [Decidable P] : signedValue (if P then 1 else 0, 0) = 𝟙[P] := by
  split_ifs with h
  · rw [signedValue_one, bitSign_zero, ind_pos h]
  · rw [signedValue_zero, ind_neg h]

/-- Two gates multiply two signed values. -/
theorem signedValue_mul (a b : F2 × F2) : signedValue (a.1 * b.1, a.2 + b.2) = signedValue a * signedValue b := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [bitSign_add]

theorem hasHeight_signedValue (a : F2 × F2) : HasHeight 0 (signedValue a) := by
  rw [HasHeight.zero_iff, signedValue]
  split_ifs
  exacts [.inl rfl, .inr (bitSign_eq_or _)]

theorem HasHeight.exists_signedValue {t : ℝ} (h : HasHeight 0 t) : ∃ a, t = signedValue a := by
  rcases HasHeight.zero_iff.1 h with rfl | rfl | rfl
  exacts [⟨(0, 1), by simp⟩, ⟨(1, 0), by simp⟩, ⟨(1, 1), by rw [signedValue_one, bitSign_one]⟩]

theorem sum_ind_num_lt (h : n ≤ 2 ^ k) : ∑ y : Word k, 𝟙[num y < n] = n := by
  rw [sum_num fun i => 𝟙[i < n], ← sum_subset (s₁ := range n) (fun i hi => by simp at hi ⊢; omega)
    (fun i _ hi => ind_neg (by simpa using hi)), sum_congr rfl fun i hi => ind_pos (mem_range.1 hi)]
  simp

namespace IsSignedSum
variable {F H : α → ℝ} {P : α → Prop}

/-- The sum may range over any type of strings. -/
theorem of_circuit (e : ℕ) (σ : α × γ → F2 × F2) (he : e ≤ len γ) (short : len γ ≤ s) (circuit : HasCirc σ s)
    (value : ∀ x, F x = (∑ y, signedValue (σ (x, y))) / 2 ^ e) : IsSignedSum F s :=
  ⟨len γ, e, fun p => σ (p.1, recode γ p.2), he, short, by gates, fun x => by
    rw [value, ← (recodeEquiv (len_word (len γ))).sum_comp]; rfl⟩

theorem mono (h : IsSignedSum F s) (le : s ≤ t) : IsSignedSum F t := by
  obtain ⟨z, e, σ, he, hz, circuit, value⟩ := h
  exact ⟨z, e, σ, he, hz.trans le, circuit.mono le, value⟩

theorem congr (h : IsSignedSum F s) (eq : ∀ x, H x = F x) : IsSignedSum H s := (funext eq : H = F) ▸ h

/-- A circuit may prepare the argument. -/
theorem comp {F : β → ℝ} {g : α → β} (h : IsSignedSum F s) (hg : HasCirc g t) :
    IsSignedSum (fun x => F (g x)) (s + t) := by
  obtain ⟨z, e, σ, he, hz, circuit, value⟩ := h
  exact ⟨z, e, fun p => σ (g p.1, p.2), he, by omega, by gates, fun x => value _⟩

/-- A signed circuit is a sum of one term. So are, in particular, a sign and a test. -/
theorem value {σ : α → F2 × F2} (h : HasCirc σ s) : IsSignedSum (fun x => signedValue (σ x)) s :=
  of_circuit (γ := Unit) 0 (fun p => σ p.1) (by simp) (by simp) (by gates) fun x => by simp

theorem sign {f : α → F2} (h : HasCirc f s) : IsSignedSum (fun x => bitSign (f x)) s :=
  (value (σ := fun x => (1, f x)) (by gates)).congr fun x => by simp

open Classical in
theorem test (h : HasCirc P s) : IsSignedSum (fun x => 𝟙[P x]) s :=
  (value (σ := fun x => (if P x then 1 else 0, 0)) (by gates)).congr fun x => (signedValue_test _).symm

theorem one : IsSignedSum (fun _ : α => 1) 0 := (test (Circ.const True)).congr fun _ => by simp

/-- A product sums over the variables of both factors. -/
theorem mul (hF : IsSignedSum F s) (hH : IsSignedSum H t) : IsSignedSum (fun x => F x * H x) (s + t + 2) := by
  obtain ⟨z, e, σ, he, hz, circuit, value⟩ := hF
  obtain ⟨z', e', σ', he', hz', circuit', value'⟩ := hH
  refine of_circuit (γ := Word z × Word z') (e + e')
    (fun p => let a := σ (p.1, p.2.1); let b := σ' (p.1, p.2.2); (a.1 * b.1, a.2 + b.2))
    (by lengths; omega) (by lengths; omega) (by gates) fun x => ?_
  simp only [signedValue_mul]
  rw [value, value', div_mul_div_comm, pow_add, Fintype.sum_prod_type, sum_mul_sum]

theorem prod (S : Finset ι) {F : ι → α → ℝ} (h : ∀ i ∈ S, IsSignedSum (F i) s) :
    IsSignedSum (fun x => ∏ i ∈ S, F i x) (S.card * (s + 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (one.congr fun x => prod_empty).mono (Nat.zero_le _)
  | insert i S hi ih =>
    refine (((h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))).congr fun x => prod_insert hi).mono ?_
    rw [card_insert_of_notMem hi, Nat.succ_mul S.card]
    omega

/-- Summing over part of the input, and dividing by at most the number of terms. -/
theorem sum_div {F : α × γ → ℝ} (h : IsSignedSum F s) {e : ℕ} (he : e ≤ len γ) :
    IsSignedSum (fun x => (∑ y, F (x, y)) / 2 ^ e) (s + len γ) := by
  obtain ⟨z, e', σ, he', hz, circuit, value⟩ := h
  refine of_circuit (γ := γ × Word z) (e' + e) (fun p => σ ((p.1, p.2.1), p.2.2))
    (by lengths; omega) (by lengths; omega) (by gates) fun x => ?_
  simp only [value]
  rw [← Finset.sum_div, div_div, pow_add, Fintype.sum_prod_type]

/-- Guessing a string. -/
theorem sum {F : α × γ → ℝ} (h : IsSignedSum F s) : IsSignedSum (fun x => ∑ y, F (x, y)) (s + len γ) :=
  (h.sum_div (Nat.zero_le _)).congr fun x => by simp

/-- Averaging over coins, exactly. -/
theorem average {F : α × γ → ℝ} (h : IsSignedSum F s) :
    IsSignedSum (fun x => (unif γ).ex fun y => F (x, y)) (s + len γ) :=
  (h.sum_div le_rfl).congr fun x => by rw [ex_unif, card_strings]; simp

/-- A dyadic constant. -/
theorem const {e : ℕ} (hn : n ≤ 2 ^ k) (he : e ≤ k) : IsSignedSum (fun _ : α => (n : ℝ) / 2 ^ e) (7 * k) := by
  have below : IsSignedSum (fun p : α × Word k => 𝟙[num p.2 < n]) (6 * k) := test (by gates)
  exact ((below.sum_div (e := e) (by simpa using he)).congr fun x => by rw [sum_ind_num_lt hn]).mono (by lengths; omega)

/-- A sum can be switched off: it then counts exactly as many strings as its denominator, so its value is 1. -/
theorem switch {_ : ∀ x, Decidable (P x)} (hP : HasCirc P u) (h : IsSignedSum F s) :
    IsSignedSum (fun x => if P x then F x else 1) (u + 7 * s + 6) := by
  obtain ⟨z, e, σ, he, hz, circuit, value⟩ := h
  refine ⟨z, e, fun p => if P p.1 then σ p else (if num p.2 < 2 ^ e then 1 else 0, 0), he, by omega, by gates,
    fun x => ?_⟩
  by_cases on : P x
  · simpa only [ite_eq_left on] using value x
  · simp only [ite_eq_right on, signedValue_test]
    rw [sum_ind_num_lt (Nat.pow_le_pow_right (by omega) he)]
    simp

end IsSignedSum
end Superlinear
