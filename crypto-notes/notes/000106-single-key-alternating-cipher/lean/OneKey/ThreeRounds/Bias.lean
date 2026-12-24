import OneKey.Ratio.Paths

/-!
# The bias when all chains are short

For a key with no chain of length four, only arcs of length at most three contribute to the sum in the ratio lemma. We
bound the sum by the numbers of chains of length two and three. The paper counts partitions of the cycle, and we unroll
the recursion for `bias` three times.
-/

namespace OneKey.ThreeRounds
open Finset

/-- A sum with at most one term of each length, in which only the lengths 1, 2 and 3 count. -/
theorem sum_le_of_short {s : Finset ℕ} {f : ℕ → ℝ} (len : ℕ → ℕ) {t₁ t₂ t₃ : ℝ}
    (inj : ∀ i ∈ s, 1 ≤ len i ∧ ∀ j ∈ s, len i = len j → i = j) (n₁ : 0 ≤ t₁) (n₂ : 0 ≤ t₂) (n₃ : 0 ≤ t₃)
    (h : ∀ i ∈ s, (len i = 1 → f i ≤ t₁) ∧ (len i = 2 → f i ≤ t₂) ∧ (len i = 3 → f i ≤ t₃) ∧ (4 ≤ len i → f i = 0)) :
    ∑ i ∈ s, f i ≤ t₁ + t₂ + t₃ := by
  have once (l : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∑ i ∈ s, (if len i = l then t else 0) ≤ t := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left ht (Nat.cast_le_one.2 (card_le_one.2 fun i hi j hj => ?_))
    rw [mem_filter] at hi hj
    exact (inj i hi.1).2 j hj.1 (hi.2.trans hj.2.symm)
  refine le_trans ?_ (add_le_add (add_le_add (once 1 n₁) (once 2 n₂)) (once 3 n₃))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h i hi
  obtain eq | eq | eq | long : len i = 1 ∨ len i = 2 ∨ len i = 3 ∨ 4 ≤ len i := by have := (inj i hi).1; omega
  · simpa [eq] using h₁
  · simpa [eq] using h₂
  · simpa [eq] using h₃
  · rw [h₄ long, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]

/-- On the intervals that start at `r` or before, `z` is at most `w ℓ` from length `ℓ` on, and vanishes from length four
on. -/
structure Short (z : ℕ → ℕ → ℝ) (r : ℕ) (w₁ w₂ w₃ : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ z i j
  one : ∀ i j, i ≤ r → i + 1 ≤ j → z i j ≤ w₁
  two : ∀ i j, i ≤ r → i + 2 ≤ j → z i j ≤ w₂
  three : ∀ i j, i ≤ r → i + 3 ≤ j → z i j ≤ w₃
  four : ∀ i j, i ≤ r → i + 4 ≤ j → z i j = 0
  sparse : 3 * w₁ ≤ 1

namespace Short

variable {z : ℕ → ℕ → ℝ} {r a b : ℕ} {w₁ w₂ w₃ : ℝ} (h : Short z r w₁ w₂ w₃)
include h

theorem weights_nonneg : 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ :=
  ⟨(h.nonneg _ _).trans (h.one r _ le_rfl le_rfl), (h.nonneg _ _).trans (h.two r _ le_rfl le_rfl),
    (h.nonneg _ _).trans (h.three r _ le_rfl le_rfl)⟩

/-- One step of the recursion: the last arc has length 1, 2 or 3. -/
theorem bias_le (lt : a < b) (hb : b ≤ r) {B₁ B₂ : ℝ} (n₁ : 0 ≤ B₁) (n₂ : 0 ≤ B₂) (h₁ : ∀ i, i + 1 = b → bias z a i ≤ B₁)
    (h₂ : ∀ i, i + 2 = b → bias z a i ≤ B₂) (h₃ : ∀ i < b, bias z a i ≤ 1) : bias z a b ≤ B₁ * w₁ + B₂ * w₂ + 1 * w₃ := by
  obtain ⟨_, _, _⟩ := h.weights_nonneg
  rw [bias_of_lt lt]
  refine sum_le_of_short (b - ·) (by simp only [mem_Ico]; exact fun i hi => ⟨by omega, by omega⟩) (by positivity)
    (by positivity) (by positivity) fun i hi => ?_
  rw [mem_Ico] at hi
  exact ⟨fun _ => mul_le_mul (h₁ i (by omega)) (h.one i b (by omega) (by omega)) (h.nonneg _ _) n₁,
    fun _ => mul_le_mul (h₂ i (by omega)) (h.two i b (by omega) (by omega)) (h.nonneg _ _) n₂,
    fun _ => mul_le_mul (h₃ i hi.2) (h.three i b (by omega) (by omega)) (h.nonneg _ _) zero_le_one,
    fun _ => by rw [h.four i b (by omega) (by omega), mul_zero]⟩

theorem crude : Short z r w₁ w₁ w₁ :=
  { h with two := fun i j hi _ => h.one i j hi (by omega), three := fun i j hi _ => h.one i j hi (by omega) }

theorem bias_le_one (hb : b ≤ r) : bias z a b ≤ 1 ∧ (a < b → bias z a b ≤ 3 * w₁) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    obtain le | lt := le_or_gt b a
    · exact ⟨by rw [bias, ite_eq_left le], by omega⟩
    have before (i : ℕ) (hi : i < b) := (ih i hi (by omega)).1
    have := h.crude.bias_le lt hb zero_le_one zero_le_one (fun i _ => before i (by omega)) (fun i _ => before i (by omega))
      before
    exact ⟨by linarith [h.sparse], fun _ => by linarith⟩

theorem bias_le_two (long : a + 2 ≤ b) (hb : b ≤ r) : bias z a b ≤ 3 * w₁ ^ 2 + 2 * w₂ := by
  have h' : Short z r w₁ w₂ w₂ := { h with three := fun i j hi _ => h.two i j hi (by omega) }
  exact (h'.bias_le (B₁ := 3 * w₁) (by omega) hb (by linarith [h.weights_nonneg.1]) zero_le_one
    (fun i _ => (h.bias_le_one (by omega)).2 (by omega)) (fun i _ => (h.bias_le_one (by omega)).1)
    fun i _ => (h.bias_le_one (by omega)).1).trans_eq (by ring)

theorem bias_le_three (long : a + 3 ≤ b) (hb : b ≤ r) : bias z a b ≤ 3 * w₁ ^ 3 + 5 * w₁ * w₂ + w₃ := by
  obtain ⟨_, _, _⟩ := h.weights_nonneg
  exact (h.bias_le (B₁ := 3 * w₁ ^ 2 + 2 * w₂) (B₂ := 3 * w₁) (by omega) hb (by positivity) (by positivity)
    (fun i _ => h.bias_le_two (by omega) (by omega)) (fun i _ => (h.bias_le_one (by omega)).2 (by omega))
    fun i _ => (h.bias_le_one (by omega)).1).trans_eq (by ring)

/-- The sum over all ways of cutting the cycle, if `w₂` and `w₃` bound even the totals over the arcs of their lengths. -/
theorem sum_cuts_le (hr : 3 ≤ r) (total₂ : ∑ i ∈ range (r + 1), z i (i + 2) ≤ w₂)
    (total₃ : ∑ i ∈ range (r + 1), z i (i + 3) ≤ w₃) :
    ∑ b ∈ range (r + 1), ∑ a ∈ range (b + 1), z b (a + (r + 1)) * bias z a b ≤
      3 * w₁ ^ 4 + 8 * w₁ ^ 2 * w₂ + 2 * w₂ ^ 2 + 4 * w₁ * w₃ := by
  obtain ⟨n₁, _, _⟩ := h.weights_nonneg
  calc _ ≤ ∑ b ∈ range (r + 1), ((if b = r then w₁ * (3 * w₁ ^ 3 + 5 * w₁ * w₂ + w₃) else 0) +
          z b (b + 2) * (3 * w₁ ^ 2 + 2 * w₂) + z b (b + 3) * (3 * w₁)) := sum_le_sum fun b hb => by
        rw [mem_range] at hb
        refine sum_le_of_short (· + (r + 1) - b) (fun a _ => ⟨by omega, fun _ _ => by omega⟩) (by split_ifs <;> positivity)
          (mul_nonneg (h.nonneg _ _) (by positivity)) (mul_nonneg (h.nonneg _ _) (by positivity))
          fun a _ => ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => by rw [h.four _ _ (by omega) (by omega), zero_mul]⟩
        · rw [ite_eq_left (by omega)]
          exact mul_le_mul (h.one _ _ (by omega) (by omega)) (h.bias_le_three (by omega) (by omega))
            (bias_nonneg h.nonneg _ _) n₁
        · rw [show a + (r + 1) = b + 2 by omega]
          exact mul_le_mul_of_nonneg_left (h.bias_le_two (by omega) (by omega)) (h.nonneg _ _)
        · rw [show a + (r + 1) = b + 3 by omega]
          exact mul_le_mul_of_nonneg_left ((h.bias_le_one (by omega)).2 (by omega)) (h.nonneg _ _)
    _ ≤ w₁ * (3 * w₁ ^ 3 + 5 * w₁ * w₂ + w₃) + w₂ * (3 * w₁ ^ 2 + 2 * w₂) + w₃ * (3 * w₁) := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (self_mem_range_succ r), ← sum_mul, ← sum_mul]
        gcongr
    _ = _ := by ring

end Short
end OneKey.ThreeRounds
