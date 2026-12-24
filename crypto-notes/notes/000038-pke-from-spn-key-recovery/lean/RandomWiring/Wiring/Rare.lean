import Shared.Probability.Basic

/-!
# Rare events

All counts and probabilities in the analysis of a random wiring are bounded by powers of the number `a` of words in a
column. Here are the union bound and Markov's inequality in terms of the exponents.
-/

namespace RandomWiring.Exploration
open Finset

variable {Ω ι : Type} {a k : ℕ} {μ : Law Ω} {E E' : Ω → Prop}

/-- The event has probability at most `a ^ -k`. -/
def Rare (a : ℕ) (μ : Law Ω) (k : ℕ) (E : Ω → Prop) : Prop := μ.pr E ≤ 1 / (a : ℝ) ^ k

/-- The sum of two numbers costs one more power. -/
theorem add_le_pow (two_le : 2 ≤ a) {x y i j k : ℕ} (first : x ≤ a ^ i) (second : y ≤ a ^ j) (lt : i < k ∧ j < k) :
    x + y ≤ a ^ k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have := Nat.pow_le_pow_of_le two_le (show i ≤ k by omega)
  have := Nat.pow_le_pow_of_le two_le (show j ≤ k by omega)
  have : a ^ k * 2 ≤ a ^ (k + 1) := Nat.mul_le_mul_left _ two_le
  omega

theorem mul_le_pow (two_le : 2 ≤ a) {x y i j k : ℕ} (first : x ≤ a ^ i) (second : y ≤ a ^ j) (le : i + j ≤ k) :
    x * y ≤ a ^ k :=
  (Nat.mul_le_mul first second).trans (Nat.pow_add a i j ▸ Nat.pow_le_pow_of_le two_le le)

/-- A quotient of two counts is small if their exponents are far apart. -/
theorem div_le_inv_pow (two_le : 2 ≤ a) {x y i j : ℕ} (top : x ≤ a ^ i) (bottom : a ^ j ≤ y) (le : i + k ≤ j) :
    (x : ℝ) / y ≤ 1 / (a : ℝ) ^ k := by
  have y_pos : 0 < y := lt_of_lt_of_le (by positivity) bottom
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (mul_le_pow two_le top (le_refl (a ^ k)) le).trans bottom

theorem mul_inv_pow_le (two_le : 2 ≤ a) {x i j : ℕ} (top : x ≤ a ^ i) (le : i + k ≤ j) :
    x * (1 / (a : ℝ) ^ j) ≤ 1 / (a : ℝ) ^ k := by
  rw [mul_one_div, ← Nat.cast_pow a j]
  exact div_le_inv_pow two_le top le_rfl le

theorem inv_pow_anti (two_le : 2 ≤ a) {j : ℕ} (le : k ≤ j) : 1 / (a : ℝ) ^ j ≤ 1 / (a : ℝ) ^ k :=
  one_div_pow_le_one_div_pow_of_le (Nat.one_le_cast.2 (by omega)) le

theorem add_le_inv_pow (two_le : 2 ≤ a) {x y : ℝ} (first : x ≤ 1 / (a : ℝ) ^ (k + 1))
    (second : y ≤ 1 / (a : ℝ) ^ (k + 1)) : x + y ≤ 1 / (a : ℝ) ^ k := by
  have double := mul_inv_pow_le (x := 2) (i := 1) two_le (by rwa [pow_one]) (show 1 + k ≤ k + 1 by omega)
  push_cast at double
  linarith

namespace Rare

theorem imp (rare : Rare a μ k E) (implies : ∀ ω, E' ω → E ω) : Rare a μ k E' := (μ.pr_mono implies).trans rare

theorem mono (two_le : 2 ≤ a) {j : ℕ} (rare : Rare a μ j E) (le : k ≤ j) : Rare a μ k E :=
  le_trans rare (inv_pow_anti two_le le)

theorem or (two_le : 2 ≤ a) (rare : Rare a μ (k + 1) E) (rare' : Rare a μ (k + 1) E') :
    Rare a μ k fun ω => E ω ∨ E' ω :=
  (μ.pr_or_le E E').trans (add_le_inv_pow two_le rare rare')

/-- Two likely events are likely to occur together. -/
theorem and (two_le : 2 ≤ a) (likely : Rare a μ (k + 1) fun ω => ¬E ω) (likely' : Rare a μ (k + 1) fun ω => ¬E' ω) :
    Rare a μ k fun ω => ¬(E ω ∧ E' ω) :=
  (likely.or two_le likely').imp fun _ => not_and_or.1

/-- The union bound. -/
theorem all (two_le : 2 ≤ a) {s : Finset ι} {E : ι → Ω → Prop} {c : ℕ} (few : #s ≤ a ^ c)
    (likely : ∀ i ∈ s, Rare a μ (c + k) fun ω => ¬E i ω) : Rare a μ k fun ω => ¬∀ i ∈ s, E i ω :=
  imp ((μ.pr_exists_mem_le_card_mul s likely).trans (mul_inv_pow_le two_le few le_rfl)) fun _ fails => by
    simpa using fails

/-- Markov's inequality: few of many likely events fail. -/
theorem few_fail (two_le : 2 ≤ a) {s : Finset ι} {E : ι → Ω → Prop} {c j n : ℕ} (few : #s ≤ a ^ c)
    (likely : ∀ i ∈ s, Rare a μ j fun ω => ¬E i ω) (le : c + k ≤ j + n) :
    Rare a μ k fun ω => ¬∃ failures : Finset ι, #failures ≤ a ^ n ∧ ∀ i ∈ s, i ∉ failures → E i ω := by
  classical
  have pos : (0 : ℝ) < a ^ n := by positivity
  have mean : (μ.ex fun ω => (#{i ∈ s | ¬E i ω} : ℝ)) ≤ #s * (1 / (a : ℝ) ^ j) := by
    rw [μ.ex_card_filter s fun i ω => ¬E i ω, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ likely
  have markov := μ.pr_ge_le (φ := fun ω => #{i ∈ s | ¬E i ω}) (fun _ => Nat.cast_nonneg _) pos
  refine imp (markov.trans ?_) fun ω many => ?_
  · grw [mean, mul_div_assoc, div_div, ← pow_add]
    exact mul_inv_pow_le two_le few le
  · exact le_of_not_ge fun small => many ⟨{i ∈ s | ¬E i ω}, by exact_mod_cast small, by simp +contextual⟩

/-- Many of many likely events occur. -/
theorem many_occur (two_le : 2 ≤ a) {s : Finset ι} {E : ι → Ω → Prop} {c : ℕ} (card : #s = a ^ c) (pos : 0 < c)
    (likely : ∀ i ∈ s, Rare a μ (k + 1) fun ω => ¬E i ω) :
    Rare a μ k fun ω => ¬∃ t ⊆ s, #t = a ^ (c - 1) ∧ ∀ i ∈ t, E i ω := by
  classical
  refine (few_fail two_le (n := c - 1) card.le likely (by omega)).imp fun ω => mt ?_
  rintro ⟨failures, few, others⟩
  have halves := add_le_pow two_le (le_refl (a ^ (c - 1))) few (k := c) (by omega)
  obtain ⟨t, subset, size⟩ := exists_subset_card_eq (s := s \ failures) (n := a ^ (c - 1))
    (le_trans (by omega) (le_card_sdiff failures s))
  exact ⟨t, subset.trans sdiff_subset, size, fun i mem => others i (mem_sdiff.1 (subset mem)).1
    (mem_sdiff.1 (subset mem)).2⟩

end Rare
end RandomWiring.Exploration
