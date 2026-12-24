import Shared.Probability.Basic

/-! # Bookkeeping that the whole proof shares -/

namespace ShamirLeakage

open Finset

variable {α ι : Type*} {s : Finset ι}

/-! ## Exceptional parties -/

section Exceptions

variable {P Q R : ι → Prop} {_ : DecidablePred P} {_ : DecidablePred Q} {_ : DecidablePred R} {a b c : ℕ}

/-- Few parties have property `P`, if it implies a property that few have. -/
theorem card_le_of_imp (few : #{i ∈ s | Q i} ≤ a) (imp : ∀ i ∈ s, P i → Q i) (le : a ≤ c := by omega) :
    #{i ∈ s | P i} ≤ c := (card_le_card (monotone_filter_right s imp)).trans (few.trans le)

/-- Few parties have property `P`, if it implies one of two properties that few have. -/
theorem card_le_of_imp_or (few : #{i ∈ s | Q i} ≤ a) (few' : #{i ∈ s | R i} ≤ b) (imp : ∀ i ∈ s, P i → Q i ∨ R i)
    (le : a + b ≤ c := by omega) : #{i ∈ s | P i} ≤ c := by
  classical
  refine (card_le_card fun i hi => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add few few').trans le))
  obtain ⟨hi, h⟩ := mem_filter.1 hi
  simpa only [mem_union, mem_filter, hi, true_and] using imp i hi h

end Exceptions

/-! ## Probabilities -/

/-- The chance that a random function takes the same value at two given points. -/
theorem pr_same_value [Fintype ι] [Fintype α] [Nonempty α] {i j : ι} (ne : i ≠ j) :
    (unif (ι → α)).pr (fun f => f i = f j) = 1 / Fintype.card α := by
  classical
  rw [unif_fun, Law.pr_pi_update _ i]
  simp only [Function.update_self, Function.update_of_ne ne.symm, pr_unif_eq, Law.ex_const]

/-- The pigeonhole principle: if an event is covered by few events, one of them is likely. -/
theorem exists_likely_of_cover {μ : Law α} {E : α → Prop} {F : ι → α → Prop} {δ : ℝ}
    (cover : ∀ a ∈ μ.support, E a → ∃ i ∈ s, F i a) (pos : 0 < μ.pr E) (h : #s * δ ≤ μ.pr E) :
    ∃ i ∈ s, δ ≤ μ.pr (F i) := by
  obtain ⟨a, ha, hE⟩ := Law.pr_pos_iff.1 pos
  obtain ⟨i, hi, -⟩ := cover a ha hE
  refine exists_le_of_sum_le ⟨i, hi⟩ ?_
  simpa using h.trans ((μ.pr_mono_support cover).trans (μ.pr_exists_mem_le s F))

/-! ## Products -/

theorem norm_prod_le_one {φ : ι → ℂ} (h : ∀ i, ‖φ i‖ ≤ 1) : ‖∏ i ∈ s, φ i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h i

/-- A product of numbers in `[0, 1]` is small if many of its factors are. -/
theorem prod_le_pow_of_small {T : Finset ι} {φ : ι → ℝ} {η : ℝ} (nonneg : ∀ i, 0 ≤ φ i) (le_one : ∀ i, φ i ≤ 1)
    (hT : T ⊆ s) (small : ∀ i ∈ T, φ i ≤ η) : ∏ i ∈ s, φ i ≤ η ^ #T :=
  (prod_le_prod_of_subset_of_le_one₀ hT (fun i _ => nonneg i) fun i _ _ => le_one i).trans <|
    (prod_le_prod₀ (fun i _ => nonneg i) small).trans_eq (prod_const η)

/-! ## Powers of one half

Inside the proof `C` is a natural number, and the paper's `2 ^ (-C k)` is written `2⁻¹ ^ (C * k)`. -/

theorem half_pow_eq_rpow (n : ℕ) : (2⁻¹ : ℝ) ^ n = 2 ^ (-(n : ℝ)) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]

theorem half_pow_le_rpow {C : ℝ} {N : ℕ} (hC : C ≤ N) (k : ℕ) : (2⁻¹ : ℝ) ^ ((N + 1) * k) ≤ 2 ^ (-((C + 1) * k)) := by
  rw [half_pow_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; gcongr)

theorem half_pow_le_iff {a b : ℕ} : (2⁻¹ : ℝ) ^ a ≤ 2⁻¹ ^ b ↔ b ≤ a :=
  pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)

theorem two_pow_mul_half_pow_le {a b c : ℕ} (h : a + c ≤ b) : (2 : ℝ) ^ a * 2⁻¹ ^ b ≤ 2⁻¹ ^ c :=
  calc (2 : ℝ) ^ a * 2⁻¹ ^ b ≤ 2 ^ a * 2⁻¹ ^ (a + c) := mul_le_mul_of_nonneg_left (half_pow_le_iff.2 h) (by positivity)
    _ = 2⁻¹ ^ c := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

theorem inv_le_half_pow {a p : ℕ} (h : 2 ^ a ≤ p) : (p : ℝ)⁻¹ ≤ 2⁻¹ ^ a := by
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)

end ShamirLeakage
