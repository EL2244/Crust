import ShamirLeakage.Relations.Basic

/-!
# Few relations take their entries from short lists

This file says what the counting bound is, and passes from vectors to relations (Corollary 11.10). The bound is deduced
from list recovery in `Relations.Count`.
-/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k ℓ : ℕ}

/-- The bound on the number of relations. -/
def few (k : ℕ) : ℝ := Real.exp ((k : ℝ) ^ (1 / 3 : ℝ))

theorem one_le_few (k : ℕ) : 1 ≤ few k := Real.one_le_exp (by positivity)

/-- `few k` exceeds every polynomial. -/
theorem pow_le_few {B : ℕ} (large : (6 * B) ^ 6 ≤ k) : (k : ℝ) ^ B ≤ few k := by
  set x := (k : ℝ) ^ (1 / 6 : ℝ) with hx
  have power (n : ℕ) : x ^ n = (k : ℝ) ^ (1 / 6 * n : ℝ) := by rw [Real.rpow_mul k.cast_nonneg, Real.rpow_natCast]
  have sixth : x ^ 6 = k := by rw [power]; norm_num
  have nonneg : 0 ≤ x := by positivity
  have le : 6 * (B : ℝ) ≤ x :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) nonneg (by rw [sixth]; exact_mod_cast large)
  calc (k : ℝ) ^ B = x ^ (6 * B) := by rw [pow_mul, sixth]
    _ ≤ Real.exp x ^ (6 * B) := pow_le_pow_left₀ nonneg (by linarith [Real.add_one_le_exp x]) _
    _ ≤ Real.exp (x ^ 2) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith
    _ = few k := by rw [power, few]; norm_num

/-- `few k` is subexponential. -/
theorem few_pow_le {B : ℕ} (large : (2 * B) ^ 3 ≤ k) : few k ^ B ≤ 2 ^ k := by
  obtain rfl | pos := B.eq_zero_or_pos
  · exact one_le_pow₀ one_le_two
  rw [few]
  set x := (k : ℝ) ^ (1 / 3 : ℝ) with hx
  have cube : x ^ 3 = k := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul k.cast_nonneg]; norm_num
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.2 pos
  have le : 2 * (B : ℝ) ≤ x := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (by rw [cube]; exact_mod_cast large)
  have log : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [← Real.exp_log (x := 2) two_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, ← cube]
  have : 1 ≤ x := by linarith
  calc B * x ≤ x ^ 2 * (1 / 2) := by nlinarith
    _ ≤ x ^ 3 * Real.log 2 := mul_le_mul (pow_le_pow_right₀ this (by norm_num)) log (by norm_num) (by positivity)

theorem few_le_sqrt (large : 64 ≤ k) : few k ≤ (2 : ℝ) ^ (k / 2 : ℝ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((few_pow_le large).trans_eq ?_)
  rw [sq, ← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]

theorem few_sq_add_lt (large : 512 ≤ k) : few k ^ 2 + 3 < 2 ^ k := by
  have : (2 : ℝ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by omega)
  linarith [few_pow_le (B := 4) large, sq_nonneg (few k ^ 2 - 1)]

theorem few_add_lt (large : 512 ≤ k) : few k + 3 < 2 ^ k := by
  linarith [few_sq_add_lt large, le_self_pow₀ (one_le_few k) two_ne_zero]

/-- The conclusion of **Lemma 11.6**. Let each member of `𝓕` have at most `ℓ` vectors attached to it, all nearly dual
and with all but `k / 4` of their entries in given lists of size `ℓ`. If no two members have nearly the same vectors,
then `𝓕` has few members. -/
def ListsGiveFew (I : Finset (ZMod p)) (k ℓ : ℕ) : Prop :=
  ∀ (α κ : Type) (𝓕 : Finset α) (J : Finset κ) (v : α → κ → ZMod p → ZMod p) (S : κ → ZMod p → Finset (ZMod p)),
    #J ≤ ℓ → (∀ j ∈ J, ∀ z, #(S j z) ≤ ℓ) →
    (∀ a ∈ 𝓕, ∀ j ∈ J, (∃ q, NearlyDual I k (v a j) q) ∧ #{z ∈ I | v a j z ∉ S j z} ≤ k / 4) →
    (∀ a ∈ 𝓕, ∀ b ∈ 𝓕, (∀ j ∈ J, #{z ∈ I | v a j z ≠ v b j z} ≤ k / 50) → a = b) → #𝓕 ≤ few k

/-- `𝓕` has one member from each class of the objects with property `P`. -/
structure IsTransversal {α : Type} (same : α → α → Prop) (P : α → Prop) (𝓕 : Finset α) : Prop where
  mem : ∀ a ∈ 𝓕, P a
  distinct : ∀ a ∈ 𝓕, ∀ b ∈ 𝓕, same a b → a = b
  complete : ∀ a, P a → ∃ b ∈ 𝓕, same a b

/-- If families of inequivalent objects have bounded size, a largest one meets every class. -/
theorem exists_transversal {α : Type} {same : α → α → Prop} {P : α → Prop} {N : ℝ} (refl : ∀ a, same a a)
    (symm : ∀ a b, same a b → same b a)
    (bound : ∀ 𝓕 : Finset α, (∀ a ∈ 𝓕, P a) → (∀ a ∈ 𝓕, ∀ b ∈ 𝓕, same a b → a = b) → #𝓕 ≤ N) :
    ∃ 𝓕, IsTransversal same P 𝓕 ∧ #𝓕 ≤ N := by
  classical
  by_contra none
  have grow (n : ℕ) : ∃ 𝓕 : Finset α, (∀ a ∈ 𝓕, P a) ∧ (∀ a ∈ 𝓕, ∀ b ∈ 𝓕, same a b → a = b) ∧ #𝓕 = n := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨𝓕, mem, distinct, rfl⟩ := ih
      obtain ⟨a, ha, new⟩ : ∃ a, P a ∧ ∀ b ∈ 𝓕, ¬same a b := by
        by_contra! complete
        exact none ⟨𝓕, ⟨mem, distinct, complete⟩, bound 𝓕 mem distinct⟩
      refine ⟨insert a 𝓕, by simpa [ha] using mem, ?_, card_insert_of_notMem fun h => new a h (refl a)⟩
      simp only [mem_insert]
      grind
  obtain ⟨n, hn⟩ := exists_nat_gt N
  obtain ⟨𝓕, mem, distinct, rfl⟩ := grow n
  exact hn.not_ge (bound 𝓕 mem distinct)

/-- **Corollary 11.10.** Relations with almost all their entries in short lists fall into few classes. -/
theorem ListsGiveFew.relations (h : ListsGiveFew I k ℓ) (hd : d < ℓ) (𝓛 : ZMod p → Finset (ZMod p)[X])
    (short : ∀ z, #(𝓛 z) ≤ ℓ) (P : Relation I d k → Prop) (listed : ∀ R, P R → #{z ∈ I | R.poly z ∉ 𝓛 z} ≤ k / 4) :
    ∃ 𝓡, IsTransversal Relation.Equivalent P 𝓡 ∧ #𝓡 ≤ few k := by
  refine exists_transversal .refl (fun _ _ => .symm) fun 𝓡 mem distinct =>
    h _ _ 𝓡 (range (d + 1)) (fun R j z => (R.poly z).coeff j) (fun j z => (𝓛 z).image (·.coeff j)) (by simpa)
      (fun _ _ z => card_image_le.trans (short z)) (fun R hR j _ => ⟨⟨_, R.nearlyDual j⟩, ?_⟩)
      fun R hR R' hR' near => distinct R hR R' hR' (Relation.equivalent_iff.2 fun z => ?_)
  · exact card_le_of_imp (listed R (mem R hR)) fun z _ => mt (mem_image_of_mem _)
  · exact Relation.poly_eq_of_coeff_not_far fun j hj => by
      have := near j (mem_range.2 (by omega))
      omega

end ShamirLeakage
