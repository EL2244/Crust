import Mathlib

/-! # Taking differences (Lemma 12.1, Step 1)

If a function `φ` is often large on the differences of a set `S`, then it is large on the whole of some set of
differences that all have about the same number of representations, and that account for many of the pairs.

One parameter `Q` stands for all the paper's losses `1 / ε_j` and `L`. Taking differences replaces it by `Q³`. -/

open Finset Pointwise

namespace DelsarteLimit

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {S S' : Finset G} {φ : G → ℝ} {Q : ℝ}

/-- The number of pairs from `S` with difference `d`. -/
abbrev diffCount (S : Finset G) (d : G) : ℕ := S.addConvolution (-S) d

/-- `S'` is a set of popular differences of `S`: a random difference of `S` is at least `1 / Q` times as likely to be
any given element as a random element of `S'` is. -/
structure Popular (Q : ℝ) (S S' : Finset G) : Prop where
  nonempty : S'.Nonempty
  le : ∀ d ∈ S', #S ^ 2 ≤ Q * #S' * diffCount S d

/-- The mean of `φ` over the differences of `S` is at least `1 / Q²`. -/
def Coherent (φ : G → ℝ) (Q : ℝ) (S : Finset G) : Prop := #S ^ 2 ≤ Q ^ 2 * ∑ a ∈ S, ∑ b ∈ S, φ (a - b)

theorem sum_sum_sub (S : Finset G) (f : G → ℝ) : ∑ a ∈ S, ∑ b ∈ S, f (a - b) = ∑ d, diffCount S d * f d := by
  rw [← sum_product', ← sum_fiberwise' (S ×ˢ S) (fun p => p.1 - p.2) f]
  simp only [sum_const, nsmul_eq_mul, card_sub_eq]

/-- A mean over the popular differences is at most `Q` times the mean over all differences. -/
theorem Popular.sum_le (h : Popular Q S S') (hQ : 0 ≤ Q) {f : G → ℝ} (hf : ∀ d, 0 ≤ f d) :
    #S ^ 2 * ∑ d ∈ S', f d ≤ Q * #S' * ∑ a ∈ S, ∑ b ∈ S, f (a - b) := by
  rw [sum_sum_sub, mul_sum, mul_sum]
  refine le_trans (sum_le_sum fun d hd => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ S') fun d _ _ => ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.le d hd) (hf d)
  · have := hf d
    positivity

/-- A set that is nearly as large as a popular set of its differences has a large additive energy. -/
theorem Popular.le_addEnergy (h : Popular Q S S') (hQ : 0 ≤ Q) : #S ^ 4 ≤ Q ^ 2 * #S' * addEnergy S S := by
  have pos : (0 : ℝ) < #S' := by exact_mod_cast h.nonempty.card_pos
  -- Two pairs with the same difference make a quadruple.
  have count : ∑ a ∈ S, ∑ b ∈ S, diffCount S (a - b) = addEnergy S S := by
    have same (a b c d : G) : c - d = a - b ↔ b + c = a + d := by grind
    rw [sum_comm]
    simp only [addEnergy, ← card_sub_eq, card_filter, sum_product, same]
  have many_pairs : #S ^ 2 ≤ Q * ∑ d ∈ S', (diffCount S d : ℝ) := by
    have := sum_le_sum h.le
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at this
    exact le_of_mul_le_mul_left (by linarith) pos
  have each_popular : #S ^ 2 * ∑ d ∈ S', (diffCount S d : ℝ) ≤ Q * #S' * addEnergy S S :=
    (h.sum_le hQ fun _ => Nat.cast_nonneg _).trans_eq (by simp only [← count, Nat.cast_sum])
  linarith [mul_le_mul_of_nonneg_left many_pairs (sq_nonneg (#S : ℝ)), mul_le_mul_of_nonneg_left each_popular hQ]

/-- The dyadic pigeonhole principle. Sort numbers below `2^L` into `L` classes by their logarithms. Then one class holds
a fraction `1 / L` of their sum, and its members differ by a factor of at most `2`. -/
theorem exists_dyadic_class {α : Type*} {B : Finset α} {r : α → ℕ} {L : ℕ} (hB : B.Nonempty)
    (hr : ∀ d ∈ B, r d ≠ 0 ∧ r d < 2 ^ L) : ∃ C ⊆ B, C.Nonempty ∧ ∀ d ∈ C, ∑ b ∈ B, r b ≤ L * (#C * (2 * r d)) := by
  have maps : ∀ d ∈ B, Nat.log 2 (r d) ∈ range L := fun d hd =>
    mem_range.2 (Nat.log_lt_of_lt_pow (hr d hd).1 (hr d hd).2)
  obtain ⟨b, hb⟩ := hB
  obtain ⟨i, -, best⟩ : ∃ i ∈ range L, ∑ b ∈ B, r b ≤ L * ∑ d ∈ B with Nat.log 2 (r d) = i, r d := by
    refine exists_le_of_sum_le ⟨_, maps b hb⟩ ?_
    rw [← mul_sum, sum_fiberwise_of_maps_to maps, sum_const, card_range, smul_eq_mul]
  refine ⟨{d ∈ B | Nat.log 2 (r d) = i}, filter_subset _ _, nonempty_iff_ne_empty.2 fun empty => ?_, fun d hd => ?_⟩
  · rw [empty, sum_empty, mul_zero] at best
    exact (hr b hb).1 (Nat.le_zero.1 ((single_le_sum (fun _ _ => Nat.zero_le _) hb).trans best))
  · have close : ∀ d' ∈ {d ∈ B | Nat.log 2 (r d) = i}, r d' ≤ 2 * r d := fun d' hd' => by
      have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r d')
      have lower := Nat.pow_log_le_self 2 (hr d (mem_filter.1 hd).1).1
      rw [(mem_filter.1 hd').2, Nat.pow_succ] at upper
      rw [(mem_filter.1 hd).2] at lower
      omega
    exact best.trans (Nat.mul_le_mul_left _ (by simpa using sum_le_sum close))

/-- Markov's inequality: `φ` is at least `1 / (2 Q²)` on a set `B` of differences, which accounts for that same fraction
of the pairs. -/
theorem Coherent.exists_large (h : Coherent φ Q S) (hφ : ∀ d, φ d ≤ 1) : ∃ B : Finset G,
    (∀ d ∈ B, 1 ≤ 2 * Q ^ 2 * φ d ∧ diffCount S d ≠ 0) ∧ #S ^ 2 ≤ 2 * Q ^ 2 * ∑ d ∈ B, (diffCount S d : ℝ) := by
  refine ⟨univ.filter fun d => 1 ≤ 2 * Q ^ 2 * φ d ∧ diffCount S d ≠ 0, fun d hd => (mem_filter.1 hd).2, ?_⟩
  have total : ∑ d, (diffCount S d : ℝ) = #S ^ 2 := by simpa [sq] using (sum_sum_sub S fun _ => 1).symm
  have each (d : G) (r : ℕ) :
      2 * Q ^ 2 * (r * φ d) ≤ r + 2 * Q ^ 2 * if 1 ≤ 2 * Q ^ 2 * φ d ∧ r ≠ 0 then (r : ℝ) else 0 := by
    have r₀ : (0 : ℝ) ≤ r := r.cast_nonneg
    split_ifs with c
    · linarith [mul_le_mul_of_nonneg_left (hφ d) (mul_nonneg (sq_nonneg Q) r₀)]
    · by_cases e : r = 0
      · simp [e]
      · linarith [mul_le_mul_of_nonneg_left (not_le.1 fun c' => c ⟨c', e⟩).le r₀]
  have := sum_le_sum fun d (_ : d ∈ univ) => each d (diffCount S d)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, ← sum_sum_sub, total] at this
  unfold Coherent at h
  linarith

/-- Step 1. Sort the differences at which `φ` is large by their number of representations, and keep the best class. -/
theorem Coherent.exists_popular {L : ℕ} (h : Coherent φ Q S) (hS : S.Nonempty) (hφ : ∀ d, φ d ≤ 1)
    (hL : Fintype.card G < 2 ^ L) (hQ : 4 * L ≤ Q) (four : 4 ≤ Q) :
    ∃ S', Popular (Q ^ 3) S S' ∧ ∀ d ∈ S', 1 ≤ Q ^ 3 * φ d := by
  have pos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  obtain ⟨B, large, many⟩ := h.exists_large hφ
  have hB : B.Nonempty := nonempty_iff_ne_empty.2 fun empty => by
    rw [empty, sum_empty] at many
    linarith [pow_pos pos 2]
  have few (d : G) : diffCount S d ≤ Fintype.card G := addConvolution_le_card_left.trans (card_le_univ S)
  obtain ⟨S', sub, hS', best⟩ := exists_dyadic_class hB fun d hd => ⟨(large d hd).2, (few d).trans_lt hL⟩
  refine ⟨S', ⟨hS', fun d hd => ?_⟩, fun d hd => ?_⟩
  · calc (#S ^ 2 : ℝ) ≤ 2 * Q ^ 2 * (L * (#S' * (2 * diffCount S d))) :=
          many.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast best d hd) (by positivity))
      _ ≤ 2 * Q ^ 2 * (Q / 4 * (#S' * (2 * diffCount S d))) := by gcongr; linarith
      _ = _ := by ring
  · linarith [mul_le_mul_of_nonneg_left (large d (sub hd)).1 (show 0 ≤ Q by linarith)]

end DelsarteLimit
