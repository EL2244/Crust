import Mathlib

/-!
# A detecting matrix (Lemma 9.5)

A matrix of zeros and ones is *detecting* if different sets of columns have different sums. We need one with R rows and
Ω(R log R) columns. The paper defines it by recursion. Here it is Lindström's matrix, whose entries have a closed form.

Think of a column as a function of `c` bits. For a set `B` of these bits and `i ∈ B`, take the parity of the bits of `B`
up to `i`, times the conjunction of the others. As a multilinear polynomial this involves only `B`, and its top coefficient
is a power of -2 that tells the different `i` apart.
-/

namespace Nechiporuk.Detecting

open Finset

variable {c : ℕ}

/-- There are 2 · 2^c rows. -/
abbrev Row (c : ℕ) := (Fin c → Bool) × Bool

/-- There are c · 2^c columns. The column `(b, i)` belongs to the set `B` of the places where `b` has the same bit as
at `i`. Each pair (B, i) occurs twice, once for each value of that bit, and the two copies use different rows. -/
abbrev Column (c : ℕ) := (Fin c → Bool) × Fin c

/-- The entry in the row `(a, σ)` and the column `(b, i)`. -/
def entry (r : Row c) (u : Column c) : Bool :=
  u.1 u.2 = r.2 ∧ (∀ j, u.1 j = r.2 → u.2 < j → r.1 j) ∧ Odd #{j | u.1 j = r.2 ∧ j ≤ u.2 ∧ r.1 j}

/-! ## The top coefficients of the columns -/

/-- The coefficient of the monomial `B` in the multilinear polynomial of `f`, by Möbius inversion. -/
private def coefficient (B : Finset (Fin c)) (f : (Fin c → Bool) → ℤ) : ℤ :=
  ∑ a, (∏ j, if j ∈ B then (if a j then 1 else -1) else (if a j then 0 else 1)) * f a

private theorem coefficient_prod (B : Finset (Fin c)) (g : Fin c → Bool → ℤ) :
    coefficient B (fun a => ∏ j, g j (a j)) = ∏ j, if j ∈ B then g j true - g j false else g j false := by
  simp only [coefficient, ← prod_mul_distrib]
  refine (Fintype.prod_sum fun j (x : Bool) =>
    (if j ∈ B then (if x then 1 else -1) else (if x then 0 else 1)) * g j x).symm.trans (prod_congr rfl fun j _ => ?_)
  by_cases h : j ∈ B <;> simp [h, sub_eq_add_neg]

/-- A column is half the difference of two products of such factors, one with `t = 1` and one with `t = -1`. -/
private def factor (σ : Bool) (u : Column c) (t : ℤ) (j : Fin c) (x : Bool) : ℤ :=
  (if u.1 j = σ → u.2 < j → x then 1 else 0) * if u.1 j = σ ∧ j ≤ u.2 ∧ x then t else 1

private theorem two_mul_coefficient (B : Finset (Fin c)) {σ : Bool} {u : Column c} (hu : u.1 u.2 = σ) :
    2 * coefficient B (fun a => if entry (a, σ) u then 1 else 0) =
      coefficient B (fun a => ∏ j, factor σ u 1 j (a j)) - coefficient B fun a => ∏ j, factor σ u (-1) j (a j) := by
  simp only [coefficient, mul_sum, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun a _ => (mul_left_comm _ _ _).trans (congrArg _ ?_)
  simp only [factor, prod_mul_distrib, prod_boole, ← prod_filter, prod_const, entry, hu, decide_eq_true_eq, true_and,
    mem_univ, true_implies]
  obtain even | odd := Nat.even_or_odd #{j | u.1 j = σ ∧ j ≤ u.2 ∧ a j}
  · simp [even.neg_one_pow, Nat.not_odd_iff_even.2 even]
  · simp only [odd, and_true, odd.neg_one_pow]
    ring

/-- A column involves only the bits of its own set. -/
private theorem coefficient_eq_zero {B : Finset (Fin c)} {σ : Bool} {u : Column c} (hu : u.1 u.2 = σ) {j : Fin c}
    (hj : j ∈ B) (outside : u.1 j ≠ σ) : 2 * coefficient B (fun a => if entry (a, σ) u then 1 else 0) = 0 := by
  rw [two_mul_coefficient B hu, coefficient_prod, coefficient_prod, prod_eq_zero (mem_univ j),
    prod_eq_zero (mem_univ j), sub_self] <;> simp [hj, factor, outside]

private theorem top_coefficient {σ : Bool} {u : Column c} (hu : u.1 u.2 = σ) :
    2 * coefficient {j | u.1 j = σ} (fun a => if entry (a, σ) u then 1 else 0) = -(-2) ^ #{j | u.1 j = σ ∧ j ≤ u.2} := by
  have top (t : ℤ) : coefficient {j | u.1 j = σ} (fun a => ∏ j, factor σ u t j (a j)) =
      (t - 1) ^ #{j | u.1 j = σ ∧ j ≤ u.2} := by
    rw [coefficient_prod, ← prod_const, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    by_cases inside : u.1 j = σ <;> by_cases early : j ≤ u.2 <;> simp [factor, inside, early]
  rw [two_mul_coefficient _ hu, top, top, sub_self, zero_pow (card_ne_zero.2 ⟨u.2, by simp [hu]⟩)]
  norm_num

/-! ## The matrix is detecting -/

/-- **Lemma 9.5.** No vector with entries in {-1, 0, 1}, other than zero, is in the kernel. -/
theorem detecting {z : Column c → ℤ} (small : ∀ u, -1 ≤ z u ∧ z u ≤ 1)
    (kernel : ∀ r, ∑ u, (if entry r u then 1 else 0) * z u = 0) (u : Column c) : z u = 0 := by
  obtain ⟨b, i⟩ := u
  obtain ⟨σ, hσ⟩ : ∃ σ, b i = σ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin c), ({j | b j = σ} : Finset _) = B := ⟨_, rfl⟩
  -- We may suppose that `z` vanishes for larger sets `B`, and for the same set with a smaller `i`.
  induction B using WellFoundedGT.induction generalizing b i with | _ B larger =>
  induction i using WellFoundedLT.induction with | _ i earlier =>
  subst hB
  let term (u : Column c) : ℤ := 2 * coefficient {j | b j = σ} (fun a => if entry (a, σ) u then 1 else 0) * z u
  have total : ∑ u, term u = 0 := by
    simp only [term, coefficient, mul_assoc, sum_mul, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, kernel, mul_zero, sum_const_zero]
  -- Then all the other columns contribute multiples of a higher power of two to the coefficient of `B`.
  have others : (-2) ^ (#{j | b j = σ ∧ j ≤ i} + 1) ∣ ∑ u ∈ univ.erase (b, i), term u := by
    refine dvd_sum fun (b', i') different => ?_
    by_cases hσ' : b' i' = σ
    swap
    · simp [term, coefficient, entry, hσ']
    by_cases subset : ∀ j, b j = σ → b' j = σ
    swap
    · obtain ⟨j, inside, outside⟩ : ∃ j, b j = σ ∧ b' j ≠ σ := by simpa using subset
      simp only [term, coefficient_eq_zero (B := {j | b j = σ}) (u := (b', i')) hσ' (by simpa) outside, zero_mul, dvd_zero]
    by_cases same : b' = b
    swap
    · suffices z (b', i') = 0 by simp [term, this]
      refine larger _ ⟨fun j => by simpa using subset j, fun h => same (funext fun j => ?_)⟩ b' i' hσ' rfl
      have both : b' j = σ ↔ b j = σ := ⟨by simpa using @h j, subset j⟩
      cases σ <;> simpa using both
    subst same
    obtain less | more := lt_or_gt_of_ne (show i' ≠ i by simpa using different)
    · simp [term, earlier i' less hσ']
    refine Dvd.dvd.mul_right ?_ _
    rw [top_coefficient (u := (b', i')) hσ', dvd_neg]
    refine pow_dvd_pow _ (card_lt_card ⟨fun j => ?_, fun h => ?_⟩)
    · simpa using fun inside early => ⟨inside, le_trans early more.le⟩
    · exact more.not_ge (mem_filter.1 (h (mem_filter.2 ⟨mem_univ i', hσ', le_rfl⟩))).2.2
  -- So `z (b, i)` is even.
  rw [← add_sum_erase _ _ (mem_univ (b, i)), add_comm, add_eq_zero_iff_eq_neg] at total
  simp only [total] at others
  simp only [term, top_coefficient (u := (b, i)) hσ, neg_mul, neg_neg, pow_succ] at others
  have even : -2 ∣ z (b, i) := (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).1 others
  have := small (b, i)
  rw [neg_dvd] at even
  omega

/-- **(9.1).** A table, with an entry `T u` for each column `u`, is determined by the sums of the columns that each of its
bits selects. -/
theorem table_eq {κ : Type} {T T' : Column c → κ → Bool}
    (same : ∀ j r, #{u | T u j ∧ entry r u} = #{u | T' u j ∧ entry r u}) : T = T' := by
  funext u j
  have count (T : Column c → κ → Bool) (r : Row c) :
      ∑ u, (if entry r u then 1 else 0) * (if T u j then 1 else 0 : ℤ) = #{u | T u j ∧ entry r u} := by
    simp only [mul_boole, ← ite_and, sum_boole]
  have zero := detecting (z := fun u => (if T u j then 1 else 0) - if T' u j then 1 else 0)
    (fun u => by split_ifs <;> simp) (fun r => by simp only [mul_sub, sum_sub_distrib, count, same, sub_self]) u
  revert zero
  cases T u j <;> cases T' u j <;> simp

end Nechiporuk.Detecting
