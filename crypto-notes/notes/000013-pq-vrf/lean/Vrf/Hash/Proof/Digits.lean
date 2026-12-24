import Mathlib
/-! Digits with a fixed sum: two vectors are equal or each is lower somewhere, and their number. -/
namespace Vrf.Hash
open Finset
theorem digits_eq {v w : ℕ} {d d' : Fin v → Fin w} (h : ∀ i, d i ≤ d' i) (a : ∑ i, (d' i : ℕ) ≤ ∑ i, (d i : ℕ)) : d = d' :=
  funext fun i => Fin.ext <| (sum_eq_sum_iff_of_le (s := univ) (f := fun i => (d i : ℕ)) (g := fun i => (d' i : ℕ)) fun i _ => h i).1
    (le_antisymm (sum_le_sum fun i _ => h i) a) i (mem_univ i)
theorem digit_lower {v w : ℕ} {d d' : Fin v → Fin w} (ne : d ≠ d') (a : ∑ i, (d' i : ℕ) = ∑ i, (d i : ℕ)) : ∃ i, d' i < d i :=
  by_contra fun h => ne (digits_eq (fun i => not_lt.1 fun k => h ⟨i, k⟩) a.le)
/-- A count as one digit of a generating function in the base B. -/
theorem count_digit {α : Type} [Fintype α] (f : α → ℕ) (S B : ℕ) (hB : Fintype.card α < B) :
    (∑ a, B ^ f a) / B ^ S % B = #{a | f a = S} := by
  have B0 : 0 < B := by omega
  have split (a) : B ^ f a = (if f a < S then B ^ f a else 0) + B ^ S * ((if f a = S then 1 else 0) + B * if S < f a then B ^ (f a - S - 1) else 0) := by
    rcases lt_trichotomy (f a) S with h | h | h
    · simp [h, h.ne, h.asymm]
    · simp [h]
    · simp only [h, h.ne', h.asymm, if_true, if_false, zero_add, ← pow_succ', ← pow_add]; congr 1; omega
  have low : ∑ a, (if f a < S then B ^ f a else 0) < B ^ S := by
    rcases S with _ | S
    · simp
    · refine (sum_le_card_nsmul _ _ (B ^ S) fun a _ => ?_).trans_lt ?_
      · split
        exacts [Nat.pow_le_pow_right B0 (by omega), Nat.zero_le _]
      · rw [card_univ, smul_eq_mul, pow_succ']; exact Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos B0)
  rw [sum_congr rfl fun a _ => split a, sum_add_distrib, ← mul_sum, Nat.add_mul_div_left _ _ (Nat.pow_pos B0), Nat.div_eq_of_lt low,
    zero_add, sum_add_distrib, ← mul_sum, Nat.add_mul_mod_self_left, ← card_filter, Nat.mod_eq_of_lt ((card_le_univ _).trans_lt hB)]
theorem count_sum (n k S B : ℕ) (h : k ^ n < B) (h' : 2 ≤ B) (P : (Fin n → Fin k) → Prop) [DecidablePred P]
    (hP : ∀ z, P z ↔ ∑ i, (z i : ℕ) = S) : #(univ.filter P) = ((B ^ k - 1) / (B - 1)) ^ n / B ^ S % B := by
  rw [filter_congr fun z _ => hP z, ← count_digit (fun z : Fin n → Fin k => ∑ i, (z i : ℕ)) S B (by simpa using h)]
  simp only [← prod_pow_eq_pow_sum]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun (_ : Fin n) (a : Fin k) => B ^ (a : ℕ), prod_const,
    Fin.sum_univ_eq_sum_range (fun a => B ^ a) k, Nat.geomSum_eq h', card_univ, Fintype.card_fin]
/-- The 16-byte strings whose bytes add up to 2,040. -/
theorem count_bytes (P : (Fin 16 → Fin 256) → Prop) [DecidablePred P] (hP : ∀ z, P z ↔ ∑ i, (z i : ℕ) = 2040) :
    #(univ.filter P) = 454918678781617793203528879683071744 :=
  (count_sum 16 256 2040 (2 ^ 129) (by norm_num) (by norm_num) P hP).trans (by decide +kernel)
end Vrf.Hash
