import Shared.Algebra.Primes.Lucas
import Shared.Complexity.Computability.Diophantine.Formulas

/-! # Comparing binary digits is Diophantine

The digits of `k` are at most those of `n` exactly when `n.choose k` is odd, and that number is a digit of a power. -/

namespace Complexity.Diophantine

open Finset

/-- Every binary digit of `k` is at most that of `n`. -/
def Masked (k n : ℕ) : Prop := ∀ i, k.testBit i = true → n.testBit i = true

theorem Masked.le {k n : ℕ} (h : Masked k n) : k ≤ n := Nat.le_of_testBit h

theorem masked_zero (n : ℕ) : Masked 0 n := by simp [Masked]

theorem masked_ones {k c : ℕ} (h : k < 2 ^ c) : Masked k (2 ^ c - 1) := fun i hi => by
  simpa using (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt h)

/-- The comparison can be made block by block. -/
theorem masked_blocks {c x y d e : ℕ} (hd : d < 2 ^ c) (he : e < 2 ^ c) :
    Masked (2 ^ c * x + d) (2 ^ c * y + e) ↔ Masked x y ∧ Masked d e := by
  simp only [Masked, Nat.testBit_two_pow_mul_add _ hd, Nat.testBit_two_pow_mul_add _ he]
  refine ⟨fun h => ⟨fun i => by simpa using h (i + c), fun i hi => ?_⟩, fun h i => ?_⟩
  · simpa [(Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt hd), hi] using h i
  · split
    exacts [h.2 i, h.1 _]

theorem Masked.split {c k y e : ℕ} (h : Masked k (2 ^ c * y + e)) (he : e < 2 ^ c) :
    ∃ x d, k = 2 ^ c * x + d ∧ Masked x y ∧ Masked d e :=
  ⟨_, _, (Nat.div_add_mod k _).symm, (masked_blocks (Nat.mod_lt k (Nat.two_pow_pos c)) he).1 (by rwa [Nat.div_add_mod])⟩

theorem digit_sum {u : ℕ} (d : ℕ → ℕ) (lt : ∀ i, d i < u) (N k : ℕ) (zero : ∀ i ≥ N, d i = 0) :
    (∑ i ∈ range N, u ^ i * d i) / u ^ k % u = d k := by
  induction N generalizing d k with
  | zero => simp [zero k k.zero_le]
  | succ N ih =>
    simp only [sum_range_succ', pow_succ', mul_assoc, ← mul_sum, pow_zero, one_mul]
    cases k with
    | zero => simp [Nat.mod_eq_of_lt (lt 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.zero_lt_of_lt (lt 0)), Nat.div_eq_of_lt (lt 0)]
      exact ih (fun i => d (i + 1)) (fun _ => lt _) k fun i h => zero _ (by omega)

theorem masked_iff {k n : ℕ} : Masked k n ↔ (2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k % 2 = 1 := by
  have digit : (2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k % 2 ^ (n + 1) = n.choose k := by
    rw [add_pow]
    simpa using digit_sum (u := 2 ^ (n + 1)) n.choose
      (fun i => (Nat.choose_le_two_pow n i).trans_lt (Nat.pow_lt_pow_succ Nat.one_lt_two)) (n + 1) k
      fun i h => Nat.choose_eq_zero_of_lt h
  rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.add_one_ne_zero n)), digit,
    show n.choose k % 2 = 1 ↔ ¬2 ∣ n.choose k by omega, Choose.not_dvd_choose_iff]
  refine forall_congr' fun i => ?_
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  omega

open Dioph in
theorem dioph_masked {α : Type} {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) : Dioph {v | Masked (f v) (g v)} := by
  simp only [masked_iff]
  diophantine []

end Complexity.Diophantine
