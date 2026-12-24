import Mathlib
import Foundations.PolyTime.Calculus.Strings
import Foundations.Extra

/-! The normal form may be computed in time polynomial in `2^(n^5)`; `Budget` says that this quantity is
polynomially bounded in the size of the input. Every quantity at most `2^(c(n+1)^5)`, for a constant `c`, is then
polynomially bounded too (`Budget.pbound`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

/-- The allowed running time, `2 ^ n ^ 5`. -/
def Budget (e : α → Unif.Tree) (n : α → ℕ) : Prop := PBound e fun a => 2 ^ n a ^ 5

theorem Budget.mono {n n' : α → ℕ} (h : Budget e n) (le : ∀ a, n' a ≤ n a) : Budget e n' :=
  h.two_pow_of_le fun a => Nat.pow_le_pow_left (le a) 5
theorem Budget.pull {n : α → ℕ} (h : Budget e n) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Budget e' fun a => n (φ a) := PBound.pull h φ hφ
theorem Budget.pbound {n k : α → ℕ} (h : Budget e n) (c : ℕ) (le : ∀ a, k a ≤ 2 ^ (c * (n a + 1) ^ 5)) :
    PBound e k := by
  refine (((PBound.const 2).mul h).pow (32 * c)).of_le fun a => (le a).trans ?_
  rw [← pow_succ', ← pow_mul]
  refine Nat.pow_le_pow_right Nat.two_pos ?_
  have : (n a + 1) ^ 5 ≤ (n a ^ 5 + 1) * 32 := by
    rcases Nat.eq_zero_or_pos (n a) with zero | pos
    · simp [zero]
    · calc (n a + 1) ^ 5 ≤ (n a * 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        _ ≤ (n a ^ 5 + 1) * 32 := by rw [mul_pow]; omega
  rw [← mul_assoc, mul_comm c]
  exact Nat.mul_le_mul_right c this
theorem Budget.two_pow {n k : α → ℕ} (h : Budget e n) (le : ∀ a, k a ≤ n a) : PBound e fun a => 2 ^ k a :=
  h.two_pow_of_le fun a => (le a).trans (Nat.le_self_pow (by omega) _)
theorem Budget.add_two_pow {n x : α → ℕ} (h : Budget e n) (le : ∀ a, x a ≤ 2 ^ n a) :
    PBound e fun a => (x a + 2) ^ n a := by
  refine h.pbound 1 fun a => (pow_le_pow_mul (u := 2) (k := n a + 2) ?_ _).trans (Nat.pow_le_pow_right two_pos ?_)
  · have := Nat.one_le_two_pow (n := n a)
    have := le a
    rw [pow_add]
    omega
  · calc (n a + 2) * n a ≤ (n a + 1) ^ 2 := by rw [add_sq, sq, add_mul]; omega
      _ ≤ _ := (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans_eq (one_mul _).symm

end Pke.UNormalForm
