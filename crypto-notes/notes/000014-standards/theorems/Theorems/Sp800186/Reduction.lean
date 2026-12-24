import Theorems.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Standards.Sp800186

/-! G.1: each expression is the remainder of `A`. -/
namespace Standards.Sp800186
open Rfc7748 (p25519 p448)
set_option exponentiation.threshold 1042

/-- G.1: `A` is the concatenation of its words. -/
theorem concat_words (w n A : ℕ) (h : A < 2 ^ (w * n)) : concat w ((List.range n).reverse.map (word w A)) = A := by
  have (n : ℕ) (X : ℤ) : ((List.range n).reverse.map (word w A)).foldl (fun (X : ℤ) (A : ℕ) => X * 2 ^ w + A) X =
      X * 2 ^ (w * n) + (A % 2 ^ (w * n) : ℕ) := by
    induction n generalizing X with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.map_append, List.foldl_append, ih, Nat.mul_succ, pow_add, pow_add,
        Nat.mod_mul]
      simp [word]; ring
  rw [concat, this, Nat.mod_eq_of_lt h]; simp

/-- The prime is a polynomial `f` in `X = 2^w`, and the expression is congruent to `A` wherever `f(X) = 0`. -/
private theorem reduce_eq {p : ℕ} [NeZero p] (w n : ℕ) (f : ℤ → ℤ) (A : Fin (p ^ 2))
    (h : p ^ 2 ≤ 2 ^ (w * n) ∧ p = f (2 ^ w)) {B : ℤ}
    (e : (f (2 ^ w) : ZMod p) = 0 → (B : ZMod p) = concat w ((List.range n).reverse.map (word w A))) :
    (B mod p).val = A % p := by
  rw [concat_words w n A (A.isLt.trans_le h.1), ← h.2, ZMod.intCast_eq_intCast_iff'] at e
  exact_mod_cast (coe_mod B p).trans (e (by simp))

local macro "words" w:num : tactic => `(tactic| (
  generalize word $w _ = a
  simp only [concat, List.range_succ, List.range_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map, List.foldl]
  generalize (2 : ℤ) ^ $w = X
  push_cast
  grind))

theorem P224.reduce_eq (A) : (P224.reduce A).val = A % P224.p :=
  Sp800186.reduce_eq 32 14 (fun X => X ^ 7 - X ^ 3 + 1) A (by decide +kernel) (by words 32)
theorem P256.reduce_eq (A) : (P256.reduce A).val = A % P256.p :=
  Sp800186.reduce_eq 32 16 (fun X => X ^ 8 - X ^ 7 + X ^ 6 + X ^ 3 - 1) A (by decide +kernel) (by words 32)
theorem P384.reduce_eq (A) : (P384.reduce A).val = A % P384.p :=
  Sp800186.reduce_eq 32 24 (fun X => X ^ 12 - X ^ 4 - X ^ 3 + X - 1) A (by decide +kernel) (by words 32)
theorem P521.reduce_eq (A) : (P521.reduce A).val = A % P521.p :=
  Sp800186.reduce_eq 521 2 (fun X => X - 1) A (by decide +kernel) (by words 521)
theorem Curve448.reduce_eq (A) : (Curve448.reduce A).val = A % p448 :=
  Sp800186.reduce_eq 224 4 (fun X => X ^ 2 - X - 1) A (by decide +kernel) (by words 224)

/-- G.1.5: the sum of ten limbs. -/
def limbs25519 (A : Fin 10 → ℕ) : ℕ :=
  A 9 * 2 ^ 230 + A 8 * 2 ^ 204 + A 7 * 2 ^ 179 + A 6 * 2 ^ 153 + A 5 * 2 ^ 128 + A 4 * 2 ^ 102 + A 3 * 2 ^ 77 +
    A 2 * 2 ^ 51 + A 1 * 2 ^ 26 + A 0

/-- G.1.5: limbs of 64 bits represent every number below `2^294`, which includes the field elements, and none from
`2^295` on, which is less than `p²`. -/
theorem limbs25519_range : (∀ a < 2 ^ 294, ∃ A, (∀ i, A i < 2 ^ 64) ∧ limbs25519 A = a) ∧
    (∀ A, (∀ i, A i < 2 ^ 64) → limbs25519 A < 2 ^ 295) ∧ p25519 < 2 ^ 294 ∧ 2 ^ 295 < p25519 ^ 2 := by
  refine ⟨fun a h => ⟨![a % 2 ^ 26, a / 2 ^ 26 % 2 ^ 25, a / 2 ^ 51 % 2 ^ 26, a / 2 ^ 77 % 2 ^ 25, a / 2 ^ 102 % 2 ^ 26,
    a / 2 ^ 128 % 2 ^ 25, a / 2 ^ 153 % 2 ^ 26, a / 2 ^ 179 % 2 ^ 25, a / 2 ^ 204 % 2 ^ 26, a / 2 ^ 230], ?_, ?_⟩,
    fun A h => ?_, by decide +kernel⟩
  · simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]; omega
  · simp only [limbs25519, Matrix.cons_val]; omega
  · have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
    have := h 5; have := h 6; have := h 7; have := h 8; have := h 9
    unfold limbs25519; omega

end Standards.Sp800186
