import ShiftConjugacy.SmallConjugacies.OnePiece
import ShiftConjugacy.SmallConjugacies.Patterns
import ShiftConjugacy.Arithmetic.Bounds
/-!
# Three bounds

The bookkeeping of `exists_small_conjugacy`. Throughout, `size` bounds the sizes and the entries of A and B. All that
matters about the bounds is that they are primitive recursive.
-/
namespace ShiftConjugacy.Signs
open Arithmetic
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}
  {S : Matrix κ ι ℤ} {b l n p size : ℕ}

theorem pow_le_succ_pow (a : ℕ) (le : n ≤ p) : a ^ n ≤ (a + 1) ^ p :=
  (Nat.pow_le_pow_left a.le_succ n).trans (Nat.pow_le_pow_right a.succ_pos le)

/-! ## The exponent p -/

/-- A bound on an exponent at which both matrices are settled. -/
def exponentBound (size : ℕ) : ℕ := (2 ^ (size * size)) ^ 2 * (2 ^ (size * size)) ^ 2

theorem exists_both_settled [Fintype ι] [DecidableEq ι] (hA : Nonneg A) (hB : Nonneg B) (cardA : Fintype.card ι ≤ size)
    (cardB : Fintype.card κ ≤ size) : ∃ p ≤ exponentBound size, Settled A p ∧ Settled B p := by
  obtain ⟨p, le, hA⟩ := exists_settled hA cardA
  obtain ⟨q, le', hB⟩ := exists_settled hB cardB
  exact ⟨p * q, Nat.mul_le_mul le le', hA.mul hB.pos, mul_comm q p ▸ hB.mul hA.pos⟩

/-! ## The index -/

/-- One bound for the input, the exponent, and the number of ways to give each piece a sign and a class. -/
def indexBound (size : ℕ) : ℕ :=
  size + exponentBound size + (2 * obBound (exponentBound size) + 1) ^ (size * (exponentBound size + 1))

theorem size_le_indexBound (size : ℕ) : size ≤ indexBound size := le_add_right (Nat.le_add_right ..)

theorem exponent_le_indexBound (le : p ≤ exponentBound size) : p ≤ indexBound size := le_add_right (le_add_left le)

theorem cosets_le_indexBound (le : n ≤ size) :
    (2 * obBound (exponentBound size)) ^ (n * (exponentBound size + 1)) ≤ indexBound size :=
  le_add_left (pow_le_succ_pow _ (Nat.mul_le_mul_right _ le))

theorem primrec_indexBound : Primrec indexBound := by unfold indexBound obBound exponentBound; fun_prop

/-! ## The last delay -/

/-- What becomes of a bound `b` on a shift equivalence when S is multiplied by B^p. -/
def delayedBound (size b : ℕ) : ℕ := size * (size * size + 1) ^ exponentBound size * b + (b + exponentBound size)

theorem within_delayedBound (cardB : Fintype.card κ ≤ size) (hB : EntriesLE size B) (le : p ≤ exponentBound size)
    (hR : EntriesLE b R) (hS : EntriesLE b S) (lag : p * l ≤ b) :
    EntriesLE (delayedBound size b) R ∧ EntriesLE (delayedBound size b) (B ^ p * S) ∧
      p * (l + 1) ≤ delayedBound size b :=
  ⟨entriesLE_mono hR (le_add_left (Nat.le_add_right ..)),
    entriesLE_mono (entriesLE_mul cardB (entriesLE_pow cardB hB p) hS) (le_add_right (by grw [pow_le_succ_pow _ le])),
    le_add_left (Nat.add_le_add lag le)⟩

theorem primrec_delayedBound {f : ℕ → ℕ} (_ : Primrec f) : Primrec fun size => delayedBound size (f size) := by
  unfold delayedBound exponentBound; fun_prop

end ShiftConjugacy.Signs
