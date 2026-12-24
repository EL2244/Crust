import Nechiporuk.Polynomials.DetectingMatrix
import Nechiporuk.Polynomials.Minors
import Shared.LinearAlgebra.Permanent

/-!
# Many independent products of permanents (Step 2 of the proof of Theorem 9.2)

The matrix `B` has about `c 2^c` rows and columns. For a shift δ, a column `u` of the detecting matrix and a word `v` of
`c` bits, we take the entries on the diagonal δ in the rows I(u, v). A table `T` chooses `v` for each δ and `u`. The
leading monomial of the product of all these minors determines the table.
-/

noncomputable section

namespace Nechiporuk.Permanent

open Finset Function Detecting MvPolynomial

variable {c : ℕ}

/-- The rows 𝓘 of `B`. -/
abbrev Left (c : ℕ) := Fin c × Row c

/-- The columns 𝓙 of `B`. The second coordinate is a residue, since cyclic shifts are easy to compute, but no shift wraps
around. -/
abbrev Right (c : ℕ) := Fin (2 * c) × ZMod (4 * 2 ^ c)

/-- The shifts δ. -/
abbrev Shift (c : ℕ) := Fin c × Fin (2 ^ c)

/-- A numbering of the rows of the detecting matrix. -/
def rowNumber (r : Row c) : ℕ := Fintype.equivFin _ r

/-- The column `a + δ`. -/
def move (δ : Shift c) (a : Left c) : Right c := (⟨a.1 + δ.1, by omega⟩, (rowNumber a.2 + δ.2 : ℕ))

/-- The entries `(a, a + δ)` of `B` with `a` in I(u, v). -/
def entries (δ : Shift c) (u : Column c) (v : Fin c → Bool) : Set (Left c × Right c) :=
  {e | v e.1.1 ∧ entry e.1.2 u ∧ move δ e.1 = e.2}

/-- The permanent of the principal submatrix of (0 B; C 0) on the rows and columns `L`. -/
def principalPermanent (K : Type) [Field K] (L : Set (Left c ⊕ Right c)) :=
  (selectRows (bipartiteMatrix K (Left c) (Right c)) L).permanent

/-! ## In the lexicographic order, each shift gives a diagonal of its own -/

private def position (c j n : ℕ) : ℤ := (4 * 2 ^ c * j + n : ℕ)

private theorem position_inj {j j' n n' : ℕ} (hn : n < 4 * 2 ^ c) (hn' : n' < 4 * 2 ^ c)
    (h : position c j n = position c j' n') : j = j' ∧ n = n' := by
  replace h := Nat.cast_injective h
  obtain rfl : n = n' := by
    simpa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] using congrArg (fun m : ℕ => m % (4 * 2 ^ c : ℕ)) h
  simpa using h

private theorem rowNumber_lt (r : Row c) : rowNumber r < 2 ^ c * 2 := (Fin.is_lt _).trans_eq (by simp)

private theorem left_injective : Injective fun a : Left c => position c a.1 (rowNumber a.2) := fun a a' h =>
  have ⟨first, second⟩ := position_inj (by have := rowNumber_lt a.2; omega) (by have := rowNumber_lt a'.2; omega) h
  Prod.ext (Fin.ext first) ((Fintype.equivFin _).injective (Fin.ext second))

private theorem right_injective : Injective fun b : Right c => position c b.1 b.2.val := fun b b' h =>
  have ⟨first, second⟩ := position_inj b.2.val_lt b'.2.val_lt h
  Prod.ext (Fin.ext first) (ZMod.val_injective _ second)

private theorem position_move (δ : Shift c) (a : Left c) :
    position c (move δ a).1 (move δ a).2.val = position c a.1 (rowNumber a.2) + position c δ.1 δ.2 := by
  have := rowNumber_lt a.2
  simp only [position, move]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  push_cast
  ring

private theorem move_inj {δ δ' : Shift c} {a : Left c} (h : move δ a = move δ' a) : δ = δ' :=
  have same := add_left_cancel ((position_move δ a).symm.trans (h ▸ position_move δ' a))
  have ⟨first, second⟩ := position_inj (by omega) (by omega) same
  Prod.ext (Fin.ext first) (Fin.ext second)

/-! ## The leading monomials are distinct -/

/-- The leading monomial of the product φ_T. -/
private def leading (T : Shift c → Column c → Fin c → Bool) :=
  ∑ z : Shift c × Column c, mirrorMonomial (entries z.1 z.2 (T z.1 z.2))

/-- Its exponents on the diagonal δ are the sums of columns that determine the table `T δ`. -/
private theorem leading_apply (T : Shift c → Column c → Fin c → Bool) (δ : Shift c) (j : Fin c) (r : Row c) :
    leading T (.inl (j, r), .inr (move δ (j, r))) = #{u | T δ u j ∧ entry r u} := by
  simp only [leading, Finsupp.finsetSum_apply, mirrorMonomial_apply]
  rw [Fintype.sum_prod_type, card_filter,
    Fintype.sum_eq_single δ fun δ' ne => sum_eq_zero fun u _ => ite_eq_right fun h => ne (move_inj h.2.2)]
  simp only [Linked, entries, Set.mem_ofPred_eq, and_true]

/-- **Step 2: independence.** The products φ_T for the different tables are linearly independent. -/
theorem products_independent (K : Type) [Field K] (c : ℕ) :
    LinearIndependent K fun T : Shift c → Column c → Fin c → Bool =>
      ∏ z : Shift c × Column c, principalPermanent K (touched (entries z.1 z.2 (T z.1 z.2))) := by
  have minor (δ : Shift c) (u v) := isLeadingMonomial_minor (ε := fun _ => (1 : K)) (fun _ => one_ne_zero) left_injective
    right_injective 0 (D := entries δ u v) fun a _ ⟨_, _, (moved : move δ a = _)⟩ => by exact moved ▸ position_move δ a
  simp only [weightedDet, one_smul, ← Matrix.permanent_apply'] at minor
  refine IsLeadingMonomial.linearIndependent (s := leading) (fun T => .prod fun z _ => minor _ _ _) fun T T' same => ?_
  exact funext fun δ => table_eq fun j r => by rw [← leading_apply, same, leading_apply]

end Nechiporuk.Permanent
