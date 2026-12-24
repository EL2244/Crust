import Superlinear.Definitions

/-! # A tall matrix times a square one, with nine products for each entry

The paper cites a theorem of Lotti and Romani (Section 21.3). We prove the case that is needed by a recursion
(`TallMatrices.lean`), and this file has the algorithm for each of its levels. It multiplies a matrix with `b` columns
and very many rows by a `b` by `b` matrix. The columns are indexed by a type `β`.

The *gadget* takes two vectors `m` and `y` with the indices 0 and `x : β`. It forms the `b + 1` products `m₀ y₀` and
`(m₀ + mₓ)(y₀ + yₓ)`, and gets from them the `b` results `m₀ yₓ + mₓ y₀ + mₓ yₓ`. The index 0 is written `none`. Two
copies of the gadget make a *place*. In both, `m` belongs to the square matrix, and the second copy has the parts of
input and output exchanged. A place either hands on a pair of indices unchanged (the terms `m₀ yₓ`), or multiplies by
an entry of the square matrix (the terms `mₓ y₀`). We take the tensor product of `b` places. A row is named by the one
place that multiplies, and by the indices at the other places. All unwanted terms then vanish, because no result
contains `m₀ y₀`.

There are `(b + 1) ^ (2b)` products and `b ^ (2b)` entries, and the ratio is below e² < 9. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset

/-- A bilinear algorithm for multiplying an `R` by `β` matrix with a `β` by `β` matrix. Its products are indexed by
`X`. -/
structure BilinearAlgorithm (X R β : Type) [Fintype X] [DecidableEq R] [DecidableEq β] where
  /-- The first factor of each product, a linear form in the tall matrix. -/
  left : X → R × β → F2
  /-- The second factor, a linear form in the square matrix. -/
  right : X → β × β → F2
  /-- The entries of the result to which the product is added. -/
  out : X → R × β → F2
  /-- The entry `o` of the result contains the product of the entries `y` and `a` exactly when it should. -/
  correct : ∀ (o y : R × β) (a : β × β),
    ∑ x, out x o * right x a * left x y = if y = (o.1, a.1) ∧ a.2 = o.2 then 1 else 0

/-- The algorithm computes the entry `o` of the product of `Y` and `A`. -/
theorem BilinearAlgorithm.computes {X R β : Type} [Fintype X] [Fintype R] [Fintype β] [DecidableEq R] [DecidableEq β]
    (B : BilinearAlgorithm X R β) (o : R × β) (Y : R × β → F2) (A : β × β → F2) :
    ∑ x, B.out x o * ((∑ y, B.left x y * Y y) * ∑ a, B.right x a * A a) = ∑ b, Y (o.1, b) * A (b, o.2) := calc
  _ = ∑ a, ∑ y, (∑ x, B.out x o * B.right x a * B.left x y) * (Y y * A a) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring)
  _ = _ := by
    simp only [B.correct, ite_and, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp only [Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true]

namespace TallProduct
variable {β : Type} [DecidableEq β]

/-- The coefficients of the linear form `y₀ + yₚ`, or of `y₀` if `p` is `none`. -/
def form (p y : Option β) : F2 := if y = none ∨ p = y then 1 else 0

/-- Result number `x` of the gadget is the sum of the products number `none` and number `x`. -/
def uses (p : Option β) (x : β) : F2 := if p = none ∨ p = some x then 1 else 0

/-- A row is named by one place, and a pair of indices at each of the other places. -/
abbrev Row (β : Type) : Type := Σ t : β, ({w // w ≠ t} → β × β)

/-- The indices, at the place `w`, of an entry of the tall matrix. -/
def inIndex (y : Row β × β) (w : β) : Option β × β :=
  if h : w = y.1.1 then (none, y.2) else (some (y.1.2 ⟨w, h⟩).1, (y.1.2 ⟨w, h⟩).2)

/-- The indices of an entry of the result. -/
def outIndex (o : Row β × β) (w : β) : β × Option β :=
  if h : w = o.1.1 then (o.2, none) else ((o.1.2 ⟨w, h⟩).1, some (o.1.2 ⟨w, h⟩).2)

/-- The indices of an entry of the square matrix. It is supplied once for each place `t`. -/
def squareIndex (t : β) (a : β × β) (w : β) : Option β × Option β :=
  if w = t then (some a.2, some a.1) else (none, none)

variable [Fintype β]

/-- The coefficient of the monomial with the indices `m` and `y` in result number `x` of the gadget. -/
def gadget (x : β) (m y : Option β) : F2 := ∑ p, uses p x * (form p m * form p y)

theorem gadget_eq (x : β) (m y : Option β) :
    gadget x m y = form none m * form none y + form (some x) m * form (some x) y := by
  simp [gadget, uses, Fintype.sum_option]

@[simp] theorem gadget_none_none (x : β) : gadget x none none = 0 := by
  simp only [gadget_eq, form, true_or, ite_true]
  decide

@[simp] theorem gadget_none_some (x y : β) : gadget x none (some y) = if x = y then 1 else 0 := by
  simp [gadget_eq, form]

@[simp] theorem gadget_some_none (x m : β) : gadget x (some m) none = if x = m then 1 else 0 := by
  simp [gadget_eq, form]

/-- The trilinear form of one place, in the indices of the result, of the square matrix and of the tall matrix. -/
def place (o : β × Option β) (a : Option β × Option β) (y : Option β × β) : F2 :=
  gadget o.1 a.1 y.1 * gadget y.2 a.2 o.2

/-- Only the terms of the matrix product survive. -/
theorem prod_place (o y : Row β × β) (t : β) (a : β × β) :
    ∏ w, place (outIndex o w) (squareIndex t a w) (inIndex y w) =
      if t = o.1.1 then (if y = (o.1, a.1) ∧ a.2 = o.2 then 1 else 0) else 0 := by
  obtain ⟨⟨s, f⟩, j⟩ := o
  obtain ⟨⟨s', f'⟩, i⟩ := y
  obtain ⟨i', j'⟩ := a
  dsimp only
  split_ifs with ht wanted
  · -- In a term of the product, every place contributes 1.
    obtain ⟨⟨⟩, rfl⟩ := wanted
    subst ht
    exact prod_eq_one fun w _ => by by_cases hw : w = t <;> simp [place, outIndex, squareIndex, inIndex, hw]
  · -- If no place vanishes, then both rows multiply at the same place, and all their other indices agree.
    subst ht
    by_contra nonzero
    have factor (w : β) := mt (prod_eq_zero (mem_univ w)) nonzero
    obtain rfl : s' = t := by
      by_contra ne
      exact factor s' (by simp [place, outIndex, squareIndex, inIndex, ne])
    have entry : i = i' ∧ j = j' := by simpa [place, outIndex, squareIndex, inIndex, and_comm] using factor s'
    have others : f' = f := funext fun ⟨w, hw⟩ => by
      have := factor w
      simp only [place, outIndex, squareIndex, inIndex, dite_eq_right hw, ite_eq_right hw, gadget_none_some] at this
      split_ifs at this with first second
      · exact Prod.ext first.symm second
      all_goals simp at this
    exact wanted (by simp [entry, others])
  · -- The square matrix is not supplied at the place where the result wants it.
    refine prod_eq_zero (mem_univ s) ?_
    simp [place, outIndex, squareIndex, Ne.symm ht]

/-- The tensor product of the places. -/
def algorithm (β : Type) [Fintype β] [DecidableEq β] : BilinearAlgorithm (β → Option β × Option β) (Row β) β where
  left x y := ∏ w, form (x w).1 (inIndex y w).1 * uses (x w).2 (inIndex y w).2
  right x a := ∑ t, ∏ w, form (x w).1 (squareIndex t a w).1 * form (x w).2 (squareIndex t a w).2
  out x o := ∏ w, uses (x w).1 (outIndex o w).1 * form (x w).2 (outIndex o w).2
  correct o y a := by
    have total : ∑ t, ∏ w, place (outIndex o w) (squareIndex t a w) (inIndex y w) =
        if y = (o.1, a.1) ∧ a.2 = o.2 then 1 else 0 := by
      simp only [prod_place, sum_ite_eq', mem_univ, ite_true]
    rw [← total]
    simp only [mul_sum, sum_mul, ← prod_mul_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [place, gadget, sum_mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => prod_congr rfl fun w _ => by ring

/-- `(1 + 1/b) ^ b ≤ e ≤ 3`. -/
theorem succ_pow_le {b : ℕ} (hb : 0 < b) : (b + 1) ^ b ≤ 3 * b ^ b := by
  have euler := (Real.one_add_inv_pow_le_exp (n := b)).trans Real.exp_one_lt_three.le
  rw [inv_eq_one_div, one_add_div (by positivity), div_pow, div_le_iff₀ (by positivity)] at euler
  exact_mod_cast euler

/-- **The algorithm uses at most nine products for each entry of the result.** -/
theorem card_products_le [Nonempty β] :
    Fintype.card (β → Option β × Option β) ≤ 9 * (Fintype.card (Row β) * Fintype.card β) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card β = n + 1 := ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  have others (t : β) : Fintype.card {w // w ≠ t} = n := by simp [Fintype.card_subtype_compl, hn]
  have euler := succ_pow_le (b := n + 1) (by omega)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod, Fintype.card_option, others, hn, sum_const,
    card_univ, smul_eq_mul, mul_pow]
  exact (Nat.mul_le_mul euler euler).trans (le_of_eq (by rw [pow_succ]; ring))

end TallProduct
end Superlinear.LinearSystems
