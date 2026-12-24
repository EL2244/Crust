import Nechiporuk.RankBound
import Nechiporuk.Polynomials.DetectingMatrix
import Shared.Algebra.MvPolynomial.Leading
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# A table hidden in the exponents (Section 9.2)

A query (u, v) is a column `u` of the detecting matrix and a word `v` of `c` bits. It selects the product of the variables
z in the set I(u, v). The product of these monomials, over the queries (u, T u), determines the table `T`.

The paper's polynomial spells a query with factors `x` and `1 - x`. Here a query is spelled in an alphabet of eight
letters, with one variable for each letter at each place. This makes the polynomial a plain sum of monomials.
-/

noncomputable section

namespace Nechiporuk.Multilinear

open Finset Real MvPolynomial Detecting

variable {c : ℕ} {ι K : Type} [Field K]

/-- The pairs (u, v). -/
abbrev Query (c : ℕ) := Column c × Word c

/-- The set I(u, v). -/
def selected (q : Query c) : Finset (Fin c × Row c) := {z | q.2 z.1 ∧ entry z.2 q.1}

/-- **By (9.1), the products for different tables are different monomials.** -/
theorem products_independent : LinearIndependent K fun T : Column c → Word c =>
    (∏ u, ∏ z ∈ selected (u, T u), X z : MvPolynomial (Fin c × Row c) K) := by
  simp only [prod_X_eq_monomial, ← monomial_sum_one]
  refine IsLeadingMonomial.linearIndependent (w := fun _ => (0 : ℕ)) (fun _ => isLeadingMonomial_monomial one_ne_zero)
    fun T T' same => table_eq fun j r => ?_
  simpa [setExponents_apply, selected] using DFunLike.congr_fun same (j, r)

/-- The alphabet in which queries are spelled. -/
abbrev Letter := Bool × Bool × Bool

/-- The letter of a query at the place `j`. -/
def spelling (q : Query c) (j : Fin c) : Letter := (q.1.1 j, j = q.1.2, q.2 j)

theorem spelling_injective : Function.Injective (spelling (c := c)) := fun q q' h => by
  simp only [_root_.funext_iff, spelling, Prod.mk.injEq, decide_eq_decide] at h
  exact Prod.ext (Prod.ext (funext fun j => (h j).1) ((h _).2.1.1 rfl)) (funext fun j => (h j).2.2)

/-- There are 2^c blocks, each with a variable for each place and letter, and there are the variables z. -/
abbrev Variable (c : ℕ) := (Word c × Fin c × Letter) ⊕ (Fin c × Row c)

instance : DecidableEq (Variable c) := @instDecidableEqSum _ _ inferInstance inferInstance

theorem card_variable (c : ℕ) : Fintype.card (Variable c) = 10 * (c * 2 ^ c) := by
  simp
  ring

/-- The variables of the monomial in which the block `l` asks the query `q`. -/
def term (l : Word c) (q : Query c) : Finset (Variable c) :=
  (univ.image fun j => .inl (l, j, spelling q j)) ∪ (selected q).image .inr

/-- The hard polynomial, at a point `x`. -/
def lookUp {A : Type} [CommRing A] (x : Variable c → A) : A := ∑ t : Word c × Query c, ∏ i ∈ term t.1 t.2, x i

/-- If one block spells a query and the other blocks are zero, then only the selected monomial is left. -/
theorem lookUp_of_spells {A : Type} [CommRing A] {x : Variable c → A} (l : Word c) (q : Query c)
    (spells : ∀ l' j a, x (.inl (l', j, a)) = if l' = l ∧ a = spelling q j then 1 else 0) :
    lookUp x = ∏ z ∈ selected q, x (.inr z) := by
  have agree (t : Word c × Query c) : (∀ j, t.1 = l ∧ spelling t.2 j = spelling q j) ↔ t = (l, q) :=
    ⟨fun h => Prod.ext (h q.1.2).1 (spelling_injective (funext fun j => (h j).2)), by rintro rfl; simp⟩
  have each (t : Word c × Query c) :
      ∏ i ∈ term t.1 t.2, x i = if t = (l, q) then ∏ z ∈ selected t.2, x (.inr z) else 0 := by
    rw [term, prod_union (by simp [disjoint_left]), prod_image fun _ _ _ _ h => congrArg (·.2.1) (Sum.inl.inj h),
      prod_image Sum.inr_injective.injOn]
    simp only [spells, prod_boole, mem_univ, true_implies, agree, boole_mul]
  simp only [lookUp, each, sum_ite_eq', mem_univ, ite_true]

variable (P : AlgebraicProgram K ι) (name : Variable c ↪ ι)

/-- The block `l`, when the variables have the given names. -/
def block (l : Word c) : Set ι := Set.range fun p => name (.inl (l, p))

/-- With N = c 2^c queries, a block can produce the monomial of any of the 2^(cN) tables. -/
theorem le_occurrencesIn_block (computes : P.polynomial = lookUp fun i => X (name i)) (l : Word c) :
    edgesNeeded (c * (c * 2 ^ c)) (c * 2 ^ c) ≤ P.occurrencesIn (block name l) := by
  let z : ι → MvPolynomial (Fin c × Row c) K := Function.extend name (Sum.elim 0 X) 0
  let y (q : Query c) : ι → K := Function.extend name (Sum.elim (fun p => if p.2.2 = spelling q p.2.1 then 1 else 0) 0) 0
  have answer (q : Query c) :
      aeval (combine (block name l) z fun i => algebraMap K _ (y q i)) P.polynomial = ∏ z ∈ selected q, X z := by
    simp only [computes, lookUp, map_sum, map_prod, aeval_X]
    refine (lookUp_of_spells l q fun l' j a => ?_).trans (prod_congr rfl fun p _ => ?_)
    · by_cases h : l = l' <;> simp [combine_apply, block, z, y, name.injective.extend_apply, h, eq_comm (a := l')]
    · simp [combine_apply, block, z, name.injective.extend_apply]
  have bound := P.le_occurrencesIn (block name l) z (J := Column c)
    (fun T => Submodule.subset_span ⟨fun u => y (u, T u), by simp only [answer]⟩) products_independent
  simpa [logb_pow, mul_comm] using bound

/-- **The exact form of Theorem 9.1.** -/
theorem le_occurrences (computes : P.polynomial = lookUp fun i => X (name i)) :
    2 ^ c * (0.27 * c * √(c * 2 ^ c) - 1) ≤ P.occurrences := by
  have bound := P.card_mul_le_occurrences (block name)
    (by rintro l l' _ ⟨p, rfl⟩ ⟨p', h⟩; exact congrArg (·.1) (Sum.inl.inj (name.injective h.symm)))
    (le_occurrencesIn_block P name computes)
  rw [edgesNeeded, ← mul_assoc, mul_div_assoc, div_sqrt] at bound
  simpa using bound

end Nechiporuk.Multilinear
