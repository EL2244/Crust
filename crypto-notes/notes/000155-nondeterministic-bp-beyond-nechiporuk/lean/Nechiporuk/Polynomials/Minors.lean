import Shared.Algebra.MvPolynomial.Leading
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# The leading monomial of a minor

Sections 7 and 9.3 both use the principal minors of a matrix (0 B; C 0) of variables. Let the rows `α` and the columns `β`
of `B` have positions in ℤ, and let `D` be a set of entries on one diagonal of `B`. The minor on the rows and columns that
`D` touches is led by the product of the entries of `B` in `D` and their mirror images in `C`.

The paper orders monomials lexicographically. Here the entry (i, j) has the weight `c - (i - j)²`, so that the claim is the
convexity of the square. The signs of the determinant play no part, and any non-zero coefficients will do.
-/

noncomputable section

namespace Nechiporuk

open Finset MvPolynomial

variable {K A V α β : Type} [Field K] [CommRing A] [Algebra K A] [Fintype V] [DecidableEq V]

/-- The determinant, with the coefficients `ε σ` in place of the signs. For `ε = 1` it is the permanent. -/
def weightedDet (ε : Equiv.Perm V → K) (M : Matrix V V A) : A := ∑ σ, ε σ • ∏ i, M i (σ i)

open Classical in
/-- The rows outside `L` are replaced by those of the identity matrix. This selects the principal minor on `L`. -/
def selectRows (M : Matrix V V A) (L : Set V) : Matrix V V A :=
  .of fun i j => if i ∈ L then M i j else if i = j then 1 else 0

variable [Fintype α] [Fintype β]

variable (K α β) in
/-- The matrix (0 B; C 0), where the entries of `B` and `C` are distinct variables. -/
def bipartiteMatrix : Matrix (α ⊕ β) (α ⊕ β) (MvPolynomial ((α ⊕ β) × (α ⊕ β)) K) :=
  .of fun i j => if i.isLeft = j.isLeft then 0 else X (i, j)

/-- The entry (i, j) of that matrix is one of the entries `D` of `B`, or the mirror image of one. -/
@[simp] def Linked (D : Set (α × β)) : α ⊕ β → α ⊕ β → Prop
  | .inl a, .inr b | .inr b, .inl a => (a, b) ∈ D
  | .inl _, .inl _ | .inr _, .inr _ => False

/-- The rows and columns that `D` touches. -/
def touched (D : Set (α × β)) : Set (α ⊕ β) := {i | ∃ j, Linked D i j}

open Classical in
/-- The exponents of the monomial ξ_D, the product of `B a b * C b a` over `(a, b) ∈ D`. -/
def mirrorMonomial (D : Set (α × β)) : (α ⊕ β) × (α ⊕ β) →₀ ℕ := setExponents {e | Linked D e.1 e.2}

open Classical in
theorem mirrorMonomial_apply (D : Set (α × β)) (e : (α ⊕ β) × (α ⊕ β)) :
    mirrorMonomial D e = if Linked D e.1 e.2 then 1 else 0 := by
  simp only [mirrorMonomial, setExponents_apply, mem_filter, mem_univ, true_and]

/-- The weight of an entry, for the positions `p` of the rows and `q` of the columns of `B`. -/
def entryWeight (p : α → ℤ) (q : β → ℤ) (c : ℤ) (e : (α ⊕ β) × (α ⊕ β)) : ℤ :=
  c - (Sum.elim p q e.1 - Sum.elim p q e.2) ^ 2

variable [DecidableEq α] [DecidableEq β]

/-- The permutations that contribute to the minor on `L`: they change sides on `L`, and fix everything else. -/
private def Contributes (L : Set (α ⊕ β)) (σ : Equiv.Perm (α ⊕ β)) : Prop :=
  ∀ i, (i ∈ L → i.isLeft ≠ (σ i).isLeft) ∧ (i ∉ L → i = σ i)

open Classical in
private def termExponents (L : Set (α ⊕ β)) (σ : Equiv.Perm (α ⊕ β)) : (α ⊕ β) × (α ⊕ β) →₀ ℕ :=
  ∑ i, if i ∈ L then Finsupp.single (i, σ i) 1 else 0

open Classical in
private theorem minor_eq_sum (ε : Equiv.Perm (α ⊕ β) → K) (L : Set (α ⊕ β)) :
    weightedDet ε (selectRows (bipartiteMatrix K α β) L) =
      ∑ σ, monomial (termExponents L σ) (if Contributes L σ then ε σ else 0) := by
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · rw [← mul_one (ε σ), ← C_mul_monomial, mul_one, smul_eq_C_mul, termExponents, monomial_sum_one]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ L
    · simp [selectRows, bipartiteMatrix, hi, (h i).1 hi, X]
    · simp [selectRows, hi, ← (h i).2 hi]
  · obtain ⟨i, bad⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ i), smul_zero, map_zero]
    by_cases hi : i ∈ L <;> simp_all [selectRows, bipartiteMatrix]

open Classical in
/-- Up to a constant, the weight of a term is minus the sum of the squared distances of its entries from the diagonal `δ`. -/
private theorem weight_term (p : α → ℤ) (q : β → ℤ) (c δ : ℤ) (L : Set (α ⊕ β)) :
    ∃ constant : ℤ, ∀ σ, Contributes L σ → Finsupp.weight (entryWeight p q c) (termExponents L σ) =
      constant - ∑ i, (Sum.elim (p · + δ) q i - Sum.elim (p · + δ) q (σ i)) ^ 2 := by
  let g : α ⊕ β → ℤ := Sum.elim (fun a => δ ^ 2 + 2 * δ * p a) fun b => -2 * δ * q b
  refine ⟨∑ i, (if i ∈ L then c + g i else -g i) + ∑ i, g i, fun σ h => ?_⟩
  rw [← Equiv.sum_comp σ g, ← sum_add_distrib, ← sum_sub_distrib, termExponents, map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ L
  · have sides := (h i).1 hi
    simp only [hi, ite_true, Finsupp.weight_single, one_smul, entryWeight]
    generalize σ i = j at sides ⊢
    rcases i with a | b <;> rcases j with a' | b' <;> simp [g] at sides ⊢ <;> ring
  · simp [hi, ← (h i).2 hi]

/-- **The leading monomial of a minor lies on its diagonal.** -/
theorem isLeadingMonomial_minor {ε : Equiv.Perm (α ⊕ β) → K} (hε : ∀ σ, ε σ ≠ 0) {p : α → ℤ} {q : β → ℤ}
    (hp : Function.Injective p) (hq : Function.Injective q) (c : ℤ) {D : Set (α × β)} {δ : ℤ}
    (diagonal : ∀ a b, (a, b) ∈ D → q b = p a + δ) :
    IsLeadingMonomial (entryWeight p q c) (weightedDet ε (selectRows (bipartiteMatrix K α β) (touched D)))
      (mirrorMonomial D) := by
  classical
  let place : α ⊕ β → ℤ := Sum.elim (p · + δ) q
  -- A touched index is linked to exactly the index on the other side that has the same place.
  have linked {i j} (h : Linked D i j) : i.isLeft ≠ j.isLeft ∧ place i = place j ∧ Linked D j i := by
    rcases i with a | b <;> rcases j with a' | b' <;> simp only [Linked] at h <;> simp [place, h, diagonal _ _ h]
  have unique {i j j'} (h : Linked D i j) (side : i.isLeft ≠ j'.isLeft) (same : place i = place j') : j' = j := by
    have sides : j'.isLeft = j.isLeft := by have := (linked h).1; grind
    have places := same.symm.trans (linked h).2.1
    rcases j with a | b <;> rcases j' with a' | b' <;> simp [place, hp.eq_iff, hq.eq_iff] at sides places ⊢ <;> exact places
  -- So the links form a permutation.
  obtain ⟨π, on, off⟩ : ∃ π : Equiv.Perm (α ⊕ β), (∀ i ∈ touched D, Linked D i (π i)) ∧ ∀ i ∉ touched D, i = π i := by
    have partner (i) : ∃ j, (i ∈ touched D → Linked D i j) ∧ (i ∉ touched D → i = j) := by
      by_cases hi : i ∈ touched D
      exacts [hi.imp fun j h => ⟨fun _ => h, fun no => (no hi).elim⟩, ⟨i, fun h => (hi h).elim, fun _ => rfl⟩]
    choose π on off using partner
    refine ⟨Function.Involutive.toPerm π fun i => ?_, on, off⟩
    by_cases hi : i ∈ touched D
    · have back := (linked (on i hi)).2.2
      exact unique back (linked (on _ ⟨i, back⟩)).1 (linked (on _ ⟨i, back⟩)).2.1
    · rw [← off i hi, ← off i hi]
  have contributes : Contributes (touched D) π := fun i => ⟨fun hi => (linked (on i hi)).1, off i⟩
  have places (i) : place i = place (π i) := by
    by_cases hi : i ∈ touched D
    exacts [(linked (on i hi)).2.1, congrArg place (off i hi)]
  have exponents : mirrorMonomial D = termExponents (touched D) π := by
    ext ⟨i, j⟩
    have iff : Linked D i j ↔ i ∈ touched D ∧ π i = j :=
      ⟨fun h => ⟨⟨j, h⟩, unique h ((contributes i).1 ⟨j, h⟩) (places i)⟩, fun h => h.2 ▸ on i h.1⟩
    rw [mirrorMonomial_apply, termExponents, Finsupp.finsetSum_apply, Fintype.sum_eq_single i fun i' ne => by
      split_ifs <;> simp [ne]]
    by_cases hi : i ∈ touched D <;> simp [-Linked, iff, hi, Finsupp.single_apply]
  -- Any other permutation has an entry off the diagonal, and is lighter.
  obtain ⟨constant, weight⟩ := weight_term p q c δ (touched D)
  rw [minor_eq_sum, exponents]
  refine isLeadingMonomial_sum_monomial (mem_univ π) (by simpa [contributes] using hε π) fun σ _ ne nonzero => ?_
  have hσ : Contributes (touched D) σ := by_contra fun h => nonzero (ite_eq_right h)
  obtain ⟨i, differs⟩ := not_forall.1 fun h => ne (Equiv.ext h)
  have hi : i ∈ touched D := by_contra fun hi => differs (((hσ i).2 hi).symm.trans (off i hi))
  have away : place i - place (σ i) ≠ 0 := sub_ne_zero.2 fun h => differs (unique (on i hi) ((hσ i).1 hi) h)
  rw [weight σ hσ, weight π contributes, sub_lt_sub_iff_left]
  calc ∑ i, (place i - place (π i)) ^ 2 = 0 := by simp [← places]
    _ < ∑ i, (place i - place (σ i)) ^ 2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero away⟩

end Nechiporuk
