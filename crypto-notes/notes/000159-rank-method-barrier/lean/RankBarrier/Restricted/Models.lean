import RankBarrier.Restricted.Size
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# Words in the three models

A word placed on the variables themselves is that word. Placed on one set of commuting variables for each position, the
words of length `d` become the set-multilinear monomials. Placed on the pair `1, x_p` at the position `p`, the words in two
letters become the multilinear monomials. In each model, the grades of a derivation give the required kind of circuit.
-/

noncomputable section

namespace RankBarrier

open Finset MvPolynomial

variable {F : Type} [Field F] {n d s : ℕ} {size : ℝ}

/-! ## Non-commutative circuits -/

/-- The inputs of a non-commutative circuit, graded by degree. -/
def ncInputs (F : Type) [Field F] (n : ℕ) : Set (ℕ × NCPolynomial (Fin n) F) := .range fun i => (1, ncX i)

theorem isPlacement_ncX : IsPlacement (fun _ => ncX) d (fun _ e => e) (ncInputs F n) :=
  ⟨fun _ _ i => ⟨i, rfl⟩, fun _ _ _ => rfl⟩

theorem place_ncX (p : ℕ) (f : NCPolynomial (Fin n) F) : place (fun _ => ncX) p f = f := by
  have words (u : List (Fin n)) : placeWord (fun _ => ncX) p u = word (F := F) u := by
    induction u generalizing p with
    | nil => rfl
    | cons i u ih => rw [placeWord, ih]; exact (word_append [i] u).symm
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg]
  | single u c => simp [place_single, words, word]

theorem ncForms_eq_map : ncForms n d F = (wordSpace F n d).map (place (fun _ => ncX (F := F)) 0) := by
  ext
  simp [ncForms_eq_wordSpace, place_ncX]

theorem Derives.hasNCCircuit {f : NCPolynomial (Fin n) F} (h : Derives F s (ncInputs F n) {(d, f)}) (le : s ≤ size) :
    HasNCCircuit size f := by
  obtain ⟨C, degree, small, output, gates, -⟩ := h.exists_circuit ncX (fun _ => 1) fun _ ⟨i, e⟩ => .inl ⟨i, e.symm⟩
  refine ⟨C, (Nat.cast_le.2 small).trans le, output, fun j => ⟨degree j, ?_⟩⟩
  rw [ncForms_eq_wordSpace, SetLike.mem_coe]
  refine (gates j).mem_grade (wordSpace F n) ?_ ?_ (degree j, C.value ncX j) (Set.mem_singleton _)
  · rintro _ ⟨i, rfl⟩
    exact ncX_mem_wordSpace i
  · rintro _ _ _ rfl _ hf _ hg
    exact mul_mem_wordSpace hf hg

/-! ## One set of commuting values for each position -/

section

variable {B : Type} [CommRing B] [Algebra F B] (y : Fin d → Fin n → B)

/-- The values `y p i`, graded by their positions. -/
def positionInputs : Set (Finset (Fin d) × B) := .range fun i : Fin d × Fin n => ({i.1}, y i.1 i.2)

/-- The values `y p i`, and zero beyond the last position. -/
def byPosition (p : ℕ) (i : Fin n) : B := if h : p < d then y ⟨p, h⟩ i else 0

/-- The `e` consecutive positions that start at `p`. -/
def interval (d p e : ℕ) : Finset (Fin d) := {q | p ≤ q.val ∧ q.val < p + e}

theorem isPlacement_byPosition : IsPlacement (byPosition y) d (interval d) (positionInputs y) where
  input p hp i := ⟨(⟨p, hp⟩, i), Prod.ext (by ext q; simp [interval, Fin.ext_iff]; omega) (by simp [byPosition, hp])⟩
  joins p e e' := ⟨disjoint_left.2 fun q => by simp [interval]; omega, by ext q; simp [interval]; omega⟩

/-- The words of length `d` become the products with one value from each position. -/
theorem map_place_wordSpace :
    (wordSpace F n d).map (place (byPosition y) 0) = .span F (.range fun u : Fin d → Fin n => ∏ p, y p (u p)) := by
  have words {k : ℕ} (p : ℕ) (u : Fin k → Fin n) :
      placeWord (byPosition y) p (.ofFn u) = ∏ q : Fin k, byPosition y (p + q) (u q) := by
    induction k generalizing p with
    | zero => simp [placeWord]
    | succ k ih => simp [placeWord, ih, Fin.prod_univ_succ, add_assoc, add_comm 1]
  rw [wordSpace_eq_span_range, Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def, place_word, words, byPosition]

end

/-- A span of monomials is described by the support. -/
private theorem mem_span_monomials {σ ι : Type} (s : ι → σ →₀ ℕ) (f : MvPolynomial σ F) :
    f ∈ Submodule.span F (.range fun u => monomial (s u) (1 : F)) ↔ ∀ t ∈ support f, ∃ u, s u = t := by
  rw [Set.range_comp' (monomial · (1 : F)) s, ← restrictSupport_eq_span, mem_restrictSupport]
  rfl

/-! ## Set-multilinear circuits -/

variable (F) in
/-- The variable `x_(p,i)`. -/
def setVariable (p : Fin d) (i : Fin n) : MvPolynomial (Fin d × Fin n) F := X (p, i)

/-- Natural numbers that add up to one. -/
private theorem sum_eq_one_iff_exists (c : Fin n → ℕ) : ∑ i, c i = 1 ↔ ∃ j, ∀ i, c i = if j = i then 1 else 0 := by
  simpa [Finsupp.sum_fintype, Finsupp.ext_iff, Finsupp.single_apply] using
    (Finsupp.equivFunOnFinite.symm c).sum_eq_one_iff

theorem setMultilinearForms_eq_map :
    setMultilinearForms n d F = (wordSpace F n d).map (place (byPosition (setVariable (n := n) (d := d) F)) 0) := by
  have exponent (u : Fin d → Fin n) (p i) : (∑ q, Finsupp.single (q, u q) 1 : _ →₀ ℕ) (p, i) = if u p = i then 1 else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, ite_and]
  ext f
  simp only [map_place_wordSpace, setVariable, X, ← monomial_sum_one, SetLike.mem_coe, mem_span_monomials]
  refine forall₂_congr fun t _ => ?_
  simp only [mem_univ, ite_true, sum_eq_one_iff_exists, Classical.skolem, Finsupp.ext_iff, Prod.forall, exponent,
    eq_comm (a := t _)]

/-- The polynomials that are set-multilinear in the sets `S`. -/
private def setMultilinearSpace (S : Finset (Fin d)) : Submodule F (MvPolynomial (Fin d × Fin n) F) :=
  restrictSupport F {t | ∀ p, ∑ i, t (p, i) = if p ∈ S then 1 else 0}

private theorem mem_setMultilinearSpace {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin n) F} :
    f ∈ setMultilinearSpace S ↔ IsSetMultilinear S f := mem_restrictSupport

theorem isSetMultilinear_setVariable (p : Fin d) (i : Fin n) : IsSetMultilinear {p} (setVariable F p i) := by
  intro t ht q
  obtain rfl : t = .single (p, i) 1 := by simpa [setVariable, support_X] using ht
  obtain rfl | other := eq_or_ne p q
  · simp [Finsupp.single_apply]
  · simp [other, other.symm]

theorem IsSetMultilinear.mul {S S' : Finset (Fin d)} {f g : MvPolynomial (Fin d × Fin n) F} (hf : IsSetMultilinear S f)
    (hg : IsSetMultilinear S' g) (disjoint : Disjoint S S') : IsSetMultilinear (S ∪ S') (f * g) := by
  intro _ h p
  obtain ⟨t, ht, t', ht', rfl⟩ := exists_add_of_mem_support_mul h
  simp only [Finsupp.add_apply, sum_add_distrib, hf t ht p, hg t' ht' p, mem_union]
  have := @disjoint_left.1 disjoint p
  grind

theorem Derives.hasSetMultilinearCircuit {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin n) F}
    (h : Derives F s (positionInputs (setVariable F)) {(S, f)}) (le : s ≤ size) : HasSetMultilinearCircuit size f := by
  obtain ⟨C, sets, small, output, gates, -⟩ := h.exists_circuit X (fun i => {i.1}) fun _ ⟨i, e⟩ => .inl ⟨i, e.symm⟩
  refine ⟨C, (Nat.cast_le.2 small).trans le, output, fun j => ⟨sets j, ?_⟩⟩
  have graded := (gates j).mem_grade setMultilinearSpace
  simp only [mem_setMultilinearSpace, positionInputs, Set.forall_mem_range, Set.mem_singleton_iff, forall_eq] at graded
  refine graded (fun i => isSetMultilinear_setVariable i.1 i.2) ?_
  rintro _ _ _ ⟨disjoint, rfl⟩ _ hf _ hg
  exact hf.mul hg disjoint

/-! ## Syntactically multilinear circuits -/

variable (F) in
/-- The two letters stand for `1` and `x_p`. -/
def oneOrVariable (p : Fin d) (i : Fin 2) : MvPolynomial (Fin d) F := X p ^ i.val

theorem multilinearPolynomials_eq_map :
    multilinearPolynomials d F = (wordSpace F 2 d).map (place (byPosition (oneOrVariable (d := d) F)) 0) := by
  have exponent (u : Fin d → Fin 2) (p) : (∑ q, Finsupp.single q (u q).val) p = (u p).val := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  ext f
  simp only [map_place_wordSpace, oneOrVariable, X_pow_eq_monomial, ← monomial_sum_one, SetLike.mem_coe, mem_span_monomials]
  refine isMultilinear_iff.trans (forall₂_congr fun t _ => ⟨fun h => ?_, ?_⟩)
  · exact ⟨fun p => ⟨t p, Nat.lt_succ_of_le (h p)⟩, Finsupp.ext (exponent _)⟩
  · rintro ⟨u, rfl⟩ p
    rw [exponent]
    exact Nat.le_of_lt_succ (u p).2

theorem Derives.hasMultilinearCircuit {S : Finset (Fin d)} {f : MvPolynomial (Fin d) F}
    (h : Derives F s (positionInputs (oneOrVariable F)) {(S, f)}) (le : s ≤ size) : HasMultilinearCircuit size f := by
  obtain ⟨C, sets, small, output, -, respects⟩ := h.exists_circuit X (fun p => {p}) <| by
    rintro _ ⟨⟨p, i⟩, rfl⟩
    match i with
    | 0 => exact .inr ⟨1, by simp [oneOrVariable]⟩
    | 1 => exact .inl ⟨p, by simp [oneOrVariable]⟩
  -- The grade of an operand contains all the variables below it.
  have below (j : Fin C.size) (o) : ∀ S, OperandHasGrade (fun p => {p}) sets j S o → variablesBelow C j o ⊆ S := by
    fun_induction variablesBelow C j o with
    | case1 j p => rintro _ rfl; simp
    | case2 => simp
    | case3 j k gate left right =>
      rintro _ rfl
      obtain ⟨-, hl, hr⟩ | ⟨S₁, S₂, ⟨-, union⟩, hl, hr⟩ := respects gate
      · exact Set.union_subset (left _ hl) (right _ hr)
      · exact (Set.union_subset_union (left _ hl) (right _ hr)).trans (by rw [← coe_union, union])
  refine ⟨C, (Nat.cast_le.2 small).trans le, output, fun j mul => ?_⟩
  obtain ⟨add | ⟨c, constant⟩, -⟩ | ⟨S₁, S₂, ⟨disjoint, -⟩, hl, hr⟩ := respects j
  · cases mul.symm.trans add
  · simp [constant, variablesBelow]
  · exact (disjoint_coe.2 disjoint).mono (below j _ _ hl) (below j _ _ hr)

end RankBarrier
