import PermutedCodes.Interpolation.Hasse
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# Common zeros are found by Gaussian elimination

A condition `Ψ⁽ᵝ⁾(a) = 0` is a linear equation in the coefficients of `Ψ`. A point is a common zero of the solutions of some
equations if and only if its own equations are linear combinations of those. So that can be decided in time polynomial in
the numbers of equations and of monomials.

Here `PTime e f` says that `f x` is computed in polynomial time from the code `e x`, `PDec` is the same for a predicate, and
`PBound e n` says that `n x` is polynomial in the length of `e x`.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset MvPolynomial

section LinearSystem

variable {K : Type} [Field K] {T τ j : ℕ}

/-- The coefficients of the equation `Ψ⁽ᵝ⁾(a) = 0`. -/
def equation (τ : ℕ) (β : Fin T → ℕ) (a : Fin T → K) (s : {s // s ∈ exponents T τ}) : K :=
  ∏ t, a t ^ (s.1 t - β t) * ((s.1 t).choose (β t) : K)

/-- The polynomial with the coefficients `v`. -/
def ofCoefficients (v : {s // s ∈ exponents T τ} → K) : MvPolynomial (Fin T) K :=
  ∑ s, monomial (Finsupp.equivFunOnFinite.symm s.1) (v s)

theorem hasse_ofCoefficients (β : Fin T → ℕ) (a : Fin T → K) (v : {s // s ∈ exponents T τ} → K) :
    hasse β a (ofCoefficients v) = v ⬝ᵥ equation τ β a := by
  classical
  refine (map_sum ..).trans (sum_congr rfl fun s _ => ?_)
  by_cases h : v s = 0 <;> simp [hasse_eq_sum, support_monomial, h, equation]

theorem mem_polys_iff {Ψ : MvPolynomial (Fin T) K} : Ψ ∈ polys K T τ ↔ ∃ v, ofCoefficients (τ := τ) v = Ψ := by
  constructor
  · refine fun h => ⟨fun s => Ψ.coeff (Finsupp.equivFunOnFinite.symm s.1), ?_⟩
    rw [polys, restrictTotalDegree_eq, mem_restrictSupport] at h
    rw [ofCoefficients, sum_coe_sort (exponents T τ) fun s =>
      monomial (Finsupp.equivFunOnFinite.symm s) (Ψ.coeff (Finsupp.equivFunOnFinite.symm s)), exponents, sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact (Ψ.as_sum.trans (sum_subset h fun s _ hs => by simp [notMem_support_iff.1 hs])).symm
  · rintro ⟨v, rfl⟩
    exact Submodule.sum_mem _ fun s _ => (mem_restrictTotalDegree ..).2 <|
      (totalDegree_monomial_le _ _).trans ((Finsupp.sum_id_eq_sum _).trans_le (mem_exponents.1 s.2))

theorem mem_commonZeros_iff_solvable {E : Finset ((Fin T → ℕ) × (Fin T → K))} {a : Fin T → K} :
    a ∈ commonZeros j (polys K T τ ⊓ solutions E) ↔ ∀ β ∈ exponents T τ, ∑ t, β t < j →
      ∃ x, (Matrix.of fun s (c : {c // c ∈ E}) => equation τ c.1.1 c.1.2 s).mulVec x = equation τ β a := by
  have solves (v) : Matrix.vecMul v (Matrix.of fun s (c : {c // c ∈ E}) => equation τ c.1.1 c.1.2 s) = 0 ↔
      ofCoefficients v ∈ solutions E := by
    simp only [mem_solutions, hasse_ofCoefficients, _root_.funext_iff, Subtype.forall]
    rfl
  simp only [Matrix.exists_mulVec_eq_iff, solves, ← hasse_ofCoefficients]
  refine ⟨fun h β _ hβ v hv => vanishesToOrder_iff.1 (h _ ⟨mem_polys_iff.2 ⟨v, rfl⟩, hv⟩) β hβ,
    fun h Ψ hΨ => vanishesToOrder_iff.2 fun β hβ => ?_⟩
  obtain ⟨v, rfl⟩ := mem_polys_iff.1 hΨ.1
  exact (lt_or_ge τ _).elim (hasse_eq_zero_of_lt hΨ.1) fun le => h β (mem_exponents.2 le) hβ v hΨ.2

theorem exponents_succ (T τ : ℕ) : exponents T (τ + 1) =
    exponents T τ ∪ (exponents T τ).biUnion fun β => univ.image fun t u => β u + if u = t then 1 else 0 := by
  ext β
  simp only [mem_union, mem_biUnion, mem_image, mem_exponents, mem_univ, true_and]
  constructor
  · refine fun h => (le_or_gt _ τ).imp_right fun lt => ?_
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_zero_of_lt lt)
    have eq : (fun u => β u - (if u = t then 1 else 0) + if u = t then 1 else 0) = β := _root_.funext fun u => by grind
    refine ⟨fun u => β u - if u = t then 1 else 0, ?_, t, eq⟩
    rw [← eq] at h
    simpa [sum_add_distrib] using h
  · rintro (h | ⟨β, h, t, rfl⟩)
    · omega
    · simpa [sum_add_distrib]

end LinearSystem

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ x, Field (K x)] [∀ x, Coded (K x)] {T τ m j : α → ℕ}
  {a : ∀ x, Fin (T x) → K x}

/-- The monomials are listed degree by degree. -/
theorem ptime_exponents (hT : PTime e T) (hτ : PTime e τ) (few : PBound e fun x => (T x + τ x).choose (T x)) :
    PTime e fun x => exponents (T x) (τ x) := by
  obtain ⟨b, hb, short⟩ : Bounded e fun x => {β // β ∈ exponents (T x) (τ x)} :=
    Bounded.of_codes (β := fun x => Fin (T x) → Fin (τ x + 1)) (by polytime)
      (fun x β t => ⟨β.1 t, Nat.lt_succ_of_le ((single_le_sum (by simp) (mem_univ t)).trans (mem_exponents.1 β.2))⟩)
      fun x β => congrArg Tree.ofList (by simp only [List.map_map]; rfl)
  obtain ⟨c, hc, small⟩ := SmallIf.list few (P := fun x β => β ∈ exponents (T x) (τ x)) ⟨b, hb, fun x β h => short x ⟨β, h⟩⟩
  refine PTime.recursion (σ := fun x k => exponents (T x) k) (P := fun x s => s ⊆ exponents (T x) (τ x))
    (fun x _ s => s ∪ s.biUnion fun β => univ.image fun t u => β u + if u = t then 1 else 0) (fun x k => exponents_succ _ k)
    ⟨c, hc, fun x s hs => small x (sorted s) ⟨?_, fun β hβ => hs (mem_sorted.1 hβ)⟩⟩
    (fun x k hk β hβ => mem_exponents.2 ((mem_exponents.1 hβ).trans hk)) hτ
    (PTime.congr (f := fun x => {fun _ => 0}) (by polytime) fun x => Finset.ext fun β => by simp [_root_.funext_iff])
    (by polytime)
  simpa [sorted, card_exponents] using card_le_card hs

/-- With logarithmically many variables and degree linear in their number, there are polynomially many monomials. -/
theorem pbound_monomials (hT : PBound e fun x => 2 ^ T x) (c : ℕ) (hτ : ∀ x, τ x ≤ c * T x) :
    PBound e fun x => (T x + τ x).choose (T x) :=
  (hT.two_pow_of_le_mul (m := fun x => T x + τ x) (c + 1) fun x => by linarith [hτ x]).of_le fun _ =>
    Nat.choose_le_two_pow _ _

/-- Binomial coefficients are computed in the field, by Pascal's triangle. -/
theorem ptime_cast_choose {n k : α → ℕ} (hK : PField e K) (hn : PTime e n) (hk : PTime e k) :
    PTime e fun x => ((n x).choose (k x) : K x) := by
  have ⟨_, _, _, _⟩ := hK
  have := hK.add.bounded
  let next (x) (row : Fin (k x + 1) → K x) (i : Fin (k x + 1)) : K x :=
    if i.1 = 0 then 1 else row ⟨i.1 - 1, by omega⟩ + row i
  have pascal (x n) : (next x)^[n] (fun i => if i.1 = 0 then 1 else 0) = fun i => (n.choose i.1 : K x) := by
    induction n with
    | zero => exact _root_.funext fun ⟨i, _⟩ => by cases i <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact _root_.funext fun ⟨i, _⟩ => by cases i <;> simp [next, Nat.choose_succ_succ]
  exact PTime.congr (f := fun x => (fun row => next x row)^[n x] (fun i => if i.1 = 0 then 1 else 0) ⟨k x, by omega⟩)
    (by polytime) fun x => by simp only [pascal]

/-- Deciding whether a point is a common zero of the solutions of the equations `E`. -/
theorem pdec_commonZeros_solutions {E : ∀ x, Finset ((Fin (T x) → ℕ) × (Fin (T x) → K x))} (hK : PField e K)
    (hT : PTime e T) (hτ : PTime e τ) (few : PBound e fun x => (T x + τ x).choose (T x)) (hj : PTime e j)
    (hE : PTime e E) (ha : PTime e a) :
    PDec e fun x => a x ∈ commonZeros (j x) (polys (K x) (T x) (τ x) ⊓ solutions (E x)) := by
  have := ptime_exponents hT hτ few
  simp only [mem_commonZeros_iff_solvable]
  have ⟨_, _, _, _⟩ := hK
  polytime [ptime_cast_choose]

/-- Derivatives of order above the degree need not be looked at. -/
theorem polys_inf_vanishing {K : Type} [Field K] {T : ℕ} (τ m : ℕ) (S : Finset (Fin T → K)) :
    polys K T τ ⊓ vanishing m S = polys K T τ ⊓ solutions ({β ∈ exponents T τ | ∑ t, β t < m} ×ˢ S) := by
  refine Submodule.ext fun Ψ => and_congr_right fun hΨ => mem_vanishing.trans (Iff.trans ?_ mem_solutions.symm)
  simp only [vanishesToOrder_iff, Prod.forall, mem_product, mem_filter, mem_exponents]
  exact ⟨fun h β a hc => h a hc.2 β hc.1.2,
    fun h a ha β hβ => (lt_or_ge τ _).elim (hasse_eq_zero_of_lt hΨ) fun le => h β a ⟨⟨le, hβ⟩, ha⟩⟩

variable {S : ∀ x, Finset (Fin (T x) → K x)}

/-- **Interpolating through `S` and testing `a` takes polynomial time,** if there are polynomially many monomials. -/
theorem pdec_commonZeros_polys (hK : PField e K) (hT : PTime e T) (hτ : PTime e τ)
    (few : PBound e fun x => (T x + τ x).choose (T x)) (hm : PTime e m) (hj : PTime e j) (hS : PTime e S) (ha : PTime e a) :
    PDec e fun x => a x ∈ commonZeros (j x) (polys (K x) (T x) (τ x) ⊓ vanishing (m x) (S x)) := by
  have := ptime_exponents hT hτ few
  simp only [polys_inf_vanishing]
  exact pdec_commonZeros_solutions hK hT hτ few hj (by polytime) ha

/-- The same for homogeneous polynomials. -/
theorem pdec_commonZeros_forms (hK : PField e K) (hT : PTime e T) (hτ : PTime e τ)
    (few : PBound e fun x => (T x + τ x).choose (T x)) (hm : PTime e m) (hj : PTime e j) (hS : PTime e S) (ha : PTime e a) :
    PDec e fun x => a x ∈ commonZeros (j x) (forms (K x) (T x) (τ x) ⊓ vanishing (m x) (S x)) := by
  classical
  have := ptime_exponents hT hτ few
  have split (x) := inf_inf_distrib_left (polys (K x) (T x) (τ x)) (vanishing (τ x) {0}) (vanishing (m x) (S x))
  simp only [polys_inf_vanishing, ← inf_inf_distrib_left, ← solutions_union] at split
  simp only [forms_eq, inf_assoc, split]
  have ⟨_, _, _, _⟩ := hK
  exact pdec_commonZeros_solutions hK hT hτ few hj (by polytime) ha

end PermutedCodes
