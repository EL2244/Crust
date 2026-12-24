import Mathlib

/-!
# Filtrations

Several arguments of the paper bound the degree of a long product of matrices, each with its own notion of degree. A
filtration is what these notions have in common: `𝓕 c` is the space of elements of degree at most `c`, and degrees add
under multiplication. Degrees may be negative.
-/

noncomputable section
namespace DualDistance

/-- An increasing sequence of subspaces of an algebra that respects products. This bundles Mathlib's `IsRingFiltration`,
so that one filtration can be built from another. -/
structure Filtration (F R : Type) [Field F] [Ring R] [Algebra F R] where
  level : ℤ → Submodule F R
  monotone : Monotone level
  one_mem' : 1 ∈ level 0
  mul_mem : ∀ {i j a b}, a ∈ level i → b ∈ level j → a * b ∈ level (i + j)

namespace Filtration
variable {F R ι : Type} [Field F] {i j k : ℤ}

section Ring
variable [Ring R] [Algebra F R] (𝓕 : Filtration F R) {a b : R}

instance : CoeFun (Filtration F R) fun _ => ℤ → Submodule F R := ⟨level⟩

instance : IsRingFiltration 𝓕.level fun i => 𝓕 (i - 1) where
  __ := IsFiltration.mk_int 𝓕.level 𝓕.monotone
  one_mem := 𝓕.one_mem'
  mul_mem _ _ _ _ := 𝓕.mul_mem

theorem mono (ha : a ∈ 𝓕 i) (h : i ≤ j) : a ∈ 𝓕 j := 𝓕.monotone h ha

theorem one_mem (h : 0 ≤ i) : 1 ∈ 𝓕 i := 𝓕.mono 𝓕.one_mem' h

theorem algebraMap_mem (c : F) (h : 0 ≤ i) : algebraMap F R c ∈ 𝓕 i :=
  𝓕.mono (SetLike.algebraMap_mem_graded 𝓕.level c) h

theorem mul_mem_of_le (ha : a ∈ 𝓕 i) (hb : b ∈ 𝓕 j) (h : i + j ≤ k) : a * b ∈ 𝓕 k := 𝓕.mono (𝓕.mul_mem ha hb) h

theorem pow_mem (ha : a ∈ 𝓕 i) (n : ℕ) : a ^ n ∈ 𝓕 (n * i) := nsmul_eq_mul n i ▸ SetLike.pow_mem_graded n ha

end Ring

variable [CommRing R] [Algebra F R] (𝓕 : Filtration F R)

/-- A polynomial of degree `D` multiplies degrees by at most `D`. -/
theorem aeval_mem (p : MvPolynomial ι F) {a : ι → R} (ha : ∀ x, a x ∈ 𝓕 i) (hi : 0 ≤ i) :
    MvPolynomial.aeval a p ∈ 𝓕 (p.totalDegree * i) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun s hs => ?_
  refine 𝓕.mul_mem_of_le (𝓕.algebraMap_mem _ le_rfl)
    (SetLike.prod_mem_graded 𝓕.level _ _ fun x _ => 𝓕.pow_mem (ha x) (s x)) ?_
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast MvPolynomial.le_totalDegree hs) hi

/-! ## Matrices -/

section Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
/-- The degree of a matrix is the largest degree of an entry. -/
def matrix : Filtration F (Matrix n n R) where
  level c := (𝓕 c).matrix
  monotone _ _ h _ hA x y := 𝓕.mono (hA x y) h
  one_mem' x y := by
    rw [Matrix.one_apply]
    split_ifs
    exacts [𝓕.one_mem', Submodule.zero_mem _]
  mul_mem hA hB x y := Submodule.sum_mem _ fun z _ => 𝓕.mul_mem (hA x z) (hB z y)

theorem map_mem_matrix (A : Matrix n n F) : A.map (algebraMap F R) ∈ 𝓕.matrix n 0 :=
  fun _ _ => 𝓕.algebraMap_mem _ le_rfl

theorem smul_mem_matrix {a : R} {A : Matrix n n R} (ha : a ∈ 𝓕 i) (hA : A ∈ 𝓕.matrix n 0) : a • A ∈ 𝓕.matrix n i :=
  fun x y => 𝓕.mul_mem_of_le ha (hA x y) (add_zero i).le

end Matrix

/-! ## Weighted monomials -/

section Monomials
variable {M : Type} [AddMonoid M] {monomial : M → R} {weight : M → ℤ}

variable (F monomial weight) in
/-- The filtration in which `𝓕 c` is spanned by the monomials of weight at most `c`. -/
def ofMonomials (zero : monomial 0 = 1 ∧ weight 0 = 0)
    (add : ∀ s s', monomial (s + s') = monomial s * monomial s' ∧ weight (s + s') = weight s + weight s') :
    Filtration F R where
  level c := Submodule.span F (monomial '' {s | weight s ≤ c})
  monotone _ _ h := Submodule.span_mono (Set.image_mono fun _ hs => le_trans hs h)
  one_mem' := Submodule.subset_span ⟨0, zero.2.le, zero.1⟩
  mul_mem {i j a b} ha hb := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span F _ _).le (Submodule.mul_mem_mul ha hb))
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨s', hs', rfl⟩, rfl⟩
    exact ⟨s + s', (add s s').2.trans_le (add_le_add hs hs'), (add s s').1⟩

variable {zero : monomial 0 = 1 ∧ weight 0 = 0}
  {add : ∀ s s', monomial (s + s') = monomial s * monomial s' ∧ weight (s + s') = weight s + weight s'} {a : R}

theorem mem_ofMonomials (s : M) (hs : weight s ≤ i) (ha : monomial s = a) :
    a ∈ ofMonomials F monomial weight zero add i :=
  Submodule.subset_span ⟨s, hs, ha⟩

/-- To see where a linear map sends the elements of degree at most `i`, it is enough to look at monomials. -/
theorem map_mem_of_monomials {V : Type} [AddCommGroup V] [Module F V]
    (ha : a ∈ ofMonomials F monomial weight zero add i) (f : R →ₗ[F] V) {U : Submodule F V}
    (h : ∀ s, weight s ≤ i → f (monomial s) ∈ U) : f a ∈ U :=
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) ha

end Monomials

variable (F) in
/-- Polynomials in `x` and `y`, where `x` has the weight `i` and `y` has the weight `j`. -/
def ofPair (x y : R) (i j : ℤ) : Filtration F R :=
  ofMonomials F (fun s : ℕ × ℕ => x ^ s.1 * y ^ s.2) (fun s => i * s.1 + j * s.2) (by simp) fun s s' =>
    ⟨by simp only [Prod.fst_add, Prod.snd_add]; ring, by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring⟩

variable {x y a : R}

theorem monomial_mem_ofPair {m n : ℕ} (h : i * m + j * n ≤ k) : x ^ m * y ^ n ∈ ofPair F x y i j k :=
  mem_ofMonomials (m, n) h rfl

theorem left_mem_ofPair : x ∈ ofPair F x y i j i := mem_ofMonomials (1, 0) (by simp) (by simp)

theorem right_mem_ofPair : y ∈ ofPair F x y i j j := mem_ofMonomials (0, 1) (by simp) (by simp)

theorem ofPair_le {U : Submodule F R} (h : ∀ m n : ℕ, i * m + j * n ≤ k → x ^ m * y ^ n ∈ U) : ofPair F x y i j k ≤ U :=
  fun _ ha => map_mem_of_monomials ha LinearMap.id fun s => h s.1 s.2

end Filtration
end DualDistance
