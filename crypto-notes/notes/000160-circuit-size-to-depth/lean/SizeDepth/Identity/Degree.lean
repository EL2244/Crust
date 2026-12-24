import Shared.Algebra.MvPolynomial.Basic
import Shared.Complexity.Definitions.Bits

/-! Weighted degrees of polynomials, and the projection of their coefficients to `F2`. -/

noncomputable section

namespace SizeDepth

open Complexity MvPolynomial

variable {σ τ ι R B : Type} [CommRing R] [CommRing B]

/-- The polynomial involves only the variables in `S`, and its degree is at most `d` when the variable `i` has the weight
`w i`. -/
structure DegreeLE (S : Set σ) (w : σ → ℕ) (d : ℕ) (p : MvPolynomial σ R) : Prop where
  supported : p ∈ supported R S
  degree_le : p.weightedTotalDegree w ≤ d

namespace DegreeLE

variable {S : Set σ} {w : σ → ℕ} {d d' : ℕ} {p q : MvPolynomial σ R} {s : σ →₀ ℕ}

theorem var_mem (h : DegreeLE S w d p) (hs : s ∈ p.support) {i : σ} (hi : i ∈ s.support) : i ∈ S :=
  mem_supported.1 h.supported (support_subset_vars_of_mem_support hs hi)

theorem weight_le (h : DegreeLE S w d p) (hs : s ∈ p.support) : s.weight w ≤ d :=
  (le_weightedTotalDegree w hs).trans h.degree_le

theorem totalDegree_le (h : DegreeLE S w d p) (pos : ∀ i, 0 < w i) : p.totalDegree ≤ d :=
  Finset.sup_le fun _ hs => le_trans (Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (pos i)) (h.weight_le hs)

theorem mono (h : DegreeLE S w d p) (le : d ≤ d') : DegreeLE S w d' p := ⟨h.supported, h.degree_le.trans le⟩

theorem of_support_subset (h : DegreeLE S w d p) {q : MvPolynomial σ B} (sub : q.support ⊆ p.support) : DegreeLE S w d q where
  supported := mem_supported.2 fun i hi => let ⟨_, hs, hi⟩ := (mem_vars_iff_mem_support i).1 hi; h.var_mem (sub hs) hi
  degree_le := (Finset.sup_mono sub).trans h.degree_le

theorem const (c : R) : DegreeLE S w d (C c) where
  supported := Subalgebra.algebraMap_mem _ c
  degree_le := Finset.sup_le fun _ hs => (isWeightedHomogeneous_C w c (mem_support_iff.1 hs)).trans_le d.zero_le

theorem zero : DegreeLE S w d (0 : MvPolynomial σ R) := C_0 (σ := σ) (R := R) ▸ const 0
theorem one : DegreeLE S w d (1 : MvPolynomial σ R) := const 1

theorem var {i : σ} (mem : i ∈ S) (le : w i ≤ d) : DegreeLE S w d (X i : MvPolynomial σ R) where
  supported := Algebra.subset_adjoin ⟨i, mem, rfl⟩
  degree_le := Finset.sup_le fun _ hs => (isWeightedHomogeneous_X R w i (mem_support_iff.1 hs)).trans_le le

theorem add (hp : DegreeLE S w d p) (hq : DegreeLE S w d q) : DegreeLE S w d (p + q) where
  supported := add_mem hp.supported hq.supported
  degree_le := Finset.sup_le fun _ hs => by classical exact (Finset.mem_union.1 (support_add hs)).elim hp.weight_le hq.weight_le

theorem mul (hp : DegreeLE S w d p) (hq : DegreeLE S w d' q) : DegreeLE S w (d + d') (p * q) where
  supported := mul_mem hp.supported hq.supported
  degree_le := Finset.sup_le fun _ mem => by
    obtain ⟨s, hs, t, ht, rfl⟩ := exists_add_of_mem_support_mul mem
    exact (map_add ..).trans_le (add_le_add (hp.weight_le hs) (hq.weight_le ht))

theorem const_mul (c : R) (h : DegreeLE S w d p) : DegreeLE S w d (C c * p) := by simpa using (const (d := 0) c).mul h

theorem sum {s : Finset ι} {f : ι → MvPolynomial σ R} (h : ∀ i, DegreeLE S w d (f i)) : DegreeLE S w d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

theorem finsetProd {s : Finset ι} {d : ι → ℕ} {f : ι → MvPolynomial σ R} (h : ∀ i ∈ s, DegreeLE S w (d i) (f i)) :
    DegreeLE S w (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.sum_cons]
    exact h.1.mul (ih h.2)

theorem prod [Fintype ι] {f : ι → MvPolynomial σ R} (h : ∀ i, DegreeLE S w d (f i)) :
    DegreeLE S w (Fintype.card ι * d) (∏ i, f i) := by
  simpa using finsetProd (s := .univ) fun i _ => h i

theorem pow (h : DegreeLE S w d p) (n : ℕ) : DegreeLE S w (n * d) (p ^ n) := by simpa using prod fun _ : Fin n => h

/-- A substitution that multiplies weights by at most `k` multiplies degrees by at most `k`. -/
theorem subst [Algebra R B] {S' : Set τ} {w' : τ → ℕ} {g : σ → MvPolynomial τ B} (h : DegreeLE S w d p) (k : ℕ)
    (hg : ∀ i ∈ S, DegreeLE S' w' (k * w i) (g i)) : DegreeLE S' w' (k * d) (aeval g p) := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_induction _ _ (fun _ _ => add) zero fun s hs => const_mul _ ?_
  refine (finsetProd fun i hi => (hg i (h.var_mem hs hi)).pow (s i)).mono (le_trans ?_ (Nat.mul_le_mul_left k (h.weight_le hs)))
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

/-- The value depends only on the variables in `S`. -/
theorem aeval_congr [Algebra R B] {a a' : σ → B} (h : DegreeLE S w d p) (eq : ∀ i ∈ S, a i = a' i) : aeval a p = aeval a' p :=
  eval₂_congr_vars _ fun i hi => eq i (mem_supported.1 h.supported hi)

theorem aeval_mem [Algebra R B] {M : Subalgebra R B} {a : σ → B} (h : DegreeLE S w d p) (ha : ∀ i ∈ S, a i ∈ M) :
    aeval a p ∈ M := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun s hs => mul_mem (M.algebraMap_mem _) (prod_mem fun i hi => pow_mem (ha i (h.var_mem hs hi)) _)

end DegreeLE

/-! ## Projecting the coefficients -/

variable [Algebra F2 R] (π : R →ₗ[F2] F2) {S : Set σ} {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}

/-- The polynomial obtained by applying the linear map `π` to each coefficient. -/
def project (p : MvPolynomial σ R) : MvPolynomial σ F2 := AddMonoidAlgebra.map π.toAddMonoidHom p

theorem coeff_project (s : σ →₀ ℕ) : (project π p).coeff s = π (p.coeff s) := rfl

/-- Projecting creates no new monomials. -/
theorem support_project : (project π p).support ⊆ p.support := Finsupp.support_mapRange (hf := π.map_zero)

theorem DegreeLE.project (h : DegreeLE S w d p) : DegreeLE S w d (project π p) := h.of_support_subset (support_project π)

/-- **The projection moves from the coefficients to the value** (Lemma 7.1), if the variables take their values in a set
`M`, closed under products, on which the coefficients act independently. -/
theorem DegreeLE.apply_aeval_project [Algebra F2 B] (h : DegreeLE S w d p) (φ : R →ₐ[F2] B) (ℓ : B →ₗ[F2] F2) (M : Submonoid B)
    (indep : ∀ c, ∀ ρ ∈ M, ℓ (φ c * ρ) = π c * ℓ ρ) {a : σ → B} (ha : ∀ i ∈ S, a i ∈ M) :
    ℓ (aeval a (SizeDepth.project π p)) = ℓ (aevalTower φ a p) := by
  show _ = ℓ (eval₂ φ a p)
  rw [eq_sum_of_support_subset (support_project π), eval₂_eq, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [RingHom.coe_coe, indep _ _ (prod_mem fun i hi => pow_mem (ha i (h.var_mem hs hi)) _), aeval_monomial,
    ← Algebra.smul_def, map_smul, coeff_project, smul_eq_mul, Finsupp.prod]

end SizeDepth
