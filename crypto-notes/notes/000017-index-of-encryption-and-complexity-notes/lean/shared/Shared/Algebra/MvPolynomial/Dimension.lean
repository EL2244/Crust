import Shared.Algebra.MvPolynomial.Homogeneous

/-! Counting monomials, the dimension of the polynomials of a given degree, and a polynomial that vanishes on a small set. -/

noncomputable section

open Finset

namespace MvPolynomial

variable {σ R F : Type*} {n : ℕ} {s : σ →₀ ℕ}

section
variable [Fintype σ]

open Classical in
variable (σ) in
/-- The monomials of degree exactly `n`. -/
def monomialsOfDegree (n : ℕ) : Finset (σ →₀ ℕ) := univ.finsuppAntidiag n

open Classical in
variable (σ) in
/-- The monomials of degree at most `n`. -/
def monomialsUpToDegree (n : ℕ) : Finset (σ →₀ ℕ) := (range (n + 1)).biUnion (monomialsOfDegree σ)

@[simp] theorem mem_monomialsOfDegree : s ∈ monomialsOfDegree σ n ↔ ∑ i, s i = n := by simp [monomialsOfDegree]

@[simp] theorem mem_monomialsUpToDegree : s ∈ monomialsUpToDegree σ n ↔ ∑ i, s i ≤ n := by
  simp [monomialsUpToDegree, Nat.lt_succ_iff]

variable (σ) in
theorem card_monomialsOfDegree (n : ℕ) : #(monomialsOfDegree σ n) = (Fintype.card σ + n - 1).choose n := by
  classical exact card_finsuppAntidiag_nat_eq_choose n

variable (σ) in
theorem card_monomialsUpToDegree (n : ℕ) : #(monomialsUpToDegree σ n) = (Fintype.card σ + n).choose n := by
  classical
  induction n with
  | zero => simpa [show monomialsUpToDegree σ 0 = monomialsOfDegree σ 0 by ext; simp] using card_monomialsOfDegree σ 0
  | succ n ih =>
    have : monomialsUpToDegree σ (n + 1) = monomialsUpToDegree σ n ∪ monomialsOfDegree σ (n + 1) := by
      ext; simp; omega
    rw [this, card_union_of_disjoint (disjoint_left.2 fun s => by simp; omega), ih, card_monomialsOfDegree]
    rfl

end

theorem linearIndependent_monomial [CommRing R] : LinearIndependent R fun s : σ →₀ ℕ => monomial s (1 : R) :=
  (basisMonomials σ R).linearIndependent

theorem finite_restrictSupport [CommSemiring R] (A : Finset (σ →₀ ℕ)) :
    Module.Finite R (restrictSupport R (A : Set (σ →₀ ℕ))) := .of_basis (basisRestrictSupport R _)

theorem finrank_restrictSupport [Field F] (A : Finset (σ →₀ ℕ)) :
    Module.finrank F (restrictSupport F (A : Set (σ →₀ ℕ))) = #A :=
  (Module.finrank_eq_card_basis (basisRestrictSupport F _)).trans (by simp)

variable [Fintype σ]

section
variable [CommSemiring R]

theorem restrictTotalDegree_eq : restrictTotalDegree σ R n = restrictSupport R (monomialsUpToDegree σ n) :=
  congrArg _ (Set.ext fun s => by simp [s.sum_id_eq_sum])

theorem homogeneousSubmodule_eq : homogeneousSubmodule σ R n = restrictSupport R (monomialsOfDegree σ n) :=
  (homogeneousSubmodule_eq_finsupp_supported σ R n).trans <|
    congrArg (restrictSupport R) (Set.ext fun s => by simp [s.degree_eq_sum])

theorem restrictDegree_eq [DecidableEq σ] : restrictDegree σ R n =
    restrictSupport R ((Fintype.piFinset fun _ : σ => range (n + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding) :=
  congrArg (restrictSupport R) <| Set.ext fun s => by
    rw [mem_coe, mem_map_equiv, Fintype.mem_piFinset]; exact forall_congr' fun _ => mem_range_succ_iff.symm

instance : Module.Finite R (homogeneousSubmodule σ R n) := by rw [homogeneousSubmodule_eq]; exact finite_restrictSupport _

end

variable [Field F]

theorem finrank_restrictTotalDegree : Module.finrank F (restrictTotalDegree σ F n) = (Fintype.card σ + n).choose n := by
  rw [restrictTotalDegree_eq, finrank_restrictSupport, card_monomialsUpToDegree]

theorem finrank_homogeneousSubmodule :
    Module.finrank F (homogeneousSubmodule σ F n) = (Fintype.card σ + n - 1).choose n := by
  rw [homogeneousSubmodule_eq, finrank_restrictSupport, card_monomialsOfDegree]

theorem finrank_restrictDegree : Module.finrank F (restrictDegree σ F n) = (n + 1) ^ Fintype.card σ := by
  classical rw [restrictDegree_eq, finrank_restrictSupport]; simp

/-- If there are more monomials than points, some nonzero polynomial vanishes at all the points. -/
theorem exists_ne_zero_forall_eval_eq_zero (A : Finset (σ → F)) (h : #A < (Fintype.card σ + n).choose n) :
    ∃ p : MvPolynomial σ F, p ≠ 0 ∧ p.totalDegree ≤ n ∧ ∀ x ∈ A, eval x p = 0 := by
  by_contra! H
  let values : restrictTotalDegree σ F n →ₗ[F] A → F :=
    LinearMap.pi fun x => (aeval x.1).toLinearMap ∘ₗ Submodule.subtype _
  have inj : Function.Injective values := (injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext <| by_contra fun h0 =>
    have ⟨x, hx, e⟩ := H p h0 ((mem_restrictTotalDegree ..).1 p.2)
    e (congrFun hp ⟨x, hx⟩)
  exact h.not_ge (by simpa [finrank_restrictTotalDegree] using LinearMap.finrank_le_finrank_of_injective inj)

end MvPolynomial
