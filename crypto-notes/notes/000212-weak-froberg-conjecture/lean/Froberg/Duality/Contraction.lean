import Froberg.Background.Forms
import Froberg.Dual.PolynomialRing
/-!
# Polynomials acting on their dual

A linear functional on S is a function φ on the monomials, and the transpose of multiplication by a polynomial is
contraction. Likewise a matrix of polynomials acts on functionals on Sʳ. The functionals of degree e that a family
of matrices annihilates are the dual of its cokernel in that degree, so the two have the same dimension.
-/
noncomputable section
namespace Froberg.Dual
open Module Submodule MvPolynomial Matrix
universe u

variable {F : Type u} [Field F] {n e : ℕ}

/-- Let a pairing identify `T` with the dual of `V`. Then it identifies the annihilator `K` of a subspace `N` with the
dual of V / N. -/
theorem finrank_annihilator {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
    (β : M →ₗ[F] M' →ₗ[F] F) {T K : Submodule F M} {V N : Submodule F M'} [FiniteDimensional F T]
    [FiniteDimensional F V] (same : finrank F T = finrank F V) (separates : ∀ φ ∈ T, (∀ v ∈ V, β φ v = 0) → φ = 0)
    (hN : N ≤ V) (hK : ∀ φ, φ ∈ K ↔ φ ∈ T ∧ ∀ v ∈ N, β φ v = 0) : finrank F K = dimModulo V N := by
  let Φ : M →ₗ[F] Module.Dual F V := β.compl₂ V.subtype
  have faithful {U : Submodule F M} (hU : U ≤ T) : finrank F (U.map Φ) = finrank F U :=
    Nat.cast_injective (dim_map_eq Φ fun φ hφ h => separates φ (hU hφ) fun v hv => LinearMap.congr_fun h ⟨v, hv⟩)
  have onto : T.map Φ = ⊤ := eq_top_of_finrank_eq (by rw [faithful le_rfl, same, Subspace.dual_finrank_eq])
  have annihilator : K = T ⊓ (N.comap V.subtype).dualAnnihilator.comap Φ := by
    ext φ
    rw [hK, mem_inf, mem_comap, mem_dualAnnihilator]
    exact and_congr_right' ⟨fun h v => h v, fun h v hv => h ⟨v, hN hv⟩ hv⟩
  have count := Subspace.finrank_add_finrank_dualAnnihilator_eq (N.comap V.subtype)
  have quotient := dimModulo_add_finrank_inf V N
  rw [← map_comap_subtype, finrank_map_subtype_eq] at quotient
  rw [annihilator, ← faithful inf_le_left, ← map_inf_eq_map_inf_comap, onto, top_inf_eq]
  omega

/-! ## Contraction -/

/-- The transpose of multiplication: the monomial x^μ takes φ to the function ν ↦ φ (ν + μ). -/
def contract : Poly F n →ₐ[F] End F ((Fin n → ℕ) → F) :=
  AddMonoidAlgebra.lift F (End F ((Fin n → ℕ) → F)) (Fin n →₀ ℕ)
    { toFun μ := LinearMap.funLeft F F (· + ⇑μ.toAdd)
      map_one' := rfl
      map_mul' _ _ := LinearMap.ext fun φ => funext fun _ => congrArg φ (add_assoc _ _ _).symm }

theorem contract_monomial (μ : Fin n →₀ ℕ) (a : F) (φ : (Fin n → ℕ) → F) (ν : Fin n → ℕ) :
    contract (monomial μ a) φ ν = a * φ (ν + μ) := by
  rw [contract, ← single_eq_monomial, AddMonoidAlgebra.lift_single]
  rfl

theorem contract_X (j : Fin n) : contract (X j : Poly F n) = ringVar F n j :=
  LinearMap.ext fun φ => funext fun ν => by
    rw [X, contract_monomial, one_mul, Finsupp.single_eq_pi_single]
    rfl

/-- The indicator function of a monomial reads off its coefficient. -/
theorem contract_indicator (μ : Fin n →₀ ℕ) (p : Poly F n) : contract p (Pi.single (⇑μ) 1) 0 = p.coeff μ := by
  induction p using MvPolynomial.induction_on' with
  | monomial ν a => simp [contract_monomial, coeff_monomial, Pi.single_apply]
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hp, ← hq]; rfl

/-! ## Vectors and matrices -/

variable {ι : Type} [Fintype ι] {φ : ι → (Fin n → ℕ) → F}

/-- The value of a functional on a vector of polynomials. -/
def pairing : (ι → (Fin n → ℕ) → F) →ₗ[F] (ι → Poly F n) →ₗ[F] F :=
  LinearMap.mk₂ F (fun φ v => ∑ k, contract (v k) (φ k) 0) (by simp [Finset.sum_add_distrib])
    (by simp [Finset.mul_sum]) (by simp [Finset.sum_add_distrib]) (by simp [Finset.mul_sum])

theorem pairing_apply (v : ι → Poly F n) : pairing φ v = ∑ k, contract (v k) (φ k) 0 := rfl

/-- The transpose of the action of a matrix on Sʳ. -/
def transposed (A : Matrix ι ι (Poly F n)) : End F (ι → (Fin n → ℕ) → F) :=
  .pi fun b => ∑ a, contract (A a b) ∘ₗ .proj a

theorem transposed_apply (A : Matrix ι ι (Poly F n)) (b : ι) : transposed A φ b = ∑ a, contract (A a b) (φ a) :=
  LinearMap.sum_apply _ _ _

theorem pairing_transposed (A : Matrix ι ι (Poly F n)) (v : ι → Poly F n) :
    pairing (transposed A φ) v = pairing φ (A *ᵥ v) := by
  simp only [pairing_apply, transposed_apply, mulVec, dotProduct, mul_comm (A _ _), map_sum, map_mul,
    LinearMap.sum_apply, Finset.sum_apply, End.mul_apply]
  exact Finset.sum_comm

variable [DecidableEq ι]

theorem pairing_monomial (k : ι) (μ : Fin n →₀ ℕ) : pairing φ (Pi.single k (monomial μ 1)) = φ k μ := by
  rw [pairing_apply, Fintype.sum_eq_single k fun l h => by simp [h], Pi.single_eq_same, contract_monomial, one_mul,
    zero_add]

theorem value_eq_pairing (φ : ι → (Fin n → ℕ) → F) (k : ι) (ν : Fin n → ℕ) :
    φ k ν = pairing φ (Pi.single k (monomial (Finsupp.equivFunOnFinite.symm ν) 1)) :=
  (pairing_monomial (φ := φ) k (Finsupp.equivFunOnFinite.symm ν)).symm

theorem ext_pairing {ψ : ι → (Fin n → ℕ) → F} (h : ∀ v, pairing φ v = pairing ψ v) : φ = ψ :=
  funext₂ fun k ν => by rw [value_eq_pairing φ, value_eq_pairing ψ, h]

theorem transposed_mul (A B : Matrix ι ι (Poly F n)) : transposed (A * B) = transposed B * transposed A :=
  LinearMap.ext fun _ => ext_pairing fun _ => by simp only [End.mul_apply, pairing_transposed, mulVec_mulVec]

theorem transposed_pow (A : Matrix ι ι (Poly F n)) : ∀ k : ℕ, transposed (A ^ k) = transposed A ^ k
  | 0 => LinearMap.ext fun _ => ext_pairing fun _ => by rw [pairing_transposed, pow_zero, one_mulVec]; rfl
  | k + 1 => by rw [pow_succ, transposed_mul, transposed_pow A k, pow_succ']

/-- A functional of degree `e` vanishes on the vectors of every other degree. -/
theorem pairing_eq_zero_of_ne (hφ : φ ∈ vectors ι (ringComponent F n e)) {c : ℕ} (ne : c ≠ e) :
    free (Poly.forms F n) ι c ≤ LinearMap.ker (pairing φ) :=
  vectors_le fun k => Poly.forms_le (E := LinearMap.ker (pairing φ ∘ₗ .single F (fun _ => Poly F n) k)) fun μ hμ =>
    (pairing_monomial k μ).trans (mem_ringComponent.1 (mem_vectors.1 hφ k) μ (by rwa [← μ.degree_eq_sum, hμ]))

/-- A matrix of forms of degree `e` is determined by its action on the functionals of that degree. -/
theorem eq_of_transposed_eq {A B : Matrix ι ι (Poly F n)} (hA : HasDegree (Poly.forms F n) A e)
    (hB : HasDegree (Poly.forms F n) B e)
    (h : ∀ φ ∈ vectors ι (ringComponent F n e), transposed A φ = transposed B φ) : A = B := by
  refine Matrix.ext fun a b => MvPolynomial.ext _ _ fun μ => ?_
  by_cases hμ : ∑ j, μ j = e
  · have reads (A : Matrix ι ι (Poly F n)) : transposed A (Pi.single a (Pi.single (⇑μ) 1)) b 0 = (A a b).coeff μ := by
      rw [transposed_apply, Fintype.sum_eq_single a fun l h => by simp [h], Pi.single_eq_same, contract_indicator]
    rw [← reads, ← reads, h]
    refine mem_vectors.2 fun k => mem_ringComponent.2 fun ν hν => ?_
    have : ν ≠ μ := fun h => hν (h ▸ hμ)
    by_cases hk : k = a <;> simp [hk, this]
  · rw [← μ.degree_eq_sum] at hμ
    rw [IsHomogeneous.coeff_eq_zero (hA a b) hμ, IsHomogeneous.coeff_eq_zero (hB a b) hμ]

/-- **Cokernels are kernels.** In each degree, the joint kernel of the transposed matrices has the dimension of the
cokernel of the matrices. -/
theorem dim_jointKernel_transposed [Nonempty ι] {α : Type} {A : α → Matrix ι ι (Poly F n)} {d : α → ℕ}
    (hA : ∀ i, HasDegree (Poly.forms F n) (A i) (d i)) (e : ℕ) :
    dim (jointKernel (vectors ι (ringComponent F n e)) fun i => transposed (A i)) =
      PowerSeries.coeff e (normalizedSeries (Poly.forms F n) A) * Fintype.card ι := by
  rw [coeff_normalizedSeries hA, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), dim, Nat.cast_inj]
  have unit (k : ι) (ν : Fin n → ℕ) := single_mem_vectors (V := Poly.forms F n (∑ j, ν j)) k
    (isHomogeneous_monomial (1 : F) (Finsupp.equivFunOnFinite.symm ν).degree_eq_sum)
  refine finrank_annihilator pairing (T := vectors ι (ringComponent F n e)) ?same ?separates
    (images_le_component fun i => (hA i).raises) fun φ => and_congr_right fun hφ => ⟨?kills, ?killed⟩
  case same =>
    have count : finrank F (ringComponent F n e) = n.multichoose e := Nat.cast_injective (dim_ringComponent n e)
    rw [finrank_vectors, finrank_vectors, Poly.finrank_forms, count]
  case separates =>
    refine fun φ hφ h => funext₂ fun k ν => ?_
    by_cases hν : ∑ j, ν j = e
    exacts [(value_eq_pairing φ k ν).trans (h _ (hν ▸ unit k ν)), mem_ringComponent.1 (mem_vectors.1 hφ k) ν hν]
  case kills =>
    refine fun h => images_le (E := LinearMap.ker (pairing φ)) fun i _ _ v _ => ?_
    rw [LinearMap.mem_ker, act_apply, ← pairing_transposed, h i, map_zero, LinearMap.zero_apply]
  case killed =>
    refine fun h i => funext₂ fun k ν => ?_
    rw [value_eq_pairing (transposed (A i) φ), pairing_transposed]
    by_cases he : ∑ j, ν j + d i = e
    exacts [h _ (mem_images (A := fun i => act F (A i)) i (unit k ν) he),
      pairing_eq_zero_of_ne hφ he ((hA i).raises _ _ (unit k ν))]

end Froberg.Dual
