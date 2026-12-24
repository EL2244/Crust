import TwoWeak.Adaptive.Polynomials
import Shared.LinearAlgebra.MatrixFunctions
import Shared.LinearAlgebra.Projections
import Shared.Quantum.Algorithms.Gram

/-!
# Non-adaptivity is a symmetry

An equivariant state whose amplitudes are matrix coefficients of a representation `τ` can be made with one query to `τ`. This
is Section 2.2, and Step 2 of Lemma 4.4.

The paper splits a representation into irreducible parts. We take a square root instead. Write the state as `Φ (τ g)` for a
linear map `Φ` that vanishes on the orthogonal complement of the matrices `τ g`. Equivariance says that `Φ†Φ` commutes with
multiplication by `τ h`. Then so does its square root, and the input of the query is that square root applied to `τ 1`.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {G X Y H : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
variable {φ : G → Ket H}

/-- A state is equivariant exactly if relabelling preserves its inner products. -/
theorem equivariant_iff : Equivariant φ ↔ ∀ h g g', braket (φ (h * g)) (φ (h * g')) = braket (φ g) (φ g') := by
  refine ⟨fun equivariant h g g' => ?_, fun same h => ?_⟩
  · obtain ⟨S, unitary, update⟩ := equivariant h
    rw [update, update, unitary.braket_mulVec]
  · obtain ⟨S, unitary, update⟩ := exists_unitary_of_gram_eq (φ := φ) (ψ := fun g => φ (h * g))
      (funext fun g => funext fun g' => (same h g g').symm)
    exact ⟨S, unitary, fun g => (update g).symm⟩

theorem Equivariant.normSq_eq (h : Equivariant φ) (g : G) : normSq (φ g) = normSq (φ 1) := by
  rw [normSq_eq_re, normSq_eq_re, ← equivariant_iff.1 h g 1 1, mul_one]

theorem isUnitary_rep (τ : UnitaryRep G Y) (g : G) : IsUnitary (τ g) := τ.conjTranspose_mul_self g

/-- A representation beside a workspace `W`, on which it acts trivially. -/
def withWorkspace (τ : UnitaryRep G Y) (W : Type) [Fintype W] [DecidableEq W] : UnitaryRep G (Y × W) where
  toFun g := τ g ⊗ₖ (1 : Op W)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, ← mul_kronecker_mul, Matrix.mul_one]
  map_inv' g := by rw [τ.apply_inv, conjTranspose_kronecker, conjTranspose_one]

/-- If the state `Φ (L g v)` is equivariant, then `Φ` can be chosen so that `Φ†Φ` commutes with the representation `L`. -/
theorem exists_commuting_map (L : UnitaryRep G Y) (v : Ket Y) (Φ : Matrix H Y ℂ)
    (equivariant : Equivariant fun g => Φ *ᵥ L g *ᵥ v) :
    ∃ Ψ : Matrix H Y ℂ, (∀ g, Ψ *ᵥ L g *ᵥ v = Φ *ᵥ L g *ᵥ v) ∧ ∀ h, Commute (Ψᴴ * Ψ) (L h) := by
  -- `P` projects on the span of the orbit of `v`.
  obtain ⟨P, projection, range⟩ := exists_isProjection_range_eq (Submodule.span ℂ (.range fun g => L g *ᵥ v))
  have fixes (g : G) : P *ᵥ L g *ᵥ v = L g *ᵥ v := by
    obtain ⟨w, hw : P *ᵥ w = _⟩ := range.ge (Submodule.subset_span ⟨g, rfl⟩)
    exact (congrArg (P *ᵥ ·) hw.symm).trans (by rw [mulVec_mulVec, projection.mul_self, hw])
  have onOrbit {Z : Type} (A B : Matrix Z Y ℂ) (same : ∀ g, A *ᵥ L g *ᵥ v = B *ᵥ L g *ᵥ v) : A * P = B * P :=
    ext_ket fun i => by
      have mem : P *ᵥ ket i ∈ LinearMap.ker (A - B).mulVecLin :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun g => (sub_mulVec A B _).trans (sub_eq_zero.2 (same g)))
          (range.le ⟨ket i, rfl⟩)
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact sub_eq_zero.1 ((sub_mulVec A B _).symm.trans mem)
  have act (h g : G) : L h *ᵥ L g *ᵥ v = L (h * g) *ᵥ v := by rw [mulVec_mulVec, map_mul]
  have keeps (h : G) : P * L h * P = L h * P := onOrbit _ _ fun g => by rw [← mulVec_mulVec, act, fixes]
  have commutes (h : G) : P * L h = L h * P := by
    have adjoint := congrArg conjTranspose (keeps h⁻¹)
    simp only [conjTranspose_mul, projection.isHermitian.eq, L.apply_inv, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc] at adjoint
    exact adjoint.symm.trans (keeps h)
  refine ⟨Φ * P, fun g => by rw [← mulVec_mulVec, fixes], fun h => ?_⟩
  obtain ⟨S, unitary, update⟩ := equivariant h
  have intertwines : Φ * P * L h = S * (Φ * P) := by
    rw [Matrix.mul_assoc, commutes, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact onOrbit _ _ fun g => by rw [← mulVec_mulVec, ← mulVec_mulVec, act]; exact update g
  generalize Φ * P = Ψ at intertwines
  calc Ψᴴ * Ψ * L h = L h * ((Ψ * L h)ᴴ * (Ψ * L h)) := by
        simp only [conjTranspose_mul, ← Matrix.mul_assoc, (isUnitary_rep L h).mul_conjTranspose, Matrix.one_mul]
    _ = L h * (Ψᴴ * Ψ) := by
        rw [intertwines, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, unitary.conjTranspose_mul, Matrix.one_mul]

/-- **An equivariant state is non-adaptive:** it has the inner products of the state after one query to `τ` on a fixed input. -/
theorem Equivariant.exists_input (equivariant : Equivariant φ) (τ : UnitaryRep G Y)
    (degree : ∀ i, (fun g => φ g i) ∈ coefficients τ) : ∃ ψ : Ket (Y × Y), gram φ = gram fun g => withWorkspace τ Y g *ᵥ ψ := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (degree i)
  -- One query on the maximally entangled vector `v` lists the entries of `τ g`.
  let v : Ket (Y × Y) := fun p => ket p.2 p.1
  have entries (g : G) : withWorkspace τ Y g *ᵥ v = fun p => τ g p.1 p.2 :=
    funext fun p => (kronecker_one_mulVec (τ g) v p).trans (congrFun (mulVec_ket (τ g) p.2) p.1)
  have linear : φ = fun g => of c *ᵥ withWorkspace τ Y g *ᵥ v := funext fun g => funext fun i => by
    rw [entries, ← congrFun (hc i) g, Finset.sum_apply]
    rfl
  obtain ⟨Φ, same, commutes⟩ := exists_commuting_map (withWorkspace τ Y) v (of c) (linear ▸ equivariant)
  have root (g : G) : withWorkspace τ Y g *ᵥ (Φᴴ * Φ).sqrt *ᵥ v = (Φᴴ * Φ).sqrt *ᵥ withWorkspace τ Y g *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, (posSemidef_conjTranspose_mul_self Φ).sqrt_eq_cfc]
    exact congrArg (· *ᵥ v) ((isHermitian_conjTranspose_mul_self Φ).commute_cfc (commutes g) Real.sqrt).eq.symm
  refine ⟨(Φᴴ * Φ).sqrt *ᵥ v, funext fun g => funext fun g' => ?_⟩
  simp only [Shared.Quantum.gram, root, linear, ← same]
  rw [braket_mulVec_left Φ, braket_mulVec_left (Φᴴ * Φ).sqrt, mulVec_mulVec _ Φᴴ, mulVec_mulVec _ (Φᴴ * Φ).sqrtᴴ,
    (posSemidef_sqrt _).isHermitian.eq, (posSemidef_conjTranspose_mul_self Φ).sqrt_mul_self]

/-- **The test of non-adaptivity is exact,** in every group. -/
theorem equivariant_iff_madeNonAdaptively [Nonempty X] {σ : UnitaryRep G X} (hσ : IsSelfContained σ) {Q : ℕ}
    (degree : StateHasDegree σ Q φ) : Equivariant φ ↔ MadeNonAdaptively σ Q φ := by
  constructor
  · intro equivariant
    obtain ⟨ψ, same⟩ := equivariant.exists_input (tensorPower σ Q) fun i => (degree i).mem_coefficients hσ
    -- In a workspace that is large enough for both, states with the same inner products differ by a unitary.
    obtain ⟨w, ⟨a⟩, ⟨b⟩⟩ : ∃ w, Nonempty ((Fin Q → X) ↪ Fin w) ∧ Nonempty (H ↪ Fin w) :=
      ⟨Fintype.card (Fin Q → X) + Fintype.card H, Function.Embedding.nonempty_of_card_le (by simp),
        Function.Embedding.nonempty_of_card_le (by simp)⟩
    have hA : IsIsometry ((1 : Op (Fin Q → X)) ⊗ₖ basisMap a) :=
      IsIsometry.kronecker isUnitary_one (isIsometry_basisMap a.injective)
    obtain ⟨B, hB⟩ : ∃ B : Matrix ((Fin Q → X) × Fin w) H ℂ, IsIsometry B :=
      ⟨basisMap fun i => (Classical.arbitrary _, b i), isIsometry_basisMap fun _ _ e => b.injective (Prod.mk.inj e).2⟩
    obtain ⟨U, unitary, maps⟩ := exists_unitary_of_gram_eq (φ := fun g => B *ᵥ φ g)
      (ψ := fun g => (1 : Op (Fin Q → X)) ⊗ₖ basisMap a *ᵥ parallel Q (σ g) ⊗ₖ (1 : Op (Fin Q → X)) *ᵥ ψ)
      (funext fun g => funext fun g' =>
        (hB.braket_mulVec _ _).trans ((congrFun (congrFun same g) g').trans (hA.braket_mulVec _ _).symm))
    refine ⟨w, (1 : Op (Fin Q → X)) ⊗ₖ basisMap a *ᵥ ψ, U * B, IsIsometry.mul unitary hB, fun g => ?_⟩
    rw [← mulVec_mulVec _ U, maps]
    simp only [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · rintro ⟨w, ψ, T, isometry, made⟩
    have act (h g : G) : T *ᵥ φ (h * g) = withWorkspace (tensorPower σ Q) (Fin w) h *ᵥ T *ᵥ φ g := by
      rw [← made, ← made, mulVec_mulVec]
      exact congrArg (· *ᵥ ψ) (map_mul (withWorkspace (tensorPower σ Q) (Fin w)) h g)
    refine equivariant_iff.2 fun h g g' => ?_
    rw [← isometry.braket_mulVec, act, act, (isUnitary_rep _ h).braket_mulVec, isometry.braket_mulVec]

end TwoWeak
