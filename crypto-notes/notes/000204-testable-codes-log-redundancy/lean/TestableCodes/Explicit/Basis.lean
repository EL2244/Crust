import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Search.Numbering
import TestableCodes.Definitions

/-!
# A basis of a code that is given by local constraints

Each constraint reads a constant number of symbols, and asks that they lie in a fixed subspace. In terms of the bits of
the symbols, this is a system of linear equations, which Gaussian elimination solves in polynomial time.
-/

namespace TestableCodes
open Complexity Matrix Submodule

variable {α : Type} {e : α → Complexity.Tree} {ι κ : α → Type}
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)]

/-- A basis of the kernel of a matrix can be computed in polynomial time. -/
theorem exists_kernel_basis {A : ∀ a, Matrix (ι a) (κ a) F₂} (hκ : Listed e κ) (hA : PTime e A) :
    ∃ (n : α → ℕ) (basis : ∀ a, Fin (n a) → κ a → F₂), PTime e basis ∧
      ∀ a, LinearIndependent F₂ (basis a) ∧ span F₂ (.range (basis a)) = LinearMap.ker (A a).mulVecLin := by
  classical
  -- Elimination gives a projection onto the kernel, whose columns span it.
  have columns := (PTime.transpose hκ (PTime.kernelProjection (.const F₂) hκ hA)).rows
  have spans (a) : span F₂ (.range fun j i => (kernelProjection (A a))ᵀ j i) = LinearMap.ker (A a).mulVecLin :=
    (range_mulVecLin (kernelProjection (A a))).symm.trans <| Submodule.ext fun x =>
      ⟨by rintro ⟨y, rfl⟩; simp [mul_kernelProjection], fun hx => ⟨x, kernelProjection_mulVec _ hx⟩⟩
  -- Select independent columns with the same span, and number them.
  obtain ⟨s, hs, selected⟩ := PTime.exists_independent_spanning (.const F₂) columns
  obtain ⟨number, -, list⟩ := (Listed.coeFinset hs).exists_equivFin
  refine ⟨_, fun a j i => (kernelProjection (A a))ᵀ ((number a).symm j) i,
    .lam list.listed (.app _ _ columns.weaken list.unlam.subtypeVal), fun a => ⟨?_, ?_⟩⟩
  · exact (selected a).1.comp _ (number a).symm.injective
  · refine Eq.trans (congrArg _ ?_) ((selected a).2.trans (spans a))
    rw [Set.image_eq_range]
    exact (number a).symm.surjective.range_comp fun j i => (kernelProjection (A a))ᵀ j.1 i

/-- **A code that is given by local constraints has a basis** that can be computed in polynomial time. The constraint at
`v` reads the symbols at the places `around v i`, and asks that they form a word of `S`. -/
theorem exists_basis_of_local {F I : Type} [AddCommGroup F] [Module F₂ F] [Fintype F] [Coded F] [Fintype I] [Coded I]
    (S : Submodule F₂ (I → F)) {around : ∀ a, ι a → I → ι a} (hι : Listed e ι) (haround : PTime e around) :
    ∃ (n : α → ℕ) (basis : ∀ a, Fin (n a) → ι a → F), PTime e basis ∧ ∀ a, LinearIndependent F₂ (basis a) ∧
      ∀ f, f ∈ span F₂ (.range (basis a)) ↔ ∀ v, (fun i => f (around a v i)) ∈ S := by
  classical
  -- A symbol consists of b bits, and S is defined by m equations. These data are constant.
  obtain ⟨b, ⟨symbol⟩⟩ : ∃ b, Nonempty ((Fin b → F₂) ≃ₗ[F₂] F) := ⟨_, ⟨(Module.finBasis F₂ F).equivFun.symm⟩⟩
  obtain ⟨m, syndrome, rfl⟩ : ∃ (m : ℕ) (syndrome : (I → F) →ₗ[F₂] Fin m → F₂), LinearMap.ker syndrome = S :=
    ⟨_, (Module.finBasis F₂ ((I → F) ⧸ S)).equivFun.toLinearMap ∘ₗ S.mkQ, by rw [LinearEquiv.ker_comp, S.ker_mkQ]⟩
  -- The unknowns are the bits of a word, and there are m equations for each place.
  let word (a) : (ι a × Fin b → F₂) ≃ₗ[F₂] ι a → F :=
    LinearEquiv.curry F₂ F₂ (ι a) (Fin b) ≪≫ₗ .piCongrRight fun _ => symbol
  let equations (a) : (ι a × Fin b → F₂) →ₗ[F₂] ι a × Fin m → F₂ :=
    .pi fun p => LinearMap.proj p.2 ∘ₗ syndrome ∘ₗ LinearMap.funLeft F₂ F (around a p.1) ∘ₗ (word a).toLinearMap
  -- Each coefficient of the system is a fixed function H of a constant number of bits.
  have coefficients (H : (I → Fin b → F₂) → Fin m → F₂) :
      PTime e fun a => Matrix.of fun (p : ι a × Fin m) (q : ι a × Fin b) =>
        H (fun i j => if (around a p.1 i, j) = q then 1 else 0) p.2 := by
    ptime
  have system : PTime e fun a => LinearMap.toMatrix' (equations a) :=
    (coefficients fun x => syndrome fun i => symbol (x i)).congr fun a => by
      ext p q
      simp only [LinearMap.toMatrix'_apply, of_apply, ← Pi.single_apply]
      rfl
  -- Solve the system, and read the solutions as words.
  obtain ⟨n, basis, computed, spec⟩ := exists_kernel_basis (by ptime) system
  have decoded (decode : (Fin b → F₂) → F) : PTime e fun a k v => decode fun j => basis a k (v, j) := by
    have := computed.listed
    ptime
  refine ⟨n, fun a => word a ∘ basis a, decoded symbol, fun a => ⟨(spec a).1.map' _ (word a).ker, fun f => ?_⟩⟩
  obtain ⟨x, rfl⟩ := (word a).surjective f
  rw [Set.range_comp, ← (word a).coe_coe, apply_mem_span_image_iff_mem_span (word a).injective, (spec a).2,
    LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact ⟨fun zero v => funext fun k => congrFun zero (v, k), fun zero => funext fun p => congrFun (zero p.1) p.2⟩

end TestableCodes
