import Shared.Quantum.Operators

/-! # An operator on one block of a register

On paper one says that an operator "acts as `U`" on a tensor factor, on a direct summand, or after the registers have
been renamed. One relation covers all of these: a map `ι` picks out some of the basis vectors of the large register, and
the amplitudes at those vectors change as `U` says. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {R R' R'' M : Type} [Fintype R] [Fintype R'] [Fintype R''] [Fintype M]

/-- On the amplitudes that `ι` selects, `U'` acts as `U`. -/
def ActsOn (U' : Op R') (ι : R → R') (U : Op R) : Prop := ∀ ψ r, (U' *ᵥ ψ) (ι r) = (U *ᵥ fun r => ψ (ι r)) r

namespace ActsOn
variable {U V : Op R} {U' V' : Op R'} {ι : R → R'}

/-! ## Products and inverses -/

theorem one [DecidableEq R] [DecidableEq R'] : ActsOn 1 ι (1 : Op R) := by
  intro ψ r
  rw [one_mulVec, one_mulVec]

theorem mul (h : ActsOn U' ι U) (h' : ActsOn V' ι V) : ActsOn (U' * V') ι (U * V) := by
  intro ψ r
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, funext (h' ψ)]

theorem evolve [DecidableEq R] [DecidableEq R'] {U : ℕ → Op R} {U' : ℕ → Op R'} (h : ∀ t, ActsOn (U' t) ι (U t)) :
    ∀ t, ActsOn (evolve U' t) ι (evolve U t)
  | 0 => one
  | t + 1 => (h t).mul (evolve h t)

theorem conjTranspose [DecidableEq R] [DecidableEq R'] (h : ActsOn U' ι U) (hU' : IsUnitary U') (hU : IsUnitary U) :
    ActsOn U'ᴴ ι Uᴴ := by
  intro ψ r
  have undone := funext (h (U'ᴴ *ᵥ ψ))
  rw [mulVec_mulVec, hU'.mul_conjTranspose, one_mulVec] at undone
  rw [undone]
  show _ = (Uᴴ *ᵥ U *ᵥ _) r
  rw [mulVec_mulVec, hU.conjTranspose_mul, one_mulVec]

/-! ## Blocks inside blocks -/

theorem congr {U' : Op R'} {ι ι' : R → R'} {U : Op R} (h : ActsOn U' ι U) (eq : ∀ r, ι r = ι' r) : ActsOn U' ι' U :=
  funext eq ▸ h

theorem trans {U'' : Op R''} {ι' : R' → R''} (h' : ActsOn U'' ι' U') (h : ActsOn U' ι U) :
    ActsOn U'' (fun r => ι' (ι r)) U :=
  fun ψ r => (h' ψ _).trans (h _ r)

/-- A block that lies inside another block is a block of that one. -/
theorem restrict {U' : Op R'} {U : Op R} {V : Op M} {ι : R → R'} {κ : M → R} (h : ActsOn U' ι U) (inj : ι.Injective)
    (h' : ActsOn U' (fun m => ι (κ m)) V) : ActsOn U κ V := by
  intro ψ m
  simpa only [inj.extend_apply] using (h (Function.extend ι ψ 0) (κ m)).symm.trans (h' _ m)

/-! ## Renaming the register -/

theorem submatrix (U' : Op R') (e : R ≃ R') : ActsOn U' e (U'.submatrix e e) :=
  fun ψ r => (e.sum_comp fun r' => U' (e r) r' * ψ r').symm

theorem reindex (U : Op R) (e : R' ≃ R) : ActsOn (U.submatrix e e) e.symm U := by
  simpa using submatrix (U.submatrix e e) e.symm

/-- A block of an operator is a block of the same operator with its register renamed. -/
theorem of_submatrix {e : R ≃ R'} {V : Op M} {κ : M → R} (h : ActsOn U' (fun m => e (κ m)) V) :
    ActsOn (U'.submatrix e e) κ V :=
  (submatrix U' e).restrict e.injective h

/-! ## Tensor factors, controls and permutations -/

theorem left [DecidableEq M] (U : Op R) (m : M) : ActsOn (U ⊗ₖ (1 : Op M)) (·, m) U :=
  fun _ _ => kronecker_one_mulVec ..

theorem right [DecidableEq M] (U : Op R) (m : M) : ActsOn ((1 : Op M) ⊗ₖ U) (m, ·) U :=
  fun _ _ => one_kronecker_mulVec ..

theorem controlled [DecidableEq M] (U : M → Op R) (m : M) : ActsOn (controlled U) (m, ·) (U m) :=
  fun _ _ => controlled_mulVec ..

theorem perm [DecidableEq R] [DecidableEq R'] {f' : R' → R'} {f : R → R} {ι : R → R'} (inj' : f'.Injective)
    (inj : f.Injective) (h : ∀ r, f' (ι r) = ι (f r)) : ActsOn (basisMap f') ι (basisMap f) := by
  intro ψ r
  obtain ⟨r, rfl⟩ := Finite.injective_iff_surjective.1 inj r
  rw [← h, basisMap_mulVec_image inj', basisMap_mulVec_image inj]

end ActsOn

end QuantumIdealCipher
