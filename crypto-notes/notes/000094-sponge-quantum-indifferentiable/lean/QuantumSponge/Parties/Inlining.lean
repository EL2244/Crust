import QuantumSponge.Parties.Scripts

/-! # Building distinguishers

A distinguisher can apply an isometry, measure all that it holds, and run a script whose queries become its calls. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {K F Kind V W W' : Type} {R : Kind → Type} [Fintype F] [∀ κ, Fintype (R κ)] [Fintype W] [DecidableEq W] [Fintype W']
  {S : Party K F} {k : K} {O : ∀ κ, Op (R κ)} {b : Bool} {perCall t : ℕ} {price : Kind → ℕ}

namespace Distinguisher

def isometry (A : Matrix W' W ℂ) (hA : IsIsometry A) (next : Distinguisher F R W') : Distinguisher F R W :=
  .measure (fun _ : Unit => A) (fun ψ => (Fintype.sum_unique _).trans (hA.normSq_mulVec ψ)) fun _ => next

theorem cost_isometry (A : Matrix W' W ℂ) (hA) (next : Distinguisher F R W') :
    (isometry A hA next).cost perCall price = next.cost perCall price := sup_const univ_nonempty _

theorem probFrom_isometry (A : Matrix W' W ℂ) (hA) (next : Distinguisher F R W') (ψ : Ket (W × S.Memory t)) :
    (isometry A hA next).probFrom S k O b t ψ = next.probFrom S k O b t fun x => (A *ᵥ fun w => ψ (w, x.2)) x.1 :=
  (Fintype.sum_unique _).trans (congrArg (next.probFrom S k O b t) (funext (kronecker_one_mulVec A ψ)))

/-- Renames the registers. -/
def rename [DecidableEq W'] (e : W ≃ W') (next : Distinguisher F R W') : Distinguisher F R W :=
  isometry (basisMap e) (isIsometry_basisMap e.injective) next

theorem probFrom_rename [DecidableEq W'] (e : W ≃ W') (next : Distinguisher F R W') (ψ : Ket (W × S.Memory t)) :
    (rename e next).probFrom S k O b t ψ = next.probFrom S k O b t fun x => ψ (e.symm x.1, x.2) := by
  simp only [rename, probFrom_isometry, basisMap_equiv_mulVec, Function.comp]

/-- Measures everything in the computational basis. -/
def observe (next : W → Distinguisher F R Unit) : Distinguisher F R W :=
  .measure (fun w => of fun _ : Unit => ket w) (fun ψ => by simp [normSq, mulVec, dotProduct, ket_def]) next

theorem probFrom_observe (next : W → Distinguisher F R Unit) (ψ : Ket (W × S.Memory t)) :
    (observe next).probFrom S k O b t ψ = ∑ w, (next w).probFrom S k O b t fun x => ψ (w, x.2) :=
  sum_congr rfl fun w _ => congrArg ((next w).probFrom S k O b t) (funext fun x => by
    rw [kronecker_one_mulVec]; simp [mulVec, dotProduct, ket_def])

end Distinguisher

namespace Script
open Distinguisher
variable [DecidableEq F] [Fintype V] [DecidableEq V]

/-- Runs the script on the first register, and goes on with `next`. -/
def andThen (next : Distinguisher F R (V × W)) : Script F V → Distinguisher F R (V × W)
  | stop => next
  | unitary U hU rest => isometry (U ⊗ₖ (1 : Op W)) (IsIsometry.kronecker hU isUnitary_one) (rest.andThen next)
  | @query _ _ _ _ W₀ _ _ wires rest =>
    let e : V × W ≃ F × W₀ × W := (wires.prodCongr (.refl W)).trans (.prodAssoc F W₀ W)
    rename e (.call (rename e.symm (rest.andThen next)))

theorem cost_andThen (P : Script F V) (next : Distinguisher F R (V × W)) :
    (P.andThen next).cost 1 price = P.queries + next.cost 1 price := by
  induction P with
  | stop => exact (zero_add _).symm
  | unitary U hU rest ih => exact (cost_isometry _ _ _).trans ih
  | query wires rest ih => simp only [andThen, rename, cost_isometry, cost, ih, queries]; omega

theorem probFrom_andThen (P : Script F V) (next : Distinguisher F R (V × W)) : ∀ (t : ℕ) (ψ : Ket ((V × W) × S.Memory t)),
    (P.andThen next).probFrom S k O b t ψ = next.probFrom S k O b (P.after t) (applyOuter (P.run S k t) ψ) := by
  have step {M M' M'' : Type} [Fintype M] [Fintype M'] (A : Matrix (V × M'') (V × M') ℂ) {B : Matrix (V × M') (V × M) ℂ}
      {ψ : Ket ((V × W) × M)} {χ : Ket ((V × W) × M')} (h : ∀ x, χ x = applyOuter B ψ x) : applyOuter A χ = applyOuter (A * B) ψ := by
    obtain rfl := funext h
    funext x
    rw [applyOuter, applyOuter, ← mulVec_mulVec]
    rfl
  induction P with
  | stop =>
    exact fun t ψ => congrArg (next.probFrom S k O b t)
      (funext fun x => (congrFun (one_mulVec fun y : V × S.Memory t => ψ ((y.1, x.1.2), y.2)) (x.1.1, x.2)).symm)
  | unitary U hU rest ih =>
    intro t ψ
    refine (probFrom_isometry _ _ _ _).trans ((ih t _).trans (congrArg (next.probFrom S k O b (rest.after t))
      (step (rest.run S k t) (B := U ⊗ₖ (1 : Op (S.Memory t))) fun x => ?_)))
    simp only [applyOuter, kronecker_one_mulVec]
  | query wires rest ih =>
    intro t ψ
    simp only [andThen, probFrom_rename, probFrom, ih]
    refine congrArg (next.probFrom S k O b (rest.after (t + 1)))
      (step (rest.run S k (t + 1)) (B := wired wires (S.call k t)) fun x => ?_)
    exact (wired_mulVec wires (S.call k t) (fun y => ψ ((y.1, x.1.2), y.2)) (x.1.1, x.2)).symm

end Script

end QuantumSponge
