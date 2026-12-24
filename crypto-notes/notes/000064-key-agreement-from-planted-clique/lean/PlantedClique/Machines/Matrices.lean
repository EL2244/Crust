import PlantedClique.Machines.Reals
import Shared.LinearAlgebra.VectorNorm

/-!
# Computing with real vectors and matrices

These are further rules for the tactic `polytime`. Each of them computes one entry of its result, by the formula that
defines it. Powers need an argument, and are in `Powers.lean`.

A hypothesis `RealTime (ext e I) fun p => x p.1 p.2` says that one machine computes any entry of the vector `x a`, given
its index.
-/

noncomputable section

namespace PlantedClique

open Complexity Finset Matrix

universe u

variable {α : Type u} {e : α → Tree} {I J K : α → Type} {i i' : ∀ a, I a} {j : ∀ a, J a} {l : ∀ a, K a} {c : α → ℝ}
  {x y : ∀ a, I a → ℝ} {z : ∀ a, J a → ℝ} {A B : ∀ a, Matrix (I a) (J a) ℝ} {C : ∀ a, Matrix (J a) (K a) ℝ}
  {S : ∀ a, Matrix (I a) (I a) ℝ}

namespace RealTime

/-! ## Entrywise operations -/

@[ptime] theorem matrix_of {f : ∀ a, I a → J a → ℝ} (h : RealTime e fun a => f a (i a) (j a)) :
    RealTime e fun a => Matrix.of (f a) (i a) (j a) := h

@[ptime] theorem matrix_add (hA : RealTime e fun a => A a (i a) (j a)) (hB : RealTime e fun a => B a (i a) (j a)) :
    RealTime e fun a => (A a + B a) (i a) (j a) := hA.add hB

@[ptime] theorem matrix_sub (hA : RealTime e fun a => A a (i a) (j a)) (hB : RealTime e fun a => B a (i a) (j a)) :
    RealTime e fun a => (A a - B a) (i a) (j a) := hA.sub hB

@[ptime] theorem matrix_smul (hc : RealTime e c) (hA : RealTime e fun a => A a (i a) (j a)) :
    RealTime e fun a => (c a • A a) (i a) (j a) := hc.mul hA

@[ptime] protected theorem transpose (hA : RealTime e fun a => A a (i a) (j a)) :
    RealTime e fun a => (A a)ᵀ (j a) (i a) := hA

@[ptime] protected theorem vecMulVec (hx : RealTime e fun a => x a (i a)) (hz : RealTime e fun a => z a (j a)) :
    RealTime e fun a => vecMulVec (x a) (z a) (i a) (j a) := hx.mul hz

@[ptime] theorem matrix_one [∀ a, Coded (I a)] [∀ a, DecidableEq (I a)] (hi : PTime e i) (hi' : PTime e i') :
    RealTime e fun a => (1 : Matrix (I a) (I a) ℝ) (i a) (i' a) :=
  (one.ite (.eq hi hi') zero).congr fun _ => Matrix.one_apply

@[ptime] theorem vector_smul (hc : RealTime e c) (hx : RealTime e fun a => x a (i a)) :
    RealTime e fun a => (c a • x a) (i a) := hc.mul hx

@[ptime] theorem vector_ite {p : α → Prop} [∀ a, Decidable (p a)] (hp : PDec e p) (hx : RealTime e fun a => x a (i a))
    (hy : RealTime e fun a => y a (i a)) : RealTime e fun a => (if p a then x a else y a) (i a) :=
  (hx.ite hp hy).congr fun _ => ite_apply ..

/-! ## Sums of products -/

section

variable [∀ a, Coded (J a)] [∀ a, Fintype (J a)]

@[ptime] protected theorem mulVec (hJ : Listed e J) (hA : RealTime (ext e J) fun p => A p.1 (i p.1) p.2)
    (hz : RealTime (ext e J) fun p => z p.1 p.2) : RealTime e fun a => (A a *ᵥ z a) (i a) :=
  .sum (f := fun a j => A a (i a) j * z a j) (.univ hJ) (hA.mul hz)

@[ptime] theorem matrix_mul (hJ : Listed e J) (hA : RealTime (ext e J) fun p => A p.1 (i p.1) p.2)
    (hC : RealTime (ext e J) fun p => C p.1 p.2 (l p.1)) : RealTime e fun a => (A a * C a) (i a) (l a) :=
  RealTime.mulVec (z := fun a j => C a j (l a)) hJ hA hC

end

variable [∀ a, Coded (I a)] [∀ a, Fintype (I a)]

@[ptime] protected theorem dotProduct (hI : Listed e I) (hx : RealTime (ext e I) fun p => x p.1 p.2)
    (hy : RealTime (ext e I) fun p => y p.1 p.2) : RealTime e fun a => x a ⬝ᵥ y a :=
  .sum (f := fun a i => x a i * y a i) (.univ hI) (hx.mul hy)

@[ptime] protected theorem l2Norm (hI : Listed e I) (hx : RealTime (ext e I) fun p => x p.1 p.2) :
    RealTime e fun a => l2Norm (x a) :=
  (hx.dotProduct hI hx).sqrt.congr fun _ => by rw [dotProduct_self_eq_l2Norm_sq, Real.sqrt_sq (l2Norm_nonneg _)]

@[ptime] protected theorem trace (hI : Listed e I) (hS : RealTime (ext e I) fun p => S p.1 p.2 p.2) :
    RealTime e fun a => (S a).trace :=
  .sum (f := fun a i => S a i i) (.univ hI) hS

end RealTime

end PlantedClique
