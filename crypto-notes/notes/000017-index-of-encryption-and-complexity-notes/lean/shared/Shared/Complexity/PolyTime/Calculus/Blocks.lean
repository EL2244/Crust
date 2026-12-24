import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.LinearAlgebra.Definitions.Matrices

/-! Matrices put together from blocks, and products of many matrices. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {R S ι κ ι' κ' μ : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (S a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (ι' a)] [∀ a, Coded (κ' a)] [∀ a, Coded (μ a)]

section
variable [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] [∀ a, Finite (ι' a)] [∀ a, Finite (κ' a)] [∀ a, Finite (μ a)]
  {A : ∀ a, Matrix (ι a) (κ a) (R a)} {B : ∀ a, Matrix (ι a) (κ' a) (R a)} {C : ∀ a, Matrix (ι' a) (κ a) (R a)}
  {D : ∀ a, Matrix (ι' a) (κ' a) (R a)}

@[ptime] theorem PTime.matrixMap {f : ∀ a, R a → S a} (hκ : Listed e κ) (hA : PTime e A)
    (hf : PTime (ext e R) fun p => f p.1 p.2) : PTime e fun a => (A a).map (f a) :=
  have := hA.rows.listed
  PTime.matrixOf (f := fun a i j => f a (A a i j)) (by polytime)
@[ptime] protected theorem PTime.fromRows (hA : PTime e A) (hC : PTime e C) : PTime e fun a => (A a).fromRows (C a) :=
  hA.rows.sumElimTable hC.rows
@[ptime] protected theorem PTime.fromCols (hA : PTime e A) (hB : PTime e B) : PTime e fun a => (A a).fromCols (B a) :=
  PTime.matrixOf (f := fun a i => Sum.elim (A a i) (B a i)) (.lam hA.rows.listed (hA.rows.unlam.sumElimTable hB.rows.unlam))
@[ptime] protected theorem PTime.fromBlocks (hA : PTime e A) (hB : PTime e B) (hC : PTime e C) (hD : PTime e D) :
    PTime e fun a => Matrix.fromBlocks (A a) (B a) (C a) (D a) := (hA.fromCols hB).fromRows (hC.fromCols hD)

variable [∀ a, CommRing (R a)]

@[ptime] protected theorem PTime.kronecker (h : PMul e R) (hκ : Listed e κ) (hκ' : Listed e κ') (hA : PTime e A)
    (hD : PTime e D) : PTime e fun a => Matrix.kroneckerMap (· * ·) (A a) (D a) :=
  have := hA.rows.listed
  have := hD.rows.listed
  PTime.matrixOf (f := fun a (i : ι a × ι' a) (j : κ a × κ' a) => A a i.1 j.1 * D a i.2 j.2) (by polytime)
@[ptime] protected theorem PTime.vecMulVec {x : ∀ a, ι a → R a} {y : ∀ a, κ a → R a} (h : PMul e R) (hx : PTime e x)
    (hy : PTime e y) : PTime e fun a => Matrix.vecMulVec (x a) (y a) :=
  have := hx.listed
  have := hy.listed
  PTime.matrixOf (f := fun a i j => x a i * y a j) (by polytime)
@[ptime] protected theorem PTime.blockDiagonal [∀ a, DecidableEq (μ a)] {M : ∀ a, μ a → Matrix (ι a) (κ a) (R a)}
    (h : PAdd e R) (hι : Listed e ι) (hκ : Listed e κ) (hM : PTime e M) : PTime e fun a => Matrix.blockDiagonal (M a) :=
  have := hM.listed
  PTime.matrixOf (f := fun a (i : ι a × μ a) (j : κ a × μ a) => if i.2 = j.2 then M a i.2 i.1 j.1 else 0) (by polytime)
@[ptime] theorem PTime.matrixSingle [∀ a, DecidableEq (ι a)] [∀ a, DecidableEq (κ a)] {i : ∀ a, ι a} {j : ∀ a, κ a}
    {c : ∀ a, R a} (h : PAdd e R) (hι : Listed e ι) (hκ : Listed e κ) (hi : PTime e i) (hj : PTime e j) (hc : PTime e c) :
    PTime e fun a => Matrix.single (i a) (j a) (c a) :=
  PTime.matrixOf (f := fun a i' j' => if i a = i' ∧ j a = j' then c a else 0) (by polytime)
end

@[polytime] theorem PTime.matrixListProd [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, CommRing (R a)]
    {l : ∀ a, List (Matrix (ι a) (ι a) (R a))} (h : PAdd e R) (h' : PMul e R) (hι : Listed e ι) (hl : PTime e l) :
    PTime e fun a => (l a).prod :=
  (PTime.foldl (f := fun _ x y => x * y) (.matrix hι hι h.bounded) hl (.matrixOne h h' hι) (by polytime)).congr fun _ =>
    List.prod_eq_foldl

end Complexity
