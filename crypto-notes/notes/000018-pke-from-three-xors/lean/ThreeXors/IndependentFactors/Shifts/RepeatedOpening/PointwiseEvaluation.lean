import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PolynomialsInSymbols

/-! # Polynomials are evaluated point by point

Lemma 23.2(g). Each bit of the value of a polynomial depends on only one bit of the table of each symbol. So a hybrid
can replace the table of one symbol with no loss in size, however large the polynomial is. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

variable {X N : Type}

/-- The value at a point depends only on the values of the symbols at that point. -/
theorem eval_apply (val : N → Table X) (f : Poly X N) (x : X → F2) :
    eval val f x = eval₂ (Pi.evalRingHom _ x) (fun ν => val ν x) f :=
  (eval₂_comp_left (Pi.evalRingHom (fun _ => F2) x) (RingHom.id _) val f).trans (by rfl)

variable [Fintype X] [DecidableEq N]

/-- **Lemma 23.2(g).** The value of a polynomial is 1-local in the table of each symbol. -/
@[fun_prop] theorem isShift_eval_update (val : N → Table X) (ν : N) (f : Poly X N) :
    IsShift fun a => eval (Function.update val ν a) f := .pi fun x => by
  simpa only [eval_apply, Function.apply_update (fun _ (t : Table X) => t x)] using
    (IsShift.of_F2 fun b => eval₂ (Pi.evalRingHom _ x) (Function.update (fun ν => val ν x) ν b) f).comp
      (IsShift.apply (δ := fun _ => F2) x)

end Pke.IndependentFactors
