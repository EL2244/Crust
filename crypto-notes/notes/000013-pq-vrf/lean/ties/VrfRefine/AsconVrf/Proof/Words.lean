import VrfRefine.AsconVrf.Statement
import Vrf.Vole.Gadget.Main
/-! # The crate's tables as lists of words -/
noncomputable section
namespace VrfRefine.AsconVrf
open Aeneas Aeneas.Std Rust ascon_vrf Vrf.Vole Vrf.Symmetric.Coded
open lean.params lean.crt.tables

def liftsOf : Params → List U128 | .Recommended => RECOMMENDED_LIFT.val | .Fast => FAST_LIFT.val | .Slow => SLOW_LIFT.val
def modulusOf : Params → U128 | .Recommended => RECOMMENDED_MODULUS | .Fast => FAST_MODULUS | .Slow => SLOW_MODULUS
def treesOf : Params → List U128
  | .Recommended => RECOMMENDED_TREE_WEIGHTS.val | .Fast => FAST_TREE_WEIGHTS.val | .Slow => SLOW_TREE_WEIGHTS.val
def formsOf : Params → Array U128 312#usize
  | .Recommended => RECOMMENDED_CHALLENGE_FORMS | .Fast => FAST_CHALLENGE_FORMS | .Slow => SLOW_CHALLENGE_FORMS
def weightsOf : Params → Array U128 312#usize
  | .Recommended => RECOMMENDED_PRODUCT_WEIGHTS | .Fast => FAST_PRODUCT_WEIGHTS | .Slow => SLOW_PRODUCT_WEIGHTS
abbrev depths (s : Size) : Fin s.τ → ℕ := Crt.depth s.τ s.b
/-- Tree i has 2 d - 1 weights, for its depth d. -/
def tableWords (p : Params) : Crt.Words where
  lift := nats (liftsOf p)
  modulus := (modulusOf p).val
  tree := List.ofFn fun i => ((nats (treesOf p)).drop (2 * Crt.start (fun i => depths (size p) i - 1 + 1) i - i)).take
    (2 * depths (size p) i - 1)
  f := nats MASK_FORMS.val
  g := nats (formsOf p).val
  weight := nats (weightsOf p).val
def moduliOf : Size → List ℕ
  | .recommended => [8219, 8231, 8245, 8275, 4105, 4119, 4129, 4147, 4149]
  | .fast => [515, 529, 535, 539, 545, 283, 285, 299, 301, 313, 319, 333, 351, 355]
  | .slow => [65579, 65581, 65593, 65599, 32771, 32785, 32791]
abbrev mods (s : Size) : Fin s.τ → ℕ := fun i => (moduliOf s).getD i 0
theorem moduli_eq (s : Size) : Crt.moduli (List.ofFn (depths s)) = moduliOf s := by
  have := Crt.moduli_sets
  simp only [Crt.sets, List.map_cons, List.cons.injEq] at this
  cases s
  exacts [this.1, this.2.1, this.2.2.1]
theorem fits_mods (s : Size) : Crt.fits (depths s) (mods s) := by
  have := (Crt.fits_sets (s.τ, s.b) (by cases s <;> decide)).1
  rwa [moduli_eq] at this
set_option maxRecDepth 100000 in
theorem check_masks : Crt.Words.checkF (nats MASK_FORMS.val) := by decide +kernel
set_option maxRecDepth 100000 in
theorem forms_lt : ∀ p ∈ [Params.Recommended, .Fast, .Slow], ∀ w ∈ nats (formsOf p).val, w < 2 ^ (size p).b := by decide +kernel
end VrfRefine.AsconVrf
