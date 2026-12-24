import DeterminantPCP.Verifier.Tests
import DeterminantPCP.Directions.Explicit
import Shared.Complexity.PolyTime.Machine.Turing

/-!
# The verifier is explicit

Each test has polynomially many choices of coins, and its constraint is easy to compute from them. The field is fixed, so
whatever depends only on a constant number of its elements is looked up in a table.
-/

noncomputable section

namespace DeterminantPCP.Verifier

open Complexity QuadraticConstraint

variable {F : Type} [Field F] [Fintype F] [Coded F] {α : Type} {e : α → Tree}

@[local ptime] theorem ptime_multiple {c : α → F} (b : Fin 4) (hc : PTime e c) : PTime e fun a => multiple (c a) b :=
  PTime.table (multiple · b) hc

@[local ptime] theorem ptime_leftSide {P : α → Fin 5 → F} (hP : PTime e P) : PTime e fun a => leftSide (P a) :=
  PTime.table leftSide hP

@[local ptime] theorem ptime_lagrangeCoeff {d : ℕ} {t : α → Fin (d + 1) → F} {i : α → Fin (d + 1)} (ht : PTime e t)
    (hi : PTime e i) : PTime e fun a => lagrangeCoeff (t a) (i a) :=
  PTime.table (Function.uncurry lagrangeCoeff) (x := fun a => (t a, i a)) (by polytime)

theorem explicit_offsets {d : ℕ} (large : d + 2 ≤ Fintype.card F) : Explicit e fun _ => offsets F d := by
  have : Nonempty {t : Fin (d + 1) → F // IsOffsets t} := let ⟨t, ht⟩ := exists_offsets large; ⟨t, ht⟩
  exact ((Explicit.uniform (.const {t : Fin (d + 1) → F // IsOffsets t})).map (f := fun _ t => t.val)
    (by polytime)).congr fun _ => (unif_cond_eq_law IsOffsets).symm

variable {κ ρ : α → Type} [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] [∀ a, Fintype (ρ a)] [∀ a, Coded (ρ a)]
  (hκ : Listed e κ) (hρ : Listed e ρ)
  (triples : Listed e fun a => Fin 3 → κ a → F) (vectors : Listed e fun a => ρ a → F)
  {H : ∀ a, Law (κ a → F)} {I : ∀ a, Identity F (κ a → F) (ρ a)}
include triples vectors

theorem explicit_consistency (b : Fin 3) : Explicit e fun a => (consistency b : Test F (κ a → F) (ρ a)) :=
  have nonempty (a) : Nonempty (Place F (κ a → F) (ρ a) × Place F (κ a → F) (ρ a)) := ⟨0⟩
  .map (.uniform (by polytime)) (by polytime)

theorem explicit_homogeneity : Explicit e fun a => (homogeneity : Test F (κ a → F) (ρ a)) :=
  .map (.uniform (by polytime)) (by polytime)

include hρ

theorem explicit_additivity : Explicit e fun a => (additivity : Test F (κ a → F) (ρ a)) :=
  .map (.uniform (by polytime)) (by polytime)

theorem explicit_vanishing (hP : PTime e fun a => (I a).P) (hZ : PTime e fun a => (I a).Z) :
    Explicit e fun a => vanishing (I a) :=
  .map (.uniform (by polytime)) (by polytime)

include hκ

theorem explicit_degree (large : 11 ≤ Fintype.card F) (hH : Explicit e H) (b : Fin 4) :
    Explicit e fun a => (degree (H a) b : Test F (κ a → F) (ρ a)) := by
  have lines : Explicit e fun a => (testDirections (H a) : Law (Place F (κ a → F) (ρ a))) :=
    .map (.pi fun _ => hH) (by polytime)
  refine .map ((lines.prod (explicit_offsets large)).prod (.uniform (by polytime))) ?_
  have scale (a) (t : F) (h : Place F (κ a → F) (ρ a)) : t • h = (fun b => t • h.1 b, t • h.2) := rfl
  simp only [predicted, scale]
  polytime

theorem explicit_verifier (large : 11 ≤ Fintype.card F) (hH : Explicit e H) (hP : PTime e fun a => (I a).P)
    (hZ : PTime e fun a => (I a).Z) : Explicit e fun a => verifier (I a) (H a) :=
  .mixture fun
    | 0 => explicit_consistency triples vectors 0
    | 1 => explicit_consistency triples vectors 1
    | 2 => explicit_consistency triples vectors 2
    | 3 => explicit_additivity hρ triples vectors
    | 4 => explicit_homogeneity triples vectors
    | 5 => explicit_degree hκ hρ triples vectors large hH 0
    | 6 => explicit_degree hκ hρ triples vectors large hH 3
    | 7 => explicit_vanishing hρ triples vectors hP hZ

end DeterminantPCP.Verifier
