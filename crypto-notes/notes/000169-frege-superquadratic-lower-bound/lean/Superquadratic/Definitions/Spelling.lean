import Mathlib
import Shared.ProofSystems.Frege.Basic
/-!
# Writing some connectives with others

A system whose language lacks ∧ or ∨ proves a DNF in translation.
-/
namespace Superquadratic
open ProofSystems.Frege

/-- A formula for each connective that uses no argument twice, such as ¬p → q for p ∨ q. -/
structure Spelling where
  not : Formula Unit
  (and or imp : Formula (Fin 2))
  once : not.vars.Nodup ∧ and.vars.Nodup ∧ or.vars.Nodup ∧ imp.vars.Nodup
  eval_not : ∀ x, not.eval x = !x ()
  eval_and : ∀ x, and.eval x = (x 0 && x 1)
  eval_or : ∀ x, or.eval x = (x 0 || x 1)
  eval_imp : ∀ x, imp.eval x = (!x 0 || x 1)

/-- Replaces every connective by its formula. -/
def Spelling.apply {V : Type} (σ : Spelling) : Formula V → Formula V
  | .var v => .var v
  | .const c => .const c
  | .not A => σ.not.subst fun _ => σ.apply A
  | .and A B => σ.and.subst ![σ.apply A, σ.apply B]
  | .or A B => σ.or.subst ![σ.apply A, σ.apply B]
  | .imp A B => σ.imp.subst ![σ.apply A, σ.apply B]

end Superquadratic
