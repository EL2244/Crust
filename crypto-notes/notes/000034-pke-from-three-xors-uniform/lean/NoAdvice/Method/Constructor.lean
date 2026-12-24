import Mathlib

/-! # Building a structure whose instances are known only from its type -/

open Lean Meta Elab Term in
/-- `mk% ⟨a, b, …⟩` is the anonymous constructor, except that instance arguments are read off the expected type and not
searched for. We use it just after an existential witness has supplied the code of a type. -/
elab "mk% " "⟨" args:term,* "⟩" : term <= type => do
  let type ← whnf type
  let .const name levels := type.getAppFn | throwError "the expected type is not a structure"
  let mk := mkAppN (.const (getStructureCtor (← getEnv) name).name levels) type.getAppArgs
  elabTerm (← `($(← exprToSyntax mk) $(args.getElems)*)) type
