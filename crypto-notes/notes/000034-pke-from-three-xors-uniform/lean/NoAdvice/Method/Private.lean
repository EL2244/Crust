import Mathlib

/-! # Reusing private lemmas

Some identities in Three XORs are private to the file that uses them. We need the same identities, so we give them a
name here instead of proving them again. -/

open Lean Elab Command in
/-- `reuse N in M : a b c` lets the private declarations `N.a`, `N.b`, `N.c` of the module M go by their short names
until the end of the current section. -/
elab "reuse " ns:ident " in " mod:ident " : " names:(colGt ident)+ : command => do
  for n in names do
    let full := mkPrivateNameCore mod.getId (ns.getId ++ n.getId)
    unless (← getEnv).contains full do throwErrorAt n "no such private declaration"
    modifyScope fun s => { s with openDecls := .explicit n.getId full :: s.openDecls }
