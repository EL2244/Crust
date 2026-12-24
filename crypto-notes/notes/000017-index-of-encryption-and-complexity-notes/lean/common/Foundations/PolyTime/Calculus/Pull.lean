import Foundations.PolyTime.Calculus.Tactic

/-! Transport of a fact along a map of parameters built from pairs and projections. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {ι : α → Type} [∀ a, Coded (ι a)]

theorem PTree.ext_mk {φ : α' → Σ a, ι a} (h : PTree e' fun a => e (φ a).1) (h' : PTime e' fun a => (φ a).2) :
    PTree e' fun a => ext e ι (φ a) := h.node h'

theorem PTree.sub_mk {c : α → Prop} {φ : α' → {a // c a}} (h : PTree e' fun a => e (φ a).1) :
    PTree e' fun a => sub e c (φ a) := h

/-- Shows that the code of a point of extended or restricted parameters is computed from its components. -/
macro (name := ptreeTac) (priority := low) "ptree" : tactic => `(tactic| ptime [PTree.self, PTree.ext_mk, PTree.sub_mk])

open Lean Meta Elab Term in
/-- The notation `h ⟪φ⟫` stands for `h.pull φ (by ptree)`; the expected type determines the new parameters. -/
elab:max (name := pullTerm) (priority := low) h:term:max noWs "⟪" φ:term "⟫" : term <= ty => do
  let code ← (← instantiateMVars ty).consumeMData.headBeta.getAppArgs.findSomeM? fun x => do
    let .forallE _ d b _ ← whnfR (← inferType x) | return none
    return if b.isConstOf ``Tree then some (d, x) else none
  let some (dom, code) := code | throwError "the expected type names no parameters{indentExpr ty}"
  elabTermEnsuringType
    (← `(($h).pull (α' := $(← exprToSyntax dom)) (e' := $(← exprToSyntax code)) $φ (by ptree))) ty

end Unif

-- Where `Pke` is open, these take precedence over the shared library's notations of the same form.
attribute [scoped tactic_parser high] Unif.ptreeTac
attribute [scoped term_parser high] Unif.pullTerm

end Pke
