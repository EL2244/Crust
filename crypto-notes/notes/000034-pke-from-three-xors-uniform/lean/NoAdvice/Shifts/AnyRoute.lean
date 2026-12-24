import ThreeXors.IndependentFactors.Shifts.Reduction.InvarianceFromHintProblem
import Lean.Elab.Command

/-! # The identities hold for every choice of summands

At each position, the reduction of Three XORs splits the polynomial that it owes among the error terms. There this
choice, `route`, is made by the axiom of choice, so nothing can be said about its running time. But the proofs use only
two properties of it. The command below therefore repeats them, unchanged, with a variable ρ that has these properties
in the place of `route`. A declaration `Shift.Maps.seed` becomes `Routed.Maps.seed ρ`, and the kernel checks the result.

This is the paper's remark before Lemma 19.4, that all the statements for circuits hold for its choice of the maps. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical

/-- A way to split polynomials among the error terms in a set s, which succeeds whenever that is possible. -/
structure Route (S : Engine) : Type where
  split : Finset S.Ent → S.P → S.Ent → S.P
  mem : ∀ s f x, split s f x ∈ S.Sp x
  sum : ∀ s f, f ∈ ⨆ x ∈ s, (S.Sp x).map (S.emb x) → ∑ x ∈ s, S.emb x (split s f x) = f

instance (S : Engine) : Inhabited (Route S) :=
  ⟨fun s => route s S.Sp S.emb, fun s => route_mem s S.Sp S.emb, fun _ _ => sum_route⟩

/-- A route for every instance of the reduction. -/
abbrev Routes : Type 1 := ∀ S, Route S

section Command
open Lean Elab Command

/-- The name of the version with a variable route. -/
def routedName (n : Lean.Name) : Lean.Name :=
  `NoAdvice.Shifts.Routed ++ ((privateToUserName? n).getD n).replacePrefix `Pke.IndependentFactors.Shift .anonymous

/-- Declares the version of n with a variable route, if n depends on `route`, and says whether it does. -/
partial def generalize (n : Lean.Name) : StateT (Std.HashMap Lean.Name Bool) CoreM Bool := do
  if let some known := (← get)[n]? then return known
  if [``route, ``route_mem, ``sum_route].contains n then return true
  let env ← getEnv
  if env.contains (routedName n) then return true
  modify (·.insert n false)
  let some idx := env.getModuleIdxFor? n | return false
  unless (`ThreeXors.IndependentFactors.Shifts).isPrefixOf env.header.moduleNames[idx.toNat]! do return false
  let info ← getConstInfo n
  let some value := info.value? (allowOpaque := true) | return false
  let changed ← (info.type.getUsedConstants ++ value.getUsedConstants).filterM generalize
  if changed.isEmpty then return false
  let ρ : Expr := .fvar ⟨`ρ⟩
  -- The three constants have the arguments D, M, M', four instances, s, `S.Sp` and `S.emb`.
  let field (f : Lean.Name) (t : Expr) : Expr :=
    let S := (t.getArg! 8).eta.appArg!
    mkApp3 (.const f []) S (.app ρ S) (t.getArg! 7)
  let close (t : Expr) : Expr := (t.replace fun t =>
    if t.isAppOfArity ``DFunLike.coe 5 && t.appArg!.isAppOfArity ``route 10 then field ``Route.split t.appArg!
    else if t.isAppOfArity ``route_mem 10 then field ``Route.mem t
    else if t.isAppOfArity ``sum_route 10 then field ``Route.sum t
    else if let .const c us := t then
      if changed.contains c then some (.app (.const (routedName c) us) ρ) else none
    else none).abstract #[ρ]
  let header : ConstantVal :=
    ⟨routedName n, info.levelParams, .forallE `ρ (.const ``Routes []) (close info.type) .default⟩
  let value := Expr.lam `ρ (.const ``Routes []) (close value) .default
  match info with
  | .defnInfo d => addDecl (.defnDecl { d with toConstantVal := header, value, all := [header.name] })
  | _ => addDecl (.thmDecl { toConstantVal := header, value })
  enableRealizationsForConst header.name
  modify (·.insert n true)
  return true

/-- Declares the given theorems, and all that they depend on, for a variable route. -/
elab "for_any_route" names:(ppSpace colGt ident)+ : command => liftCoreM do
  discard <| StateT.run (s := {}) <| names.forM fun n => do
    unless ← generalize (← resolveGlobalConstNoOverload n) do throwErrorAt n "this does not depend on the route"

end Command

-- The output of the reduction has the law of the noise, computed from the shown tables.
for_any_route Shift.Maps.law_outputAt
-- After a change of coins the shown tables are sums of parts, and each part depends only on keys of higher rank.
for_any_route Shift.Maps.law_shown Shift.Maps.Keys.shown_eq Shift.Maps.Keys.msg_mem Shift.Maps.Keys.entry_dep
  Shift.Maps.Keys.lanes_dep Shift.Maps.Keys.lane_runs

end NoAdvice.Shifts
