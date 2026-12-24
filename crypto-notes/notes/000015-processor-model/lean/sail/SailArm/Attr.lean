import Lean
open Lean Meta
/-- normal forms of the values that Sail's functions compute -/
register_simp_attr sail_simp
namespace SailArm
initialize specExt : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun m (f, t) => m.insert f (t :: (m.find? f).getD []) }
/-- The function that a rule speaks of: it ends in WP (f ..) σ Q E, or in f .. σ = .ok v τ. -/
def specHead (ty : Expr) : MetaM (Option Name) := forallTelescope ty fun _ c => do
  if c.isAppOfArity `SailArm.WP 5 then return (c.getArg! 1).getAppFn.constName?
  if let some (_, l, _) := c.eq? then return l.getAppFn.constName?
  return none
initialize registerBuiltinAttribute {
  name := `sail_spec, descr := "a rule for a function of Sail"
  add := fun n _ k => MetaM.run' do
    let some f ← specHead (← getConstInfo n).type | throwError "not a rule"
    specExt.add (f, n) k }
end SailArm
