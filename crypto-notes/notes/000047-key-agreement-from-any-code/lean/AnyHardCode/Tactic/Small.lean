import AnyHardCode.Tactic.Efficient
import AnyHardCode.Tactic.Size

/-! # The attribute `@[small k]`

Marking a line or a derivation `S.foo` with it states and proves the theorem `foo.small`: in every setting, it has the size
of `Õ(h^k)` objects, and if it is a derivation then it has `Õ(1)` rounds. An object has `Õ(h^4)` bits, and `h = 2^logH`. -/

namespace AnyHardCode.Tactic
open Lean Meta Elab

/-- States and proves `name.small`, and makes it a rule of `size`. -/
def deriveSmall (name : Name) (k : Nat) : TermElabM Unit := withCurrHeartbeats do
  withLocalDecl `c .implicit Nat.mkType fun c => withLocalDecl `α .implicit (.sort 1) fun α => do
  withLocalDeclD `a α fun a => do withFamilies a (← instantiateForall (← getConstVal name).type #[c]) fun xs => do
    let value := mkAppN (.app (.const name []) c) (xs.map (.app · a))
    let logH ← mkAppM `AnyHardCode.Setting.logH #[.app xs[0]! a]
    let goal ← mkAppM (predicate (← whnfR (← inferType value)) ++ `Small)
      (← #[logH, value, mkNatMul (mkNatLit (k + 4)) logH].mapM (mkLambdaFVars #[a] ·))
    let main ← mkFreshExprSyntheticOpaqueMVar goal
    try Term.withDeclName (name ++ `small) <| run [`size] #[] Size.bound main.mvarId!
    catch e => logError m!"{name}: {e.toMessageData}"; main.mvarId!.admit
    addDecl <| .thmDecl
      { name := name ++ `small, levelParams := [], type := ← mkForallFVars (#[α, c] ++ xs) goal
        value := ShareCommon.shareCommon' (← mkLambdaFVars (#[α, c] ++ xs) (← instantiateMVars main)) }
  Term.applyAttributes (name ++ `small) #[{ name := `size, stx := ← `(attr| size) }]

/-- Bounds the size of a line or a derivation by `Õ(h^k)` objects. -/
syntax (name := small) "small " num : attr

initialize registerBuiltinAttribute {
  name := `small
  descr := "proves a bound on the size of a line or a derivation"
  add := fun name stx _ => (deriveSmall name stx[1].toNat).run'.run' }

end AnyHardCode.Tactic
