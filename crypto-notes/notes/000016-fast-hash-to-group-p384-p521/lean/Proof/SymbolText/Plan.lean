import NistP.Edge.Texts
import NistP.Edge.QuietFind
import NistP.Edge.QuietSound
/-! # Plans for the claims on branches and addresses

`quiet_plan K for P, [entries], [far]` searches a plan `K` for the entries of the program `P` and proves
`K.quiet`: the entries are quiet if the functions `far` are tame. The kernel checks the plan, in pieces of a bounded number
of nodes. -/
namespace Symbol.Twin
open NistP.Edge NistP.Edge.Q Lean Elab Command

deriving instance ToExpr for Lay
deriving instance ToExpr for T
deriving instance ToExpr for Sig
deriving instance ToExpr for Plan

partial def nodes : Code → Nat
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .ret a | .load _ a | .probe _ a | .alloca a => nodes a + 1
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .seq a b | .loop a b | .arg a b | .scope _ a _ b | .store _ a b | .call a b => nodes a + nodes b + 1
  | .ite a b c | .copy _ a b c | .fill a b c => nodes a + nodes b + nodes c + 1
  | .apart a b c d => nodes a + nodes b + nodes c + nodes d + 1
  | _ => 1

elab "quiet_plan " k:ident " for " p:ident ", " "[" es:str,* "]" ", " "[" far:str,* "]" : command => do
  let P ← liftCoreM (programOf (← liftCoreM (realizeGlobalConstNoOverload p)))
  let es := es.getElems.toList.map (·.getString)
  let far := far.getElems.toList.map (·.getString)
  let (K, refused) := find P far [] (fun _ _ => none) (es.map (·, [])) []
  unless refused.isEmpty do throwError "refused: {refused}"
  liftCoreM (addDef ((← getCurrNamespace) ++ k.getId) (mkConst ``Plan) (toExpr K) (compile := false))
  let mut cuts := #[0]
  let mut size := 0
  for ((f, F), i) in P.funcs.zipIdx do
    size := size + nodes F.body * ((K.sigs.lookup (key f)).getD []).length
    if size > 15000 || i + 1 == P.funcs.length then cuts := cuts.push (i + 1); size := 0
  let mut proof ← `(by decide +kernel)
  for (a, b) in (cuts.zip (cuts.extract 1)).reverse do
    let h := mkIdent (k.getId ++ Name.mkSimple s!"piece{a}")
    elabCommand (← `(theorem $h : ((Program.funcs $p |>.drop $(quote a)).take $(quote (b - a))).all (Plan.covers $p $k) = true := by decide +kernel))
    proof ← `(piece $(quote (b - a)) $h $proof)
  let all := mkIdent (k.getId ++ `covered)
  elabCommand (← `(theorem $all : (Program.funcs $p |>.drop 0).all (Plan.covers $p $k) = true := $proof))
  elabCommand (← `(theorem $(mkIdent (k.getId ++ `quiet)) {X : Outside} (h : Tame X $(quote far) []) :
    ∀ e ∈ ($(quote es)).map (·, ([] : List Nat)), Quiet $p X e.1 e.2 $(quote far) := quiet_pieces (K := $k) h $all (by decide +kernel)))

end Symbol.Twin
