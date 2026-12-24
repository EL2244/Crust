import PrunedLedger.MergeCreditToy
import Ledger.PlaySizeBounds
/-! A small adversary that meets the counters -/
namespace PrunedLedger.M.ToyReleases
open PrunedLedger.ToySizeRuns Hide
/-- an Eo plan, its release and one step -/
def tiny : AdvStep 2 := .move (depositPair 7) ⟨[], []⟩ [] fun o => .move (.release 0 [] 0 1) ⟨[], []⟩ (anCalls T H []) fun
  | .form .. => .put r (.step (.node 0 [] [] 0)) [(.it, [0, 0])] fun b => .out (b.outs.length = 1)
  | _ => .out false
theorem tiny_run : ∀ s, realStep PR T S 1 Z (fun _ v _ _ => v) tiny s ω = true := by decide +kernel
open Lean Elab Tactic Meta in
/-- the outermost stuck case on a Decidable or Bool, with its context -/
def spine : Nat → Expr → MetaM (Option ((Expr → Expr) × Expr × Name))
  | 0, _ => pure none
  | n + 1, e => do
    let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
    let args := e.getAppArgs
    match e.getAppFn with
    | .proj s i x => return (← spine n x).map fun (f, r) => (fun z => mkAppN (.proj s i (f z)) args, r)
    | g@(.const c _) =>
      let some (.recInfo r) := (← getEnv).find? c | return none
      let j := r.getMajorIdx
      if j ≥ args.size then return none
      if c == ``Decidable.rec || c == ``Bool.rec then return some (fun z => mkAppN g (args.set! j z), args[j]!, c)
      return (← spine n args[j]!).map fun (f, r) => (fun z => mkAppN g (args.set! j (f z)), r)
    | _ => return none
theorem decAll {p : Prop} {m : Decidable p → Prop} (a : ∀ h, m (isFalse h)) (b : ∀ h, m (isTrue h)) : ∀ d, m d
  | isFalse h => a h | isTrue h => b h
theorem boolAll {m : Bool → Prop} (a : m false) (b : m true) : ∀ d, m d | false => a | true => b
open Lean Elab Tactic Meta in
/-- builds one step of the proof term; the kernel checks it at the end -/
elab "sstep" : tactic => withMainContext do
  let g ← getMainGoal
  let t0 := (← instantiateMVars (← g.getType)).headBeta
  let split (f : Expr → Expr) (x : Expr) (c : Name) : TacticM Unit := do
    if c == ``Bool.rec then
      let mo ← withLocalDeclD `z (mkConst ``Bool) fun z => mkLambdaFVars #[z] (f z)
      let a ← mkFreshExprSyntheticOpaqueMVar (f (mkConst ``false)); let b ← mkFreshExprSyntheticOpaqueMVar (f (mkConst ``true))
      g.assign (mkApp4 (mkConst ``boolAll) mo a b x); replaceMainGoal [a.mvarId!, b.mvarId!]
    else
      let ty ← whnfD (← inferType x); let p := ty.appArg!
      let mo ← withLocalDeclD `z ty fun z => mkLambdaFVars #[z] (f z)
      let a ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `h (mkNot p) fun h => mkForallFVars #[h] (f (mkApp2 (mkConst ``isFalse) p h)))
      let b ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `h p fun h => mkForallFVars #[h] (f (mkApp2 (mkConst ``isTrue) p h)))
      g.assign (mkApp5 (mkConst ``decAll) p mo a b x); replaceMainGoal [a.mvarId!, b.mvarId!]
  if t0.isForall then replaceMainGoal [(← g.intro1).2] else
  if t0.isAppOfArity ``LE.le 4 then
    g.assign (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) t0.appFn!.appArg! t0.appArg! (← mkEqRefl (mkConst ``true)))
    replaceMainGoal []
  else
  let t ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) t0)
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); replaceMainGoal [] else
  if t.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar t.appFn!.appArg!; let b ← mkFreshExprSyntheticOpaqueMVar t.appArg!
    g.assign (mkApp4 (mkConst ``And.intro) t.appFn!.appArg! t.appArg! a b); replaceMainGoal [a.mvarId!, b.mvarId!]
  else match ← spine 200 t with
    | some (f, x, c) => split f x c
    | none => throwError "stuck"
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem small_ff : Small (playStep PR T S 1 Z false tiny false) 99999 := by repeat sstep
theorem small_ft : Small (playStep PR T S 1 Z false tiny true) 99999 := by repeat sstep
theorem small_tf : Small (playStep PR T S 1 Z true tiny false) 99999 := by repeat sstep
theorem small_tt : Small (playStep PR T S 1 Z true tiny true) 99999 := by repeat sstep
theorem smallB_f : Small (playB PR T S 1 Z tiny false) 99999 := by repeat sstep
theorem smallB_t : Small (playB PR T S 1 Z tiny true) 99999 := by repeat sstep
end PrunedLedger.M.ToyReleases
