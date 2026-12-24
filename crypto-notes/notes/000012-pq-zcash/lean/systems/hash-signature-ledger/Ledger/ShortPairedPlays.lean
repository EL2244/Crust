import Ledger.BoundCounters
import Ledger.PairedMoveRules
import Ledger.TermCode
/-! A paired adversary whose plays are short -/
namespace PrunedLedger
open Hide
/-- other accounts, payees, caps, inputs and kinds; an early opening; a stop would output false -/
def pairsStop : Adv2 2 :=
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 30)], .addr 1 2, 10, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
    else (0, ⟨[], [(.addr 0 1, 30)], .addr 1 5, 10, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)) fun
  | .words _ => .move (.opn 0 (some fun _ => 0) 0) fun _ => .move (.release 0 [] 0 1) fun
    | .form Y _ =>
      .move (.plan fun s => if s then (1, ⟨[(2, .change 0 1)], [], .word 8, 19, 2, -10, 78, [], 9, []⟩, .fresh 1)
        else (0, ⟨[], [(.addr 1 0, 4)], .addr 0 2, 6, 3, -10, 78, [], 8, []⟩, .fresh 1)) fun _ =>
      .move (.release 1 [[Y]] 1 2) fun | .form .. => .out true | _ => .out false
    | _ => .out false
  | _ => .out false
theorem pairsStop_run : ∀ s, gameR ToySizeRuns.P ToySizeRuns.S (envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a)
    (pairsStop.side ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩ = true := by decide +kernel
theorem pairsStop_keeps (s) : pairsStop.Keeps Past.Admitted s ⟨[], [], [], false⟩ := by
  cases s <;>
  · refine ⟨?_, fun r => ?_⟩; swap
    cases r <;> try trivial
    refine ⟨?_, fun _ => ⟨?_, fun r => ?_⟩⟩; rotate_left 2
    cases r <;> try trivial
    refine ⟨?_, fun _ => ⟨?_, fun r => by cases r <;> trivial⟩⟩
    all_goals simp [Past.Admitted, Past.Ok, Past.Valid, Pair.move, Past.after, Past.payee, nameOf, NoteName.at]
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
  if t0.isAppOfArity ``Fit 2 then
    match ← spine 200 t0.appArg! with
    | some (f, x, c) => split (fun z => mkApp t0.appFn! (f z)) x c
    | none => g.assign (← mkEqRefl (mkConst ``true)); replaceMainGoal []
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
theorem short0 : Short 99999 (play ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P false)) 60 := by repeat sstep
theorem short0' : Short 99999 (play' ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P false)) 60 := by repeat sstep
theorem short1 : Short 99999 (play ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P true)) 60 := by repeat sstep
theorem short1' : Short 99999 (play' ToySizeRuns.P ToySizeRuns.S (pairsStop.side ToySizeRuns.P true)) 60 := by repeat sstep
end PrunedLedger
