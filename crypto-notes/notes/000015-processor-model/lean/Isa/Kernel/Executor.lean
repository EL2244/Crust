import Isa.Kernel.Eval
import Isa.AbiExtract
import Isa.Kernel.Fast
import Isa.Kernel.Rest
/-! # The symbolic executor and the calling convention, evaluated in the kernel where compiled code would be asked -/
set_option autoImplicit true
namespace Isa.Kernel
open Lean Meta Isa Isa.Sym Core X86

def note (s : String) : IO Unit := do
  if (← IO.getEnv "KX_PROGRESS").isSome then IO.eprintln s

theorem checkEq_of {p : Program} {j : Job} {c : Contract} {fn : Fn} (h : check p j = some (c, fn)) : checkEq p j c fn = true := by
  simp [checkEq, h]

/-- The tables of a program that the executor in the kernel reads (as `x86_trie` makes them), once. -/
unsafe def programTables (p : Name) : M Unit := do
  if (← getEnv).contains (p ++ `trie) then return
  let o ← constValue p
  let v : Program := unsafeCast o
  let ty := mkApp (mkConst ``Trie) (mkConst ``Instr)
  let (t, _) ← quoteValue ty (unsafeCast (Trie.ofList v.code))
  discard <| addPlain (p ++ `trie) ty t
  let code := mkApp (mkConst ``Program.code) (mkConst p)
  let h ← addThm (← mkEq (mkConst (p ++ `trie)) (mkApp2 (mkConst ``Trie.ofList) (mkConst ``Instr) code))
    (← mkEqRefl (mkConst (p ++ `trie)))
  addDecl <| .thmDecl { name := p ++ `trie_eq, levelParams := [], type := ← inferType h, value := h }
  let m := SMem.init v.data
  let cellsTy := mkApp (mkConst ``Trie) (mkApp2 (mkConst ``Prod [0, 0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``SV)
    (mkApp (mkConst ``List [0]) (mkConst ``Nat))) (mkConst ``Bool))
  for b in [0:v.data.length] do
    let (t, _) ← quoteValue cellsTy (unsafeCast ((m.cells.get b).getD .nil))
    discard <| addPlain (p ++ `mem ++ Name.mkSimple s!"block{b}") cellsTy t
  let e ← addPlain (p ++ `mem) (mkConst ``SMem) (memE p v.data.length m)
  let init := mkApp (mkConst ``SMem.init) (mkApp (mkConst ``Program.data) (mkConst p))
  let h ← addThm (← mkEq e init) (← mkEqRefl e)
  addDecl <| .thmDecl { name := p ++ `mem_eq, levelParams := [], type := ← inferType h, value := h }
  -- the meaning of each instruction, computed once
  let msTy := mkApp (mkConst ``Trie) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Mn) (mkConst ``Micro))
  let (ms, _) ← quoteValue msTy (unsafeCast (Trie.meanings (Trie.ofList v.code)))
  discard <| addPlain (p ++ `sems) msTy ms
  let trieC := mkConst (p ++ `trie)
  let h ← addThm (← mkEq (mkConst (p ++ `sems)) (mkApp (mkConst ``Trie.meanings) trieC)) (← mkEqRefl (mkConst (p ++ `sems)))
  addDecl <| .thmDecl { name := p ++ `sems_eq, levelParams := [], type := ← inferType h, value := h }

/-- The tables of a program, for all the modules that import this one. -/
elab "program_tables " p:ident : command => Elab.Command.liftTermElabM do
  M.run (unsafe programTables (← Elab.realizeGlobalConstNoOverloadWithInfo p))

/-- The runs proved in this process: program, job, and the terms of job, contract, function and theorem. -/
initialize runs : IO.Ref (Array (Name × Job × Expr × Expr × Expr × Expr)) ← IO.mkRef #[]

/-- The compiled values of a program and of its table of instructions, once in a process. -/
initialize programs : IO.Ref (NameMap (Program × Trie Instr)) ← IO.mkRef {}

unsafe def programOf (pn : Name) : M (Program × Trie Instr) := do
  if let some x := (← programs.get).find? pn then return x
  let pv ← if (`_kernel).isPrefixOf pn then unsafeCast <$> constValue pn else evalExpr Program (mkConst ``Program) (mkConst pn)
  let x := (pv, Trie.ofList pv.code)
  programs.modify (·.insert pn x)
  return x

def sameByRfl (a b : Expr) : M Expr := do addThm (← mkEq a b) (← mkEqRefl a)

unsafe def rawState (r : Raw) : M Expr := do
  let (q, holes) ← quoteValue (mkConst ``Raw) (unsafeCast r)
  unless holes.isEmpty do throwError "a state holds a proof"
  addValue (← freshName "state") (mkConst ``Raw) q (unsafeCast r)

def reflRaw (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``Raw)) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Raw) x)

def reachE (ctx : Array Expr) (n : Nat) (r : Expr) : Expr := mkAppN (mkConst ``Sym.Reach) (ctx ++ #[mkRawNatLit n, r])

/-- The effort of compiled code to which a step of the executor in the kernel corresponds. -/
def stepEffort : Nat := 200

/-- At least one step and at most `most`, while the effort of compiled code stays within `limit`: the steps, the effort, the state. -/
unsafe def stepsUpTo (g : Cfg) (most limit : Nat) (r : Raw) : IO (Option (Nat × Nat × Raw)) := do
  let mut x := (r.st (unsafeCast ()), r.guard)
  let mut (k, c) := (0, 0)
  while k < most do
    let h0 ← IO.getNumHeartbeats
    let some y ← IO.lazyPure fun _ => stepG g x.1 x.2 | return none
    let d := max stepEffort ((← IO.getNumHeartbeats) - h0)
    if k > 0 && c + d > limit then break
    x := y; k := k + 1; c := c + d
  return some (k, c, x.1.raw x.2)

/-- The statement `q`, to be proved from `h`. -/
def After {p : Prop} (_h : p) (q : Prop) : Prop := q

/-- From step `n` in the state `re` (proof `H`) to step `stop`, in pieces whose size follows what the kernel made of the piece before; the states between
them are written out sharing what did not change (`quoteValue`).  The last state is `last` if that is given.  All terms are closed:
on terms with variables the kernel compares numbers without its arithmetic. -/
unsafe def proveRun (pn : Name) (ctx : Array Expr) (J : Job) (n : Nat) (re H : Expr) (r : Raw) (stop : Nat) (last : Option Expr) :
    M (Expr × Expr) := do
  let (pv, code) ← programOf pn
  let g : Cfg := { J.cfg pv with code }
  let mut (r, re, H, n, ratio) := (r, re, H, n, 400)      -- allocations of the kernel for one of compiled code
  let target := ((← IO.getEnv "KX_PIECE").bind (·.toNat?)).getD 8000000
  while n < stop do
    let some (k, cost, r') ← stepsUpTo g (stop - n) (target / ratio) r | throwError "a step after {n} fails"
    let re' ← match last.filter fun _ => n + k == stop with | some x => pure x | none => rawState r'
    let piece := addThm (reachE ctx (n + k) re') (mkAppN (mkConst ``Reach.stepC) #[ctx[0]!, mkConst (pn ++ `sems), ctx[1]!, ctx[2]!, ctx[3]!,
      mkRawNatLit n, mkRawNatLit k, re, re', mkConst (pn ++ `sems_eq), H, reflRaw re'])
    let some t ← if k ≤ 1 then some <$> piece else bounded piece | ratio := max (4 * ratio) (2 * target / cost); continue
    H := t; r := r'; re := re'; n := n + k
    let kc ← kernelCost.swap 0
    note s!"piece: {k} steps, {kc / 1000}k kernel allocations"
    ratio := max (ratio / 4) (kc / cost) + 1
  return (re, H)

def checkIs (p job c fn : Expr) : MetaM Expr := do
  let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Contract) (mkConst ``Fn)
  mkEq (mkApp2 (mkConst ``Sym.check) p job)
    (mkApp2 (mkConst ``Option.some [0]) ty (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Contract) (mkConst ``Fn) c fn))

unsafe def jobOf (job : Expr) : M Job := do
  alignConsts job
  return unsafeCast (← evalObj (mkConst ``Job) job)

/-- From the last state of a run to its contract and function. -/
unsafe def proveEnd (pn : Name) (ctx : Array Expr) (steps : Nat) (re H c fn : Expr) : M Expr := do
  let (nIn, body) := (mkApp (mkConst ``Fn.nIn) fn, mkApp (mkConst ``Fn.body) fn)
  let goal ← checkIs ctx[2]! ctx[3]! c fn
  let r : Raw := unsafeCast (← constValue re.constName!)
  let long := r.rev.length + r.leaks.length > deepest
  let inParts (e : Expr) (v : Option Expr) : M (Expr × Expr) := do
    let v ← v.getDM (mkFreshExprMVar (← inferType e))
    let h ← mkFreshExprMVar (← mkEq e v)
    withOptions (kernel.budget.set · 8000) (kernelDecide h.mvarId!)
    let v ← instantiateMVars v
    return (v, ← addThm (← mkEq e v) (← instantiateMVars h))
  let wf := mkApp2 (mkConst ``wfBody) nIn body
  let w ← if !fn.constName?.any (`_kernel).isPrefixOf then liftMetaM (proveWf fn) else if long then (·.2) <$> inParts wf (mkConst ``true) else byRfl wf (mkConst ``true)
  let (hc, hd) := (mkConst (pn ++ `trie_eq), mkConst (pn ++ `mem_eq))
  unless long do return ← addThm goal (mkAppN (mkConst ``Reach.checkC) (ctx ++ #[re, c, fn, hc, hd, H, ← mkEqRefl goal.appArg!, w]))
  let some (_, rev) := finishOut (← jobOf ctx[3]!) r (unsafeCast ()) | throwError "the run does not end"
  let revT ← inferType (mkApp (mkConst ``Raw.rev) re)
  let rev ← addValue (← freshName "value") revT (← quoteValue revT (unsafeCast rev)).1 (unsafeCast rev)
  let nArg := mkApp (mkConst ``Job.nArg) ctx[3]!
  let (l, m) ← inParts (← mkAppM ``List.map #[← mkAppOptM ``Prod.snd #[mkConst ``Nat, mkConst ``Stmt], rev]) none
  let (_, b) ← inParts (← mkAppM ``List.reverse #[l]) body
  let (t, pub) ← inParts (mkApp3 (mkConst ``pubBody) (mkApp2 (mkConst ``pubInputs) nArg (mkApp (mkConst ``Job.pub) ctx[3]!)) nArg body) none
  let (_, leaks) ← inParts (← mkAppM ``List.all #[mkApp (mkConst ``Raw.leaks) re, mkApp (mkConst ``Atom.isPub) t]) (mkConst ``true)
  let res ← addThm goal (mkAppN (mkConst ``Reach.checkLong) (ctx ++ #[re, c, fn, rev, l, t, hc, hd, H,
    ← mkEqRefl (← mkAppM ``some #[← mkAppM ``Prod.mk #[mkApp (mkConst ``Fn.outs) fn, rev]]), m, b, ← mkEqRefl nArg, pub, leaks, ← mkEqRefl (← mkAppM ``some #[c]), w]))
  note s!"finish in parts: {steps} steps"
  return res

/-- The effort of a step by what the compiled run allocates: steps on vector registers and calls by contract cost several times as much. -/
unsafe def effortOfStep (pn : Name) (J : Job) : M Nat := do
  let (pv, code) ← programOf pn
  let some r := startT (unsafeCast (← constValue (pn ++ `mem))) pv J | return stepEffort
  let h ← IO.getNumHeartbeats
  discard <| IO.lazyPure fun _ => (runT code pv J J.steps r (unsafeCast ())).isSome
  return max stepEffort (3 * (((← IO.getNumHeartbeats) - h) / (J.steps + 1)) / 2)

/-- Proves `Sym.check p job = some (c, fn)` in the kernel.  A job that has been run in this process is not run again.
A plan leaves the run to other processes, a long one in stretches. -/
unsafe def proveCheck (p job c fn : Expr) : M Expr := do
  let some pn := p.constName? | throwError "the program is not a constant"
  programTables pn
  let (pv, code) ← programOf pn
  let J ← jobOf job
  if let some (_, _, job', c', _, t) := (← runs.get).find? fun x => x.1 == pn && x.2.2.2.2.1 == fn && x.2.1 == J then
    note "the same job as before"
    return mkApp9 (mkConst ``check_same) p job job' c c' fn (← sameByRfl job job') (← sameByRfl c c') t
  let plan ← planning.get
  let data ← constValue (pn ++ `mem)
  let some r0 := startT (unsafeCast data) pv J | throwError "the job does not start"
  let g : Cfg := { J.cfg pv with code }
  let most ← (if · then 1000 else 1) <$> closedParts.get
  let first ← match plan with | some (whole, _) => stepsUpTo g J.steps (most * whole) r0 | none => pure none
  let res ← if let (some (_, leave), some (_, cost, _)) := (plan, first.filter (·.1 == J.steps)) then
      leave (← checkIs p job c fn) (cost + 20000)
    else
      let ctx := #[mkConst (pn ++ `trie), mkConst (pn ++ `mem), p, job]
      let mut re ← rawState r0
      let mut H ← addThm (reachE ctx 0 re) (mkAppN (mkConst ``Reach.startK) (ctx ++ #[re, reflRaw re]))
      if let some (whole, leave) := plan then
        let mut (r, a) := (r0, 0)
        while a < J.steps do
          let some (k, cost, r') ← stepsUpTo g (J.steps - a) whole r | throwError "a step after {a} fails"
          let re' ← rawState r'
          H ← leave (mkApp3 (mkConst ``After) (reachE ctx a re) H (reachE ctx (a + k) re')) cost
          r := r'; re := re'; a := a + k
        addThm (← checkIs p job c fn) (← leave (mkApp3 (mkConst ``After) (reachE ctx J.steps re) H (← checkIs p job c fn)) (J.steps * 20))
      else
        let (last, H') ← proveRun pn ctx J 0 re H r0 J.steps none
        proveEnd pn ctx J.steps last H' c fn
  runs.modify (·.push (pn, J, job, c, fn, res))
  return res

/-- What a plan leaves: a whole run, a stretch of a run, the end of a run. -/
unsafe def runHandler : Handler := fun prove g e => do
  let #[p, j] := e.getAppArgs | return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  if (v.isMVar || v.isApp && v.appArg!.isMVar) && p.isConst then      -- the result is written out first
    if !j.isConst && (← isValue j) then      -- a small job is not given a name when it is written out
      let h ← mkFreshExprMVar (← mkEq (mkApp2 e.getAppFn p (← addValue (← freshName "job") (mkConst ``Job) j (← evalObj (mkConst ``Job) j))) v)
      prove h.mvarId!
      g.assign h
      return true
    unless j.isConst do
      firstArg prove g ty v j (.lam `x (mkConst ``Job) (mkApp2 e.getAppFn p (.bvar 0)) .default)
      return true
    let some (c, f) := Sym.check (← programOf p.constName!).1 (← jobOf j) | return false
    let write (t : Name) (o : Obj) : M Expr := do addValue (← freshName "result") (mkConst t) (← quoteValue (mkConst t) o).1 o
    let (c, f) := (← write ``Contract (unsafeCast c), ← write ``Fn (unsafeCast f))
    unless ← isDefEq v (← checkIs p j c f).appArg! do return false
    g.assign (← proveCheck p j c f)
    return true
  let (``Option.some, #[_, x]) := v.getAppFnArgs | return false
  let (``Prod.mk, #[_, _, c, fn]) := x.getAppFnArgs | return false
  unless p.isConst && j.isConst && c.isConst && fn.isConst do return false
  g.assign (← proveCheck p j c fn)
  return true

unsafe def stretchHandler (g : MVarId) (t : Expr) : M Bool := do
  let (``After, #[a, H, b]) := t.getAppFnArgs | return false
  let (``Sym.Reach, #[tr, mem, p, job, .lit (.natVal n), re]) := a.getAppFnArgs | return false
  let ctx := #[tr, mem, p, job]
  let some pn := p.constName? | return false
  if let (``Sym.Reach, #[_, _, _, _, .lit (.natVal stop), last]) := b.getAppFnArgs then
    discard <| constValue (pn ++ `mem)
    let J ← jobOf job
    g.assign (← proveRun pn ctx J n re H (unsafeCast (← constValue re.constName!)) stop (some last)).2
  else
    let some (_, _, v) := b.eq? | return false
    g.assign (← proveEnd pn ctx n re H v.appArg!.appFn!.appArg! v.appArg!.appArg!)
  return true

unsafe def checkHandler : Handler := fun _ g e => do
  let #[p, j, c, fn] := e.getAppArgs | return false
  let (some _, true, true, true) := (p.constName?, j.isConst, c.isConst, fn.isConst) | return false
  let t ← proveCheck p j c fn
  g.assign (mkApp5 (mkConst ``checkEq_of) p j c fn t)
  return true

unsafe def entryOf (p en : Expr) : M (Option (Program × Entry)) := do
  let (some pn, true) := (p.constName?, en.isConst) | return none
  programTables pn
  alignConsts en
  return some ((← programOf pn).1, unsafeCast (← evalObj (mkConst ``Entry) en))

/-- One residue of an entry, with the jobs written out. -/
unsafe def proveResidue (ctx : Array Expr) (pv : Program) (ev : Entry) (r : Nat) : M Expr := do
  let #[p, en, f1, f2, _] := ctx | throwError "not an entry"
  let jobT := mkConst ``Job
  let jobs := mkApp3 (mkConst ``Entry.jobs) en (← mkAppM ``List.length #[mkApp (mkConst ``Program.data) p]) (natE r)
  let (j1, j2) := ev.jobs pv.data.length r
  let half (proj : Name) (J : Job) (f : Expr) : M (Expr × Expr) := do
    let some (c, _) := Sym.check pv J | throwError "residue {r} is refused"
    let cE ← addValue (← freshName "contract") (mkConst ``Contract) (← quoteValue (mkConst ``Contract) (unsafeCast c)).1 (unsafeCast c)
    let jE ← addValue (← freshName "job") jobT (← quoteValue jobT (unsafeCast J)).1 (unsafeCast J)
    let job := mkApp3 (mkConst proj [0, 0]) jobT jobT jobs
    let t ← proveCheck p jE cE f
    return (cE, mkApp9 (mkConst ``check_same) p job jE cE cE f (← sameByRfl job jE) (← mkEqRefl cE) t)
  let (c1, h1) ← half ``Prod.fst j1 f1
  let (c2, h2) ← half ``Prod.snd j2 f2
  addThm (← mkEq (mkAppN (mkConst ``Entry.checkAt) (ctx.push (natE r))) (mkConst ``Bool.true))
    (mkAppN (mkConst ``checkAt_of) (ctx ++ #[natE r, c1, c2, h1, h2, ← mkEqRefl (mkConst ``Bool.true)]))

/-- `Entry.check`, residue by residue as `proveEntryInKernel` does it.  A plan leaves residues whole if there are many. -/
unsafe def entryHandler : Handler := fun _ g e => do
  let ctx := e.getAppArgs
  let #[p, en, _, _, _] := ctx | return false
  let some (pv, ev) ← entryOf p en | return false
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let (j1, j2) := ev.jobs pv.data.length 8
  let cost ← if ev.m > 64 && (← planning.get).isSome then
      pure (j1.steps * (← effortOfStep p.constName! j1) + j2.steps * (← effortOfStep p.constName! j2) + 300000) else pure 0
  let plan := (← planning.get).filter fun x => ev.m > 64 && cost ≤ x.1
  let mut acc := tt
  for i in [0:ev.m / 16] do
    let r := 16 * i + 8
    let h ← match plan with
      | some (_, leave) => leave (← mkEq (mkAppN (mkConst ``Entry.checkAt) (ctx.push (natE r))) (mkConst ``Bool.true)) cost
      | none => proveResidue ctx pv ev r
    acc := mkAppN (mkConst ``Entry.checkFrom_succ) (ctx ++ #[natE i, h, acc])
  g.assign (← addThm (← mkEq (mkAppN (mkConst ``Entry.check) ctx) (mkConst ``Bool.true))
    (mkAppN (mkConst ``Entry.check_of) (ctx ++ #[natE (ev.m / 16), tt, acc])))
  return true

unsafe def residueHandler : Handler := fun _ g e => do
  let #[p, en, f1, f2, w, r] := e.getAppArgs | return false
  let some r := r.rawNatLit? <|> r.nat? | return false
  let some (pv, ev) ← entryOf p en | return false
  g.assign (← proveResidue #[p, en, f1, f2, w] pv ev r)
  return true

initialize handlers.modify (·.insert ``Entry.checkAt (unsafe residueHandler))

initialize handlers.modify fun m =>
  ((m.insert ``checkEq (unsafe checkHandler)).insert ``Entry.check (unsafe entryHandler)).insert ``Sym.check (unsafe runHandler)

initialize statements.modify (·.push (unsafe stretchHandler))

end Isa.Kernel
