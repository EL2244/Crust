import Isa.Kernel.Quote
import Isa.Kernel.Close
import Isa.Kernel.Copies
/-!
# Evaluation in the kernel, in pieces

* `kernel_eval` proves `e = v` (also with `v` unknown, which is then written out) by one evaluation;
* `kernel_decide` proves a decidable statement; it first applies the rules tagged `@[kernel_rule]`,
  which reduce long computations to short ones and to `iter f n s = some t`, which is evaluated in pieces;
  what has no rule and is long is taken apart: definitions are unfolded, arguments evaluated first;
* `def_value x : T := e` defines `x` as the value of `e`, written out.

Files that use them need `set_option Elab.async false`.
-/
set_option autoImplicit true
namespace Isa.Kernel
open Lean Meta Elab

/-- `n` steps of `f`. -/
def iter {σ : Type} (f : σ → Option σ) : Nat → σ → Option σ
  | 0, s => some s
  | n + 1, s => match f s with
    | some t => iter f n t
    | none => none

theorem iter_add {σ : Type} {f : σ → Option σ} : ∀ {n m : Nat} {s t : σ} {r : Option σ},
    iter f n s = some t → iter f m t = r → iter f (Nat.add m n) s = r
  | 0, _, _, _, _, h, k => by cases h; exact k
  | n + 1, m, s, t, r, h, k => by
    show iter f (Nat.add m n + 1) s = r
    simp only [iter] at h ⊢
    split at h
    · exact iter_add h k
    · cases h

theorem iter_count {σ : Type} {f : σ → Option σ} {n m : Nat} {s : σ} {r : Option σ} (e : Nat.beq n m = true)
    (h : iter f m s = r) : iter f n s = r := Nat.eq_of_beq_eq_true e ▸ h

theorem exFst {p : Prop} {q : p → Prop} (h : ∃ x, q x) : p := h.elim fun x _ => x
theorem exSnd {p : Prop} {q : p → Prop} (h : ∃ x, q x) : q (exFst h) := h.elim fun _ y => y

theorem iter_one {σ : Type} {f : σ → Option σ} {s t : σ} (h : f s = some t) : iter f 1 s = some t := by
  simp only [iter, h]

register_option kernel.budget : Nat :=
  { defValue := 80000, descr := "allocations of compiled code that one evaluation in the kernel may correspond to" }

kernelize iter

register_option kernel.piece : Nat := { defValue := 10, descr := "millions of allocations of the kernel in a piece of iter" }

register_option kernel.progress : Bool := { defValue := false, descr := "report each piece on the error stream" }

register_option kernel.profile : Bool := { defValue := false, descr := "report what the kernel unfolds most" }

register_option kernel.close : Bool := { defValue := false, descr := "evaluate copies with closed alternatives (Kernel/Close)" }

register_option kernel.trial : Bool := { defValue := false, descr := "report definitions that the kernel cannot evaluate" }

def progress (s : String) : CoreM Unit := do
  if (← getOptions).getBool `kernel.progress then (← IO.FS.Handle.mk "/dev/stderr" .append).putStrLn s

/-- The largest number of allocations of the kernel in one piece since this was reset. -/
initialize kernelCost : IO.Ref Nat ← IO.mkRef 0

/-- The effort for the next piece of a loop, so that the kernel makes about eight million allocations. -/
def nextLimit (limit : Nat) : BaseIO Nat := do
  return min (4 * limit) (limit * 8000000 / ((← kernelCost.swap 0) + 1))

/-- Steps of a loop in one piece: some kernels recurse at each step, to a bounded depth. -/
def deepest : Nat := 8000

/-- Thousands of allocations after which the kernel gives up (0: never). -/
initialize bound : IO.Ref Nat ← IO.mkRef 0

/-- `none` if a piece turns out to be too long. -/
def bounded (x : M α) : M (Option α) := do
  let old ← bound.swap (3000 * kernel.piece.get (← getOptions))
  try
    tryCatchRuntimeEx (some <$> x) fun ex => do
      unless ((← ex.toMessageData.toString).splitOn "timeout").length > 1 do throw ex
      progress "too long"
      return none
  finally bound.set old

/-- With `NISTP_DRAFT` in the environment the pieces become axioms, for quick trials; the checks on axioms refuse them. -/
def draft : BaseIO Bool := return (← IO.getEnv "NISTP_DRAFT").isSome

/-- What a plan has left to other modules becomes a premise. -/
def addThm (type value : Expr) : M Expr := do
  let name ← freshName "step"
  if ← draft then
    addDecl <| .axiomDecl { name := name ++ `draft, levelParams := [], type, isUnsafe := false }
    return mkConst (name ++ `draft)
  let left := (value.collectMVars {}).result.map mkMVar
  let (type, value) := (← mkForallFVars left type, ← mkLambdaFVars left value)
  let prof := (← getOptions).getBool `kernel.profile
  if prof then modifyEnv fun env => Kernel.resetDiag (Kernel.enableDiag env true)
  let (h, t) := (← IO.getNumHeartbeats, ← IO.monoMsNow)
  let lim ← bound.get
  IO.setNumHeartbeats 0
  try
    withOptions (fun o => maxHeartbeats.set (diagnostics.set (maxRecDepth.set o 1000000) prof) lim) <|
      addDecl <| .thmDecl { name, levelParams := [], type, value }
  finally IO.addHeartbeats h
  kernelCost.modify (max · ((← IO.getNumHeartbeats) - h))
  progress s!"{name}: {(← IO.monoMsNow) - t} ms, {((← IO.getNumHeartbeats) - h) / 1000}k allocations"
  if prof && (← IO.getNumHeartbeats) - h > 5000000 then
    progress s!"unfolded {((Kernel.getDiagnostics (← getEnv)).unfoldCounter.toArray.qsort (·.2 > ·.2)).extract 0 40}"
  return mkAppN (mkConst name) left

def forKernel' (e : Expr) : MetaM (Expr × Expr) := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let ty ← inferType e
  Kernelize.scope.set (`_kernel ++ (← getMainModule))
  let all ← Kernelize.callees e
  try for g in all do Copies.make g.constName! finally Kernelize.scope.set .anonymous
  Kernelize.scope.set (`_kernel ++ (← getMainModule))
  let copy (g : Expr) : MetaM (Expr × Expr) := do
    let us := g.constLevels!
    let (k, h) := (Expr.const (← Copies.kName g.constName!) us, Expr.const (← Copies.eqName g.constName!) us)
    unless (← getOptions).getBool `kernel.close do return (k, h)
    let env ← getEnv
    try
      let (c, hc) ← Close.copyOf k
      return (c, ← mkEqTrans hc h)
    catch _ =>
      setEnv env
      return (k, h)
  let names ← all.mapM copy
  Kernelize.scope.set .anonymous
  let build (cs : Array (Expr × Expr × Expr)) : MetaM (Expr × Expr) := do
    let t ← Kernelize.abstractConsts e (cs.map (·.1))
    let mut τ ← Kernelize.arrows (cs.toList.map (·.1)) ty
    let mut prf := mkApp2 (.const ``Eq.refl [← getLevel τ]) τ t
    let mut l := t
    let mut r := t
    for (g, k, h) in cs do
      let α := τ.bindingDomain!
      τ := τ.bindingBody!
      prf := mkApp8 (.const ``congr [← getLevel α, ← getLevel τ]) α τ l r k g prf h
      l := l.beta #[k]
      r := r.beta #[g]
    return (l, prf)
  let cs := all.zip names
  let fit (gs : Array Expr) : MetaM Bool := do
    let t ← Kernelize.abstractConsts e gs
    isTypeCorrect t <&&> do isDefEq (← inferType t) (← Kernelize.arrows gs.toList ty)
  if ← fit all then return ← build cs
  let mut ok := #[]
  for c in cs do
    if ← fit ((ok.push c).map (·.1)) then ok := ok.push c
  build ok

/-- Constants that the commands for programs and certificates write out when the kernel is to be used. -/
def extracted : Name → Bool
  | .str _ s => ["fn", "cert", "prog", "job"].contains s
  | _ => false

initialize scanned : IO.Ref NameSet ← IO.mkRef {}

/-- Reports what the kernel cannot evaluate. -/
partial def scan (e : Expr) : MetaM Unit := do
  for c in e.getUsedConstants do visit .anonymous c
where visit (via c : Name) : MetaM Unit := do
  if (← scanned.get).contains c || [``String.Internal.append, ``System.Platform.getNumBits].contains c || extracted c then return
  scanned.modify (·.insert c)
  match (← getEnv).find? c with
  | some (.opaqueInfo _) => logWarning m!"not for the kernel: {c} in {via}"
  | some (.defnInfo d) =>
    if ← isProp d.type then return
    if d.value.getUsedConstants.any fun w => w == ``WellFounded.fix || w == ``WellFounded.Nat.fix then
      logWarning m!"well-founded: {c} in {via}"
    let via := if via.isAnonymous && !d.type.isForall && !(`_kernel).isPrefixOf c then c else via
    unless Kernelize.primitive.contains c || (← writtenOut d) do d.value.getUsedConstants.forM (visit via)
  | _ => pure ()

/-- `e` with the definitions replaced by their copies for the kernel, and the proof of `copy = e`. -/
def forKernel (e : Expr) : MetaM (Expr × Expr) := do
  let r ← forKernel' e
  if (← getOptions).getBool `kernel.trial then scan r.1
  return r

/-- A proof of `e = v` by evaluation of `e`. -/
def byRfl (e v : Expr) : M Expr := do
  let ty ← inferType e
  let u ← getLevel ty
  if (← draft) && (← whnfD ty).isConstOf ``Bool && v.isConst && !e.hasFVar then
    let b : Bool ← unsafe (do alignConsts e; pure (unsafeCast (← evalObj ty e)))
    unless b == v.isConstOf ``true do throwError "the evaluation gives {b}"
    return ← addThm (← mkEq e v) v
  let (k, h) ← forKernel e
  let t ← addThm (mkApp3 (.const ``Eq [u]) ty k v) (mkApp2 (.const ``Eq.refl [u]) ty v)
  return mkApp6 (.const ``Eq.trans [u]) ty e k v (mkApp4 (.const ``Eq.symm [u]) ty k e h) t

/-- The value `o` as a new constant `c`, with a proof of `stmt c`.  A proof inside the value is taken from the
term that `within` is applied to. -/
unsafe def writeOut (ty : Expr) (within : (Expr → Expr) → MetaM Expr) (o : Obj) (stmt proof : Expr → Expr) :
    M (Expr × Expr) := do
  let (v, holes) ← quoteValue ty o
  if holes.isEmpty then
    let c ← if v.isConst || v.isLit || isBoxed o then pure v else addValue (← freshName "value") ty v o
    return (c, ← addThm (stmt c) (proof c))
  let #[h] := holes | throwError "more than one proof in a state"
  let p ← instantiateMVars (← inferType h.var)
  let v ← withLocalDeclD `h p fun x => do h.var.mvarId!.assign x; mkLambdaFVars #[x] (← instantiateMVars v)
  let q := Expr.lam `h p (stmt v.bindingBody!) .default
  let w ← within h.path
  let t ← addThm (mkApp2 (.const ``Exists [0]) p q)
    (mkApp4 (.const ``Exists.intro [0]) p q w (proof (v.beta #[w])))
  let c ← addValue (← freshName "value") ty (v.beta #[← addThm p (mkApp3 (.const ``exFst []) p q t)]) o
  return (c, ← addThm (stmt c) (mkApp3 (.const ``exSnd []) p q t))

/-- The proof at the end of `path` in the content of the option `e`. -/
def inSome (σ e : Expr) (path : Expr → Expr) : MetaM Expr := withLocalDeclD `s σ fun s => do
  let oTy := mkApp (mkConst ``Option [0]) σ
  let t ← mkLambdaFVars #[s] (← inferType (path s))
  let motive := Expr.lam `o oTy (mkApp5 (mkConst ``Option.rec [1, 0]) σ (.lam `o oTy (.sort 0) .default)
    (mkConst ``True) t (.bvar 0)) .default
  return mkApp5 (mkConst ``Option.rec [0, 0]) σ motive (mkConst ``trivial) (← mkLambdaFVars #[s] (path s)) e

def closedEq (g : MVarId) : MetaM (Expr × Expr × Expr) := do
  let some (ty, e, v) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  if e.hasMVar || e.hasFVar then throwError "the term is not closed{indentExpr e}"
  return (ty, e, v)

/-- `o` is the value of the left side, if it is known already. -/
unsafe def kernelRfl (g : MVarId) (o : Option Obj := none) : M Unit := g.withContext do
  let (ty, e, v) ← closedEq g
  if !v.hasMVar then g.assign (← byRfl e v); return
  alignConsts e
  let (k, h) ← forKernel e
  let u ← getLevel ty
  let o ← match o with | some o => pure o | none => evalObj ty e
  let eq := mkApp3 (.const ``Eq [u]) ty k
  let refl := mkApp2 (.const ``Eq.refl [u]) ty
  let (c, t) ← match v.getAppFnArgs with
    | (``Option.some, #[σ, _]) =>
      let some x := (unsafeCast o : Option Obj) | throwError "the value is none:{indentExpr e}"
      let sm := mkApp2 (mkConst ``Option.some [0]) σ
      let (c, t) ← writeOut σ (inSome σ k) x (eq ∘ sm) (refl ∘ sm)
      pure (sm c, t)
    | _ => writeOut ty (fun p => pure (p k)) o eq refl
  unless ← isDefEq v c do throwError "the value is not of the form{indentExpr v}"
  g.assign (mkApp6 (.const ``Eq.trans [u]) ty e k c (mkApp4 (.const ``Eq.symm [u]) ty k e h) t)

initialize ruleExt : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ←
  registerSimpleScopedEnvExtension { addEntry := fun m (f, r) => m.insert f r, initial := {} }

/-- The head of the left side of an equation. -/
def headOf (t : Expr) : Option Name := t.eq?.bind fun (_, e, _) => e.getAppFn.constName?

initialize registerBuiltinAttribute {
  name := `kernel_rule
  descr := "reduces `f .. = v` to smaller evaluations"
  add := fun c _ kind => MetaM.run' do
    let some f ← forallTelescope (← getConstInfo c).type fun _ t => pure (headOf t) | throwError "not an equation"
    ruleExt.add (f, c) kind }

theorem and_rule {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by simp [h, k]

/-! ## Taking a long evaluation apart -/

abbrev letV {α : Sort u} {β : Sort v} (a : α) (k : α → β) : β := k a

/-- As a premise of a rule: `b` is to be the value of `a`, which compiled code finds; nothing is claimed. -/
def Hint {α : Type} (_a _b : α) : Prop := True

theorem first_arg {α : Sort u} {β : Sort v} {a c : α} (k : α → β) {v : β} (h : a = c) (e : k c = v) : k a = v := h ▸ e
theorem letV_skip {α : Sort u} {β : Sort v} {a : α} {k : α → β} {v : β} (e : k a = v) : letV a k = v := e
theorem ite_true' {α : Sort u} {c : Prop} [i : Decidable c] {a b v : α} (h : decide c = true) (e : a = v) : ite c a b = v :=
  (ite_eq_left (of_decide_eq_true h)).trans e
theorem ite_false' {α : Sort u} {c : Prop} [i : Decidable c] {a b v : α} (h : decide c = false) (e : b = v) : ite c a b = v :=
  (ite_eq_right (of_decide_eq_false h)).trans e
theorem forall_bool {p : Bool → Prop} (a : p false) (b : p true) : ∀ x, p x | false => a | true => b
theorem decide_bool {b r : Bool} (h : b = r) : decide (b = true) = r := by cases h; cases b <;> rfl
theorem decide_and {p q : Prop} [Decidable p] [Decidable q] (h : decide p = true) (k : decide q = true) :
    decide (p ∧ q) = true := by simp_all
theorem decide_same {α : Sort u} {a b : α} [i : Decidable (a = b)] (h : a = b) : decide (a = b) = true := decide_eq_true h
theorem beq_same {α : Type u} [BEq α] [ReflBEq α] {a b : α} (h : a = b) : (a == b) = true := h ▸ BEq.rfl

partial def isValue (e : Expr) : M Bool := do
  match e with
  | .lit _ => return true
  | .mdata _ b => isValue b
  | _ =>
    let .const c _ := e.getAppFn | return false
    if c == ``BitVec.ofNat || c == ``OfNat.ofNat || (negative? e).isSome || (← valueHeads.get).contains c then return true
    if let some (.ctorInfo k) := (← getEnv).find? c then
      return ← (e.getAppArgs.extract k.numParams).allM fun a => do pure ((← isValue a) || !(← isData (← inferType a)))
    if (← getEnv).isProjectionFn c && e.isApp && e.appArg!.isConst then
      if (← getProjectionFnInfo? c).any (!·.fromClass) && (← isData (← inferType e.appArg!)) then return ← isValue e.appArg!
    unless e.isConst do return false
    if (← getOptions).getBool `kernel.trial && extracted c then return true
    let st ← (← readThe (IO.Ref Store)).get
    if st.values.contains c then return !st.computed.contains c
    let some (.defnInfo d) := (← getEnv).find? c | return false
    writtenOut d

partial def letAsCall : Expr → MetaM Expr
  | .letE n t v b _ => do
    let k ← withLocalDeclD n t fun x => do
      let b := b.instantiate1 x
      unless ← isTypeCorrect b do return none
      if (← inferType b).containsFVar x.fvarId! then return none
      return some (← mkLambdaFVars #[x] (← letAsCall b), ← inferType b)
    let some (k, β) := k | letAsCall (b.instantiate1 v)
    return mkApp4 (mkConst ``letV [← getLevel t, ← getLevel β]) t β v k
  | e => pure e

def letsAsCalls (e : Expr) : MetaM Expr :=
  Meta.transform e (usedLetOnly := true) (post := fun e => return .done (← letAsCall e))

/-- A proof of `e = e'`, where `step` makes `e'` from `e` (and may prove it) with variables for the arguments at `pos`. -/
def onVariables (e : Expr) (pos : Array Nat) (step : Expr → MetaM (Expr × Option Expr)) : M (Expr × Expr) := do
  let args := e.getAppArgs
  let rec go (i : Nat) (as xs : Array Expr) (fuel : Nat) : MetaM (Expr × Expr) := do
    match fuel with
    | 0 => throwError "onVariables"
    | fuel + 1 =>
      if h : i < pos.size then
        let f := mkAppN e.getAppFn (as.extract 0 pos[i])
        let .forallE _ t _ _ ← whnfD (← inferType f) | throwError "onVariables"
        withLocalDeclD `x t fun x => go (i + 1) (as.set! pos[i] x) (xs.push x) fuel
      else
        let l := mkAppN e.getAppFn as
        let (r, p) ← step l
        let p ← match p with | some p => pure p | none => mkEqRefl l
        return (← mkForallFVars xs (← mkEq l r), ← mkLambdaFVars xs p)
  let (t, p) ← go 0 args #[] (pos.size + 1)
  let used := pos.map (args[·]!)
  let some (_, _, r) := (← instantiateForall t used).eq? | unreachable!
  return (r, mkAppN (← addThm t p) used)

/-- Places of what is matched on and of the alternatives. -/
def branching? (e : Expr) : MetaM (Option (Array Nat × Nat)) := do
  let .const f _ := e.getAppFn | return none
  if f == ``cond then return some (#[1], 2)
  if let some m ← getMatcherInfo? f then
    return some ((Array.range m.numDiscrs).map (m.numParams + 1 + ·), m.numParams + 1 + m.numDiscrs)
  if isCasesOnRecursor (← getEnv) f then
    let i ← getConstInfoInduct f.getPrefix
    return some (#[i.numParams + 1 + i.numIndices], i.numParams + 2 + i.numIndices)
  return none

/-- The recursive functions that are being unfolded, with the cost at the last step. -/
initialize unfolded : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-- Long evaluations are not repeated: values and efforts of terms, and those of the goal that is being taken apart. -/
initialize measured : IO.Ref (Std.HashMap Expr (Obj × Nat)) ← IO.mkRef {}
initialize apart : IO.Ref (Option (Obj × Nat)) ← IO.mkRef none

def measure (e : Expr) (o : Obj) (cost : Nat) : BaseIO Unit := do
  if cost > 2000000 then measured.modify (·.insert e.cleanupAnnotations.headBeta (o, cost))

unsafe def costOf (ty e : Expr) : M (Obj × Nat) := do
  alignConsts e
  if let some r := (← measured.get)[e.cleanupAnnotations.headBeta]? then return r
  let o ← evalObj ty e
  let cost ← lastCost.get
  let cs := (← (← readThe (IO.Ref Store)).get).computed
  let cost := (← expose e).getUsedConstants.foldl (fun n c => n + (cs.find? c).getD 0) cost
  measure e o cost
  return (o, cost)

initialize seekers : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- The term has a check of what a search finds (`foundOk`) or of what code is reached (`forSecrets`), which the kernel cannot evaluate as a whole. -/
partial def seeks (e : Expr) : MetaM Bool := e.getUsedConstants.anyM fun c => do
  if c == `Isa.foundOk || c == `Isa.searchOk || c == `Isa.Core.Program.forSecrets then return true
  if let some b := (← seekers.get).find? c then return b
  seekers.modify (·.insert c false)
  let some (.defnInfo d) := (← getEnv).find? c | return false
  unless (← ours.get).any (·.isPrefixOf c) && (d.type.isForall || d.type.isConstOf ``Bool) do return false
  let b ← seeks d.value
  seekers.modify (·.insert c b)
  return b

def abstractTerm (e a : Expr) : MetaM Expr := do
  withLocalDeclD `x (← inferType a) fun x => mkLambdaFVars #[x] (e.replace fun s => if s == a then some x else none)

initialize writables : IO.Ref (Std.HashMap Expr Bool) ← IO.mkRef {}

/-- Values of the type hold no functions. -/
partial def writable (t : Expr) : MetaM Bool := do
  let t ← whnfD t
  if t.isForall then return false
  if let some b := (← writables.get)[t]? then return b
  writables.modify (·.insert t true)
  let .const n us := t.getAppFn | return true
  let some (.inductInfo i) := (← getEnv).find? n | return true
  if n == ``Thunk || i.numIndices > 0 then return true
  let b ← i.ctors.allM fun c => do
    forallTelescope (← instantiateForall (← inferType (mkConst c us)) (t.getAppArgs.extract 0 i.numParams)) fun xs _ =>
      xs.allM fun x => do
        let u ← inferType x
        if (← isErased u) || u.hasFVar || (← isClass? u).isSome then return true
        writable u
  writables.modify (·.insert t b)
  return b

/-- A costly closed term inside a function. -/
unsafe def costlyIn (e : Expr) : M (Option Expr) := do
  match e with
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => inner e #[b]
  | .letE _ _ a b _ => inner e #[a, b]
  | .app .. | .const .. => inner e e.getAppArgs
  | _ => return none
where inner (e : Expr) (parts : Array Expr) : M (Option Expr) := do
  unless e.hasLooseBVars do
    let t ← inferType e
    if ← isErased t <||> (Option.isSome <$> isClass? t) then return none
    if (← isData t) && (← writable t) then
      if ← isValue e then return none
      return if (← costOf t e).2 > 500 || (← seeks e) then some e else none
  parts.findSomeM? costlyIn

/-- Proves `k a = v` by evaluating `a` first. -/
unsafe def firstArg (prove : MVarId → M Unit) (g : MVarId) (ty v a k : Expr) : M Unit := do
  let whole ← apart.swap none
  let t ← inferType a
  let c ← match (← whnfD t).getAppFnArgs with
    | (``Option, #[σ]) =>
      if (unsafeCast (← costOf t a).1 : Option Obj).isSome then
        pure (mkApp2 (mkConst ``Option.some [← getDecLevel σ]) σ (← mkFreshExprMVar σ)) else mkFreshExprMVar t
    | (``Bool, _) => pure (toExpr (unsafeCast (← costOf t a).1 : Bool))
    | _ => mkFreshExprMVar t
  let mut h ← mkFreshExprMVar (← mkEq a c)
  let st ← readThe (IO.Ref Store)
  match (← st.get).proved[a]? with
  | some (x, p) => discard <| isDefEq c x; h := p
  | none =>
    let h0 ← IO.getNumHeartbeats
    prove h.mvarId!
    if (← IO.getNumHeartbeats) - h0 > 4000000 then
      let x ← instantiateMVars c
      h ← addThm (← mkEq a x) (← instantiateMVars h)
      st.modify fun s => { s with proved := s.proved.insert a (x, h) }
  let c ← instantiateMVars c
  unless ← isValue c do throwError "the value{indentExpr c}\nof{indentExpr a}\nis not written out"
  if let some (o, cost) := whole then
    let part := (((← measured.get)[a.cleanupAnnotations.headBeta]?).map (·.2)).getD 0
    if 2 * part < cost then measure (k.beta #[c]) o (cost - part)
  let p ← mkFreshExprMVar (← mkEq (k.beta #[c]) v)
  prove p.mvarId!
  g.assign (mkAppN (mkConst ``first_arg [← getLevel t, ← getLevel ty]) #[t, ty, a, c, k, v, h, p])

/-! ## Long recursions -/

/-- Stands for a recursive call: notes the arguments. -/
@[noinline, never_extract] unsafe def record (α : Type) (slot : NonScalar) (a : List NonScalar) : α :=
  unsafeBaseIO do (unsafeCast slot : IO.Ref (Option (List NonScalar))).set (some a); pure (unsafeCast ())

/-- The body with the recursive calls replaced; they must be last actions, or the tail of a list that is returned.
`rests` has variables that may not occur otherwise.  The state has the places of the arguments that change, and whether a list is built. -/
partial def cutCalls (f : Name) (xs : Array Expr) (rests : IO.Ref (Array Expr)) (call : Array Expr → MetaM Expr) (e : Expr) :
    OptionT (StateRefT (Array Nat × Bool) MetaM) Expr := do
  let has (e : Expr) := (e.find? (·.isConstOf f)).isSome
  unless has e do return e
  let go := cutCalls f xs rests call
  let under (e : Expr) : OptionT (StateRefT (Array Nat × Bool) MetaM) Expr := do
    let e ← if e.isLambda then pure e else etaExpand e
    lambdaTelescope e fun ys b => do
      let b ← go b
      let rs ← rests.get
      guard !ys.any fun y => rs.contains y && b.containsFVar y.fvarId!
      mkLambdaFVars ys b
  match e with
  | .mdata _ b => go b
  | .letE n t v b _ =>
    guard !has v
    withLetDecl n t v fun x => do mkLetFVars #[x] (← go (b.instantiate1 x))
  | _ =>
    let .const c _ := e.getAppFn | failure
    let as := e.getAppArgs
    let from' (k : Nat) (t : Expr → OptionT (StateRefT (Array Nat × Bool) MetaM) Expr) := do
      guard !(as.extract 0 k).any has
      return mkAppN e.getAppFn (as.extract 0 k ++ (← (as.extract k).mapM t))
    if c == f then
      guard (as.size == xs.size && !as.any has)
      for i in [0:as.size] do
        if as[i]! != xs[i]! then modify fun s => (if s.1.contains i then s.1 else s.1.push i, s.2)
      call as
    else if c == ``cond then from' 2 go
    else if c == ``ite then from' 3 go
    else if c == ``dite then from' 3 under
    else if c == ``and || c == ``or then from' 1 go
    else if c == ``Option.bind then from' 3 under
    else if c == ``letFun then from' 3 under
    else if c == ``List.cons then modify (fun s => (s.1, true)); from' 2 go
    else if let some (_, alts) ← branching? e then from' alts under
    else failure

/-- The last attempt to cut a recursion ended because its first step is long. -/
initialize longFirst : IO.Ref Bool ← IO.mkRef false

/-- Proves `e = v` for a long recursion over a list or a number, some steps at a time; `o` is the value. -/
unsafe def longLoop (prove : MVarId → M Unit) (g : MVarId) (ty e v : Expr) (o : Obj) (eqn : Name) : M Bool := do
  let .const f us := e.getAppFn | return false
  let some info := Structural.eqnInfoExt.find? (← getEnv) f | return false
  let r := info.recArgPos
  let args := e.getAppArgs
  let obj := mkConst ``NonScalar
  let cast (x : Expr) : MetaM Expr := do
    let t ← inferType x
    return mkApp3 (mkConst ``unsafeCast [← getLevel t, 1]) t obj x
  let rests ← IO.mkRef #[]     -- what is left of the list or number may be used by the call only
  let some (vary, builds) ← forallTelescope (← inferType (mkConst eqn us)) fun xs t => do
      if xs.size != args.size then return none
      let (b, s) ← (cutCalls f xs rests (fun as => do
        rests.modify (·.push as[r]!); pure (mkAppN (mkConst f us) (as.set! r xs[r]!))) t.appArg!).run.run (#[], false)
      return b.map fun _ => (s.1.qsort (· < ·), s.2)
    | return false
  let tys ← vary.mapM fun i => inferType args[i]!
  unless vary.contains r && (← tys.allM (isData ·)) do return false
  let rTy ← whnfD (← inferType args[r]!)
  let isList := rTy.isAppOf ``List
  unless isList || rTy.isConstOf ``Nat do return false
  for i in vary do
    unless ← isValue args[i]! do
      firstArg prove g ty v args[i]! (.lam `x (← inferType args[i]!) (mkAppN e.getAppFn (args.set! i (.bvar 0))) .default)
      return true
  let ri := (vary.idxOf? r).get!
  let withVary (k : Array Expr → Array Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclsDND (tys.map fun t => (`x, t)) fun ys => k ys ((vary.zip ys).foldl (fun a p => a.set! p.1 p.2) args)
  let arr := mkApp (mkConst ``Array [0]) obj
  let body ← forallTelescope (← inferType (mkConst eqn us)) fun xs t => withLocalDeclD `slot obj fun slot => do
    let (some b, _) ← (cutCalls f xs (← IO.mkRef #[]) (fun zs => do
        return mkApp3 (mkConst ``record) t.appFn!.appFn!.appArg! slot
          (← mkListLit obj (← (vary.toList.map (zs[·]!)).mapM cast))) t.appArg!).run.run (#[], false)
      | throwError "longLoop"
    mkLambdaFVars (xs.push slot) b
  let one ← withLocalDeclD `a arr fun a => do
    let vals ← tys.mapIdxM fun i t => do
      return mkApp3 (mkConst ``unsafeCast [1, ← getLevel t]) obj t (mkApp2 (mkConst ``pick) a (mkRawNatLit i))
    mkLambdaFVars #[a] (← cast (body.beta (((vary.zip vals).foldl (fun a p => a.set! p.1 p.2) args).push
      (mkApp2 (mkConst ``pick) a (mkRawNatLit vary.size)))))
  let step : Array Obj → Obj := unsafeCast (← evalObj (← mkArrow arr obj) one)
  let slot : IO.Ref (Option (List Obj)) ← IO.mkRef none
  let lam ← withVary fun ys as => mkLambdaFVars ys (mkAppN e.getAppFn as)
  let lTy ← inferType lam
  let (k, hk) ← forKernel lam
  let k ← addPlain (← freshName "fn") lTy k
  let budget := kernel.budget.get (← getOptions)
  let u ← getLevel ty
  let eq := mkApp3 (mkConst ``Eq [u]) ty
  let quote (t : Expr) (x : Obj) (named : Bool) : M Expr := do
    let (q, holes) ← quoteValue t x
    unless holes.isEmpty do throwError "{f} needs a rule: its state contains a proof"
    if named && !(q.isConst || q.isLit || isBoxed x) then addValue (← freshName "value") t q x else pure q
  let consTo (t : Expr) (xs : Array Expr) (tail : Expr) : MetaM Expr := do
    let α := (← whnfD t).appArg!
    let c := mkApp (mkConst ``List.cons [← getDecLevel α]) α
    return xs.foldr (mkApp2 c) tail
  let mut cur := vary.map (args[·]!)
  let mut os ← (cur.zip tys).mapM fun p => evalObj p.2 p.1
  let mut steps := #[]
  let mut limit := budget / 2
  let mut long := false
  kernelCost.set 0
  repeat
    let mut os' := os
    let mut made : Array Obj := #[]
    let mut m := 0
    let mut cost := 0
    let mut over := false
    while cost ≤ limit && m < deepest do
      slot.set none
      let h1 ← effort
      let y ← IO.lazyPure fun _ => step (os'.push (unsafeCast slot))
      let c := (← effort) - h1
      let some next ← slot.get | over := true; break
      if c > 2 * limit then     -- a long step is unfolded instead
        if m == 0 then over := true; long := true
        break
      os' := next.toArray; m := m + 1; cost := cost + c
      if builds then made := made ++ (unsafeCast y : List Obj).toArray
    if over then break
    progress s!"{f}: {m} steps"
    let nxt ← (os'.zip tys).mapM fun p => quote p.2 p.1 true
    let heads ← if isList then ((unsafeCast os[ri]! : List Obj).take m).toArray.mapM (quote rTy.appArg! · false) else pure #[]
    let spread (t : Expr) : MetaM Expr :=
      if isList then consTo rTy heads t else pure (m.fold (fun _ _ t => mkApp (mkConst ``Nat.succ) t) t)
    let outs ← if builds then made.mapM (quote (← whnfD ty).appArg! · false) else pure #[]
    let wrap (x : Expr) : MetaM Expr := if builds then consTo ty outs x else pure x
    let (t, p) ← withLocalDeclD `rest tys[ri]! fun x => do
      let rhs ← wrap (mkAppN k (nxt.set! ri x))
      return (← mkForallFVars #[x] (eq (mkAppN k (cur.set! ri (← spread x))) rhs),
        ← mkLambdaFVars #[x] (mkApp2 (mkConst ``Eq.refl [u]) ty rhs))
    let some h ← bounded (addThm t p)
      | if m == 1 then long := true; break else limit := cost / 4; continue
    let h := mkApp h nxt[ri]!
    let whole ← spread nxt[ri]!
    let w ← getLevel tys[ri]!
    let hl ← addThm (mkApp3 (mkConst ``Eq [w]) tys[ri]! whole cur[ri]!) (mkApp2 (mkConst ``Eq.refl [w]) tys[ri]! whole)
    let h := mkApp6 (mkConst ``Eq.subst [w]) tys[ri]!
      (.lam `x tys[ri]! (eq (mkAppN k (cur.set! ri (.bvar 0))) (← wrap (mkAppN k nxt))) .default) whole cur[ri]! hl h
    let h := mkApp6 (mkConst ``Eq.subst [← getLevel lTy]) lTy
      (.lam `g lTy (eq (mkAppN (.bvar 0) cur) (← wrap (mkAppN (.bvar 0) nxt))) .default) k lam hk h
    steps := steps.push (lam.beta cur, lam.beta nxt, outs, h)
    cur := nxt; os := os'
    if cost > limit then limit ← nextLimit limit else kernelCost.set 0
  if steps.isEmpty then longFirst.set long; return false
  let last ← if builds then mkFreshExprMVar ty else pure v
  let h ← mkFreshExprMVar (eq (lam.beta cur) last)
  if ← pure long <||> Option.isNone <$> bounded (kernelRfl h.mvarId!) then
    withOptions (kernel.budget.set · (max 4000 (min budget limit))) (prove h.mvarId!)
  let mut val ← instantiateMVars last
  let mut prf ← instantiateMVars h
  for (a, b, outs, h) in steps.reverse do
    if builds then
      let c := Expr.lam `x ty (← consTo ty outs (.bvar 0)) .default
      let val' ← addPlain (← freshName "value") ty (c.beta #[val])
      prf ← addThm (eq a val') (mkApp6 (mkConst ``Eq.trans [u]) ty a (c.beta #[b]) (c.beta #[val]) h
        (mkApp6 (mkConst ``congrArg [u, u]) ty ty b val c prf))
      val := val'
    else
      prf := mkApp6 (mkConst ``Eq.trans [u]) ty a b val h prf
  if builds then
    (← readThe (IO.Ref Store)).modify fun st => { st with values := st.values.insert val.constName! o }
    align val o
    if v.hasMVar then
      unless ← isDefEq v val do throwError "the value is not of the form{indentExpr v}"
    else
      prf := mkApp6 (mkConst ``Eq.trans [u]) ty e val v prf (← byRfl val v)
  g.assign prf
  return true

/-- The rest of a list that is written with `++`, as the kernel leaves it, in a form for compiled code. -/
partial def foldAppend (e : Expr) : Expr :=
  if (e.find? (·.isConstOf `List.append._f)).isNone then e else
  e.replace fun
    | .app (.proj _ 0 r) ys =>
      match r.getAppFn, r.getAppArgs with
      | .const ``List.rec [_, u], #[α, _, n, _, xs] =>
        if (n.find? (·.isConstOf `List.append._f)).isSome then some (mkApp3 (.const ``List.append [u]) α (foldAppend xs) (foldAppend ys)) else none
      | _, _ => none
    | _ => none

/-- One step of taking `e = v` apart; `false` if there is nothing to take apart. -/
unsafe def spine (prove : MVarId → M Unit) (g : MVarId) (ty e v : Expr) (o : Obj) (cost : Nat) : M Bool := do
  let u ← getLevel ty
  let goal (l : Expr) : M Expr := do
    let h ← mkFreshExprMVar (mkApp3 (mkConst ``Eq [u]) ty l v)
    prove h.mvarId!
    instantiateMVars h
  let first (a k : Expr) : M Bool := do apart.set (some (o, cost)); firstArg prove g ty v a k; return true
  let rewrite (r p : Expr) : M Bool := do
    measure r o cost
    let q ← goal r
    g.assign (mkApp6 (mkConst ``Eq.trans [u]) ty e r (← instantiateMVars v) p q)
    return true
  let via (thm : Name) : M Bool := do
    for h in ← withReducibleAndInstances <| g.applyConst thm { newGoals := .all } do
      if ← isProp (← h.getType) then prove h
    return true
  let argFirst (i : Nat) : M Bool := do
    let args := e.getAppArgs
    first args[i]! (.lam `x (← inferType args[i]!) (mkAppN e.getAppFn (args.set! i (.bvar 0))) .default)
  if let .proj s i a := e then
    if ← isValue a then return false
    return ← first a (.lam `x (← inferType a) (.proj s i (.bvar 0)) .default)
  let .const f _ := e.getAppFn | return false
  let args := e.getAppArgs
  if f == ``letV && args.size == 4 then
    if (← isData args[0]!) && !(← isValue args[2]!) && (← writable args[0]!) then
      return ← first args[2]! (.lam `x args[0]! (mkAppN e.getAppFn (args.set! 2 (.bvar 0))) .default)
    measure (mkApp args[3]! args[2]!) o cost
    return ← via ``letV_skip
  if f == ``ite && args.size == 5 then
    let d := mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!
    return ← via (if (unsafeCast (← evalObj (mkConst ``Bool) d) : Bool) then ``ite_true' else ``ite_false')
  if f == ``Decidable.decide then
    let p := args[0]!
    if let some (t, _, b) := p.eq? then
      if t.isConstOf ``Bool && b.isConstOf ``true then
        measure p.appFn!.appArg! o cost
        return ← via ``decide_bool
      if v.isConstOf ``true then return ← via ``decide_same
    if p.isAppOf ``And && v.isConstOf ``true then return ← via ``decide_and
    if p.isForall && p.bindingDomain!.isConstOf ``Bool && v.isConstOf ``true then
      let h ← mkFreshExprMVar p
      prove h.mvarId!
      g.assign (mkApp3 (mkConst ``decide_eq_true) p args[1]! (← instantiateMVars h))
      return true
    return false
  if let some (ds, alts) ← branching? e then
    let (ds, fs) ← do
      let d ← ds.filterM fun i => do isData (← inferType args[i]!)
      pure (d, ds.filter (!d.contains ·))
    let fs ← fs.filterM fun i => do return !(← isErased (← inferType args[i]!))
    for i in ds do
      unless ← isValue args[i]! do return ← argFirst i
    let (r, p) ← onVariables e (fs ++ (Array.range (args.size - alts)).map (alts + ·)) fun l => do
      return (foldAppend (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) l)), none)
    return ← rewrite r p
  let mut data := #[]
  for i in [0:args.size] do
    let t ← inferType args[i]!
    if ← isData t then
      data := data.push i
      unless ← isValue args[i]! do
        if ((← costOf t args[i]!).2 > 2000 || (← seeks args[i]!)) && (← writable t) then return ← argFirst i
    else if !(← isErased t) && (← isClass? t).isNone then
      data := data.push i
      if let some a ← costlyIn args[i]! then return ← first a (← abstractTerm e a)
  if f == ``BEq.beq && v.isConstOf ``true then
    if (← synthInstance? (mkApp2 (mkConst ``ReflBEq [← getDecLevel args[0]!]) args[0]! args[1]!)).isSome then
      return ← via ``beq_same
  let some (.defnInfo _) := (← getEnv).find? f | return false
  if Kernelize.primitive.contains f then return false
  let eqn ← if ← isRecursiveDefinition f then getUnfoldEqnFor? f else pure none
  if let some q := eqn then
    longFirst.set false
    if ← longLoop prove g ty e v o q then return true
    if cost < 2 * kernel.budget.get (← getOptions) && !(← longFirst.get) then return false
    if let some c := (← unfolded.get).find? f then
      if c < cost + kernel.budget.get (← getOptions) / 16 && !(← longFirst.get) then logWarning m!"{f} needs a rule (cost {cost})"; return false
  let outer ← unfolded.get
  if eqn.isSome then unfolded.set (outer.insert f cost)
  let (r, p) ← onVariables e data fun l => do
    if let some q := eqn then
      let p := mkConst q l.getAppFn.constLevels!
      let n ← forallTelescope (← inferType p) fun xs _ => pure xs.size
      let as := l.getAppArgs
      let mut p := mkAppN p (as.extract 0 n)
      for a in as.extract n do p ← mkCongrFun p a
      let some (_, _, r) := (← inferType p).eq? | throwError "equation of {f}"
      return (← letsAsCalls r.headBeta, some p)
    let some r ← withTransparency .all (unfoldDefinition? l) | throwError "cannot unfold {f}"
    return (← letsAsCalls r.headBeta, none)
  rewrite r p <* unfolded.set outer

partial def allBeta (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isHeadBetaTarget then allBeta e.headBeta else e

/-- Provers for statements whose left side has a given head: they get the prover of further goals, the goal and its left
side, and say whether they have closed the goal. -/
abbrev Handler := (MVarId → M Unit) → MVarId → Expr → M Bool

initialize handlers : IO.Ref (NameMap Handler) ← IO.mkRef {}

/-- Provers for statements that are not equations; they say whether they have closed the goal. -/
initialize statements : IO.Ref (Array (MVarId → Expr → M Bool)) ← IO.mkRef #[]

/-- A process that only plans a long evaluation leaves its parts to other processes: the effort up to which a part
is left whole, and what stands for the proof of a statement of a given effort. -/
initialize planning : IO.Ref (Option (Nat × (Expr → Nat → M Expr))) ← IO.mkRef none

/-- No part may depend on the proof of another. -/
initialize closedParts : IO.Ref Bool ← IO.mkRef false

/-- Proves what a value holds as a proof, so that a part does not depend on the one before. -/
initialize holeProver : IO.Ref (Expr → M (Option Expr)) ← IO.mkRef fun _ => pure none

/-- Leaves `e = v` to another process; what is unknown of `v` is written out first.  A proof inside the value is said to exist. -/
unsafe def leaveEq (leave : Expr → Nat → M Expr) (g : MVarId) (ty e v : Expr) (o : Obj) (cost : Nat) : M Bool := do
  let leave (t : Expr) := leave t cost
  let eq := mkApp3 (mkConst ``Eq [← getLevel ty]) ty e
  unless v.hasMVar do g.assign (← leave (eq v)); return true
  let (t, x, wrap) ← match v.getAppFnArgs with
    | (``Option.some, #[σ, _]) =>
      let some x := (unsafeCast o : Option Obj) | throwError "the value is none:{indentExpr e}"
      pure (σ, x, mkApp2 (mkConst ``Option.some [← getDecLevel σ]) σ)
    | _ => pure (ty, o, id)
  let (q, holes) ← quoteValue t x
  let (q, holes) ← do
    let (#[h], true) := (holes, ← closedParts.get) | pure (q, holes)
    let some y ← (← holeProver.get) (← instantiateMVars (← inferType h.var)) | pure (q, holes)
    h.var.mvarId!.assign y
    pure (← instantiateMVars q, #[])
  let (c, h) ← if holes.isEmpty then
      let c ← if q.isConst || q.isLit || isBoxed x then pure q else addValue (← freshName "value") t q x
      pure (c, ← leave (eq (wrap c)))
    else
      let (#[h], false) := (holes, ← closedParts.get) | return false
      let p ← instantiateMVars (← inferType h.var)
      let q ← withLocalDeclD `h p fun y => do h.var.mvarId!.assign y; mkLambdaFVars #[y] (← instantiateMVars q)
      let s := Expr.lam `h p (eq (wrap q.bindingBody!)) .default
      let all ← addThm (mkApp2 (mkConst ``Exists [0]) p s) (← leave (mkApp2 (mkConst ``Exists [0]) p s))
      let c ← addValue (← freshName "value") t (q.beta #[← addThm p (mkApp3 (mkConst ``exFst) p s all)]) x
      pure (c, ← addThm (eq (wrap c)) (mkApp3 (mkConst ``exSnd) p s all))
  unless ← isDefEq v (wrap c) do throwError "the value is not of the form{indentExpr v}"
  g.assign h
  return true

/-- The projections that lead to the variable in a term of constructors. -/
partial def pathTo (w : Expr) (r : Expr) : MetaM Expr := do
  if w.isBVar then return r
  let .const k _ := w.getAppFn | throwError "no way to the proof in{indentExpr w}"
  let k ← getConstInfoCtor k
  let some i := (w.getAppArgs.extract k.numParams).findIdx? (·.hasLooseBVars) | throwError "no way to the proof"
  pathTo w.getAppArgs[k.numParams + i]! (.proj k.induct i r)

/-- `∃ h, e = w h`, as a plan leaves it. -/
unsafe def proveExists (prove : MVarId → M Unit) (g : MVarId) (t : Expr) : M Bool := do
  let (``Exists, #[p, s@(.lam _ _ b _)]) := t.getAppFnArgs | return false
  let some (ty, e, w) := b.eq? | return false
  unless (← isProp p) && !e.hasLooseBVars do return false
  let (σ, w, wrap) ← match w.getAppFnArgs with
    | (``Option.some, #[σ, w]) => pure (σ, w, mkApp2 (mkConst ``Option.some [← getDecLevel σ]) σ)
    | _ => pure (ty, w, id)
  let c ← mkFreshExprMVar σ
  let h ← mkFreshExprMVar (← mkEq e (wrap c))
  prove h.mvarId!
  let c ← instantiateMVars c
  g.assign (← addThm t (mkApp4 (mkConst ``Exists.intro [0]) p s (← pathTo w c) (← instantiateMVars h)))
  return true

mutual
unsafe def kernelIter (g : MVarId) : M Unit := g.withContext do
  let (oTy, e, v) ← closedEq g
  let (``iter, #[σ, f, n, s]) := e.getAppFnArgs | throwError "not an iteration"
  alignConsts e
  let budget := kernel.budget.get (← getOptions)
  let nat := mkConst ``Nat
  let total : Nat := unsafeCast (← evalObj nat n)
  let step : Obj → Option Obj := unsafeCast (← evalObj (← mkArrow σ oTy) f)
  let it := mkApp2 (mkConst ``iter) σ f
  let seeking ← seeks f
  let (fk, hf) ← if seeking then do pure (it, ← mkEqRefl it) else forKernel it
  let fTy ← inferType it
  let fk ← addPlain (← freshName "fn") fTy fk
  let (sk, hs) ← forKernel s
  let some' := mkApp2 (mkConst ``Option.some [0]) σ
  let eq := mkApp3 (mkConst ``Eq [1]) oTy
  let mut cur := sk
  let mut o ← evalObj σ s
  let mut done := 0
  let mut steps := #[]
  let mut plan ← planning.get
  let mut limit := (plan.map (·.1)).getD budget
  let mut longStep := limit
  let given := match v.getAppFnArgs with      -- the last state, if the goal names it
    | (``Option.some, #[_, c]) => if c.isConst then some c else none
    | _ => none
  let mut most := 256        -- steps in a piece for the kernel, by what it made of the piece before
  let mut each := if f.isAppOf `Isa.Kernel.Flat.stepF then 30 else 0          -- the effort to which a step has come in the kernel
  let mut fresh := false     -- a plan has tried steps in the kernel since it last left some
  let mut roof := total + 1  -- below the last piece that was too long
  kernelCost.set 0
  while done < total || steps.isEmpty do
    let mut cost := 0
    let mut o' := o
    let mut m := 0
    let mut long := false
    while done + m < total do
      let h1 ← effort
      let some x := step o' | throwError "step {done + m} fails"
      let h2 ← effort
      long := h2 - h1 > longStep || seeking
      if long && m > 0 then long := false; break
      o' := x; m := m + 1
      cost := cost + max each (h2 - h1)
      if steps.isEmpty && m == 1 && 4 * cost > budget then most := 1      -- long steps are tried singly first
      if plan.isSome && !fresh && m == 1 && 4 * (h2 - h1) > budget then fresh := true      -- its effort tells enough
      if long || cost > limit || (plan.isNone || !fresh) && (m ≥ most || plan.isSome && 4 * cost > budget) then break
    let mut next := none
    progress s!"{m} steps from {done}"
    if long && cur == sk && sk != s then
      m := 0; o' := o; long := false     -- write the first state out
    let last := if done + m == total && cur != sk || cur == s && done + m == total then given else none
    if let some c := last then      -- drafts and plans would not notice
      let x ← evalObj σ c
      if isBoxed x && ptrAddrUnsafe x != ptrAddrUnsafe o' then throwError "the steps do not end in {c}"
    if long then
      let c ← match last with | some c => pure c | none => mkFreshExprMVar σ
      let h ← mkFreshExprMVar (eq (f.beta #[cur]) (some' c))
      withOptions (kernel.budget.set · (max 4000 (min budget longStep))) (kernelDecide h.mvarId!)
      let c ← instantiateMVars c
      o' ← evalObj σ c
      next := some (c, mkApp5 (mkConst ``iter_one) σ f cur c (← instantiateMVars h))
    else if let some (_, leave) := plan.filter (fun _ => fresh && cost > budget && (cur != sk || sk == s)) then
      let c ← match last with | some c => pure c | none => mkFreshExprMVar σ
      let lhs := mkApp2 it (mkRawNatLit m) cur
      let h ← mkFreshExprMVar (eq lhs (some' c))
      unless ← leaveEq leave h.mvarId! oTy lhs (some' c) (unsafeCast (some o')) cost do      -- a state that holds a proof
        plan := none; limit := budget; longStep := budget
        continue
      next := some (← instantiateMVars c, ← instantiateMVars h)
      fresh := false
    else
      if plan.isSome && fresh && cost > budget then m := 0; o' := o     -- write the first state out
      let lhs := mkApp2 fk (mkRawNatLit m) cur
      let refl := fun c => mkApp2 (mkConst ``Eq.refl [1]) oTy (some' c)
      let some (c, t) ← (if m == 0 then (some <$> ·) else bounded) (match last with
          | some c => do pure (c, ← addThm (eq lhs (some' c)) (refl c))
          | none => writeOut σ (inSome σ lhs) o' (fun c => eq lhs (some' c)) refl)
        | most := m / 4 + 1; roof := m * 3 / 4 + 1
          if plan.isSome then
            fresh := m ≤ 1
            if fresh then each := 30000 * kernel.piece.get (← getOptions)
          else
            limit := cost / 4
            if m ≤ 1 then longStep := cost / 2
          continue
      let made ← kernelCost.get
      most := max 1 (min (min (min (4 * most) deepest) roof) (m * 1000000 * kernel.piece.get (← getOptions) / (made + 1)))
      roof := roof + roof / 4 + 1
      if plan.isNone && m > 0 then limit := max 2000 (2 * cost * most / m)
      if m == 1 && made > 60000000 then longStep := min longStep (cost / 2)      -- such steps are taken apart: they may share parts
      if plan.isSome && m > 0 then
        each := max (made / (100 * m) + 1) (each / 2); fresh := true
      let motive := Expr.lam `g fTy (eq (mkApp2 (.bvar 0) (mkRawNatLit m) cur) (some' c)) .default
      next := some (c, mkApp6 (mkConst ``Eq.subst [1]) fTy motive fk it hf t)
    kernelCost.set 0
    let some (c, t) := next | unreachable!
    steps := steps.push (m, cur, c, t)
    cur := c; o := o'; done := done + m
  progress s!"{f.getAppFn}: {total} steps in {steps.size} pieces"
  let r := some' cur
  unless ← isDefEq v r do throwError "the result is not{indentExpr v}"
  let mut count := 0
  let mut prf := mkApp2 (mkConst ``Eq.refl [1]) oTy r
  for (m, a, b, t) in steps.reverse do
    prf := mkAppN (mkConst ``iter_add) #[σ, f, mkRawNatLit m, mkRawNatLit count, a, b, r, t, prf]
    count := count + m
  let all ← addThm (eq (mkApp2 it (mkRawNatLit count) sk) r) prf
  let cnt ← byRfl (mkApp2 (mkConst ``Nat.beq) n (mkRawNatLit count)) (mkConst ``true)
  let motive := Expr.lam `x σ (eq (mkApp2 it n (.bvar 0)) r) .default
  g.assign (mkApp6 (mkConst ``Eq.subst [1]) σ motive sk s hs
    (mkAppN (mkConst ``iter_count) #[σ, f, n, mkRawNatLit count, sk, r, cnt, all]))

/-- A statement that is not an equation between values. -/
unsafe def viaDecide (g : MVarId) (t : Expr) : M Unit := do
  let d ← mkDecide t
  let h ← mkFreshExprMVar (← mkEq d (mkConst ``true))
  kernelDecide h.mvarId!
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! (← instantiateMVars h))

unsafe def kernelDecide (g : MVarId) : M Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  if let .forallE n (.const ``Bool _) b _ := t then
    let p := Expr.lam n (mkConst ``Bool) b .default
    let hs ← [``false, ``true].mapM fun c => mkFreshExprMVar (b.instantiate1 (mkConst c))
    for h in hs do kernelDecide h.mvarId!
    return ← g.assign (mkApp3 (mkConst ``forall_bool) p hs[0]! hs[1]!)
  if let (``Hint, #[ty, a, b]) := t.getAppFnArgs then
    alignConsts a
    let o ← evalObj ty a
    let (q, holes) ← quoteValue ty o
    unless holes.isEmpty do throwError "the value contains proofs"
    let q ← if q.isConst || q.isLit || isBoxed o then pure q else addValue (← freshName "value") ty q o
    unless ← isDefEq b q do throwError "the value is not of the form{indentExpr b}"
    return ← g.assign (mkConst ``trivial)
  let some (ty, e, v) := t.eq? | do
    for h in ← statements.get do
      if ← h g t then return
    if ← proveExists kernelDecide g t then return
    viaDecide g t
  -- a constant whose value is another's in the build with written-out values (kernelx values): by definition
  if let (.const a us, .const b _) := (e.consumeMData, v.consumeMData) then
    if b == a ++ `chosen then return ← g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty (.const a us))
  if ← isErased ty then return ← viaDecide g t
  let e := allBeta e
  let t := mkApp2 t.appFn!.appFn! e v
  let g ← g.change t (checkDefEq := false)
  discard <| closedEq g
  if (← draft) && ty.isConstOf ``Bool && v.isConst then return ← g.assign (← byRfl e v)
  if v.isConstOf ``true then
    if let (``Decidable.decide, #[p, _]) := e.getAppFnArgs then
      if let some (t, b, r) := p.eq? then
        let hs ← handlers.get
        if t.isConstOf ``Bool && r.isConstOf ``true && (b.getAppFn.constName?.any hs.contains) then
          let h ← mkFreshExprMVar (← mkEq b (mkConst ``true))
          kernelDecide h.mvarId!
          return ← g.assign (mkApp3 (mkConst ``decide_bool) b (mkConst ``true) (← instantiateMVars h))
  if let some f := e.getAppFn.constName? then
    if let some h := (← handlers.get).find? f then
      if ← h kernelDecide g e then return
  if let (``iter, #[σ, f, n, s]) := e.getAppFnArgs then
    if let some a ← costlyIn f then
      let k ← abstractTerm f a
      return ← firstArg kernelDecide g ty v a (k.updateLambdaE! k.bindingDomain! (mkApp4 e.getAppFn σ k.bindingBody! n s))
    if ← isConstructorApp s then      -- the parts of the first state are values
      for a in s.getAppArgs do
        if ← isData (← inferType a) then
          unless (← isValue a) || plainTerm (← getEnv) a do
            if (← costOf (← inferType a) a).2 > 2000 then return ← firstArg kernelDecide g ty v a (← abstractTerm e a)
    return ← kernelIter g
  if ← isValue e then
    if v.hasMVar then
      if ← isDefEq e v then return ← g.assign (← mkEqRefl e)
    return ← kernelRfl g
  let st ← readThe (IO.Ref Store)
  if let .const c [] := e then
    if (← getEnv).contains (c ++ `_native.value) && !v.isConstOf (c ++ `val) then
      let (x, h) := (mkConst (c ++ `val), mkConst (c ++ `_native.value))
      discard <| constValue (c ++ `val)
      if !v.hasMVar then return ← g.assign (← mkEqTrans h (← byRfl x v))
      if ← isDefEq v x then return ← g.assign h
    if v.hasMVar then
      if let some (x, h) := (← st.get).solved.find? c then
        if h.isConst && (← getEnv).contains h.constName! then
          if ← isDefEq v x then return ← g.assign h
      else
        st.modify fun s => { s with solved := s.solved.insert c (e, .mdata {} e) }
        let h ← mkFreshExprMVar t
        kernelDecide h.mvarId!
        let x ← instantiateMVars v
        let h ← addThm (← mkEq e x) (← instantiateMVars h)
        st.modify fun s => { s with solved := s.solved.insert c (x, h) }
        return ← g.assign h
  let (o, cost) ← costOf ty e
  let budget := kernel.budget.get (← getOptions)
  -- arrays are cheap in compiled code only
  let cost := if (e.find? (·.isConstOf `Isa.Core.Program.forSecrets)).isSome then max cost budget else cost
  let mut cost := if ← seeks e then max cost (max budget 20000) else cost
  if cost < max budget 20000 then      -- also after a whole that was too long, short parts are tried whole
    if (← bounded (kernelRfl g o)).isSome then return
    if (← planning.get).isSome then cost := max cost 1200000      -- the attempt has shown that it is long
    if cost < 4000 && (← planning.get).isNone then return ← kernelRfl g o
  if let some (whole, leave) ← planning.get then
    if cost ≤ whole then
      if ← leaveEq leave g ty e v o cost then return
  withOptions (kernel.budget.set · (if cost < budget then max 4000 (cost / 4) else budget)) do
  let f := e.getAppFn.constName?.getD .anonymous
  progress s!"{if f.isAnonymous then e.getAppFn.ctorName else toString f}: cost {cost}"
  if f == ``or && v.isConstOf ``true then      -- the side that holds
    let (a, b) := (e.appFn!.appArg!, e.appArg!)
    let left : Bool := unsafeCast (← costOf ty a).1
    let h ← mkFreshExprMVar (← mkEq (if left then a else b) v)
    kernelDecide h.mvarId!
    let (p, q) := (← mkEq a v, ← mkEq b v)
    let o := mkApp3 (mkConst (if left then ``Or.inl else ``Or.inr)) p q (← instantiateMVars h)
    return ← g.assign (mkApp4 (mkConst ``Iff.mpr) t (mkApp2 (mkConst ``Or) p q) (mkApp2 (mkConst ``Bool.or_eq_true_iff) a b) o)
  let rules := ruleExt.getState (← getEnv)
  if let some r := if f == ``and && v.isConstOf ``true then some ``and_rule else rules.find? f then
    if let some hs ← (observing? (withReducible <| g.applyConst r { newGoals := .all }) : MetaM _) then
      for h in hs do
        if ← isProp (← h.getType) then kernelDecide h
      return
  if let some (whole, leave) ← planning.get then      -- a recursion without a rule is left whole, but for the walk along the look-ups of a tree
    if cost ≤ 4 * whole && !(← stepwise.get).any (·.isPrefixOf f) && (← isRecursiveDefinition f) && (← e.getAppArgs.allM fun a => do pure (!(← isData (← inferType a))) <||> isValue a) then
      if ← leaveEq leave g ty e v o cost then return
  -- what is written with recursors cannot be run by compiled code: it is not taken apart
  if let some (.defnInfo d) := (← getEnv).find? f then
    if ![``or, ``and, ``not, ``cond].contains f && (Kernelize.ready.contains f || d.value.getUsedConstants.any fun c => c.isStr && c.getString! == "rec") then
      return ← kernelRfl g o
  unless ← spine kernelDecide g ty e v o cost do kernelRfl g o
end

/-- `value% e` is the value of `e`, written out. -/
elab "value% " e:term:max : term <= ty => do
  let e ← instantiateMVars (← Term.elabTermEnsuringType e ty <* Term.synthesizeSyntheticMVarsNoPostponing)
  let ty ← instantiateMVars (← inferType e)
  M.run do
    if let some v := (← (← read).get).given[e]? then return v
    unsafe alignConsts e
    let o ← unsafe evalObj ty e
    let (v, holes) ← unsafe quoteValue ty o
    unless holes.isEmpty do throwError "the value contains proofs"
    let v ← if v.isConst then pure v else unsafe addValue (← freshName "value") ty v o
    (← read).modify fun s => { s with given := s.given.insert e v }
    return v

def noAsync : CoreM Unit := do
  if Elab.async.get (← getOptions) then throwError "set_option Elab.async false is needed"

elab "kernel_eval" : tactic => do noAsync; Tactic.liftMetaFinishingTactic fun g => M.run (unsafe kernelRfl g)
elab "kernel_decide" : tactic => do
  noAsync
  unfolded.set {}
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <|
    Tactic.liftMetaFinishingTactic fun g => M.run (unsafe kernelDecide g)

elab doc:(docComment)? "def_value " x:ident " : " t:term " := " e:term : command => Command.liftTermElabM do
  let ty ← instantiateMVars (← Term.elabType t)
  let e ← instantiateMVars (← Term.elabTermEnsuringType e ty <* Term.synthesizeSyntheticMVarsNoPostponing)
  let name := (← getCurrNamespace) ++ x.getId
  let impl := name ++ `search
  addAndCompile <| .defnDecl { name := impl, levelParams := [], type := ty, value := e, hints := .opaque, safety := .safe }
  let v ← M.run do
    unsafe alignConsts e
    let o ← unsafe evalObj ty (mkConst impl)
    let (v, holes) ← unsafe quoteValue ty o
    unless holes.isEmpty do throwError "the value contains proofs"
    unsafe remember o (mkConst name) 1
    (← read).modify fun s => { s with values := s.values.insert name o, aligned := s.aligned.insert name }
    pure v
  addDecl <| .defnDecl { name, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  Lean.setImplementedBy name impl
  compileDecls #[name]
  if let some d := doc then addDocStringCore name (← getDocStringText d)

end Isa.Kernel
