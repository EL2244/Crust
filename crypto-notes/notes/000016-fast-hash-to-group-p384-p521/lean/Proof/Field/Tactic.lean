import Mathlib.Data.ZMod.Basic
import NistP.Cert.Shell.Tactic
import Proof.Field.Linear
import NistP.Cert.Shell.Basic
/-!
# Elimination of the nodes of a word function

After `fn_nat` every node is defined by an equation `n<i>`.  The tactics here substitute these equations, newest
first, and hand the multipliers to the checker of `Linear.lean`.

* `fn_carries` shows that carries which the code drops are zero (hypotheses `z<i>`);
* `fn_le` proves `a ≤ b` or `a < b`;
* `fn_mod` proves `(m : Int) ∣ a - b`.
-/
namespace HashToGroup.Field
open NistP NistP.Shell
open Lean Meta Elab Tactic Isa

/-- The big-endian number of true bytes, after `a`. -/
def bn' (l : List W) (a : Nat) : Nat := l.foldl (fun a b => a * 256 + b.toNat) a

theorem bn_eq {l : List W} (h : IsBytes l) : bn l = bn' l 0 := by
  unfold bn bn'
  generalize 0 = a
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [List.foldl]; rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le h.1), ih h.2]

theorem isBytes_one {σ : Nat → W} {o k : Nat} (h : IsBytes (seg σ o k)) (j : Nat) (hj : o ≤ j ∧ j + 1 ≤ o + k) :
    (σ j).toNat ≤ 255 := (h.part j 1 hj).1

/-- Adds the bound of every byte. -/
elab "byte_bounds " h:term : tactic => withMainContext do
  let h ← Tactic.elabTerm h none
  let l := (← instantiateMVars (← inferType h)).appArg!
  let #[σ, o, k] := l.getAppArgs | throwError "not a segment"
  let mut hs := #[]
  for j in [← natOf o : (← natOf o) + (← natOf k)] do
    let p := mkAppN (mkConst ``isBytes_one) #[σ, o, k, h, lit j]
    let d := (← inferType p).bindingDomain!
    hs := hs.push { userName := Name.mkSimple s!"byte{j}", type := ← mkLE (toNatE (mkApp σ (lit j))) (lit 255), value := mkApp p (← decideProof d) }
  replaceMainGoal [(← (← getMainGoal).assertHypotheses hs).2]

abbrev QPoly := Std.HashMap Nat Rat

structure Def where
  node : Nat
  l : Lin.E
  r : Lin.E
  prf : Expr
  poly : QPoly
  /-- for a sum and its carry: the variables of the two -/
  low : Nat
  carry : Option Nat
  deriving Inhabited

structure Cx where
  atoms : Array Expr := #[mkNatLit 0]
  index : Std.HashMap Expr Nat := {}
  defs : Array Def := #[]
  hi : Std.HashMap Nat (Nat × Expr) := {}
  lo : Std.HashMap Nat (Nat × Expr) := {}

abbrev LM := StateRefT Cx MetaM

def atomIx (e : Expr) : LM Nat := do
  if let some i := (← get).index[e]? then return i
  let i := (← get).atoms.size
  modify fun c => { c with atoms := c.atoms.push e, index := c.index.insert e i }
  return i

partial def reify (e : Expr) : LM Lin.E := do
  if let some n := e.nat? <|> e.rawNatLit? then return .num n
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify a) (← reify b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reify a) (← reify b)
  | _ =>
    if !e.hasFVar then return .num (← natOf e)
    let words (l : Expr) : LM (List Lin.E) := do
      (← listOf l).mapM fun w => do
        if let some n := wLit? w then return .num n
        return .var (← atomIx (toNatE (mkApp w.appFn! (lit (← natOf w.appArg!)))))
    let e' ← whnfR e
    match e'.getAppFnArgs with
    | (``val, #[k, l]) =>
      let b := 2 ^ (← natOf k)
      return (← words l).foldr (fun w r => .add w (.mul (.num b) r)) (.num 0)
    | (``bn', #[l, a]) => return (← words l).foldl (fun a w => .add (.mul a (.num 256)) w) (← reify a)
    | _ => return .var (← atomIx e)

def QPoly.addTerm (p : QPoly) (k : Nat) (c : Rat) : QPoly :=
  let v := p.getD k 0 + c
  if v == 0 then p.erase k else p.insert k v

def mulK (a b : Nat) : Nat := (Lin.mulKey a b).getD 0

def QPoly.addMul (p : QPoly) (c : Rat) (m : Nat) (q : QPoly) : QPoly :=
  q.fold (fun p k d => p.addTerm (mulK m k) (c * d)) p

def toQ : Lin.E → QPoly
  | .num n => ({} : QPoly).addTerm 0 n
  | .var i => ({} : QPoly).addTerm i 1
  | .add a b => (toQ a).addMul 1 0 (toQ b)
  | .smul n a | .muls a n => ({} : QPoly).addMul n 0 (toQ a)
  | .mul a b => let q := toQ b; (toQ a).fold (fun p k c => p.addMul c k q) {}

def nodeOf? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w := e.appArg!
    if w.isApp && w.appFn!.isFVar then w.appArg!.nat? else none
  else none

def nameIx (pre : String) (n : Name) : Option Nat :=
  match n with
  | .str .anonymous s => if s.startsWith pre then (s.drop pre.length).toString.toNat? else none
  | _ => none

def firstVar : Lin.E → Option Nat
  | .var i => some i
  | .add a _ => firstVar a
  | _ => none

def noteBound (t prf : Expr) : LM Unit := do
  let upper (x : Expr) (n : Nat) (p : Expr) : LM Unit := do
    let i ← atomIx x
    if ((← get).hi[i]?.map (fun r => decide (r.1 > n))).getD true then modify fun c => { c with hi := c.hi.insert i (n, p) }
  let lower (x : Expr) (n : Nat) (p : Expr) : LM Unit := do
    let i ← atomIx x
    if ((← get).lo[i]?.map (fun r => decide (r.1 < n))).getD true then modify fun c => { c with lo := c.lo.insert i (n, p) }
  let ok (x : Expr) := (nodeOf? x).isSome || x.isAppOfArity ``HDiv.hDiv 6
  match t.getAppFnArgs with
  | (``LE.le, #[_, _, x, y]) =>
    if let (true, some n) := (ok x, y.nat?) then upper x n prf
    if let (true, some n) := (ok y, x.nat?) then lower y n prf
  | (``Eq, #[ty, x, y]) =>
    if ty.isConstOf ``Nat then
      if let (true, some n) := (ok x, y.nat?) then
        upper x n (← mkAppM ``Nat.le_of_eq #[prf]); lower x n (← mkAppM ``Nat.le_of_eq #[← mkEqSymm prf])
  | _ => pure ()

def gather : LM Unit := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    noteBound t d.toExpr
    let some i := nameIx "n" d.userName | continue
    let (t, prf) ← match t.and? with
      | some (a, b) => do
        noteBound b (mkApp3 (mkConst ``And.right) a b d.toExpr)
        pure (a, mkApp3 (mkConst ``And.left) a b d.toExpr)
      | none => pure (t, d.toExpr)
    let some (_, a, b) := t.eq? | continue
    let l ← reify a; let r ← reify b
    let some low := firstVar l | continue
    let poly := (toQ l).addMul (-1) 0 (toQ r)
    let atoms := (← get).atoms
    let carry := if nodeOf? atoms[low]! == some i then none
      else poly.toList.findSome? fun (k, _) => if k < 4096 && nodeOf? atoms[k]! == some i then some k else none
    modify fun c => { c with defs := c.defs.push { node := i, l, r, prf, poly, low, carry } }
  modify fun c => { c with defs := c.defs.qsort (fun a b => a.node > b.node) }

def quot? (e : Expr) : Option (Expr × Nat) :=
  match e.getAppFnArgs with
  | (``HDiv.hDiv, #[_, _, _, _, x, k]) => k.nat?.map ((x, ·))
  | _ => none

partial def hiOf (v : Nat) : LM (Nat × Expr) := do
  let e := (← get).atoms[v]!
  let direct := (← get).hi[v]?
  if let some (x, k) := quot? e then
    let (h, p) ← hiOf (← atomIx x)
    if let some r := direct then if r.1 ≤ h / k then return r
    return (h / k, ← mkExpectedTypeHint (← mkAppOptM ``Nat.div_le_div_right #[none, none, lit k, p]) (← mkLE e (lit (h / k))))
  if let some r := direct then return r
  if (nodeOf? e).isNone then throwError "no bound for {e}"
  return (two64 - 1, ← mkExpectedTypeHint (← mkAppM ``Nat.le_of_lt_succ #[mkApp (mkConst ``W.lt) e.appArg!]) (← mkLE e (lit (two64 - 1))))

def loOf (v : Nat) : LM Nat := do return ((← get).lo[v]?.map (·.1)).getD 0

inductive Use where
  | eq (c : Rat) (m : Nat) (l r : Lin.E) (prf : Expr)
  | le (c : Rat) (l r : Lin.E) (prf : Expr)

def eExpr : Lin.E → Expr
  | .num n => mkApp (mkConst ``Lin.E.num) (mkRawNatLit n)
  | .var i => mkApp (mkConst ``Lin.E.var) (mkRawNatLit i)
  | .add a b => mkApp2 (mkConst ``Lin.E.add) (eExpr a) (eExpr b)
  | .mul (.num n) b | .smul n b => mkApp2 (mkConst ``Lin.E.smul) (mkRawNatLit n) (eExpr b)
  | .mul a (.num n) | .muls a n => mkApp2 (mkConst ``Lin.E.muls) (eExpr a) (mkRawNatLit n)
  | .mul a b => mkApp2 (mkConst ``Lin.E.mul) (eExpr a) (eExpr b)

def intExpr (c : Int) : Expr :=
  if c ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit c.toNat) else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-c - 1).toNat)

/-- The context, the list of facts scaled by `k`, and the proof that they hold. -/
def assemble (us : List Use) (k : Nat) : LM (Expr × Expr × Expr) := do
  let atoms := (← get).atoms
  let ρ ← if h : 0 < atoms.size then RArray.toExpr Nat.mkType id (RArray.ofArray atoms h) else throwError "empty"
  let fT := mkConst ``Lin.Fact
  let mut fs := mkApp (mkConst ``List.nil [0]) fT
  let mut hs := mkConst ``True.intro
  for u in us do
    let (f, p) := match u with
      | .eq c m l r p => (mkApp4 (mkConst ``Lin.Fact.eq) (intExpr (c * k).num) (mkRawNatLit m) (eExpr l) (eExpr r), p)
      | .le c l r p => (mkApp3 (mkConst ``Lin.Fact.le) (mkRawNatLit (c * k).num.toNat) (eExpr l) (eExpr r), p)
    hs := mkApp4 (mkConst ``And.intro) (mkApp2 (mkConst ``Lin.Fact.Holds) ρ f) (mkApp2 (mkConst ``Lin.Holds) ρ fs) p hs
    fs := mkApp3 (mkConst ``List.cons [0]) fT f fs
  return (ρ, fs, hs)

/-- Wraps a proof into a lemma of its own, so that the kernel checks it once, now. -/
def sealed (ty prf : Expr) : MetaM Expr := mkAuxTheorem ty prf (zetaDelta := true)

def isLinear (p : QPoly) : Bool := p.toList.all (·.1 < 4096)

/-- Substitutes a definition into the products that contain its variable. -/
def intoProducts (d : Def) (p : QPoly) (us : List Use) : QPoly × List Use := Id.run do
  let mut p := p; let mut us := us
  if d.carry.isSome || !isLinear d.poly || d.poly.size > 2 then return (p, us)
  for _ in [0:3] do
    for (k, _) in p.toList do
      if k ≥ 4096 && (k / 4096 == d.low || k % 4096 == d.low) then
        let m := if k / 4096 == d.low then k % 4096 else k / 4096
        let c := p.getD k 0
        if c != 0 then
          p := p.addMul (-c) m d.poly; us := .eq c m d.l d.r d.prf :: us
  return (p, us)

def known (v : Nat) : LM (Option Nat) := do
  let some (h, _) := (← get).hi[v]? | return none
  return if h == (← loOf v) then some h else none

/-- The bound of a polynomial from the bounds of its variables, with the facts used. -/
def boundUses (p : QPoly) : LM (Rat × List Use) := do
  let mut t : Rat := 0; let mut us := []
  for (k, c) in p.toList do
    if k == 0 then t := t + c
    else if k < 4096 then
      if c > 0 then
        let (h, q) ← hiOf k
        t := t + c * h; us := .le c (.var k) (.num h) q :: us
      else if let some (l, q) := (← get).lo[k]? then
        t := t + c * l; us := .le (-c) (.num l) (.var k) q :: us
    else if c > 0 then
      let (h, q) ← hiOf (k / 4096); let (h', q') ← hiOf (k % 4096)
      t := t + c * (h * h' : Nat)
      us := .le c (.mul (.var (k / 4096)) (.var (k % 4096))) (.mul (.num h) (.num h')) (← mkAppM ``Nat.mul_le_mul #[q, q']) :: us
  return (t, us)

def boundVal (p : QPoly) : LM Rat := do
  let mut t : Rat := 0
  for (k, c) in p.toList do
    if k == 0 then t := t + c
    else if k < 4096 then
      if c > 0 then t := t + c * (← hiOf k).1 else t := t + c * (← loOf k)
    else if c > 0 then t := t + c * ((← hiOf (k / 4096)).1 * (← hiOf (k % 4096)).1 : Nat)
  return t

/-- A proof of `a ≤ b`. -/
def elimLe (a b : Expr) (globals : List Expr) (quo neg : Bool) (seed : Option (Nat × Rat)) : LM (Option Expr) := do
  let ea ← reify a; let eb ← reify b
  let mut p := (toQ ea).addMul (-1) 0 (toQ eb)
  let mut us : List Use := []
  let finish (p : QPoly) (us : List Use) : LM Expr := do
    let us := (← boundUses p).2 ++ us
    let k := us.foldl (fun k u => match u with | .eq c .. | .le c .. => Nat.lcm k c.den) 1
    let (ρ, fs, hs) ← assemble us k
    let chk := mkApp4 (mkConst ``Lin.checkLe) (mkRawNatLit k) (eExpr ea) (eExpr eb) fs
    let prf := mkAppN (mkConst ``Lin.le_of_check) #[ρ, mkRawNatLit k, eExpr ea, eExpr eb, fs, hs,
      mkApp2 (mkConst ``eagerReduce [0]) (← mkEq chk (mkConst ``true)) (← mkEqRefl (mkConst ``true))]
    sealed (← mkLE a b) prf
  let B : Rat := two64
  let atoms := (← get).atoms
  let expandQuo (p : QPoly) (us : List Use) (node : Option Nat) : LM (QPoly × List Use) := do
    let mut p := p; let mut us := us
    for (k, c) in p.toList do
      if k < 4096 && c > 0 then
        if let some (x, n) := quot? atoms[k]! then
          if node.isNone || nodeOf? x == node then
            let v ← atomIx x
            p := QPoly.addTerm (p.erase k) v (c / n)
            us := .le (c / n) (.mul (.num n) (.var k)) (.var v) (mkApp2 (mkConst ``Nat.mul_div_le) x (lit n)) :: us
    return (p, us)
  for d in (← get).defs do
    if (← boundVal p) < 1 then return some (← finish p us)
    if quo then
      (p, us) ← expandQuo p us (some d.node)
      (p, us) ← expandQuo p us (nodeOf? atoms[d.low]!)
    (p, us) := intoProducts d p us
    let cr := p.getD d.low 0
    let lam : Rat ← match d.carry with
      | some s => do
        let cs := p.getD s 0
        let sgn := d.poly.getD s 0
        if (← known s).isSome then pure (if neg then cr else max cr 0)
        else if sgn > 0 then pure (if cs > 0 || neg then cs / B else 0)
        else pure (if cs + B * cr > 0 || neg then -cs / B else cr)
      | none => do
        if (cr ≤ 0 && !neg) || (← known d.low).isSome then pure 0
        else
          -- a piece whose upper cut is not taken up by another piece is bounded as it is
          let cut := d.poly.toList.any fun (k, c) => k != d.low && k != 0 && k < 4096 && c > 0 &&
            (quot? atoms[k]!).isSome && (if cr > 0 then p.getD k 0 < c * cr else p.getD k 0 > c * cr)
          let odd := d.poly.toList.any fun (k, _) => k != 0 && k < 4096 && (nodeOf? atoms[k]!).isNone && (quot? atoms[k]!).isNone
          pure (if cut || odd then 0 else cr)
    let lam := match seed with
      | some (n, w) => if n == d.node then w else lam
      | none => lam
    if lam != 0 then
      p := p.addMul (-lam) 0 d.poly; us := .eq lam 0 d.l d.r d.prf :: us
  if (← boundVal p) < 1 then return some (← finish p us)
  if quo then (p, us) ← expandQuo p us none
  for g in globals do
    let (l, r) ← match (← instantiateMVars (← inferType g)).getAppFnArgs with
      | (``LE.le, #[_, _, l, r]) => pure (l, r)
      | (``LT.lt, #[_, _, l, r]) => pure (mkNatAdd l (lit 1), r)
      | _ => continue
    let el ← reify l; let er ← reify r
    let q := (toQ el).addMul (-1) 0 (toQ er)
    let ratios := q.toList.filterMap fun (k, c) => if k != 0 && c > 0 then some (p.getD k 0 / c) else none
    let mut best := (← boundVal p, (0 : Rat))
    for lam in ratios do
      if lam > 0 then
        let v ← boundVal (p.addMul (-lam) 0 q)
        if v < best.1 then best := (v, lam)
    if best.2 != 0 then
      p := p.addMul (-best.2) 0 q; us := .le best.2 el er g :: us
  if (← boundVal p) < 1 then return some (← finish p us)
  trace[Meta.debug] "elimLe {a}: bound {(← boundVal p).floor}, left {p.toList.map fun (k, c) => (if k < 4096 then atoms[k]! else mkNatLit k, c.floor)}"
  return none

def elimLe' (a b : Expr) (globals : List Expr) : LM (Option Expr) := do
  for (quo, neg) in [(true, false), (false, false), (true, true), (false, true)] do
    if let some p ← elimLe a b globals quo neg none then return some p
  -- start from the equation of a bit on which the proof has been split
  for d in ← getLCtx do
    let some n := nameIx "s" d.userName | continue
    for j in [0:11] do
      for w in [(2 : Rat) ^ (64 * j), -(2 : Rat) ^ (64 * j)] do
        for (quo, neg) in [(true, false), (false, false), (true, true), (false, true)] do
          if let some p ← elimLe a b globals quo neg (some (n, w)) then return some p
  return none

def hyps (ts : Array (TSyntax `term)) : TacticM (List Expr) := ts.toList.mapM (fun (t : TSyntax `term) => Tactic.elabTerm t.raw none)

/-- Takes a call off `hs` and adds the callee's specification at its arguments as `c`. -/
elab "fn_app " h:term : tactic => withMainContext do
  let h ← Tactic.elabTerm h none
  let hs ← getFVarId (mkIdent `hs)
  let σ := (← instantiateMVars (← hs.getType)).getArg! 1
  let some (.app _ _ _ e, g, _) ← pop (← getMainGoal) hs | throwError "not a call"
  g.withContext do
  let y := (← instantiateMVars (← inferType e)).getArg! 0
  let t ← instantiateMVars (← inferType h)
  let t ← if t.isForall then pure t else pure ((← unfoldDefinition? t (ignoreTransparency := true)).getD t).headBeta
  let .forallE _ _ b _ := t | throwError "specification: {t}"
  let ty := (b.instantiate1 y.appArg!).replace fun x =>
    if x.isAppOfArity ``Calls.fn 3 && x.appArg! == y.appArg! then some y else none
  let prf ← mkExpectedTypeHint (mkApp (← mkExpectedTypeHint h t) y.appArg!) ty
  let r ← normSub σ #[e] ty
  let prf ← match r.proof? with
    | some q => mkEqMP q prf
    | none => pure prf
  let (_, g) ← note g `c r.expr prf
  replaceMainGoal [← g.clear e.fvarId!]

syntax "fn_le" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| fn_le $[[$ts,*]]?) => withMainContext do
    let gl ← hyps ((ts.map (·.getElems)).getD #[])
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let (a, b, strict) ← match t.getAppFnArgs with
      | (``LE.le, #[_, _, a, b]) => pure (a, b, false)
      | (``LT.lt, #[_, _, a, b]) => pure (mkNatAdd a (lit 1), b, true)
      | _ => throwError "not an inequality"
    let (some p, _) ← (do gather; elimLe' a b gl).run {} | throwError "fn_le failed"
    g.assign (← if strict then mkExpectedTypeHint p t else pure p)

syntax "fn_carries" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| fn_carries $[[$ts,*]]?) => withMainContext do
    let gl ← hyps ((ts.map (·.getElems)).getD #[])
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let (new, _) ← (do
      gather
      let defs := (← get).defs
      let mut count : Std.HashMap Nat Nat := {}
      for d in defs do
        for (k, _) in d.poly.toList do
          for v in [k / 4096, k % 4096] do count := count.insert v (count.getD v 0 + 1)
      let atoms := (← get).atoms
      let seen ← IO.mkRef ([] : List Expr)
      t.forEach fun e => do
        if e.isAppOfArity ``seg 3 then
          for w in ← listOf e do seen.modify (mkApp w.appFn! (lit (← natOf w.appArg!)) :: ·)
      let seen ← seen.get
      let t := seen.foldl (fun t w => mkApp t w) t
      let inQuo := atoms.toList.filterMap fun e => (quot? e).map (·.1)
      let mut new := #[]
      for d in defs.reverse do
        let some s := d.carry | continue
        let e := atoms[s]!
        let unused (v : Nat) := count.getD v 0 ≤ 1 && !inQuo.contains atoms[v]! && (t.find? (· == atoms[v]!.appArg!)).isNone
        if (← known s).isSome && unused d.low && (← known d.low).isNone then
          if let some p ← elimLe' atoms[d.low]! (lit 0) gl then
            modify fun c => { c with hi := c.hi.insert d.low (0, p) }
            new := new.push (d.node - 1, ← mkLE atoms[d.low]! (lit 0), p)
        if count.getD s 0 > 1 || (← known s).isSome || inQuo.contains e || (t.find? (· == e.appArg!)).isSome then continue
        if let some p ← elimLe' e (lit 0) gl then
          modify fun c => { c with hi := c.hi.insert s (0, p) }
          new := new.push (d.node, ← mkLE e (lit 0), p)
        else if let some p ← elimLe' (lit 1) e gl then
          modify fun c => { c with lo := c.lo.insert s (1, p) }
          new := new.push (d.node, ← mkLE (lit 1) e, p)
      pure new : LM _).run {}
    let mut g := g
    for (i, ty, p) in new do g := (← note g (Name.mkSimple s!"z{i}") ty p).2
    replaceMainGoal [g]

syntax "fn_mod" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| fn_mod $[[$ts,*]]?) => withMainContext do
    let gl ← hyps ((ts.map (·.getElems)).getD #[])
    let g ← getMainGoal
    let t ← whnfR (← instantiateMVars (← g.getType))
    let (``Dvd.dvd, #[_, _, m, d]) := t.getAppFnArgs | throwError "not a divisibility"
    let (``HSub.hSub, #[_, _, _, _, a, b]) := d.getAppFnArgs | throwError "not a difference"
    let a := a.appArg!; let b := b.appArg!
    let m ← natOf m.appArg!
    let (p, _) ← (do
      gather
      let ea ← reify a; let eb ← reify b
      let mut p := (toQ ea).addMul (-1) 0 (toQ eb)
      let mut us : List Use := []
      for d in (← get).defs do
        (p, us) := intoProducts d p us
        let c := p.getD d.low 0
        if c != 0 && (← known d.low).isNone then
          p := p.addMul (-c) 0 d.poly; us := .eq c 0 d.l d.r d.prf :: us
      let atoms := (← get).atoms
      -- an equation between known values ties the others that it contains
      for d in (← get).defs do
        if (← known d.low).isSome && isLinear d.poly then
          for (k, c) in d.poly.toList do
            if k != 0 && c.num.natAbs == 1 && (← known k).isNone && (p.getD k 0).num.natAbs % m != 0 then
              let lam := p.getD k 0 / c
              p := p.addMul (-lam) 0 d.poly; us := .eq lam 0 d.l d.r d.prf :: us
              break
      for (k, c) in p.toList do
        if k != 0 && k < 4096 then
          if let some v ← known k then
            let q ← if v == 0 then mkAppM ``Nat.eq_zero_of_le_zero #[(← hiOf k).2]
              else mkAppM ``Nat.le_antisymm #[(← hiOf k).2, ((← get).lo[k]!).2]
            p := QPoly.addTerm (p.erase k) 0 (c * v); us := .eq c 0 (.var k) (.num v) q :: us
          else if (← hiOf k).1 == 0 then
            p := p.erase k; us := .eq c 0 (.var k) (.num 0) (← mkAppM ``Nat.eq_zero_of_le_zero #[(← hiOf k).2]) :: us
          else if c.num.natAbs % m != 0 then
            if let some q ← elimLe' atoms[k]! (lit 0) gl then
              p := p.erase k; us := .eq c 0 (.var k) (.num 0) (← mkAppM ``Nat.eq_zero_of_le_zero #[q]) :: us
            else
              let some q ← elimLe' atoms[k]! (lit 1) gl | throwError "left over: {c.num} * {atoms[k]!}"
              let some q' ← elimLe' (lit 1) atoms[k]! gl | throwError "left over: {c.num} * {atoms[k]!}"
              p := QPoly.addTerm (p.erase k) 0 c; us := .eq c 0 (.var k) (.num 1) (← mkAppM ``Nat.le_antisymm #[q, q']) :: us
      if let some (k, c) := p.toList.find? (fun (_, c) => c.num.natAbs % m != 0) then
        throwError "left over: {c.num} * {atoms[k / 4096]!} * {atoms[k % 4096]!}"
      let (ρ, fs, hs) ← assemble us 1
      let chk := mkApp4 (mkConst ``Lin.checkDvd) (mkRawNatLit m) (eExpr ea) (eExpr eb) fs
      let prf := mkAppN (mkConst ``Lin.dvd_of_check) #[ρ, mkRawNatLit m, eExpr ea, eExpr eb, fs, hs,
        mkApp2 (mkConst ``eagerReduce [0]) (← mkEq chk (mkConst ``true)) (← mkEqRefl (mkConst ``true))]
      sealed t prf : LM _).run {}
    g.assign p

/-- Congruence of natural numbers, in the form that `fn_mod` proves. -/
abbrev Cong (m a b : Nat) : Prop := (m : Int) ∣ (a : Int) - (b : Int)
theorem Cong.cast {m a b : Nat} (h : Cong m a b) : (a : ZMod m) = (b : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff a b m).2 (Nat.modEq_iff_dvd.2 h).symm
theorem Cong.mod {m a b : Nat} (h : Cong m a b) (ha : a < m) : a = b % m := by
  rw [← Nat.mod_eq_of_lt ha]; exact (Nat.modEq_iff_dvd.2 h).symm

theorem zero_of_mask {m : W} {p : Prop} (h : Mask m p) :
    (p ∧ 18446744073709551615 ≤ m.toNat) ∨ (¬ p ∧ m.toNat ≤ 0) := by
  by_cases w : p
  · exact .inl ⟨w, by rw [h.1 w]⟩
  · exact .inr ⟨w, by rw [h.2 w]⟩

macro "bounds" : tactic => `(tactic| (and_intros <;> first | with_reducible assumption | fn_le))

end HashToGroup.Field
