import CircuitFiles.Inputs
import tools.Checks
/-! Advice for the check of an input's table. It is read off the advice of the soundness check, and the check does not trust it. -/
namespace Tools
open CompiledCircuits TowerField RecursiveGate GenericNodeText StepInputs
open RecursiveVerifier.NodeText (Ev)
open NodeHiding.Files (Plan)
abbrev Key := List Nat
structure Ops where
  ops : Array Op := #[]
  cv : Cv := #[]
  tab : Std.HashMap Key Nat := {}
def Ops.norm (b : Ops) (r : Nat) : Nat := match known b.cv r with | some c => 2 * c.toNat + 1 | none => 2 * r
def Ops.key (b : Ops) : Op → Key
  | .app (.call n f _) a => 10 :: n :: f :: a.map b.norm
  | .app o a => code o ++ a.map b.norm
  | .out j r => [20, j, r]
def Ops.push (kv : Nat → Option K) (b : Ops) (o : Op) : Ops := let k := b.key o; let r := b.ops.size
  ⟨b.ops.push o, cpush kv b.cv o, match o with | .app (.call _ _ true) _ => b.tab.insert k r | _ => b.tab.insertIfNew k r⟩
/-- the register of an op, which is added if it is new -/
def mk (kv : Nat → Option K) (o : Op) : StateM Ops Nat := do
  if let some r := (← get).tab[(← get).key o]? then return r
  modifyGet fun b => (b.ops.size, b.push kv o)
def Ops.find (b : Ops) (u : Cn) : Nat := let t := 2 * u.t.toNat + 1
  let side := fun r => match b.ops[r]! with
    | .app .xor [x, g] => (match b.ops[g]! with | .app .gate [h, c] => (match b.ops[h]! with | .app .xor [_, y] => (x, y, c) | _ => (0, 0, 0)) | _ => (0, 0, 0))
    | _ => (0, 0, 0)
  b.tab.getD (10 :: u.n :: u.f :: t :: (u.k.l ++ u.p.l ++ u.q.l).map b.norm) <| let s := u.p.l.map side
    b.tab.getD (code (.node u.f) ++ t :: (u.k.l ++ [s[0]!.2.2] ++ s.map (·.1) ++ s.map (·.2.1)).map b.norm) 0
/-- The op list of a source, with each variable of dv after the term that defines it, and its place in Q. -/
partial def simOf (Q : Array Op) (c : Source) (kv : Nat → Option K) (dv : Nat → Bool) : Prog × Sim := Id.run do
  let p := toProg c.s []; let mut df : Std.HashMap Nat (Nat × Nat) := {}
  for (z, n) in p.zs.zipIdx do
    if let .app .xor [u, t] := p.ops[z]! then if let .app (.var v) _ := p.ops[u]! then if dv v then
      let ask := match p.ops[t]! with | .out _ e => (match p.ops[e]! with | .app (.ext _) _ => true | _ => false) | _ => false
      if ask || !df.contains u then df := df.insert u (t, n)
  let rec go (df : Std.HashMap Nat (Nat × Nat)) (r : Nat) : StateM (Array Op × Array Nat × Array Nat) Nat := do
    let x := (← get).2.1[r]!; if x > 0 then return x - 1
    let d := df[r]?; if let some (t, _) := d then let _ ← go df t
    let o ← match p.ops[r]! with | .app o a => do pure (Op.app o (← a.mapM (go df))) | .out j u => do pure (Op.out j (← go df u))
    modifyGet fun (A, m, e) => (A.size, A.push o, m.set! r (A.size + 1), e.push ((d.map (·.2)).getD 0))
  let ((zs, pub), (ops, _, dz)) := (do
    let z ← p.zs.reverse.mapM (go df); pure (z.reverse, ← p.pub.mapM (go df)) : StateM _ _).run (#[], .replicate p.ops.size 0, #[])
  let za := zs.toArray; let mut b : Ops := Q.foldl (Ops.push kv) {}; let mut μ : Array Nat := #[]
  let (z0, b') := (mk kv (.app (.cst 0) [])).run b; b := b'
  for o in ops do
    let r := μ.size
    let (x, b') := (match o with
      | .app (.var v) _ => if let some y := c.pre v then pure y else if dv v then (match ops[za[dz[r]!]!]! with | .app _ [_, t] => pure μ[t]! | _ => pure 0) else mk kv (.app (.var (c.off + v)) [])
      | .app (.bit v) _ => mk kv (.app (.bit (c.off + v)) [])
      | .app (.ext _) a => do
        let b ← get; let l := a.map (μ[·]!); let m := l.drop 5
        let lo := fun u => let c := b.find u; let o := fun j => b.tab.getD [20, j, c] 0; some ⟨o 0, o 1, o 2, o 3⟩
        pure ((trN lo z0 (four z0 l 1) m 4 0 ((m.length + 127) / 128) true).elim 0 fun u => b.find { u with t := (known b.cv l[0]!).getD 0 })
      | .app o a => mk kv (.app o (a.map (μ[·]!)))
      | .out j u => mk kv (.out j μ[u]!) : StateM Ops Nat).run b
    b := b'; μ := μ.push x
  let hit := Std.HashMap.ofList (zs.zipIdx.map fun (z, n) => (μ[z]!, n)); let f := b; let m := μ
  pure (⟨ops, zs, pub, []⟩, ⟨f.ops.extract Q.size, (m.getD · 0), (dz.getD · 0), (hit.getD · 0), f.find, fun c j => f.tab.getD [20, j, c] 0, z0⟩)

/-- The arithmetic x of an inner proof's verifier reads words of the verifier y: each becomes a port of both. -/
def tie (x y : Part × DerivationTables.Ad) : List (Part × DerivationTables.Ad) := Id.run do
  let (p, L) := x.2; let (q, K) := y.2; let R := (q.run K (2 ^ 30) (fun _ _ => ()) ()).regs; let mut at' : Std.HashMap Kv Nat := {}
  let mut ops := q.ops
  for (o, r) in q.ops.zipIdx do match o with
    | .app (.tri f) a =>  -- the word that holds length, flags and digit
      let n := ops.size; ops := ops ++ #[.app (.cst (.ofNat 64 (64 + f * 2 ^ 32 + 7 * 2 ^ 56))) [], .app (.sc e1) [a[13]!], .app (.sc e2) [a[14]!], .app .xor [n, n + 1, n + 2]]
      at' := at'.insert (vr (256 * K.blk r + 167)) (n + 3)
    | .app (.call ..) a => for (u, j) in a.zipIdx do at' := at'.insertIfNew (place false (K.blk r) j) u
    | _ => at' := at'.insert (R[r]!.at 0).1 r
  let e := p.ops.zipIdx.toList.filterMap fun | (.app (.var v) _, r) | (.app (.bit v) _, r) => some (r, ((L.var v).headD (0, 0)).1, at'[L.var v]?) | _ => none
  let e := e.filterMap fun (r, c, u) => u.map (r, c, ·); let n := names 100000 e.length
  let f := fun (z : Part × DerivationTables.Ad) (l : List Nat) => let T := terms z.2.1.ops
    ({ z.1 with stm := { z.1.stm with port := z.1.stm.port ++ l.map (T[·]!) }, ports := z.1.ports ++ n }, { z.2.1 with port := z.2.1.port ++ l.zip (e.map (·.2.1)) }, z.2.2)
  pure [f x (e.map (·.1)), f (y.1, { q with ops := ops }, K) (e.map (·.2.2))]
/-- The statements of the app of id i. The circuit imp hands its child's root on. -/
def statements [DerivationTables.Shp] (c : Cfg) (i : Nat) (a : Tools.Adv) (F : List Nat) : List (Part × DerivationTables.Ad) := let l := (parts c i).map fun p => (p, a.get p.name)
  let s : Stm := ⟨[], [], (FrameRows.v4 0).l ++ (FrameRows.v4 0).l⟩
  if i = 19 then [(rel "root" s (names 0 8), toProg s F, { noAd.2 with var := fun v => vr (F.getD v 0) })] else
  l.filter (·.1.kind = 0) ++ match l.filter (·.1.kind ≥ 2) with | [x, y] => tie x y | _ => []
/-- The app's statements with their op lists and layouts. Where two of them share a call, its arguments become ports. -/
def appOf (l : List (Part × DerivationTables.Ad)) : List ((Stm × List Nat) × Prog × Lay) := Id.run do
  let mut own : Std.HashMap Nat (Nat × List Nat) := {}; let mut more : Array (List (Nat × Nat × Nat)) := .replicate l.length []; let mut n := 3000
  for ((_, p, L), k) in l.zipIdx do
    for (o, r) in p.ops.zipIdx do
      if let .app (.call ..) a := o then match own[L.blk r]? with
        | none => own := own.insert (L.blk r) (k, a)
        | some (k', a') => if k' ≠ k then for ((x, y), j) in (a.zip a').zipIdx do
            if let .app (.cst _) _ := p.ops[x]! then continue
            if let .out .. := p.ops[x]! then continue
            let c := ((place false (L.blk r) j).headD (0, 0)).1; more := (more.modify k (· ++ [(x, n, c)])).modify k' (· ++ [(y, n, c)]); n := n + 1
  pure (l.zipIdx.map fun ((q, p, L), k) => let T := terms p.ops; let e := more[k]!
    ((⟨q.stm.zs, [], q.stm.port ++ e.map (T[·.1]!)⟩, q.ports ++ e.map (·.2.1)), { p with pub := [], port := p.port ++ e.map fun x => (x.1, x.2.2) }, L))

/-- a word that no op list names is defined by a linear row of T -/
def solveRest (T : Array RowChecker.Row) (l : List (Prog × Lay)) : CompiledCircuits.Adv := Id.run do
  let a := advOf l; let A := l.toArray; let tm := fun r => match (A.getD (r / a.S) noAd).1.ops[r % a.S]! with | .app o _ => Tm.app o .nil | _ => .nil
  let mut h : Std.HashMap Nat Kv := {}
  for r in T do
    if r.ps = [] then
      let f := fun c => h.getD c (a.dl tm c)
      if let [(c, 1)] := (back r.c).filter fun e => f e.1 = [] then h := h.insert c (sub f (back r.c))
  let k := h; pure { a with fr := fun c => k.getD c (a.fr c) }
partial def adviceOf (g : Gt) (i : Nat) (P : Plan) (app : List ((Stm × List Nat) × Prog × Lay)) : Advice := Id.run do
  let y := txt tv g.R g.X i; let s := y.2; let ad := g.a i s; let ks : List Kd := y.1.2; let k := ks.length
  -- the variables of the node's text: held in a word of the table, or defined
  let mut held : Array Bool := .replicate s.nv false; let mut at' : Array Nat := .replicate s.nv 0; let mut n := 0; let mut cur := 0
  let mut ws : Array (Array Nat) := .replicate (2 * k + 1) #[]; let mut all : Array Nat := #[]; let mut ds : Array (Nat × Tm) := #[]; let mut free : Array Bool := .replicate s.nv false
  for e in s.ev do match e with
    | .s j => n := n + 1; cur := if n % 2 = 0 then 0 else if n ≤ 2 * k then 2 * j + 1 else 2 * j + 2
    | .w v => if 99000 ≤ v then held := held.set! v true; ws := ws.modify cur (·.push v); at' := at'.set! v cur; all := all.push v
    | .p v => held := held.set! v true; free := free.set! v true; ws := ws.modify cur (·.push v); at' := at'.set! v cur
    | .d v t => ds := ds.push (v, t)
    | _ => pure ()
  let out := ks.flatMap fun x => x.h.l ++ results x.y
  let (p, blk) := ad.prog ⟨s.z, ds.toList.map (·.2), s.c.reverse.map (fun c => ap c.2.o c.2.a) ++ out⟩ (.replicate (s.c.length + out.length) 0)
  let df := Std.HashMap.ofList ((ds.toList.map (·.1)).zip p.pub)
  -- registers that depend on the draws
  let rec dirty (r : Nat) : StateM (Array Nat) Bool := do
    let x := (← get)[r]!; if x > 0 then return x = 2
    let b : Bool ← match p.ops[r]! with
      | .app (.var v) _ | .app (.bit v) _ => if v < 99000 then pure (decide (10 ≤ v ∧ v < 300)) else if held[v]! ∧ at'[v]! % 2 = 1 then pure false else if free[v]! then pure true else dirty df[v]!
      | .app (.ext n) a => if n = 6 ∨ n = 7 then pure true else a.anyM dirty
      | .app _ a => a.anyM dirty
      | .out _ u => dirty u
    modify (·.set! r (if b then 2 else 1)); pure b
  let dt := ((p.pub ++ p.zs).forM (fun r => do let _ ← dirty r) |>.run (.replicate p.ops.size 0)).2
  let mut name : Std.HashMap Nat Nat := {}
  for (sl, j) in slots g i do
    let aw := (verifier g (sl.headD 0)).y.2.ev.filterMap fun | .w v | .p v => some v | _ => none
    if aw.size ≠ ws[2 * j + 1]!.size then panic! s!"words {aw.size} {ws[2 * j + 1]!.size}"
    for (v, u) in ws[2 * j + 1]!.zip aw do name := name.insert v ((1 + j) * 2 ^ 24 + u)
    for (v, u) in (ws[2 * j + 2]!.filter fun v => dt[df[v]!]! = 1).zipIdx do name := name.insert v ((8 + j) * 2 ^ 24 + 6 + u)
  let nm := fun v => if v < 99000 then v else name.getD v (2 ^ 22 + v)
  let none' : Nat → Option K := fun _ => none
  let rec em (r : Nat) : StateT (Array Nat × Std.HashMap Nat Nat) (StateM Ops) Nat := do
    let x := (← get).1[r]!; if x > 0 then return x - 1
    let q ← match p.ops[r]! with
      | .app (.var v) _ => if 99000 ≤ v ∧ !held[v]! then em df[v]! else mk none' (.app (.var (nm v)) [])
      | .app (.bit v) _ => mk none' (.app (.bit (nm v)) [])
      | .app o a => do
        if isC o ∨ o = .alu then
          let l ← a.dropLast.mapM em; let q ← modifyGetThe Ops fun b => (b.ops.size, b.push none' (.app o l))
          for j in [0:(match o with | .call _ _ true => 8 | .alu => 3 | _ => 4)] do let _ ← mk none' (.out j q)
          modify fun (m, b) => (m, b.insert q (blk r)); pure q
        else mk none' (.app o (← a.mapM em))
      | .out j u => do mk none' (.out j (← em u))
    modify fun (m, b) => (m.set! r (q + 1), b); pure q
  let names := app.flatMap (·.1.2); let var := fun v => mk none' (.app (.var v) [])
  let (((zs, o, exA, exS, exP), (_, qb)), b) := ((do
    let o ← p.port.mapM (em ·.1)
    let zs ← (p.zs.filter (dt[·]! = 1)).filterMapM fun z => do
      if let .app .xor [a, c] := p.ops[z]! then if (← em a) = (← em c) then return none
      pure (some (← em z))
    let o := (o.drop s.c.length).toArray; let w := fun j => (ks.take j).foldl (fun n x => n + 4 + (results x.y).length) 0
    let dg := fun j => (o.extract (w j) (w j + 4)).toList
    let F := (← [300, 301, 302, 303].mapM (var ·)) ++ (← (List.range k).mapM fun j => do
      let c := 1000 * j + 1000; pure ((← [c + 6, c + 7, c + 8, c + 9].mapM (var ·)) ++ dg j ++ (← [c, c + 1].mapM (var ·)))).flatten
    let exA ← names.mapM fun n => if n < 1000 then pure F[n]! else var (2 ^ 23 + n)
    let exS := (← (List.range 10).mapM (var ·)) ++ (← mk none' (.app (.bit 304) [])) :: (← (shownV g i).mapM (var ·))
    let exP ← (List.range k).mapM fun j => do let c := 1000 * j + 1000; pure ((← [c, c + 1, 2, 3, 4, 5].mapM (var ·)) ++ dg j)
    pure (zs, (Array.range k).map fun j => (o.extract (w j + 4) (w (j + 1))).toList, exA, exS, exP.flatten) : StateT _ (StateM Ops) _).run (.replicate p.ops.size 0, {})).run {}
  let Q := b.ops
  let cls := Q.foldl (fun (c : Array Nat) o => c.push (match o with
    | .app (.var v) _ | .app (.bit v) _ => let n := v / 2 ^ 24; if n = 0 then 0 else if n < 8 then 2 * n - 1 else 2 * (n - 8) + 2
    | o => (StepInputs.args o).foldl (fun m r => max m (c.getD r 0)) 0)) #[]
  let Z := (Array.range (2 * k + 1)).map fun n => zs.filter (cls[·]! = n)
  -- layouts
  let col := Std.HashMap.ofList (app.flatMap fun x => x.1.2.zip (x.2.1.port.map (·.2)))
  let back := Std.HashMap.ofList ((Array.range s.nv).toList.map fun v => (nm v, v))
  let L : Lay := ⟨fun v => if 2 ^ 23 ≤ v ∧ v < 2 ^ 24 then (let c := col.getD (v - 2 ^ 23) 0; if c = 0 then [] else vr c) else ad.var (back.getD v 0), (qb.getD · 0), fun _ _ => []⟩
  let G := NodeHiding.Files.tab 32 16384 (RecursiveVerifier.ProductDecider.Gm (g.R.C i))
  let adv := solveRest (limbs (freeRows P fun q r => (G.getD q #[]).getD r [])) ((⟨Q, Z.toList.flatten, [], []⟩, L) :: app.map (·.2))
  let rec form (r : Nat) : Kv := match p.ops[r]! with
    | .app (.var v) _ | .app (.bit v) _ => ad.var v
    | .app (.cst c) _ => ck c
    | .app (.sc c) [a] => scl c (form a)
    | .app _ a => (a.map form).foldr add []
    | _ => []
  let a : Advice := ⟨Q, (Z.getD · []), exA, exS, exP, (o.getD · []), (noAd.1, ⟨#[], id, id, id, fun _ => 0, fun _ _ => 0, 0⟩), fun j d y =>
      let c := 1000 * j + 1000; let dv := y.2.ev.foldl (fun (h : Array Bool) e => match e with | .d v _ => h.set! v true | .w v => h.set! v false | _ => h) (.replicate y.2.nv false)
      simOf Q ⟨⟨y.2.z, results y.1.1, []⟩, (1 + j) * 2 ^ 24, fun t => if t < 10 then exP[10 * j + t]? else none, false⟩
        (fun t => if t = c + 1 then some (Leaf.n64 (g.X.lo d)) else if 2 ≤ t ∧ t < 6 then (words g d)[t]? else none) (dv.getD · false),
    fun j => simOf Q ⟨quotS (g.wd (((g.kids i).getD j []).headD 0)), (8 + j) * 2 ^ 24, fun t => if t < 6 then (o.getD j [])[16 + t]? else none, false⟩ none' fun _ => false,
    fun n => (app.getD n ((⟨[], [], []⟩, []), noAd)).2.1, fun j => (ks[j]?.map (sizes ·.y)).getD [], adv, fun _ => [], (toProg · []),
    fun n => (app.getD n ((⟨[], [], []⟩, []), noAd)).2.2, (col.getD · 0)⟩
  let ww := if k = 0 then #[] else ((weightText g i a).run { nv := 2 ^ 22 }).2.ev.filterMap fun | .w v => some v | _ => none
  let mut vr' := Std.HashMap.ofList (ww.zip (all.extract (all.size - 3 - 3 * ((3 * k + 7) / 8) - ww.size)) |>.toList.map fun (x, v) => (x, ad.var v))
  let mut rest := (p.port.drop s.c.length).map (·.1)
  for (x, j) in ks.zipIdx do
    let l := (results x.y).length
    for (r, t) in ((rest.drop 4).take l).zipIdx do vr' := vr'.insert (20000 * j + 20000 + t) (form r)
    rest := rest.drop (4 + l)
  let h := vr'
  pure { a with frame := simOf Q ⟨frameS g i (app.map (·.1)), 0, fun _ => none, true⟩ none' fun _ => false, var := (h.getD · []) }
end Tools
