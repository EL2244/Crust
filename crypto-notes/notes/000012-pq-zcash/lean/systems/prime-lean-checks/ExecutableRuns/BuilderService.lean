import LedgerSpec.BuilderHistory
import ExecutableRuns.ProverHelpers
/-! Honest builder and service for the history. -/
namespace RunHarness
open PrimeDesign
/-- What wallets and aggregators ask of a builder: witnesses, with the child node if there is one. -/
structure Svc (Wt : Type) where
  onBlock : Nat → List (W × List W) → IO Unit
  tip : IO (Nat × W)                                   -- epoch index and word of the newest anchor that the next block admits
  lastOf : Nat → IO W                                  -- newest admitted anchor of an epoch
  born : W → Nat → Nat → IO Wt
  lifts : W → W → IO (List (Option Nat × Wt))
  look : Nat → Nat → W → IO (Option Nat × Wt)          -- mode, epoch, word: absent
  has : Nat → Nat → W → IO (Option Nat × Wt)           -- member
  cheat : Nat → Nat → W → IO Unit                      -- negative vectors: mode, epoch, word to hide
  save : IO (IO Unit)
  shut : Nat → IO (List (Option Nat × Wt)) := fun _ => pure []   -- lifts from the final anchor to what Cross reads
deriving instance Inhabited for Pth
structure Tick where (e ht : Nat) (a0 n : W) (ws : List W) (a1 : W) deriving Inhabited
instance : Inhabited Op := ⟨.list .tg []⟩
instance : Inhabited BuilderHist.Net := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inhabited BuilderHist.Pref := ⟨⟨0, 0⟩⟩
structure Bk where (ref : Nat) (n : BuilderHist.Net) (p : BuilderHist.Pref) (B : W) (cells : List (List W)) deriving Inhabited
structure Indexed where (bks : List Bk) (root : Nat) (rw : W) (lv : List (Array W)) deriving Inhabited  -- levels: leaves first
structure BuilderSvc where
  ticks : Array Tick := #[]
  entry : Array (W × W) := #[]      -- (final of e-1, entry of e)
  last : W := 0
  ends : Array (Nat × W) := #[]
  ixd : Std.HashMap Nat Indexed := {}
  stretches : List (W × W × Nat × Op) := []
  minD : Nat := 1
  ch : Nat × Nat × W := (0, 0, 0)
variable (E : Env) (c : Cfg) (push : BuilderHist.Wt → Option Nat → Option Nat → IO (Nat × BuilderHist.Ob)) (rng : List Nat → Nat → Option BuilderHist.Ob → IO Nat)
partial def bal {α : Type} [Inhabited α] (f : α → α → IO α) (l : List α) : IO α :=
  match l with | [x] => pure x | [] => throw (IO.userError "bal []") | _ => do f (← bal f (l.take (l.length / 2))) (← bal f (l.drop (l.length / 2)))
def joinRouted (a b : Nat × Op) : IO (Nat × Op) := do pure ((← push .routedJoin a.1 b.1).1, .join a.2 b.2)
def cellsOf (R : W) (d : Nat) (ws : List W) : List (List W) :=
  (ws.foldl (fun (a : Array (List W)) x => a.modify (BuilderHist.spell (c.cls R x) d c.cb) (x :: ·)) (.replicate (2 ^ c.cb) [])).toList.map fun l => l ++ .replicate (c.ch * 2 ^ c.cd - l.length) 0
def HonestBuilder.without (x : W) : Op → Op | .list k l => .list k (l.map fun w => if w = x then 0 else w) | .join a b => .join (HonestBuilder.without x a) (HonestBuilder.without x b) | o => o
def otherR (R v : W) : W := (((List.range 99).map fun i => R + num i).find? fun Q => BuilderHist.spell (c.cls Q v) 0 1 ≠ BuilderHist.spell (c.cls R v) 0 1).get!
partial def route (R fin : W) (minD d : Nat) (m : Nat) (v : W) (ins : List (Nat × Op)) : IO (List Bk) := do
  let lo := fun (x : Nat × Op) => (pure x : IO _); let two := joinRouted push
  let ws := ins.flatMap (·.2.mem); let cs := cellsOf c R d ws
  if ws = [] ∨ (minD ≤ d ∧ ws.length ≤ 2 * c.room ∧ cs.all (·.length = c.ch * 2 ^ c.cd)) then
    let x ← bal (joinRouted push) (← ins.mapM lo)
    let cs := if m = 3 ∨ m = 7 then cs.map (·.map fun w => if w = v then 0 else w) else if m = 4 ∧ v ∈ ws then cs.rotateLeft 1 else cs
    let x := if m = 7 then (x.1, HonestBuilder.without v x.2) else x; let B := ev E ((Op.cells cs).name c)
    match ← push (.store (num 7) fin x.2 B cs) x.1 none with
    | (r, .bank n p B) => pure [⟨r, n, p, B, cs⟩] | _ => throw (IO.userError "store")
  else
    -- small neighbours merge in pairs
    let mut acc : List (Nat × Op) := []
    for x in ins do
      match acc with
      | y :: r => if 0 < d ∧ (m = 19 ∨ y.2 matches .list ..) ∧ x.2.mem.length + y.2.mem.length ≤ c.room then acc := (← two y x) :: r else acc := x :: acc
      | [] => acc := [x]
    let mut s0 := []; let mut s1 := []
    for x in acc do
      let R := if m = 19 ∧ d = 0 ∧ v ∈ x.2.mem then otherR c R v else R
      let (l1, l0) := x.2.mem.partition fun w => (BuilderHist.spell (c.cls R w) d 1 = 1) ≠ (m = 2 ∧ w = v)
      let (l1, l0) := if m = 1 then (l1.erase v, l0.erase v) else (l1, l0); let sw := m = 14 ∧ v ∈ x.2.mem
      let sd ← push (.halve (num 5) x.2 (ev E ((olist c .tg l0).name c)) (ev E ((olist c .tg l1).name c)) (fill c l0) (fill c l1)) (← lo x).1 none
      s0 := ((← push (.choose sw) sd.1 none).1, olist c .tg (if sw then l1 else l0)) :: s0
      s1 := ((← push (.choose !sw) sd.1 none).1, olist c .tg (if sw then l0 else l1)) :: s1
    pure ((← route R fin minD (d + 1) (if m = 14 ∨ m = 2 then 0 else m) v s0) ++ (← route R fin minD (d + 1) (if m = 14 ∨ m = 2 then 0 else m) v s1))
def pad4 {α : Type} [Inhabited α] (l : List α) : List α := l ++ .replicate ((4 - l.length % 4) % 4) l.getLast!
def rootW : BuilderHist.Ob → W | .tree _ r => r | _ => 0
partial def grow (first : Bool) (l : List (Nat × W)) (lv : List (Array W)) : IO (Nat × W × List (Array W)) := do
  if !first ∧ l.length = 1 then
    if lv.length % c.lv = 0 ∧ 2 ≤ lv.length then return (l[0]!.1, l[0]!.2, lv)
    let t ← push .raise l[0]!.1 none
    return ← grow false [(t.1, rootW t.2)] (lv ++ [.replicate 4 l[0]!.2])
  let l := pad4 l; let a := l.toArray; let w : BuilderHist.Wt := if first then .bankPair else .pairJoin
  let up ← (List.range (l.length / 4)).mapM fun i => do
    let t ← push .treeJoin (← push w a[4 * i]!.1 a[4 * i + 1]!.1).1 (← push w a[4 * i + 2]!.1 a[4 * i + 3]!.1).1
    pure (t.1, rootW t.2)
  grow false up (lv ++ [a.map (·.2)])
variable (st : IO.Ref BuilderSvc)
def indexOf (e : Nat) : IO Indexed := do
  let s ← st.get
  if let some x := s.ixd[e]? then return x
  let R := toyH 5 (.prf, [num e]); let ts := (s.ticks.filter (·.e = e)).toList; let one := fun (t : Tick) => olist c .tg t.ws
  let m := if s.ch.2.1 = e then s.ch.1 else 0; let v := s.ch.2.2
  let ts := if m = 5 then ts.filter (v ∉ ·.ws) else if m = 6 then [] else if m = 18 then (ts.dropWhile (v ∉ ·.ws)).tail else ts
  let ins ← (match ts with
    | [] => do pure [((← push (.emptyRoute s.entry[e]!.2 e R) none none).1, olist c .tg [])]
    | t :: u :: r => do
      if m ≠ 0 then return ← (t :: u :: r).mapM fun t => do pure ((← push (.stampRoute t.a0 e t.n (if m = 19 ∧ v ∈ t.ws then otherR c R v else R)) none none).1, one t)
      let a ← push (.heapStart t.a0 e t.n) none none; let b ← push (.heapAdd u.n) a.1 none
      pure (((← push (.heapRoute R) b.1 none).1, Op.join (one t) (one u)) :: (← r.mapM fun t => do pure ((← push (.stampRoute t.a0 e t.n R) none none).1, one t)))
    | r => r.mapM fun t => do pure ((← push (.stampRoute t.a0 e t.n R) none none).1, one t) : IO (List (Nat × Op)))
  let bks ← route E c push R s.entry[e]!.1 s.minD 0 m v ins
  let (r, w, lv) ← grow c push true (bks.map fun b => (b.ref, ev E (BuilderHist.leaf b.n b.p b.B))) []
  let x : Indexed := ⟨bks, r, w, lv⟩
  st.modify fun s => { s with ixd := s.ixd.insert e x }; pure x
/-- The bank of x: mode 0 as stored, 1 replayed from the tree, 2 from a range over epochs 0..e. -/
def bank (abs : Bool) (mode e : Nat) (x : W) : IO (Option Nat × BuilderHist.Wt) := do
  let v ← indexOf E c push st e
  let some i := v.bks.findIdx? fun b => BuilderHist.spell (c.cls b.n.R x) 0 b.p.d = b.p.bits | throw (IO.userError "no bank")
  let ch := (← st.get).ch; let m := if ch.2 = (e, x) then ch.1 else 0; let tru := v.bks[i]!
  let i := if m = 9 ∨ m = 10 then (i + 1) % v.bks.length else i
  let b := v.bks[i]!; let j := (BuilderHist.spell (c.cls b.n.R x) (if m = 10 then tru else b).p.d c.cb + if m = 8 then 1 else 0) % 2 ^ c.cb
  if m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 15 ∨ m = 16 ∨ m = 17 then
    -- the empty bank of another epoch, or a made-up one, under this epoch's extent
    let o ← indexOf E c push st 2; let z := o.bks[0]!; let j := BuilderHist.spell (c.cls b.n.R x) 0 c.cb
    let w := BuilderHist.Wt.cell z.cells[j]! (sibs E .bn (fun l => chunks c c.cd l.flatten) 1 c.cb z.cells j)
    let lf := ev E (BuilderHist.leaf b.n z.p z.B); let l0 := ev E (BuilderHist.leaf b.n b.p b.B); let l1 := ev E (BuilderHist.leaf z.n z.p z.B)
    if m = 15 then return (z.ref, w)
    if m = 16 then return (b.ref, .cell z.cells[0]! (sibs E .bn (fun l => chunks c c.cd l.flatten) 1 c.cb b.cells (BuilderHist.spell (c.cls b.n.R x) b.p.d c.cb)))
    let t ← if m = 11 then do let q ← push .bankPair b.ref z.ref; push (.down [([l0, l1, l0, l1], 1)]) (← push .treeJoin q.1 q.1).1 none
      else if m = 12 then do pure (← rng [o.root] 0 (some (.tree b.n lf)), .tree b.n 0)
      else if m = 13 then push (.down [([lf, lf, lf, lf], 0)]) v.root none else pure (v.root, .tree b.n 0)
    return ((← push (.opn z.p z.B) t.1 none).1, w)
  if m = 22 then return (b.ref, .mem { listPth E c (x :: b.cells[j]!.tail) 0 with j := j, up := sibs E .bn (fun l => chunks c c.cd l.flatten) 1 c.cb b.cells j })
  if 23 ≤ m ∧ m ≤ 28 then
    -- one child of a true node, the bank word of a true leaf, or the root of a true range leaf is replaced
    let z := (← indexOf E c push st 2).bks[0]!; let j := BuilderHist.spell (c.cls b.n.R x) (if m = 27 then b.p.d else 0) c.cb
    let w := BuilderHist.Wt.cell z.cells[j]! (sibs E .bn (fun l => chunks c c.cd l.flatten) 1 c.cb z.cells j); let lf := ev E (BuilderHist.leaf b.n z.p z.B); let l0 := ev E (BuilderHist.leaf b.n b.p b.B)
    let q ← push .bankPair b.ref b.ref; let t ← push .treeJoin q.1 q.1
    if m = 28 then return ((← push (.opn z.p z.B) (← rng [t.1] 0 (some (.tree b.n lf))) none).1, w)
    let t ← push (.down [([l0, l0, l0, l0].set (m - 23) lf, (m - 23) % 4)]) t.1 none
    return ((← push (.opn (if m = 27 then b.p else z.p) z.B) t.1 none).1, w)
  let mode := if m = 10 then 1 else mode
  let up := sibs E .bn (fun l => chunks c c.cd l.flatten) 1 c.cb b.cells j
  let w := if abs then BuilderHist.Wt.cell b.cells[j]! up else .mem { listPth E c b.cells[j]! (b.cells[j]!.idxOf x) with j := j, up := up }
  if mode = 0 then return (b.ref, w)
  let mut t := v.root
  if mode = 2 then
    let es := List.range' (e - min e 2) (min e 2 + 1)
    t ← rng (← es.mapM fun f => do pure (← indexOf E c push st f).root) (es.idxOf e) none
  let steps := (v.lv.zipIdx.map fun (a, k) => let q := i / 4 ^ k; ((a.extract (q / 4 * 4) (q / 4 * 4 + 4)).toList, q % 4)).reverse
  for g in List.range (steps.length / c.lv) do t := (← push (.down ((steps.drop (g * c.lv)).take c.lv)) t none).1
  pure ((← push (.opn (if m = 10 then tru else b).p b.B) t none).1, w)
def stretchOver (ts : List Tick) : IO (Nat × Op) := do
  let k := (ts.head!.a0, ts.getLast!.a1)
  if let some x := (← st.get).stretches.find? fun x => (x.1, x.2.1) = k then return x.2.2
  let x ← bal (fun a b => do pure ((← push .stretchJoin a.1 b.1).1, Op.join a.2 b.2))
    (← ts.mapM fun t => do
      pure ((← push (.stretchStart t.a0 t.e t.n) none none).1, olist c .anc [t.a1]))
  st.modify fun s => { s with stretches := (k.1, k.2, x) :: s.stretches }; pure x
def svcBuilder : IO (Svc BuilderHist.Wt) := do
  let g := ev E (h .ep [0, num 0]); st.modify fun s => { s with entry := #[(0, g)], last := g, ends := #[(0, g)] }
  pure {
  onBlock := fun ht l => do
    let y := ht / 2 ^ c.lgE; let mut s ← st.get
    for x in l do let a := ev E (h .st [s.last, num y, x.1]); s := { s with ticks := s.ticks.push ⟨y, ht, s.last, x.1, x.2, a⟩, last := a }
    s := { s with ends := s.ends.push (y, s.last) }
    if (ht + 1) % 2 ^ c.lgE = 0 then
      let a := ev E (h .ep [s.last, num (y + 1)]); s := { s with entry := s.entry.push (s.last, a), last := a, ends := s.ends.push (y + 1, a) }
    st.set s
  tip := do pure (← st.get).ends.back!
  lastOf := fun e => do pure ((← st.get).ends.filter (·.1 = e)).back!.2
  born := fun cm e _ => do
    let s ← st.get
    if s.ch.1 = 22 then return .born s.ticks.back!.a0 (pthOf E c cm (olist c .tg [cm])).get!
    let some t := s.ticks.find? fun t => (t.e = e ∨ s.ch.1 = 20) ∧ (if s.ch.1 = 21 then s.ch.2.2 else cm) ∈ t.ws | throw (IO.userError "born")
    pure (.born t.a0 (pthOf E c (if s.ch.1 = 21 then s.ch.2.2 else cm) (olist c .tg t.ws)).get!)
  lifts := fun a b => do
    if a = b ∨ (← st.get).ch.1 = 37 then return []
    let s ← st.get
    let some k := s.ticks.findIdx? (·.a1 = b) | throw (IO.userError "lift target")
    let ts := ((s.ticks.extract 0 (k + 1)).filter fun t => t.e = s.ticks[k]!.e ∨ (32 ≤ s.ch.1 ∧ s.ch.1 < 34 ∧ t.e + 2 ≥ s.ticks[k]!.e)).toList
    let x ← stretchOver c push st ts
    let x ← (if s.ch.1 = 34 then do pure (← rng [x.1] 0 (some (.stretch a b 0 0)), x.2) else if ts.length % 2 = 0 then do pure (← rng [x.1] 0 none, x.2) else pure x : IO (Nat × Op))
    if s.ch.1 = 35 then return [(x.1, .lift (pthOf E c a (olist c .anc [a])))]
    if s.ch.1 = 36 then return [((← push (.stretchStart a ts.getLast!.e ts.getLast!.n) none none).1, .lift none)]
    pure [(x.1, .lift (if a = ts.head!.a0 then none else (pthOf E c a x.2 <|> if s.ch.1 % 2 = 0 then none else pthOf E c b x.2)))]
  look := bank E c push rng st true
  has := bank E c push rng st false
  cheat := fun m e x => st.modify fun s => { s with ch := (m, e, x), ixd := if m ≤ 7 ∨ m = 14 ∨ m = 18 ∨ m = 19 then s.ixd.erase e else s.ixd }
  save := do let s ← st.get; pure (st.set s) }
end RunHarness
