import LedgerSpec.Statement
import ExecutableRuns.ArchiveService
import ExecutableRuns.WireEncoder
/-! Honest wallet, host, aggregator, miner. Every node is run as it is pushed; every block is run as it is mined. -/
namespace RunHarness
open PrimeDesign
deriving instance Inhabited for Note, Acct, Role, Item, Eff, Body, Seed, Group
structure Sim (Hi : Hist) where
  (E : Env) (c : Cfg) (dag : IO.Ref (Array (Wit Hi × Option Nat × Option Nat))) (obs : IO.Ref (Array (Obj Hi)))
  (blocks : IO.Ref (Array Str)) (view : IO.Ref (View Hi)) (presses : IO.Ref (Array (Seed × Bool × Group × Eff × List Act × List Far))) (ctr : IO.Ref Nat) (cur : IO.Ref W) (pages : IO.Ref (List Page)) (held : IO.Ref (List (Acct × W × Note))) (svc : Svc Hi.Wt)
variable {Hi : Hist}
def pushTo (E : Env) (c : Cfg) (dag : IO.Ref (Array (Wit Hi × Option Nat × Option Nat))) (obs : IO.Ref (Array (Obj Hi)))
    (w : Wit Hi) (l r : Option Nat) : IO (Nat × Obj Hi) := do
  let a ← obs.get; let n := a.size
  let o ← must E s!"step {w.ctorIdx} at node {n}" (step c w (l.bind (a[·]?)) (r.bind (a[·]?)))
  obs.modify (·.push o); dag.modify (·.push (w, l, r)); pure (n, o)
/-- Objects go under one Range (with an empty leaf); number k is opened again, through Sub and Id; fake is opened in its place. -/
def ranged (E : Env) (c : Cfg) (dag : IO.Ref (Array (Wit Hi × Option Nat × Option Nat))) (obs : IO.Ref (Array (Obj Hi))) (l : List Nat) (k : Nat) (fake : Option (Obj Hi)) : IO Nat := do
  let p := fun w a b => do let y ← pushTo E c dag obs w a b; pure (y.1, match y.2 with | .range r => r | _ => 0)
  let sd ← l.zipIdx.mapM fun (i, n) => do let y ← p .rangeStart i none; pure (y, if n = k then some (0, ([] : List W)) else none)
  let y ← bal (fun a b => do pure (← p .rangeJoin a.1.1 b.1.1, (a.2.map fun (j, u) => (j, b.1.2 :: u)) <|> (b.2.map fun (j, u) => (j + 2 ^ u.length, a.1.2 :: u)))) sd
  let z ← p .rangeEmpty none none; let b := l.length % 2 = 0
  let top ← if b then p .rangeJoin z.1 y.1.1 else p .rangeJoin y.1.1 z.1
  let t ← p .id (← p (if b then .rangeSub 0 y.1.2 true else .rangeSub y.1.2 0 false) top.1 none).1 none
  let some o := fake <|> (← obs.get)[l[k]!]? | throw (IO.userError "ranged")
  pure (← p (.rangeOpen o y.2.get!.1 y.2.get!.2) t.1 none).1
def mkSim (E : Env) (c : Cfg) (Hi : Hist) (f : (Hi.Wt → Option Nat → Option Nat → IO (Nat × Hi.Ob)) → (List Nat → Nat → Option Hi.Ob → IO Nat) → IO (Svc Hi.Wt)) : IO (Sim Hi) := do
  let dag ← IO.mkRef #[]; let obs ← IO.mkRef #[]
  let svc ← f (fun w l r => do match ← pushTo E c dag obs (.hist w) l r with | (n, .hist o) => pure (n, o) | _ => throw (IO.userError "hist"))
    fun l k o => ranged E c dag obs l k (o.map .hist)
  pure ⟨E, c, dag, obs, ← IO.mkRef #[], ← IO.mkRef (← must E "genesis" (validate c Hi accToy [])), ← IO.mkRef #[], ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef [], ← IO.mkRef [], svc⟩
/-- A node with a set: index, anchor, members (ascending). -/
structure Ref where (i : Nat) (a : W) (ws : List W) deriving Inhabited
/-- A stamped transaction and the stripped ones under it. -/
structure Pend where (tx : Body × List Str) (st : Ref) (guests : List (Body × List Str)) deriving Inhabited
/-- A group and those who sign: devices (a press is logged) or bare host keys; batch = links a walk. -/
structure GIn where (G : Group) (seeds : List Seed) (dev : Bool := true) (batch : Nat := 100) (seen : List Act := []) (far : List Far := [])
namespace Sim
variable (s : Sim Hi)
def push (w : Wit Hi) (l r : Option Nat := none) : IO Nat := do pure (← pushTo s.E s.c s.dag s.obs w l r).1
def obj (i : Nat) : IO (Obj Hi) := do match (← s.obs.get)[i]? with | some o => pure o | none => throw (IO.userError "obj")
def rand : IO W := do s.ctr.modify (· + 1); pure (toyH 77 (.prf, [num (← s.ctr.get)]))
def e {α : Type} [Inhabited α] (p : Pg α) : α := ev s.E p
def ht : IO Nat := do pure (← s.view.get).ch.len
def seed (n : Nat) : IO Seed := do pure ⟨1, (le 32 n, ← s.rand), ← s.rand, [(2, le 3 n)]⟩
def solo (x : Seed) : Acct := ⟨x.alg, 1, [x.key], x.vr⟩
def note (a : Acct) (i : W) (v : Nat) : IO Note := do
  let o : Note := ⟨(s.e (a.addr i)).2.2, v, ← s.rand, ← s.rand⟩; s.held.modify ((a, i, o) :: ·); pure o
def sets (k : Kind) (l r : List W) : Sets × List W := let o := sorted (l ++ r)
  (⟨num 9, fill s.c l, fill s.c r, fill s.c o, s.e ((olist s.c k o).name s.c)⟩, o)
def liftTo (x : Ref) (b : W) : IO Ref := do
  let mut i := x.i
  for (k, w) in ← s.svc.lifts x.a b do i ← s.push (.lift w) i k
  pure { x with i := i, a := match ← s.obj i with | .act a _ _ | .bun a _ _ | .stamp a _ | .liveHd _ _ a => a | _ => b }
/-- The service's segment over epochs es .. en - 1 for the values f e; with joinParts, two halves are joined. -/
partial def segment (mode : Nat) (joinParts : Bool) (f : Nat → W) (es en : Nat) : IO Nat := do
  if joinParts ∧ es + 2 ≤ en then
    let m := (es + en) / 2
    return ← s.push (.clearJoin ((List.range' m (en - m)).map f)) (← segment mode false f es m) (← segment mode false f m en)
  let (k, w) ← s.svc.look mode es (f es); let mut i ← s.push (.clearOpen w (f es)) k
  for y in List.range' (es + 1) (en - es - 1) do let (k, w) ← s.svc.look mode y (f y); i ← s.push (.clearExtend w (f y)) i k
  if mode = 2 then ranged s.E s.c s.dag s.obs [i, i, i] 1 none else pure i
def shift (sp : Nat) (b : W) : IO Nat := do match ← s.obj sp with | .liveHd _ _ a => pure (← s.liftTo ⟨sp, a, []⟩ b).i | _ => throw (IO.userError "shift")
def shutAt (i e : Nat) : IO Nat := do (← s.svc.shut e).foldlM (fun i x => s.push (.lift x.2) i x.1) i
def secret (o : Note) (ak nk : W) : IO (Nat × W × W) := do
  let i ← s.push (.noteStart o.v o.psi o.rcm ak nk)
  match ← s.obj i with | .secret cm _ _ mq => pure (i, cm, mq) | _ => throw (IO.userError "secret")
/-- Secret and Live headers of a note at epoch e. -/
def liveHd (o : Note) (ak nk : W) (e0 e mode : Nat) : IO (Nat × Nat) := do
  let (sec, cm, mq) ← s.secret o ak nk; let f := fun y => s.e (nf mq y)
  if e ≤ e0 then return (sec, ← s.push (.liveOpen (← s.svc.born cm e0 e) e0) sec)
  let u ← s.push .bind (← s.segment mode false f e0 (e0 + 1)) sec
  let sp ← if mode = 3 then do s.push .cross (← s.shutAt (← s.shift (← s.push (.liveOpen (← s.svc.born cm e0 e0) e0) sec) (← s.svc.lastOf e0)) e0) u
    else do let (k, w) ← s.svc.has mode e0 cm; s.push (.oldOpen w) u k
  if e = e0 + 1 then return (sec, sp)
  pure (sec, ← s.push .liveExtend sp (← s.push .bind (← s.segment mode (mode ≠ 0) f (e0 + 1) e) sec))
/-- cur: the txid word that the next actions carry. -/
def on (x : Eff) : IO W := do let t := s.e x.txid; s.cur.set t; pure t
def note' (o : Note) : IO Unit := s.held.modify fun l => ((l.find? (·.2.2.pk = o.pk)).toList.map fun z => (z.1, z.2.1, o)) ++ l
def spendAct (sec sp : Nat) (theta ak nk : W) : IO (Ref × W × W × W) := do
  let b ← s.push .spendAttach sp sec
  let .sph id n0 n1 a _ _ ← s.obj b | throw (IO.userError "sph")
  let r := s.e (rkIn theta id ak); let t ← s.cur.get
  pure (⟨← s.push (.spendRoot theta ak nk t (n1 < n0)) b, a, [s.e (dRoot r t (asc (n0, n1)))]⟩, r, asc (n0, n1))
/-- pd: another list under the pad (negative vectors). -/
def outAct (o : Note) (theta au a : W) (pd : Option (List W) := none) : IO (Ref × W × W × W) := do
  let b ← s.push (.outputAttach o.rcm o.pk o.v); let t ← s.cur.get; s.note' (o.at t)
  let r := s.e (rkOut theta o.rcm o.pk o.v au); let p := pd.getD [o.rcm, o.pk, num o.v, r]; let cm := s.e (o.at t).cm; let pad := s.e (h .pad p)
  pure (⟨← s.push (.outputRoot theta au t a (pad < cm)) b, a, [s.e (dRoot r t (asc (cm, pad)))]⟩, r, asc (cm, pad))
def merge (x y : Ref) : IO Ref := do let (z, o) := s.sets .act x.ws y.ws; pure ⟨← s.push (.merge z) x.i y.i, x.a, o⟩
/-- theta, au, beta of item i. -/
def blinds (G : Group) (i : Nat) : W × W × W := let y := G.items[i]!
  let be := s.e (if y.role = .spend then h .prf [G.acct.vr, y.own.getD 0, 0] else h .be (y.k :: if y.role = .fee then G.ins else []))
  (y.theta, s.e (do h .ak [← G.acct.avk, be]), be)
/-- What AuthWalk opens for item i. -/
def opening (G : Group) (i : Nat) : Bool × W × W := let y := G.items[i]!; let (th, _, be) := s.blinds G i; let cm := s.e y.o.cm
  match y.role with
  | .fee => (true, s.e (do h .fm [num y.o.v, ← h .fb [y.o.pk, y.o.rcm], num y.em, num y.fm]), be)
  | .out => (false, s.e (h .ou [th, y.o.rcm, y.o.pk, num y.o.v]), be)
  | .spend => (false, s.e (h .sp [th, cm]), be)
def linkOf (a : Acct) (y : Bool × W × W) : Link := (y.1, s.e do h (if y.1 then .fcw else .rk) [y.2.1, ← h .ak [← a.avk, y.2.2]])
def farOf (G : Group) (i : Nat) : Far := let y := G.items[i]!; let au := (s.blinds G i).2.1
  if y.role = .fee then ⟨true, y.o.pk, y.o.rcm, au, y.o.v, y.fm, y.em⟩ else ⟨false, y.theta, s.e y.o.cm, au, 0, 0, 0⟩
def signW (a : Acct) (m cl : W) (next left place : Nat) (sig : Str) : Sign := let lv := a.ks.map fun k => s.e (leaf k); let f := fun (l : List W) => (pure (l.headD 0) : Pg W)
  ⟨a.alg, a.t, s.e (tree .kn f 1 4 lv), s.e (h .hv [a.vr]), m, cl, next, left, a.ks[place]!, place, sibs s.E .kn f 1 4 lv place, sig⟩
/-- Signatures counted, then the list walked; prev is an earlier closed Auths to grow. -/
def auths (a : Acct) (m : W) (op : List (Bool × W × W)) (sigs : List (Nat × Str)) (batch : Nat) (prev : Option Ref) : IO Ref := do
  let ls := op.map (s.linkOf a); let c0 := s.e (h .c0 []); let cl := s.e (links c0 ls); let avk := s.e a.avk
  let mut i := prev.map (·.i); let mut next := 0; let mut left := a.t; let mut ws := (prev.map (·.ws)).getD []
  for (p, g) in sigs do
    if batch = 0 ∧ left = 1 then
      let (z, o) := s.sets .act [] (ls.map fun l => s.e (aRoot m l)); return ⟨← s.push (.exact z []) (← s.push (.last (s.signW a m cl next 1 p g) op) i), s.e (h .on [avk, m]), o⟩
    i := some (← s.push (.authSign (s.signW a m cl next left p g)) i); next := p + 1; left := left - 1
  let mut n := op.length; let mut first := some (num next)
  while n > 0 do
    let k := n - batch; let (z, o) := s.sets .act ws (((ls.take n).drop k).map fun l => s.e (aRoot m l))
    i := some (← s.push (.authWalk avk m first (s.e (links c0 (ls.take k))) ((op.take n).drop k) z) i); ws := o; n := k; first := none
  pure ⟨i.get!, s.e (h .on [avk, m]), ws⟩
def approve (g : GIn) (x : Eff) : IO (List (Nat × Str) × List (W × Str)) := do
  let mut a := []; let mut t := []
  for d in g.seeds do
    let wh := ((press d true g.G x g.seen g.far).run s.E).isSome
    let sh ← must s.E "press" (press d wh g.G x g.seen g.far)
    if g.dev then s.presses.modify (·.push (d, wh, g.G, x, g.seen, g.far))
    let sg := sh.signed.map fun y => toySign y.1 y.2.1 y.2.2
    a := a ++ [(g.G.acct.ks.idxOf d.key, sg.head!)]; t := t ++ ((x.pick g.G.ins).map (·.id)).zip sg.tail
  pure (a, t)
def close (b : Ref) : IO Ref := do pure ⟨← s.push .close b.i, b.a, [s.e (do h .wd [← name s.c .act b.ws])]⟩
def effOf (gs : List Group) (tin : List TIn) (tout : List (W × Nat)) (memo : Str) (exp := 0) : Eff :=
  let ls := gs.flatMap fun G => (List.range G.items.length).map fun i => s.linkOf G.acct (s.opening G i)
  let sum := fun r => (((gs.flatMap (·.items)).filter (·.role = r)).map fun y => (y.o.v : Int)).sum
  ⟨tin, tout, [1, 2, 3], exp, true, sum .spend - sum .out - sum .fee, sorted ((ls.filter (!·.1)).map (·.2)), ((ls.find? (·.1)).getD (true, 0)).2, memo⟩
/-- The actions and the fee step of all groups at anchor t, before any approval. -/
def bundle (gs : List Group) (x : Eff) (fee : Nat) (t : Nat × W) (mode : Nat) (ov : Option (Nat × Nat) := none) (fe := t.1) (tw : Nat × W := (0, 0)) : IO (Body × Ref) := do
  let tx ← s.on x; let tt := fun i => if tw.1.testBit i then tw.2 else tx  -- tw: a false txid word for outputs (1), spends (2), the fee (4)
  let mut acts := []; let mut fo : Note × W := (default, 0); let mut ln : List Line := []; let mut em := 0; let mut fm := 0
  for G in gs do
    for (y, i) in G.items.zipIdx do
      let (th, au, _) := s.blinds G i
      match y.role with
      | .fee => fo := (y.o.at (tt 2), au); em := y.em; fm := y.fm
      | .out => s.cur.set (tt 0); let u ← s.outAct y.o th au t.2; acts := u :: acts; ln := ⟨⟨false, y.o.at (tt 0), th, au⟩, 0, 0, 0, [y.o.rcm, y.o.pk, num y.o.v, u.2.1]⟩ :: ln
      | .spend =>
        let (ak, nk, _) := s.e (G.acct.addr (y.own.getD 0)); let (sec, sp) ← (match ov with | some z => pure z | none => s.liveHd y.o ak nk y.em t.1 mode : IO (Nat × Nat))
        let sp ← if mode = 3 then s.shift sp t.2 else pure sp
        s.cur.set (tt 1); let r ← s.spendAct sec sp th ak nk; acts := (← s.liftTo r.1 t.2, r.2) :: acts; ln := ⟨⟨true, y.o, th, ak⟩, nk, y.em, t.1, []⟩ :: ln
  let cn := s.e (fo.1.change fee fe); let chg := s.e cn.cm; let f := s.e (fRoot x.fcw fee chg x.vb fe (tt 2))
  let b : Body := ⟨x, x.rks.map fun r => ((acts.find? (·.2.1 = r)).map (·.2.2)).getD (0, 0), fee, chg⟩
  s.note' cn
  s.pages.modify (⟨0, b, x.rks.filterMap fun r => ((acts.zip ln).find? (·.1.2.1 = r)).map (·.2), fo.1, fo.2, fe, cn, em, fm, tx⟩ :: ·)
  if acts.isEmpty then return (b, ⟨← s.push (.feeStart fo.1.pk fo.1.psi fo.1.rcm fo.2 t.2 fe em), t.2, [f]⟩)
  let a ← bal s.merge (acts.map (·.1)); let (z, o) := s.sets .act a.ws [f]
  pure (b, ⟨← s.push (.feeJoin fo.1 fo.2 fee x.vb fe em fm z) (← s.push .id a.i), t.2, o⟩)
/-- A whole payment. Approvals join in rising order of their account words. -/
def pay (gs : List GIn) (fee : Nat) (t : Nat × W) (mode := 0) (tin : List TIn := []) (tout : List (W × Nat) := []) (memo : Str := []) (exp := 0)
    (ov : Option (Nat × Nat) := none) : IO Pend := do
  let x := s.effOf (gs.map (·.G)) tin tout memo exp; let m := s.e x.m
  let (b, r) ← s.bundle (gs.map (·.G)) x fee t mode ov
  let mut ts := []; let mut aus : List Ref := []
  for g in gs do
    let (a, t) ← s.approve g x; ts := ts ++ t
    let au ← s.auths g.G.acct m ((List.range g.G.items.length).map (s.opening g.G)) a g.batch none
    aus := { au with i := ← s.push .id au.i } :: aus
  let r ← (aus.mergeSort (swap ·.a ≤ swap ·.a)).foldlM s.merge r
  let st ← s.close { r with i := ← s.push .id r.i }
  pure ⟨(b, x.ins.map fun i => (ts.lookup i.id).getD (toySign i.alg i.key (s.e (h .tsig [m, i.id])))), { st with i := ← s.push .id st.i }, []⟩
def gather (x : Ref) (y : Option Ref) (drop : List W) : IO Ref := do
  let r := (y.map (·.ws)).getD []; let o := sorted (drop.foldl List.erase (x.ws ++ r))
  pure ⟨← s.push (.gather ⟨num 3, fill s.c x.ws, fill s.c r, fill s.c o, s.e ((olist s.c .wd o).name s.c)⟩ (s.e ((olist s.c .wd drop).name s.c)) (fill s.c drop)) x.i (y.map (·.i)), x.a, o⟩
def lift (p : Pend) (b : W) : IO Pend := do pure { p with st := ← s.liftTo p.st b }
def absorb (p q : Pend) : IO Pend := do pure ⟨p.tx, ← s.gather p.st q.st [], p.guests ++ q.tx :: q.guests⟩
def cut (p : Pend) (q : Body) (e : Nat) : IO Pend := do pure ⟨p.tx, ← s.gather p.st none [s.e (q.word s.c e)], p.guests.filter (·.1 ≠ q)⟩
def txsOf (p : Pend) : List Tx := let ws := sorted ((p.tx :: p.guests).flatMap (·.1.words))
  ⟨p.tx.1, p.tx.2, some ⟨p.st.a, s.e (name s.c .tg ws), sorted (p.guests.map fun b => s.e b.1.eff.txid), be p.st.a ++ be (s.e (name s.c .wd p.st.ws))⟩⟩ ::
    p.guests.map fun b => ⟨b.1, b.2, none⟩
/-- real = the proof check is membership among the objects derived so far; else every proof is taken. -/
def mineTx (real : Bool) (l : List Tx) (f : Str → Str := id) : IO Unit := do
  let got := (← s.obs.get).toList.filterMap fun | .stamp a Y => some (a, Y) | _ => none
  let n ← s.ht; let v ← s.view.get
  let v' ← must s.E "block" (block s.c Hi (fun a Y _ => !real || (a, Y) ∈ got) v (f (encBlock l)))
  s.view.set v'; s.blocks.modify (·.push (f (encBlock l))); s.svc.onBlock n v'.arch.getLast!
def save : IO (IO Unit) := do
  let a ← s.dag.get; let b ← s.obs.get; let c ← s.blocks.get; let d ← s.view.get; let e ← s.presses.get; let f ← s.pages.get; let g ← s.held.get; let k ← s.svc.save
  pure do s.dag.set a; s.obs.set b; s.blocks.set c; s.view.set d; s.presses.set e; s.pages.set f; s.held.set g; k
def mine (ps : List Pend) (more : List Tx := []) : IO Unit := do
  let bytes := encBlock (more ++ ps.flatMap s.txsOf); let n ← s.ht
  s.view.set (← must s.E s!"block {n}" (block s.c Hi accToy (← s.view.get) bytes)); s.blocks.modify (·.push bytes)
  s.svc.onBlock n (ps.map fun p => let ws := sorted ((p.tx :: p.guests).flatMap (·.1.words)); (s.e (name s.c .tg ws), ws))
def skipTo (n : Nat) : IO Unit := do while (← s.ht) < n do s.mine []
end Sim
end RunHarness
