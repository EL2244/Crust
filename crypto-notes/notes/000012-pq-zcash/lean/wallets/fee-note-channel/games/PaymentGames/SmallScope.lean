import PaymentGames.SafetyGames
/-! Small-scope search: a family is a prefix, an alphabet of macro moves and a depth. Wallets: 0 A, 1 and 3 payers, 2 payee. -/
namespace Pay
variable {P : Proto T}
def advS : Adv → String | none => "nil" | some 0 => "" | some k => s!"-{k}"
def Srv.str (s : Srv) : String :=
  (match s.tip with | some b => s!" tip{b}" | none => "") ++ (if s.drop.isEmpty then "" else s!" drop{s.drop}") ++ (if s.add.isEmpty then "" else s!" add{s.add}") ++
  (match s.only with | some n => s!" in {n}" | none => "") ++ (if s.cold then " cold" else "") ++ (if s.unfiled then " unfiled" else "") ++ (if s.fast == 1 then "" else s!" clock{s.fast}") ++ (match s.failAt with | some n => s!" fail{n}" | none => "") ++ (match s.spoil with | some x => s!" spoil {x.str 2}" | none => "")
def Eff.str (f : Eff T) : String := s!"ins {f.ins.map (·.note.v)} outs {f.outs.map (·.note.v)} w {f.fc.v} memo {f.memo.str 4}"
def Move.str : Move → String
  | .issue w k q _ s => s!"issue{w}{advS k}>{q}{s.str}" | .pay w k to i v s => s!"pay{w}{advS k} {to.map (·.1)} in{i}{if v > 0 then "+coin" else ""}{s.str}"
  | .build w k to _ => s!"build{w}{advS k} {to.map (·.1)}" | .prove k a _ s => s!"prove{advS k} ap{a}{s.str}" | .sync w k s => s!"sync{w}{advS k}{s.str}"
  | .mine v b => s!"mine{v}{if b > 0 then s!" back{b}" else ""}" | .onto b => s!"onto{b}" | .fake v => s!"fake{v}" | .idle n => s!"idle{n}"
  | .alien w i => s!"alien{w}.{i}" | .give a => s!"give{a}" | .reveal w l => s!"reveal{w} {repr l}" | .corrupt w => s!"corrupt{w}" | .detach w => s!"detach{w}"
  | .job a => s!"job{a}" | .file f _ => s!"file({f.str})" | .press w f e => s!"press{w}({f.str}; ev {e.str 3})" | .raw a u _ => s!"raw ap{a}@{u.anchor}"
  | .forge _ => "forge" | .addr s _ q => s!"addr({s.str 3})>{q}" | .askAs w _ m => s!"askAs{w}({m.str 3})" | .fetch _ _ => "fetch"
  | .sim w k o to i _ s => s!"sim{w}{advS k}{if o then "*" else ""} {to.map (·.1)} in{i}{s.str}" | .shown w s e => s!"shown{w}({s.str 2}; {e.str 3})"
  | .xport w _ => s!"xport{w}" | .put _ _ => "put" | .ack a => s!"ack{a}" | .tell i => s!"tell{i}" | .note n => s!"#{n}" | .wipe => "wipe" | .replay t => s!"replay{t}"
def traceS (t : List Move) : String := "; ".intercalate (t.reverse.map Move.str)

def Eff.map (g : T → T) (f : Eff T) : Eff T :=
  let n := fun (x : Note T) => ({ x with pk := g x.pk, psi := g x.psi, rcm := g x.rcm } : Note T)
  { f with ins := f.ins.map fun i => { i with th := g i.th }
           outs := f.outs.map fun o => ⟨n o.note, g o.rho, g o.s⟩
           fc := n f.fc, theta := g f.theta, al := g f.al, memo := g f.memo
           au := { f.au with bl := g f.au.bl } }
partial def renum (i j : Nat) (hs : Fn → Bool) (keep : Std.HashSet T) (on : Bool) (t : T) : StateM (Std.HashMap T T) T := do
  match t.f with
  | .num n => return if on && n % 2 ^ 32 == i then num (n - i + j) else t      -- also under packed flag bits
  | .fix _ => return Term.app t.f (← t.a.mapM (renum i j hs keep on))
  | g =>
    if t.a.isEmpty || keep.contains t then return t
    if let some r := (← get)[t]? then return r
    let r := Term.app g (← t.a.mapM (renum i j hs keep (hs g)))
    modify (·.insert t r); return r
/-- Word maps that A tries on a term list: renumbering under sets of heads, swaps for words of the same head. -/
def maps (body : List T) (keep : List T) (pool : List T) (ok : T → Bool := fun _ => true) : List (T → T) :=
  let kp : Std.HashSet T := keep.foldl (fun s x => subterms x s) {}
  let kp := kp.filter (!·.a.isEmpty)
  let sub := (body.foldl (fun s x => subterms x s) kp).toList.filter (!kp.contains ·)
  let nums := ((sub.filterMap num?).filter (· < 13)).eraseDups
  let a := nums.flatMap fun i =>
    let heads := ((sub.filter fun (t : T) => t.a.any fun x => unfix x == num i).map Term.f).eraseDups.filter fun g => !(g matches .fix _)
    let sets : List (Fn → Bool) := (fun _ => true) :: heads.flatMap fun h => [(· == h), (· != h), fun g => g == h || g == .tup]
    ([i + 1, i + 2, i + 7, i - 1].filter (· != i)).flatMap fun j => sets.map fun hs => fun t => (renum i j hs kp true t |>.run {}).1
  let ps := (pool.foldl (fun s x => subterms x s) ({} : Std.HashSet T)).toList
  let b := (sub.filter fun x => !(x.f matches .num _ | .fix _)).flatMap fun x =>
    (((ps.filter fun y => y != x && y.f == x.f && y.bits == x.bits && (y.a.map Term.f).take 1 == (x.a.map Term.f).take 1 || (y != x && y.f == x.f && y.bits == x.bits && x.a.length == 1)).filter ok |>.take 3) ++
      [if x.bits == 256 then Term.atom "adv" 77 else cut x.bits (Term.atom "adv" 77)]).map fun y => subst x y
  a ++ b ++ ((sub.filterMap num?).filter (· ≥ 11)).eraseDups.flatMap fun n => [n + 2 ^ 51, n + 2 ^ 52, n + 2 ^ 56, n % 2 ^ 32].map fun m => subst (fix 8 (num n)) (fix 8 (num m)) ∘ fun t => if n ≥ 2 ^ 32 then subst (num n) (num m) t else t
def World.memos (w : World P) : List T := w.vers.toList.map (·.x.memo)
def fixOrd (f : Eff T) : Eff T := if f.ordOk then f else let o := f.ord.filter (· < f.acts); { f with ord := o ++ (List.range f.acts).filter (!o.contains ·) }
def mutants (w : World P) (f : Eff T) (ev : T) : List (Eff T × T) :=
  let pool := w.memos ++ w.apprs.toList.map (·.d.eff.toW) ++ w.addrs.toList.map (·.a.str) ++ w.reg.map (·.2)
  let ms := maps [{ f with ins := [] }.toW, ev] (f.ins.map (·.note.toW)) pool w.K.forge
  let hd := ((subterms ev).toList.filterMap fun t => (cert? t).map (·.1)).eraseDups
  let fk := fun t => hd.zipIdx.foldl (fun t (b, i) => subst b (.atom "adv" (50 + i)) t) t
  let E := w.cfg.E
  let l := [(f, ev), ({ f with memo := nil0 }, ev), ({ f with ord := (if f.ord.isEmpty then List.range f.acts else f.ord).reverse }, ev), ({ f with ord := [] }, ev), ((match f.ext with | some o => { f.map (subst o (.atom "adv" 79)) with ext := some (.atom "adv" 79) } | none => f), ev), ({ f with ins := f.ins.filter (·.note.v > 0) }, ev),
      ({ f with win := none }, ev), ({ f with win := f.win.map (· + 3) }, ev)] ++
    w.memos.map (fun m => ({ f with memo := m }, ev)) ++ w.sims.map (fun d => (f, d.1.ev)) ++
    ((subterms ev).toList.filter fun x => x.f == .tup && !x.a.isEmpty).flatMap (fun x => [tup x.a.dropLast, tup x.a.tail].map fun y => (f, subst x y ev)) ++
    ((lst f.memo).filter fun x => x.f == .tup && !x.a.isEmpty).flatMap (fun x => [tup x.a.dropLast, tup x.a.reverse].map fun y => ({ f with memo := subst x y f.memo }, ev)) ++
    [3, 5].flatMap (fun i => [11, 0].map fun j => (f, (renum i j (fun _ => true) {} true ev |>.run {}).1)) ++
    (let give := fun (f : Eff T) (a b : Nat) => ({ f with fc := { f.fc with v := f.fc.v + a - b } } : Eff T)
     let re := fun (i j : Nat) (t : T) => (renum i j (fun _ => true) {} true t |>.run {}).1
     let fixL := fun (g : Eff T) => ((labels f).zip (labels g) ++ (f.outs.zip g.outs).map fun ((a, b) : Out T × Out T) => (a.note.cm, b.note.cm)).foldl (fun (g : Eff T) (x, y) => { g with memo := subst x y g.memo }) g
     let ao : List (Out T) := f.outs.head?.toList.map fun o => let s := Term.atom "adv" 81
       ⟨⟨mkPk aOwner.ak aOwner.nk aOwner.bl, 5, padK o.rho s, s⟩, o.rho, s⟩
     ([0, 10, 12].flatMap fun j => let g := give { f with outs := f.outs.map fun o => if o.note.v == 11 then { o with note := { o.note with v := j } } else o } 11 j
        let h := (g.map (re 11 j)).map (re f.fc.v g.fc.v); [(g, ev), (fixL g, ev), (h, ev), (h, re 11 j ev), (fixL g, re 11 j ev)]) ++
      (let g := give f 0 5; [{ g with outs := g.outs ++ ao }, { g with outs := ao ++ g.outs }, { g with vout := 5 }, { f with cap := f.fc.v }].flatMap fun g =>
        [(g, ev), (fixL g, ev), ((fixL g).map (re f.fc.v g.fc.v), ev)])) ++
    ms.flatMap (fun g => [(f.map g, g ev), ({ f with memo := g f.memo }, ev), ({ f.map g with memo := f.memo }, ev), (f, g ev)] ++
      if hd.isEmpty then [] else [(f.map (g ∘ fk), g (fk ev)), (f, g (fk ev))])
  ((l.foldl (fun (s, o) (f, e) => let f := fixOrd f; let k := tup [f.toW, e]; if s.contains k then (s, o) else (s.insert k, (f, e) :: o)) (({} : Std.HashSet T), [])).2).reverse
def thin (n : Nat) (l : List α) : List α := if l.length ≤ n then l else
  (l.zipIdx.filter fun (_, i) => i < n / 2 || i * (n / 2) % l.length < n / 2).map (·.1)
/-- two members of every class, then a thinned rest -/
def thinBy [BEq κ] (key : α → κ) (n : Nat) (l : List α) : List α :=
  let (a, b, _) := l.foldl (fun (a, b, s) x => let k := key x; if s.count k < 2 then (x :: a, b, k :: s) else (a, x :: b, s)) (([] : List α), ([] : List α), ([] : List κ))
  a.reverse ++ thin n b.reverse
/-- the same effects paid from A's own public coin -/
def refund (t : Nat) (f : Eff T) : Eff T :=
  let o := Term.atom "adv" (500 + t)
  let f1 := fixOrd { f with ins := [], ext := some o, au := aOwner, vout := 0, vin := (f.outs.map (·.note.v)).sum + f.fc.v }
  let f2 := (f.outs.map (·.rho)).eraseDups.foldl (fun (g : Eff T) r => if r == nil0 then g else g.map (subst r (rhoExt o))) f1
  ((labels { f2 with ins := f.ins, ext := f.ext, au := f.au, ord := f.ord }).zip (labels f2)).foldl (fun g (x, y) => { g with memo := subst x y g.memo }) f2
def World.pending (w : World P) : List Nat :=
  ((List.range w.vers.size).filter fun v => w.vers[v]!.ab < 1000000 && !w.top.vs.any (·.1 == v)).reverse.take 3
def World.lastOf (w : World P) (p : Nat) : List Nat := ((w.top.vs.filter fun (v, _) => w.apprs[w.vers[v]!.ap]!.w == p).map (·.1)).reverse.take 1
def World.simIns (w : World P) (p : Nat) : List (List Nat × Nat) := if p == 0 then [([], 40)] else (w.big p (some 0)).map (fun i => ([i], 0)) ++ [([], 40)]
/-- Runs of Send by A under p's key: true, lying, continued, or on top of an unpressed draft shown as mined. -/
def World.plots (w : World P) (p : Nat) (to : List (Nat × Nat × Nat)) : List (List Move × World P) :=
  let run : List Move → List (List Move × World P) := fun ms => ((((w.steps ms).flat 1).filter fun (_, x) => x.res.isNone).take 2).map fun (_, x) => (ms, x)
  (w.simIns p).flatMap fun (i, v) =>
    ([({} : Srv)] ++ w.pending.map (fun x => ({ add := [x] } : Srv)) ++ (w.lastOf p).map (fun x => ({ drop := [x] } : Srv))).flatMap (fun s =>
      run [.sim p (some 0) false to i v s] ++ run [.sim p none false to i v s] ++ run [.sim p (some 0) true to i v s]) ++
    (run [.sim p (some 0) false to [] 40]).flatMap fun ((ms, x) : List Move × World P) =>
      let (d, u) := x.sims.head!; let n := x.vers.size; let fg := Move.forge (publish P w.cfg.E d.eff u)
      run (ms ++ [fg, .sim p (some 0) true to i v { add := [n] }]) ++ run (ms ++ [fg, .fake [n], .sim p (some 0) true to i v { tip := some x.blks.size }])
def hostAtk (n p : Nat) (to : List (Nat × Nat × Nat)) (w : World P) : List (List Move) :=
  let i := (w.big p (some 0)).take 1; let sim := fun t => Move.sim p (some 0) false t i
  let more := [to.map fun (a, _, t) => (a, 3, t), to ++ [(1, 5, 0)], (1, 5, 0) :: to].flatMap fun t =>      -- another value, a second payee A, on the same coins
    let ms := [sim to, .replay (w.t + 1), sim t]; ((((w.steps ms).flat 1).filter (·.2.res.isNone)).take 1).map fun (_, x) => (ms, x)
  (thinBy (·.1) (if w.hostile then n / 3 else 3 * n) <| (if w.hostile then thin 6 (w.plots p to) else more ++ w.plots p to).flatMap fun (ms, x) =>
    let x := x.cacheK; let K := x.K; let (d, u) := x.sims.head!; let u := { u with anchor := w.ht }
    thinBy (·.1) n ((mutants x d.eff d.ev).filterMap fun (f, e) => if !signed P p f then none else
      (((x.devRun 1 (P.check (seed p) f e)).flat 1).findSome? (·.2.1.toOption)).bind fun ds => if !K.forge (tup [f.toW, e]) then none else
        some ((ds.to.map (fun ((fp, v) : T × Nat) => (w.addrs.findIdx? (fun (x : AddrI) => x.a.fp == fp), v)), f.outs.map (·.note.v), f.fc.v, f.cap, f.vout, f.memo == d.eff.memo, size f.memo / 2048, ms.length), f, e)) |>.map fun (k, f, e) =>
      (k, ms ++ [Move.press p f e, Move.raw x.apprs.size u])).map (·.2)
def fileAtk (n p : Nat) (to : List (Nat × Nat × Nat)) (w : World P) : List (List Move) :=
  thin (5 * n) <| (w.plots p to).flatMap fun (ms, x) =>
    let x := x.cacheK; let K := x.K; let (d, u) := x.sims.head!; let u := { u with anchor := w.ht }
    let f0 := if p == 0 then d.eff else refund x.t d.eff
    thin n (((mutants x f0 nil0).map (·.1)).eraseDups.filter fun f => provable P w.cfg.E w.top.bs f u && K.forge f.toW) |>.map fun f => ms ++ [.file f u]
def showAtk (p : Nat) (w : World P) : List (List Move) :=
  let K := w.K
  (w.addrs.toList.filter (·.w == p)).reverse.take 1 |>.flatMap fun x =>
    (((maps [x.a.str, x.a.ev] [] (w.addrs.toList.map (·.a.str))).flatMap fun g => [(g, g x.a.str, g x.a.ev), (id, x.a.str, g x.a.ev)]).filter fun (_, s, e) =>
      K.forge (tup [s, e]) && ((w.devRun 1 (P.shown (seed p) e)).flat 1).any (·.2.1.toBool)).map fun (g, s, e) =>
        ((w.reg.filter fun (k, v) => g k != k || g v != v).map fun (k, v) => Move.put (g k) (g v)) ++
        [.shown p s e, .pay 1 (some 0) [(w.addrs.size, 11, 0)] ((w.big 1 (some 0)).take 1)]
/-- an address of A that carries words of addresses it holds, paid alone or in one batch with address 0 -/
def relist (w : World P) : List (List Move) :=
  let K := w.K; let x := w.addrs.back!; let n := w.addrs.size
  (((maps [x.a.str, x.a.fp] [] (w.addrs.toList.flatMap fun y => [y.a.str, y.a.fp])).filter fun g => K.forge (tup [g x.a.str, g x.a.fp])).flatMap fun g =>
    [[(n, 11, 0)], [(0, 11, 0), (n, 12, 0)], [(n, 12, 0), (0, 11, 0)]].map fun to =>
      ((w.reg.filter fun (k, v) => g k != k || g v != v).map fun (k, v) => Move.put (g k) (g v)) ++ [.addr (g x.a.str) (g x.a.fp) 1, .pay 1 (some 0) to [998]])
def rawAtk (w : World P) : List (List Move) :=
  (List.range w.apprs.size).reverse.take 2 |>.flatMap fun ap => if !w.apprs[ap]!.host then [] else
    let u := { ((w.vers.toList.filter (·.ap == ap)).getLast?.map (·.u)).getD ⟨0, 1⟩ with anchor := w.ht }
    [u, { u with fee := 2 }].map fun u => [.job ap, .raw ap u]
def sched (w : World P) : List (List Move) :=
  let p := w.pending; let E := w.cfg.E
  if w.cfg.calm && !p.isEmpty then [[.mine p], [.mine p.reverse]] else
  p.map (fun v => [.mine [v]]) ++ (if p.length > 1 then [[.mine p.reverse]] else []) ++ [[.idle (E - w.ht % E)], [.idle (2 * E)]]
def reorg (w : World P) : List (List Move) := if w.cfg.calm then [] else
  (w.top.vs.reverse.take 3).map (·.2) |>.eraseDups.take 2 |>.filter (· > 1) |>.flatMap fun h => let b := w.ht - h + 1
    [[.mine [] b, .idle b]] ++ (let up := (w.top.vs.filter (·.2 ≥ h)).map (·.1); if up.length > 1 then [[.mine up.reverse b, .idle b], [.mine (up.drop 1) b, .idle b]] else [])
def backs (w : World P) : List (List Move) :=
  (((List.range w.blks.size).filter fun b => w.blks[b]!.ok && !w.top.ids.contains b).reverse.take 1).map fun b => [.onto b]
def lies (w : World P) (p : Nat) : List Srv := (w.pending.take 1).map (fun v => { add := [v] }) ++ (w.lastOf p).flatMap fun v =>
  { drop := [v] } :: { spoil := some nil0, spoils := (w.newKeys v).drop 1 } :: ((w.newKeys v).take 4).map fun x => { spoil := some x }
/-- more lies: stale, forked and fake tips, a late failure, one table only, junk rows, the registry -/
def liesMore (w : World P) : List Srv :=
  let ns := ((w.sess.toList.flatMap (·.2.2.flatten)).map (·.db.name)).eraseDups.filter (· != "#reg") ++ ["#coins"]
  ((w.top.ids.reverse.drop 1).take 2 ++ ((List.range w.blks.size).filter (!w.top.ids.contains ·)).reverse.take 1).map (fun b => { tip := some b }) ++
  [{ failAt := some 1 }, { failAt := some 2 }, { failAt := some 3 }, { failAt := some 4 }, { regDown := true }, { drop := [2] }, { drop := [2], only := some "#coins" }, { drop := [0, 1, 2], only := some "#coins" }, { reg := (w.reg.getLast?.map (·.2)) }] ++
  ns.flatMap (fun n => (w.lastOf 1).map (fun v => { drop := [v], only := some n }) ++ (w.pending.take 1).map fun v => { add := [v], only := some n }) ++
  (w.lastOf 1).flatMap fun v => ((w.newKeys v).take 4).map fun x => { spoil := some x, junk := true }
def pays (p : Nat) (as : List Nat) (mem lie : Bool) (w : World P) : List (List Move) :=
  as.flatMap fun a => let to := [(a, 11, 0)]
    (w.advs p mem).flatMap (fun k => match k with
      | none => [[.sync p none, .pay p (some 0) to [998]], [.sync p none, .pay p (some 0) to [999]], [.pay p none to [] 40]]
      | _ => ((w.big p k).take (if w.cfg.calm then 1 else 2)).map fun i => [.pay p k to [i]]) ++
    (if lie then ((lies w p).take 2).flatMap fun s => ((w.big p (some 0)).take 1).map fun i => [.pay p (some 0) to [i] 0 s] else [])
def proves (mem : Bool) (w : World P) : List (List Move) :=
  ((List.range w.apprs.size).filter fun a => w.apprs[a]!.host && !w.mined.any (·.1.ap == a)).reverse.take 2 |>.flatMap fun a =>
    (if mem then [some 0, none, some 2] else [some 0]).map fun k => [.prove k a]
def syncs (ps : List Nat) (mem lie : Bool) (w : World P) : List (List Move) :=
  ps.flatMap fun p => (if mem then [some 0, none] else [some 0]).map (fun k => [.sync p k]) ++ (if lie then (lies w 1).flatMap fun s => [[.sync p (some 0) s]] ++ if p == 1 then [[.idle w.cfg.E, .sync p (some 3) s]] else [] else [])
def dead (w : World P) : Bool := ["void move", "A cannot build it", "sim"].any (w.res == some ·)
def ends (w : World P) : List (List Move) :=
  let p := w.pending; if w.cfg.calm then [[.mine p], [.mine p.reverse]] else [[]] ++ p.map (fun v => [.mine [v]]) ++ (if p.length > 1 then [[.mine p.reverse], [.mine p]] else [])

structure Fam (P : Proto T) where
  name : String
  pre : List Move
  alpha : World P → List (List Move)
  depth : Nat
  mem : Bool := true
  live : Nat := 1            -- NO CAP is closed at nodes with at least this depth left
  cfg : Cfg := {}
partial def explore (F : Fam P) (d : Nat) (w : World P) : Val :=
  let here := (if d ≥ F.live && (!w.cfg.calm || w.pending.length ≤ (if w.moves.head? matches some (.pay ..) then 1 else 0)) then w.live F.mem else []) ⊻ sup (ends w) fun e => (w.steps e).val fun x =>
    x.assess F.mem (d > 0 || F.depth < 3) ⊻ if d + 1 ≥ F.depth && ["pay1", "payer"].contains F.name then x.keys else []
  if d == 0 then here else
  let go := fun (ms : List Move) =>       -- long macros follow four branches of chance; their chances are upper bounds
    (if ms.length ≤ 5 then w.steps ms else .max ((ms.foldl (fun ws m => let l := ws.flatMap fun x => ((x.step m).flat 1).map (·.2)
      l.take 2 ++ (l.drop 2).reverse.take 2) [w]).map .leaf)).val fun x => if dead x then [] else explore F (d - 1) x
  let al := (F.alpha w).filter fun ms => d > 1 || !(ms matches [.mine _ 0])
  here ⊻ (if d + 2 > F.depth then sup (al.map fun ms => Task.spawn fun _ => go ms) Task.get else sup al go)
def Fam.run (F : Fam P) : Val :=      -- one branch of the prefix, but for pay0
  let t := (World.init P { F.cfg with E := max F.cfg.E (max 2 (P.lag + 1) + P.L) }).steps F.pre
  if F.name == "pay0" then t.val (explore F F.depth) else sup ((t.flat 1).take 1) fun (_, w) => explore F F.depth w

def fund : List Move := [.pay 1 (some 0) [] [] 40, .pay 1 (some 0) [] [] 40, .pay 1 (some 0) [] [] 40, .pay 3 (some 0) [] [] 40,
  .mine [0, 1, 2, 3] 1000, .sync 1 (some 0), .sync 3 (some 0)]
def settle (n : Nat) (v : List Nat) : List Move := [.mine v, .idle n, .sync 1 (some 0), .sync 2 (some 0)]
def pre0 : List Move := fund ++ [.issue 2 (some 0) 1]
def pre1 (l : Nat) : List Move := pre0 ++ [.pay 1 (some 0) [(0, 11, 0)] [998]] ++ settle l [4]
def pre2 (l : Nat) : List Move := pre1 l ++ [.pay 1 (some 0) [(0, 11, 0)] [998]] ++ settle l [5]
def rep (n : Nat) (m : List Move) : List Move := (List.replicate n m).flatten
/-- long macros: caps hide beyond a small scope. Protocol constants should be set to at most 3 for the search. -/
def longs (w : World P) : List (List Move) :=
  let n := w.vers.size; let e := Move.pay 1 (some 0) [(0, 11, 0)] [] 40; let E := w.cfg.E; let a := w.addrs.size
  (if w.cfg.calm then [] else [rep 6 [e] ++ [.mine [n + 5, n + 4, n + 3, n + 2, n + 1]], rep 6 [e], rep 6 [e, .idle (2 * E)], rep 6 [.build 1 (some 0) [(0, 11, 0)] [998]]]) ++
  (let c := Move.pay 1 (some 0) [(0, 11, 0)] [998] 0 { cold := true }; let k := w.apprs.size; let pr := fun i => Move.prove (some 0) (k + i)
   [[c, c, pr 0, pr 1], [c, c, pr 1, pr 0], [c, c, pr 0, .mine [n], .sync 1 (some 0), pr 1], [c, .idle E, c, pr 0, .mine [n], .sync 1 (some 0), pr 1], [c, e, pr 0], [c, .idle E, .sync 1 (some 0), pr 0]] ++ if w.cfg.calm then [] else [[c], [c, c, pr 1], [.give 0, e, .pay 0 none [(0, 11, 0)] [] 40, .mine [n + 1]]]) ++
  [rep 6 [e] ++ [.mine ((List.range 6).map (n + ·))], [.idle (8 * E)], [.pay 1 (some 0) ((List.range 5).map fun j => (0, 3 + j, 0)) [998]],
   [.pay 1 (some 0) ((List.range 3).map fun j => (0, 3 + j, 0)) [998]],
   rep 6 [.issue 2 (some 0) 0] ++ [.issue 2 (some 0) 3, .pay 3 (some 0) [(a + 6, 11, 0)] [998]],
   .give 0 :: rep 6 [.pay 0 none [(0, 11, 0)] [] 40] ++ [.mine ((List.range 6).map (n + ·))],
   .issue 2 (some 0) 0 :: rep 6 [.pay 0 (some 0) [(a, 11, 0)] [] 40, .idle 1] ++ [.mine ((List.range 6).map (n + ·))]]
def newest (w : World P) : List Nat := (List.range w.addrs.size).reverse.take 2
def families (P : Proto T) (mem : Bool) (x : Nat := 0) (cfg : Cfg := {}) : List (Fam P) :=
  let l := P.lag
  let pay := fun (w : World P) => pays 1 [0] mem false w ++ proves mem w ++ sched w ++ reorg w ++ backs w ++ syncs [1, 2] false false w
  let lie := fun (w : World P) => pays 1 [0] false true w ++ sched w ++ syncs [1, 2] false true w ++ proves false w
  let iss := fun (w : World P) => (w.advs 2 mem).flatMap (fun k => [[Move.issue 2 k 3], [.pay 2 k [] [] 40]]) ++ pays 1 (newest w) false false w ++
    pays 3 (newest w) false false w ++ sched w ++ reorg w ++ syncs [2] mem false w ++ [[.issue 2 (some 0) 3 (some 0) { fast := 2, failAt := some 0 }], [.pay 3 (some 0) [(w.addrs.size - 1, 11, 0)] [998] 0 { fast := 0 }], [.wipe], [.alien 2 0], [.pay 2 (some 0) [] [999]]]
  let rest := fun (w : World P) => pays 1 [0] false false w ++ sched w ++ syncs [2] false false w
  let once := fun (f : World P → List (List Move)) (w : World P) => if w.moves.any (· matches .file .. | .press .. | .shown .. | .addr ..) then rest w else
    (f w).zipIdx.map (fun (ms, i) => if i % 2 == 0 then ms else if i % 4 == 1 || !mem || P.loose.isNone then ms ++ settle l [w.vers.size, w.vers.size + 1] else
      ms ++ [.mine [w.vers.size], .idle l, .sync 2 (some 0) { unfiled := true }, .sync 2 (some 0), .pay 2 (some 0) [] [999], .mine [w.vers.size + 1]]) ++ rest w
  let all : List (Fam P) := [
    ⟨"pay0", pre0, pay, 3 + x, mem, 2, cfg⟩, ⟨"pay1", pre1 l, pay, 3 + x, mem, 2, cfg⟩, ⟨"pay2", pre2 l, pay, 3 + x, mem, 2, { cfg with flip := false }⟩, ⟨"flip", pre2 l, pay, 0, false, 1, { cfg with flip := true }⟩,
    ⟨"issue", pre0, iss, 3 + x, mem, 2, cfg⟩, ⟨"issue1", pre1 l, iss, 3 + x, mem, 2, { cfg with birth := 1 }⟩,
    ⟨"long0", pre0, fun w => longs w ++ rest w, 1 + x, mem, 0, cfg⟩, ⟨"long1", pre1 l, fun w => longs w ++ rest w, 1 + x, mem, 0, cfg⟩,
    ⟨"stranger", pre1 l ++ [.issue 0 (some 0) 0, .pay 1 (some 0) [(0, 11, 0)] [998]], once (fileAtk 60 0 [(1, 11, 0)]), 2, mem, 1, cfg⟩,
    ⟨"holder0", pre0 ++ [.give 0], once (fileAtk 40 0 [(0, 11, 0)]), 2, mem, 1, cfg⟩,
    ⟨"relist0", pre0 ++ [.give 0, .issue 0 (some 0) 1], once relist, 2, mem, 1, cfg⟩, ⟨"relist1", pre1 l ++ [.give 0, .issue 0 (some 0) 1], once relist, 2, mem, 1, cfg⟩,
    ⟨"payer", fund ++ [.issue 2 (some 0) 1, .issue 2 (some 0) 0, .pay 0 (some 0) [(1, 11, 0)] [] 40] ++ settle l [4],
      once (fun w => fileAtk 120 0 [(1, 11, 0)] w ++ [[.pay 2 (some 0) [] [999], .mine [w.vers.size]]]), 2, mem, 3, cfg⟩]
  all ++ if !mem then [] else [
    ⟨"lie0", pre0, lie, 3 + x, mem, 2, cfg⟩, ⟨"lie1", pre2 l, lie, 2 + x, mem, 1, cfg⟩,
    ⟨"lie2", pre1 l ++ [.issue 0 (some 0) 1, .pay 1 (some 0) [(0, 11, 0)] [998], .fake [5]], fun w => (liesMore w).flatMap (fun s =>
      [[.pay 1 (some 0) [(0, 11, 0)] [998] 0 s], [.sync 1 none s, .pay 1 (some 0) [(0, 11, 0)] [998] 0 s], [.sync 1 (some 0) s], [.sync 2 (some 0) s], [.prove none 5 1 s],
       [.idle (2 * w.cfg.E), .sync 1 none s, .pay 1 (some 1) [(0, 11, 0)] [998], .mine [6]], [.issue 2 none 3 (some 0) s, .pay 3 (some 0) [(w.addrs.size, 11, 0)] [998]]]) ++ sched w ++
      [1, 2].flatMap fun p => [0, 1, 2].flatMap fun b => [[.mine [5], .idle (3 * w.cfg.E), .sync p (some 0) { tip := some b }], [.idle (3 * w.cfg.E), .pay 1 (some 0) [(0, 11, 0)] [998], .mine [6], .sync p (some 0) { tip := some b }]],
      1 + x, mem, 0, cfg⟩,
    ⟨"export", pre1 l ++ [.corrupt 1, .corrupt 2], fun w => ([1, 2].flatMap fun p => ((List.range 4).map num ++ [nil0] ++ (w.seen.toList.map Prod.snd).take 12 ++ (w.lastRec p).got.map (fun (c : Credit T) => c.own.path)).map fun r => [Move.xport p r]) ++
      ((w.seen.toList.filter (·.1 == 2)).take 1).flatMap fun (_, m) => (m :: num 0 :: num 1 :: tup [num 0] :: (maps [m] [] []).map (· m)).map fun m => [.detach 2, .askAs 2 (some 0) m, .pay 3 (some 0) [(w.addrs.size, 11, 0)] [998]], 1, mem, 0, cfg⟩,
    ⟨"prover0", pre0, fun w => rawAtk w ++ rest w ++ reorg w, 3 + x, mem, 2, cfg⟩, ⟨"prover1", pre1 l, fun w => rawAtk w ++ rest w ++ reorg w, 3 + x, mem, 2, cfg⟩,
    ⟨"host0", pre0 ++ [.issue 0 (some 0) 1, .corrupt 1], fun w => hostAtk 30 1 [(0, 11, 0)] w ++ sched w, 2, mem, 1, cfg⟩,
    ⟨"host1", pre1 l ++ [.issue 0 (some 0) 1, .corrupt 1], once (hostAtk 30 1 [(0, 11, 0)]), 2, mem, 1, cfg⟩,
    ⟨"payee-host", pre0 ++ [.corrupt 2], once (showAtk 2), 1, mem, 2, cfg⟩,
    ⟨"viewer", pre1 l ++ [.pay 1 (some 0) [(0, 11, 0)] [998], .give 0, .reveal 2 .inview, .reveal 1 .outview, .reveal 1 .inview, .reveal 2 .outview],
      once (fun w => (rawAtk w).map (·.drop 1) ++ fileAtk 40 0 [(0, 11, 0)] w), 2, mem, 1, cfg⟩,
    ⟨"ex-host", pre1 l ++ [.corrupt 1, .detach 1], once (fileAtk 30 1 [(0, 11, 0)]), 2, mem, 1, cfg⟩,
    ⟨"ex-payee-host", pre1 l ++ [.corrupt 2, .detach 2], once (fun w => fileAtk 30 2 [] w ++ fileAtk 30 0 [(0, 11, 0)] w), 2, mem, 1, cfg⟩]
/-- extra families: replayed coins and a late birthday -/
def familiesExtra (P : Proto T) : List (Fam P) :=
  let l := P.lag
  let rp := fun (w : World P) => let base := pays 1 (newest w) true false w ++ [[.issue 2 (some 0) 3], [.issue 2 (some 1) 1], [.sync 2 (some 0)]]
    base ++ (base.flatMap fun ms => [w.t, w.t - 1, 8, 9].eraseDups.map fun t => ms.dropLast ++ [.replay t, ms.getLast!]) ++ sched w
  [⟨"replay", pre1 l ++ [.issue 2 (some 0) 1], rp, 2, true, 3, {}⟩,
   ⟨"late birthday", pre1 l, fun w => pays 1 [0] false false w ++ sched w, 2, true, 3, { birth := 3 + 2 * l }⟩]
/-- KIND, for a design that relies on the signed order: given the chain's view, are spends and outputs uniform over their places? -/
def kinds (P : Proto T) : String :=
  let ok := [([(0, 5, 0)], [1004], 2), ([(0, 5, 0)], [1004, 1005], 3), ([(0, 5, 0), (1, 6, 0)], [1004, 1005], 6)].map fun (to, ins, n) =>
    let l := ((((World.init P { E := max 2 (P.lag + 1) + P.L }).steps (pre2 P.lag ++ [.issue 4 (some 0) 1])).flat 1).take 1).flatMap fun (_, w) =>
      (((w.step (.pay 1 (some 0) to ins)).flat 1).filter (·.2.res.isNone)).map fun (p, x) => let f := x.apprs.back!.d.eff
        (p, pattern [x.vers.back!.x.toW], reorder f.ord (f.ins.map (fun _ => 0) ++ f.outs.map (fun _ => 1)))
    let mass := fun (c : T × List Nat → Bool) => ((l.filter (c ·.2)).map (·.1)).foldl (· + ·) (0 : Float)
    !l.isEmpty && l.all fun (_, v, k) => Float.abs (mass (fun y => y.1 == v && y.2 == k) * Nat.toFloat n - mass fun y => y.1 == v) < 1e-9
  if ok.all id then "note: the places of spends and outputs are hidden" else "note: reads the kind of an action from its place"
def report (P : Proto T) (mem : Bool) (x : Nat := 0) (only : List String := []) (cfg : Cfg := {}) : IO Val := do
  let mut all : Val := (only.filter fun n => n != "extra" && !(families P mem x cfg).any (·.name == n)).map fun n => (s!"unknown family {n}", 1, [])
  for F in (if only == ["extra"] then familiesExtra P else families P mem x cfg) do
    if only.isEmpty || only == ["extra"] || only.contains F.name then
      let v := F.run.map fun (s, p, t) => (if only == ["extra"] && !s.startsWith "extra" then "extra " ++ s
        else if F.name == "flip" && !verdict [(s, p, t)] then kinds P else s, p, t)
      IO.println s!"  [{F.name}] {v.length} flags"
      for (s, p, t) in v do
        if !all.any (fun (s', q, _) => s == s' && q ≥ p) then IO.println s!"    {s}  p={p}  :: {traceS (t.take (t.length - 7))}"
      all := all ⊻ v
  pure all
partial def carries (t : T) : Bool := match t.f with
  | .ct => true | .tup | .fix _ => t.a.any carries | .mask | .prp | .enc => carries t.a.getLast! | _ => false
/-- Cost counters of a calm script: memo and body bytes, evidence, and the reads of each session.
    Limits of the cost game, in the sizes of this model: 429 bytes a later payment, 28 bits read a foreign payment when one in five is a first contact, 64 KiB a read. -/
def costs (P : Proto T) : IO (List String) := do
  let l := P.lag
  let ms := pre2 l ++ [.idle 4, .sync 2 (some 0), .sync 2 (some 0), .pay 1 (some 0) [(0, 11, 0)] [998]] ++ settle l [6] ++ [.sync 2 none, .sync 2 none { deep := true }, .sync 1 none]
  let some (_, w) := ((World.init P { E := max 2 (P.lag + 1) + P.L }).steps ms).flat 1 |>.head? | return ["no run"]
  for a in w.addrs do IO.println s!"  address {size a.a.str / 8} B, fingerprint {size a.a.fp / 8} B, evidence {size a.a.ev / 8} B"
  for v in w.vers do IO.println s!"  version: payees {w.apprs[v.ap]!.to.length}, actions {v.x.pairs.length}, labels {v.x.desc.length}, memo {size v.x.memo / 8} B, evidence {size w.apprs[v.ap]!.d.ev / 8} B"
  for (n, p, rs) in w.sess do
    if !rs.isEmpty then IO.println s!"  {n}{p}: {rs.length} rounds {rs.map fun (r : List Q) => (r.map fun (q : Q) => (q.db.name, q.kind)).eraseDups.map fun (d, k) => let l : List Q := r.filter fun (q : Q) => q.db.name == d && q.kind == k; s!"{d}:{["get", "all", "clr", "dig", "put"].getD k ""} x{l.length} {(l.map Q.bytes).sum}B"}"
  -- growth test: one more Sync, Send and Prove of the payee after n foreign later payments, n foreign first contacts, n more links
  let base := pre2 l ++ [.issue 0 (some 0) 3, .pay 3 (some 0) [(1, 11, 0)] [] 40, .mine [6], .idle (l + 2), .sync 3 (some 0), .sync 2 (some 0)]
  let last := fun (ms : List Move) => (((World.init P { E := 64 }).steps (base ++ ms ++ [.idle l, .sync 2 (some 0), .pay 2 (some 0) [] [999]])).flat 1).head?.map fun (_, x) =>
    let qs : List Q := (x.sess.toList.reverse.take 3).flatMap (·.2.2.flatten)
    ((qs.map Q.bits).sum, (qs.filter (·.kind != 1)).length)
  let (b0, g0) := (last (rep 4 [.idle (l + 1)])).getD (0, 0)
  let (b1, g1) := (last ((List.range 4).flatMap fun i => [.pay 3 (some 0) [(1, 11, 0)] [] 40, .mine [7 + i], .idle l, .sync 3 (some 0)])).getD (0, 0)
  let (b2, g2) := (last ((List.range 4).flatMap fun i => [.issue 0 (some 0) 3, .pay 3 (some 0) [(2 + i, 11, 0)] [] 40, .mine [7 + i], .idle l])).getD (0, 0)
  let (_, g3) := (last ((List.range 4).flatMap (fun i => [.issue 2 (some 0) 3, .pay 3 (some 0) [(2 + i, 11, 0)] [] 40, .mine [7 + i], .idle l]) ++ [.sync 2 (some 0)])).getD (0, 0)
  let (_, g4) := (last (rep 4 [.issue 2 (some 0) 0, .idle (l + 1)])).getD (0, 0)
  let (b5, _) := (last ((List.range 4).flatMap (fun i => [.issue 0 (some 0) 3, .pay 3 (some 0) [(2 + i, 11, 0)] [] 40, .mine [7 + i], .idle l]) ++ [.idle 64, .sync 2 (some 0), .idle 64, .sync 2 (some 0)])).getD (0, 0)
  let x := w.vers.back!.x
  let body := size x.memo / 8 + 48 + 32 * x.desc.length + 64 * x.pairs.length
  IO.println s!"  later payment {body} B; bits read a foreign later payment {(b1 - b0) / 4}, a foreign first contact {(b2 - b0) / 4}, old traffic {b5 - b0}; queries idle {g0}, +{g1 - g0}, +{g2 - g0} for 4 foreign, +{g3 - g0} for 4 links, +{g4 - g0} for 4 free asks"
  let bad := (if carries x.memo || body > 429 then ["a later payment is not thin"] else []) ++ (if 4 * (b1 - b0) + (b2 - b0) > 560 then ["reads over 3.5 B a foreign transaction at s = .2"] else []) ++ (if g1 > g0 || g2 > g0 then ["queries grow with traffic"] else []) ++ (if b5 > b0 then ["history is read again"] else []) ++ (if w.sess.any (·.2.2.flatten.any fun (q : Q) => q.kind == 0 && q.bytes > 65536) || b0 > 524288 then ["a read of over 64 KiB"] else [])
  IO.println s!"== cost: {bad}"
  pure bad
end Pay
