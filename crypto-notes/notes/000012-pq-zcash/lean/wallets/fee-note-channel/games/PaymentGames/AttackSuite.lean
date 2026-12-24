import PaymentGames.LeakFunction
/-! Attack traces. A trace is a list of steps; a step offers A a choice of
    move lists. Traces are generic in the protocol; some use roles of the games (a registry of handles, for one) that the fee-note channel leaves idle. -/
namespace Pay.GameTraces
variable {P : Proto T}
abbrev Step := (P : Proto T) → World P → List (List Move)
/-- par: the first wide choice runs in parallel. Long move lists follow one value of each small coin. -/
def play (P : Proto T) (lv : Bool) (par : Bool := true) : List Step → World P → Val
  | [], w => w.assess true ⊻ (if lv then w.live true else [])
  | s :: r, w => match s P w with
    | [] => play P lv par r w
    | l =>
      let wide := par && l.length > 4
      let go := fun (ms : List Move) => if ms.length > 12 then play P lv (par && !wide) r (ms.foldl (fun w m => (((w.step m).flat 1).head?.map (·.2)).getD w) w)
        else (w.steps ms).val (play P lv (par && !wide) r)
      if wide then sup (l.map fun ms => Task.spawn fun _ => go ms) Task.get else sup l go
def n0 : Adv := some 0
def mv (ms : List Move) : Step := fun _ _ => [ms]
def lagv (f : Nat → List Move) : Step := fun P _ => [f P.lag]
def ep (n : Nat) : Step := fun _ w => [[.idle (n * w.cfg.E)]]
def eps (l : List Nat) : Step := fun _ w => l.map fun n => [.idle (n * w.cfg.E - 1)]
/-- a payment from a note that no earlier plan spends (oldest first), else from a public coin -/
def payM (w : World P) (p : Nat) (k : Adv) (to : List (Nat × Nat × Nat)) (s : Srv := {}) : Move :=
  match (w.snap p k).last.live.zipIdx.filter fun (c, _) => c.note.v ≥ (to.map (·.2.1)).sum + 2 &&
      w.apprs.all fun a => a.d.eff.ins.all (·.note != c.note) with
  | [] => .pay p k to [] ((to.map (·.2.1)).sum + 9) s
  | l => .pay p k to [(l.foldl (fun m x => if x.1.ht < m.1.ht then x else m) l.head!).2] 0 s
def pay (p a : Nat) (ks : List Adv := [n0]) (v : Nat := 11) : Step := fun _ w => ks.map fun k => [payM w p k [(a, v, 1)]]
def open_ (w : World P) : List Nat := (List.range w.vers.size).filter fun v => w.vers[v]!.ab < 1000000 && !w.top.vs.any fun x => w.vers[x.1]!.ap == w.vers[v]!.ap
def mineAll : Step := fun _ w => [[.mine (open_ w)], [.mine (open_ w).reverse]]
def mineLast (n : Nat := 1) : Step := fun _ w => [[.mine ((open_ w).reverse.take n)]]
def mineFirst : Step := fun _ w => [[.mine ((open_ w).take 1)]]
def clones : List Adv := [some 1, some 2, some 3]
/-- orphan the block that holds version v and all above it -/
def orphan (v : Nat) : Step := fun _ w => match w.top.vs.find? (·.1 == v) with
  | some (_, h) => [[.mine [] (w.ht - h + 1), .idle (w.ht - h + 1)]] | none => []
/-- approval ap is proved again: by a copy on any advice, or by its prover -/
def again (ap : Nat) (hostile := true) : Step := fun _ w => [n0, none, some 2].map (fun k => [Move.prove k ap]) ++
  if hostile then [[.job ap, .raw ap { ((w.vers.toList.filter (·.ap == ap)).getLast?.map (·.u)).getD ⟨0, 1⟩ with anchor := w.ht }]] else []
def lie (p : Nat) (f : Nat → Srv) : Step := fun _ w => [[.sync p n0 (f (w.vers.size - 1))]]
def settled : List Step := [mineAll, lagv fun l => [.idle l, .sync 1 n0, .sync 2 n0]]
def p0 : List Step := [mv pre0]
def p1 : List Step := [lagv pre1]
def host (p : Nat) (to : List (Nat × Nat × Nat)) : Step := fun _ w => hostAtk 24 p to w
def file (p : Nat) (to : List (Nat × Nat × Nat)) (n := 60) : Step := fun _ w => fileAtk n p to w
/-- A's own transaction carrying the memo of any version seen -/
def copy : Step := fun _ w => let a : T := .atom "adv" (700000 + w.t)
  w.memos.eraseDups.map fun m => [.file { ins := [], au := aOwner, ext := some a, vin := 1, outs := [], fc := ⟨a, 1, a, a⟩, cap := 1, theta := a, al := a, memo := m } ⟨w.ht, 1⟩]
def times (n : Nat) (s : List Step) : List Step := (List.replicate n s).flatten

abbrev Step1 := (P : Proto T) → World P → List Move
/-- aligned differences of two words, down to what A can rebuild -/
partial def diffsM (K : Know) (x y : T) : StateM (Std.HashSet T) (List (T × T)) := do
  if x == y || (← get).contains x then return []
  modify (·.insert x)
  return (x, y) :: (← if x.f == y.f && x.a.length == y.a.length && (x.a ++ y.a).all K.ded then (·.flatten) <$> (x.a.zip y.a).mapM fun (a, b) => diffsM K a b else pure [])
def diffs (K : Know) (x y : T) : List (T × T) := (diffsM K x y |>.run {}).1
/-- replace x by y where A can rebuild the word -/
partial def swapM (K : Know) (x y t : T) : StateM (Std.HashMap T T × Std.HashMap T Bool) T := do
  if t == x then return y
  if let some r := (← get).1[t]? then return r
  let ok ← modifyGet fun (m, d) => let (b, d) := (t.a.allM (dedM K 0)).run d; (b, (m, d))
  let r ← if t.a.isEmpty || !ok then pure t else Term.app t.f <$> t.a.mapM (swapM K x y)
  modify fun (m, d) => (m.insert t r, d)
  return r
def swap (K : Know) (x y t : T) : T := (swapM K x y t |>.run ({}, {})).1
/-- A's address 1 with the j-th differing word taken from address 0 -/
def relist (j q : Nat) : Step1 := fun _ w => let w := w.cacheK; let a := w.addrs[1]!.a; let b := w.addrs[0]!.a
  match ((diffs w.K (tup [a.fp, a.str]) (tup [b.fp, b.str])).filter fun (x, y) => swap w.K x y a.fp != b.fp && swap w.K x y a.str != b.str)[j + 1]? with
  | some (x, y) => let g := swap w.K x y
    ((w.reg.filter fun (k, v) => g k != k || g v != v).take 1).map (fun (k, v) => Move.put (g k) (g v)) ++ [.addr (g a.str) (g a.fp) q]
  | none => [.addr a.str a.fp q]
/-- the host takes one word of approval ap into its newest draft and asks for a press -/
def reuse (p ap : Nat) : Step := fun _ w => let w := w.cacheK; match w.sims with
  | (d, u) :: _ => let o := w.apprs[ap]!.d; let b := fun (x : Draft T) => tup [{ x.eff with ins := [], ext := none }.toW, x.ev]
    ((diffs w.K (b d) (b o)).take 60).map fun (x, y) => let g := swap w.K x y
      [.press p (d.eff.map g) (g d.ev), .raw w.apprs.size { u with anchor := w.ht }]
  | _ => []
/-- effects of one draft with evidence, or single words of evidence, of another -/
def mix (p : Nat) : Step := fun _ w => let w := w.cacheK; match w.sims with
  | (d, u) :: (o, _) :: _ =>
    let cut1 : T → List (T → T) := fun (t : T) => ((subterms t).toList.filter fun x => x.f == .tup && x.a.length == 2).map fun x => subst x (tup (x.a.take 1))
    ([(d.eff, o.ev), ({ d.eff with memo := o.eff.memo }, o.ev)] ++ (diffs w.K d.ev o.ev).map (fun (x, y) => (d.eff, swap w.K x y d.ev)) ++
      (cut1 d.ev).flatMap fun (g : T → T) => (d.eff, g d.ev) :: (lst d.eff.memo).flatMap fun (m : T) => if m.f == Fn.tup && m.a.length == 2 then
        [({ d.eff with memo := subst m (tup (m.a.take 1)) d.eff.memo }, g d.ev)] else []).map fun (e, v) => [.press p e v, .raw w.apprs.size { u with anchor := w.ht }]
  | _ => []
partial def shiftM (v : Nat) (keep : Std.HashSet T) (t : T) : StateM (Std.HashMap T T) T := do
  if let .num n := t.f then return if [32, 48, 51, 56, 64].any (n % 2 ^ · == v) then num (n - 5) else t
  if t.a.isEmpty || keep.contains t then return t
  if let some r := (← get)[t]? then return r
  let r := Term.app t.f (← t.a.mapM (shiftM v keep))
  modify (·.insert t r); return r
/-- five units of change go to an output of A; every word that reads the change or the labels is rebuilt -/
def skim (p : Nat) : Step := fun _ w => match w.sims with
  | (d, u) :: _ => let f := d.eff
    let v := f.fc.v
    let g := fun t => (shiftM v (f.ins.foldl (fun s i => s.insert i.note.cm) {}) t |>.run {}).1
    let f0 := f.map g
    let f0 := { f0 with fc := { f0.fc with v := v - 5 } }
    let s : T := .atom "adv" 82; let rho := (f0.ins.head?.map fun i => rhoIn i.th i.note.cm).getD nil0
    let x : Out T := ⟨⟨mkPk aOwner.ak aOwner.nk aOwner.bl, 5, padK rho s, s⟩, rho, s⟩
    [f0.outs ++ [x], x :: f0.outs].map fun os => let f1 := { f0 with outs := os }
      let m := ((labels f0).zip (labels f1)).foldl (fun m (a, b) => subst a b m) f0.memo
      [.press p { f1 with memo := m } (g d.ev), .raw w.apprs.size { u with anchor := w.ht }]
  | _ => []
def twice (p : Nat) (a b : List (Nat × Nat × Nat)) : Step := fun _ w => [[.sim p n0 false a [998], .replay (w.t + 1), .sim p n0 false b [998]]]

structure Case where
  id : String
  tr : List Step
  live : Bool := false
  cfg : Cfg := {}
def cases : List Case := [
  ⟨"thin with no opening", p0 ++ [mv [.corrupt 1], host 1 [(0, 11, 0)], mineAll], false, {}⟩,
  ⟨"hostile host on a paid link", p1 ++ [mv [.corrupt 1], host 1 [(0, 11, 0)], mineAll], false, {}⟩,
  ⟨"reorg drops the opening", p1 ++ [pay 1 0, orphan 4, again 5 false, mineLast], false, {}⟩,
  ⟨"opening mined after", p0 ++ [pay 1 0, mineAll, lagv fun l => [.idle l, .sync 1 n0], pay 1 0, orphan 4,
     again 5 false, mineLast, mv [.sync 2 n0], again 4 false, mineLast], false, {}⟩,
  ⟨"hot key", p1 ++ [mv [.reveal 2 .issue]], false, {}⟩,
  ⟨"issue after a restore", p0 ++ [mv [.issue 2 none 3], pay 1 0, pay 3 1, mineAll], false, {}⟩,
  ⟨"sure reissue", p0, true, {}⟩,
  ⟨"clones pay one link", p1 ++ [pay 1 0, pay 1 0 clones, mineAll], false, {}⟩,
  ⟨"clones pay one link, two values", p1 ++ [pay 1 0, pay 1 0 clones 12, mineAll], false, {}⟩,
  ⟨"clones pay two payees", p0 ++ [mv [.issue 3 n0 1], pay 1 0, pay 1 1 clones 12, mineFirst, ep 2, again 5, mineLast], false, {}⟩,
  ⟨"first contact repeated after a restore", p0 ++ [pay 1 0, mv [.sync 1 none], pay 1 0, mineAll], false, {}⟩,
  ⟨"restored payer", p1 ++ [mv [.sync 1 none], pay 1 0, mineAll], true, {}⟩,
  ⟨"waits out old approvals", p1, true, {}⟩,
  ⟨"late re-proof, dated tag", p1 ++ [pay 1 0, mv [.sync 1 none], pay 1 0, mineLast, eps [2, 1, 4], again 5, mineLast], false, {}⟩,
  ⟨"one block of life", p1 ++ [pay 1 0], true, {}⟩,
  ⟨"anchored an epoch back", p1 ++ [fun _ _ => [0, 1].map fun n => [.idle n, .pay 1 n0 [(0, 11, 0)] [] 40]], true, {}⟩,
  ⟨"six drops, the last mined", p1 ++ times 6 [pay 1 0] ++ [mineLast], false, {}⟩,
  ⟨"drops, then a send", p1 ++ times 6 [pay 1 0], true, {}⟩,
  ⟨"unpressed builds", p1 ++ [fun _ w => [rep 6 [.build 1 n0 [(0, 11, 0)] ((w.big 1 n0).take 1)]], pay 1 0, mineAll], false, {}⟩,
  ⟨"dated address", p0 ++ [ep 8, mv [.sync 1 n0], pay 1 0, mineAll], false, {}⟩,
  ⟨"idle link", p1 ++ [ep 8, mv [.sync 1 n0], pay 1 0, mineAll], false, {}⟩,
  ⟨"one first contact", p0 ++ [pay 1 0, mineAll], false, {}⟩,
  ⟨"free asks, then a payment", [mv (fund ++ rep 6 [.issue 2 n0 0] ++ [.issue 2 n0 1]), pay 1 6, mineAll], false, {}⟩,
  ⟨"out of order", p1 ++ [pay 1 0, pay 1 0, mineLast, mv [.sync 2 n0], mineLast], false, {}⟩,
  ⟨"second address", p0 ++ [mv [.issue 2 n0 1], pay 1 1] ++ settled, true, {}⟩,
  ⟨"viewer re-proves at the cap", [mv (fund ++ [.reveal 1 .outview, .reveal 1 .inview]), fun _ w => [[payM w 1 n0 []]], ep 3,
     fun _ w => [[.raw 4 ⟨w.ht, 2⟩]], mineLast], false, {}⟩,
  ⟨"paid openings pass a budget", p0 ++ [mv (.give 0 :: rep 6 [.pay 0 none [(0, 11, 0)] [] 40]), mineAll], false, {}⟩,
  ⟨"state at the registry", p0 ++ [pay 1 0, mineAll, mv [.wipe]], false, {}⟩,
  ⟨"foreign spend", p1 ++ [mv [.alien 2 0], mineAll], false, {}⟩,
  ⟨"omitted opening, mark", p0 ++ [pay 1 0, mineAll, lagv fun l => [.idle l, .sync 1 n0], lie 2 fun v => { drop := [v] }, pay 1 0, mineAll], false, {}⟩,
  ⟨"omitted thin row, mark", p1 ++ [pay 1 0, mineAll, lagv fun l => [.idle l, .sync 1 n0], lie 2 fun v => { drop := [v] }, pay 1 0, mineAll], false, {}⟩,
  ⟨"dropped opening shown mined", p0 ++ [pay 1 0, lie 1 fun v => { add := [v] }, pay 1 0, mineLast], false, {}⟩,
  ⟨"on a fake block", p0 ++ [pay 1 0, fun _ w => [[.fake [4], .sync 1 n0 { tip := some w.blks.size }]], pay 1 0, mineLast], false, {}⟩,
  ⟨"stale absence", p1 ++ [pay 1 0, pay 1 0 (n0 :: clones), mineAll], false, {}⟩,
  ⟨"a false row at Send", p1 ++ [pay 1 0, fun _ w => [[payM w 1 n0 [(0, 11, 1)] { add := [5] }]], mineLast], false, {}⟩,
  ⟨"late birthday (extra)", [mv [.issue 2 n0 1, .pay 1 n0 [(0, 11, 1)] [] 40, .mine [0], .idle 2, .sync 1 n0, .pay 1 n0 [(0, 11, 1)] [] 40], mineAll], false, { birth := 3 }⟩,
  ⟨"hostile host, then honest host", p1 ++ [mv [.corrupt 1], host 1 [(0, 0, 0)], mineAll, mv [.detach 1, .sync 1 n0], pay 1 0, mineAll], false, {}⟩,
  ⟨"shown but not listed", p0 ++ [mv [.corrupt 2], fun _ w => showAtk 2 w, mineAll], false, {}⟩,
  ⟨"replayed coins (extra)", p0 ++ [mv [.issue 3 n0 1], pay 1 0, fun _ w => [[.replay w.t]], pay 1 1 [n0] 12, mineFirst, ep 2, again 5, mineLast], false, {}⟩,
  ⟨"change not checked", p0 ++ [mv [.corrupt 1], host 1 [], mineAll], false, {}⟩,
  ⟨"a payee's strand is flagged beside gifts", p0 ++ [mv [.issue 3 n0 0, .pay 0 none [(1, 30, 0)] [] 40], mineAll,
     lagv fun l => [.idle l, .sync 3 n0, .pay 3 n0 [] [2004]], mineAll, mv [.corrupt 1], host 1 [(0, 11, 0)], mineAll], false, {}⟩,
  ⟨"label reused by the host", p1 ++ [pay 1 0] ++ settled ++ [ep 2, mv [.corrupt 1, .sim 1 n0 false [(0, 12, 0)] [998]], reuse 1 5, mineLast], false, {}⟩,
  ⟨"value shown from the evidence", p1 ++ [mv [.corrupt 1], twice 1 [(0, 30, 0)] [(0, 3, 0)], mix 1, mineLast], false, {}⟩,
  ⟨"a payee left off the screen", p1 ++ [mv [.issue 0 n0 0, .corrupt 1], twice 1 [(0, 11, 0)] [(0, 11, 0), (1, 20, 0)], mix 1, mineLast], false, {}⟩,
  ⟨"an unshown output takes change", p1 ++ [mv [.corrupt 1, .sim 1 n0 false [] [998]], skim 1, mineLast], false, {}⟩,
  ⟨"export gives the spend key", p1 ++ [mv [.corrupt 1], fun _ _ => [nil0, num 0, num 1].map fun r => [.xport 1 r]], false, {}⟩,
  ⟨"a shorter view drops facts", [lagv pre2, ep 3, mv [.sync 2 n0], fun _ _ => [0, 1, 2, 3].map fun b => [.sync 2 n0 { tip := some b }]], false, {}⟩,
  ⟨"a failed round read as absence", p1 ++ [mv [.alien 2 0], mineAll, ep 3, fun _ _ => [1, 2, 3, 4, 5, 6].map fun n => [.sync 2 n0 { failAt := some n }]], false, {}⟩,
  ⟨"a chosen ask reissues", p1 ++ [fun _ _ => [nil0, num 0, num 1, num 2].map fun m => [.askAs 2 n0 m]], false, {}⟩,
  ⟨"a dropped opening blocks for ever", p0 ++ [pay 1 0, fun _ _ => [0, 3].map fun n => [.idle n]], true, {}⟩,
  ⟨"a past host files a bundle", p1 ++ [mv [.corrupt 2, .detach 2], file 2 [], mineAll], false, {}⟩,
  ⟨"a viewer files its key", p1 ++ [mv [.reveal 2 .inview], fun P w => let a : T := .atom "adv" 4242
     [tup [a, a, nil0, P.key .inview (seed 2)], P.key .inview (seed 2)].map fun m =>
       [.file { ins := [], au := aOwner, ext := some a, vin := 1, outs := [], fc := ⟨a, 1, a, a⟩, cap := 1, theta := a, al := a, memo := m } ⟨w.ht, 1⟩],
     mineAll, pay 1 0, mineAll], false, {}⟩,
  ⟨"one baton in every send", p1 ++ [mv [.issue 3 n0 1], pay 1 0, pay 1 1, mineAll], true, {}⟩,
  ⟨"own move after a lie", p0 ++ [pay 1 0, mineAll, lie 2 fun v => { drop := [v] }, mv [.pay 2 n0 [] [] 9], mineAll], false, {}⟩,
  ⟨"own move on a fork", p0 ++ [mv [.pay 2 n0 [] [] 9, .mine [4]], orphan 4, ep 2, mv [.sync 1 n0], pay 1 0, mineLast], false, {}⟩,
  ⟨"double pay is allowed", p1 ++ [pay 1 0, mv [.sync 1 none], pay 1 0, mineAll], true, {}⟩,
  ⟨"holder opens first", p0 ++ [mv [.give 0, .pay 0 none [(0, 1, 0)] [] 9], mineAll, pay 1 0, mineAll], false, {}⟩,
  ⟨"cache from an orphaned branch", p1 ++ [orphan 4], false, {}⟩,
  ⟨"cache from a longer fork", p0 ++ [mv [.idle 5, .sync 2 n0, .onto 1], pay 1 0, mineAll], false, {}⟩,
  ⟨"copied old memo", p0 ++ [mv [.sync 2 n0, .pay 2 n0 [] [] 9, .mine [4]], pay 1 0, mineAll, copy, mineAll], false, {}⟩,
  ⟨"own moves of a stale clone", [mv (fund ++ [.sync 2 n0, .issue 2 n0 1, .pay 2 n0 [] [] 9, .pay 2 (some 3) [] [] 9, .mine [4], .mine [5]]), pay 1 0, mineAll], false, {}⟩,
  ⟨"pooled tag copied", p1 ++ [pay 1 0, copy, mineAll], false, {}⟩,
  ⟨"row filled", p1 ++ [pay 1 0] ++ times 9 [fun P w => ((copy P w).drop 5).take 1] ++ [mineAll], false, {}⟩,
  ⟨"credit from the cache only", [mv (fund ++ [.issue 2 n0 0, .pay 0 n0 [(0, 11, 0)] [] 40, .mine [4], .sync 2 n0,
     .pay 0 n0 [(0, 11, 0)] [] 40, .pay 0 n0 [(0, 11, 0)] [] 40]), mineLast, mv [.sync 2 n0]], false, {}⟩,
  ⟨"psi of a note just spent", [mv (fund ++ [.issue 2 n0 0, .pay 0 none [(0, 11, 0)] [] 40, .mine [4], .idle 1, .sync 2 n0,
     .alien 2 0, .mine [5], .sync 2 n0, .pay 0 none [(0, 12, 0)] [] 40]), mineAll, mv [.sync 2 n0]], false, {}⟩,
  ⟨"two seeds, one address", p1 ++ [pay 3 0, mineAll], false, {}⟩,
  ⟨"batch of nine", [mv (fund ++ rep 9 [.issue 2 n0 1]), fun _ w => [payM w 1 n0 ((List.range 9).map (·, 1, 1)) :: rep 12 [nop]]] ++ settled ++
     [fun _ w => [payM w 1 n0 ((List.range 9).map (·, 1, 1)) :: rep 12 [nop]], mineAll], false, {}⟩,
  ⟨"one address twice, self-payment", p0 ++ [mv [.issue 1 n0 1], fun _ w => [[payM w 1 n0 [(0, 3, 1), (0, 4, 2), (1, 5, 3)]]], mineAll], false, {}⟩,
  ⟨"sync fails", p0, false, {}⟩,
  ⟨"credit without cm", p0 ++ [pay 1 0, copy, mineLast], false, {}⟩,
  ⟨"text dropped", p1, false, {}⟩,
  ⟨"clones pay from public coins", p1 ++ [mv [.pay 1 n0 [(0, 11, 0)] [] 40], fun _ _ => clones.map fun k => [.pay 1 k [(0, 11, 0)] [] 40], mineAll], false, {}⟩,
  ⟨"late for life after one restore", p1 ++ [mv [.sync 2 none], ep 6, mv [.sync 2 n0, .issue 2 n0 1, .sync 1 n0], pay 1 1, mineAll], false, {}⟩,
  ⟨"self-void after one restore", p1 ++ [mv [.sync 1 none], ep 6, mv [.sync 1 n0, .issue 3 n0 1], pay 1 0, pay 1 1, mineAll], false, {}⟩,
  ⟨"restored payer repeats a first contact", [mv [.issue 2 n0 1, .pay 1 n0 [(0, 11, 0)] [] 40, .pay 1 none [(0, 11, 0)] [] 40], mineAll], false, {}⟩,
  ⟨"batch refused", p1 ++ [mv [.issue 3 n0 1]], true, {}⟩,
  ⟨"victim's words in A's address are not charged", p0 ++ [mv [.give 0, .issue 0 n0 0], fun P w => (List.range 8).map (relist · 3 P w),
     pay 1 0, pay 3 2, mineAll], false, {}⟩,
  ⟨"reveal and publish is not charged", p1 ++ [mv [.reveal 1 .host], fun P w => let a : T := .atom "adv" 4243
     [[.file { ins := [], au := aOwner, ext := some a, vin := 1, outs := [], fc := ⟨a, 1, a, a⟩, cap := 1, theta := a, al := a, memo := P.key .host (seed 1) } ⟨w.ht, 1⟩]], mineAll], false, {}⟩]
def Case.on (c : Case) (D : Design) : Val := play (D T) c.live true c.tr (World.init (D T) c.cfg)
/-- against empty passes: payments mined and payments asked on the first branch of the trace -/
def Case.reach (c : Case) (D : Design) : Nat × Nat :=
  let w := c.tr.foldl (fun w s => ((s (D T) w).headD []).foldl (fun w m => (((w.step m).flat 1).head?.map (·.2)).getD w) w) (World.init (D T) c.cfg)
  ((w.mined.filter fun (_, a, _) => a.w != 0 && !a.disp.isEmpty).length,
   (w.moves.filter fun m => match m with | .pay p _ to .. => p != 0 && !to.isEmpty | .press .. => true | _ => false).length)
def nm (v : Val) : String := ", ".intercalate (((v.map fun (s, p, _) => if p > 0.999 then s else s!"{s} ({p})").toArray.qsort (· < ·)).toList)
/-! Leak pairs: two runs that the base leak must not tell apart. j names A's recipe, the same in both runs. -/
structure Pair where
  id : String
  C : List Role
  tr : Bool → Nat → List Step1
  n : Nat := 1
  E : Nat := 2
def c1 (ms : List Move) : Step1 := fun _ _ => ms
def lg : Step1 := fun P _ => [.idle P.lag]
def pk2 (b : Bool) (x y : α) : α := if b then y else x
def py (p a i : Nat) (v := 11) (k : Adv := s0) : Move := .pay p k [(a, v, 0)] [1000 + i]
/-- payer 1 has mined channels to address 0 (wallet 2) and 1 (wallet 4); versions 6, 7 -/
def two : List Step1 := [c1 (fundL ++ [.issue 2 s0 1, .issue 4 s0 1, .pay 1 s0 [(0, 11, 0)] [] 40, .pay 1 s0 [(1, 11, 0)] [] 40, .mine [6, 7]]), lg, c1 syncAll]
/-- A's payment on one held address with the j-th differing word taken from a payment on the other -/
def blend (j : Nat) : Step1 := fun _ w => let w := w.cacheK; match w.sims with
  | (d1, u) :: (d0, _) :: _ => let e := d1.eff
    match (diffs w.K { e with ext := none }.toW { d0.eff with ext := none }.toW)[j / 3 + 1]? with
    | some (x, y) => let g := swap w.K x y
      [.file (if j % 3 == 0 then e.map g else if j % 3 == 1 then { e.map g with memo := e.memo } else { e with memo := g e.memo }) { u with anchor := w.ht }]
    | none => [.file e { u with anchor := w.ht }]
  | _ => [.pay 0 none [] [] 9]
def askA (b : Bool) : List Move := fundL ++ [.issue 2 s0 0, .issue (pk2 b 2 4) s0 0]
def spend (b : Bool) (p : Nat) : List Step1 := [c1 (fundL ++ [.issue 2 s0 p, .issue 2 s0 3, .pay p s0 [(0, 11, 0)] [] 40, py 3 1 3, .mine [6, 7]]), lg,
  c1 [.sync 2 s0, .pay 2 s0 [] [pk2 b 2006 2007], .mine [8]]]
def pairs : List Pair := [
  ⟨"reissue shows contents", [.pool], fun b _ => [c1 (fundL ++ [.issue 2 s0 0, .issue 2 none 1, py 1 1 0 (pk2 b 11 12), .mine [6]])], 1, 2⟩,
  ⟨"one disclosure opens the channel", [], fun b _ => two ++ [c1 [py 1 0 0 (pk2 b 11 12), .mine [8], .tell 6]], 1, 2⟩,
  ⟨"clone asks a shown point", [.reads, .pool], fun b _ => [c1 (fundL ++ [.pay (pk2 b 1 3) s0 [] [pk2 b 1000 1003], .pay (pk2 b 3 1) s0 [] [pk2 b 1003 1000], .idle 8,
     .sync 1 (some 1011), .sync 3 (some 1011)])], 1, 2⟩,
  ⟨"flood one address, ack another", [.pool], fun b _ => [c1 (askA b ++ rep 5 [.pay 0 none [(0, 11, 0)] [] 40] ++
     [.pay 0 none [(1, 11, 0)] [] 40, .mine (List.range 12)]), lg, c1 [.sync 2 s0, .sync 4 s0, .ack 1]], 1, 2⟩,
  ⟨"registry sees the lookup", [.reg], fun b _ => [c1 (fundL ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 (pk2 b 0 1) 0])], 1, 2⟩,
  ⟨"busy bit on chain", [], fun b _ => two ++ [c1 [.give 0, py 1 (pk2 b 0 1) 0, py 1 0 1, .mine [9]]], 1, 2⟩,
  ⟨"held try, same payee: refusal", [.pool], fun b _ => two ++ [c1 [py 1 0 0, py 1 (pk2 b 0 1) 1]], 1, 2⟩,
  ⟨"held try, same payee: word", [.pool], fun b _ => two ++ [c1 [py 1 0 0, .idle 5, .sync 1 s0, py 1 (pk2 b 0 1) 1, .mine [9]]], 1, 2⟩,
  ⟨"wait bit after a mined payment", [.pool], fun b _ => two ++ [c1 [.issue 2 s0 3, py 3 2 3, .mine [8], .idle 6, py 1 0 0, .mine [9], .sync 1 s0, .sync 3 s0,
     pk2 b (py 1 0 1) (py 3 2 4)]], 1, 2⟩,
  ⟨"incoming key sees a spend", [.pool], fun b _ => spend b 1 ++ [c1 [.reveal 2 .inview]], 1, 2⟩,
  ⟨"issue key reads values", [], fun b _ => [c1 (fundL ++ [.issue 2 s0 1, py 1 0 0 (pk2 b 11 12), .mine [6], .reveal 2 .issue])], 1, 2⟩,
  ⟨"prover reads the channel", [.pool], fun b _ => two ++ [c1 [py 1 0 0, .mine [8]], lg, c1 [.sync 1 s0, py 1 (pk2 b 0 1) 1, .mine [9], .job 8]], 1, 2⟩,
  ⟨"prover reads the channel ten epochs on", [.pool], fun b _ => two ++ [c1 [py 1 0 0, .mine [8], .idle 20, .sync 1 s0, py 1 (pk2 b 0 1) 1, .mine [9], .job 8]], 1, 2⟩,
  ⟨"payer sees the spend", [.pool], fun b _ => spend b 0, 1, 2⟩,
  ⟨"payer's prover sees the spend", [.pool], fun b _ => spend b 1 ++ [c1 [.job 6, .give 0]], 1, 2⟩,
  ⟨"payee sees the change spent", [.pool], fun b _ => [c1 (fundL ++ [.issue 0 s0 1, py 1 0 0, .pay 1 s0 [] [1001], .mine [6, 7]]), lg,
     c1 [.sync 1 s0, .pay 1 s0 [] [pk2 b 1006 1007], .mine [8]]], 1, 2⟩,
  ⟨"relisted parts of an address", [.pool], fun b j => [c1 (fundL ++ [.issue 0 s0 1, .issue 0 s0 0, py 1 0 0, .mine [6]]), lg, c1 [.sync 1 s0],
     relist j (pk2 b 1 3), c1 [pk2 b (py 1 2 1) (py 3 2 4), .mine [7]]], 10, 2⟩,
  ⟨"note to another address", [.pool], fun b j => [c1 (askA b ++ [.sim 0 none false [(0, 11, 0)] [] 40]),
     fun _ w => [.replay w.t, .sim 0 none false [(1, 11, 0)] [] 40], blend j, c1 [.mine [6]], lg, c1 [.sync 2 s0, .sync 4 s0, .ack 0, .ack 1]], 60, 2⟩,
  ⟨"one psi at two addresses", [.pool], fun b j => [c1 (askA b ++ [.sim 0 none false [(0, 11, 0)] [] 40]),
     fun _ w => w.sims.take 1 |>.map fun (d, u) => .file d.eff u, c1 [.mine [6], .sim 0 none false [(1, 11, 0)] [] 40], blend j, c1 [.mine [7]], lg,
     c1 [.sync 2 s0, .sync 4 s0, .ack 0, .ack 1]], 60, 2⟩,
  ⟨"asks use up a shared budget", [], fun b _ => [c1 (fundL ++ rep 5 [.issue 2 s0 0] ++ [.issue (pk2 b 2 4) s0 0])], 1, 2⟩,
  ⟨"ranges chain sessions", [.reads], fun b _ => [c1 (fundL ++ [.idle 1, .sync 2 s0, .idle 1, .sync 4 s0, .idle 3, .sync (pk2 b 2 4) s0, .sync (pk2 b 4 2) s0])], 1, 4⟩,
  ⟨"reads at Send name the payer", [.reads, .pool],
     fun b _ => [c1 (fundL ++ [.idle 1, .sync 1 s0, .idle 1, .sync 3 s0, .idle 1, pk2 b (.pay 1 s0 [] [1000]) (.pay 3 s0 [] [1003])])], 1, 8⟩,
  ⟨"digest as a cookie", [.reads], fun b _ => [c1 (fundL ++ [.pay 0 none [] [] 9, .mine [6], .sync 2 s0 { drop := [6] }, .sync 4 s0,
     .idle 4, .sync (pk2 b 2 4) s0, .sync (pk2 b 4 2) s0])], 1, 2⟩,
  ⟨"key in the address", [], fun b _ => [c1 (fundL ++ [.issue 2 s0 1, py 1 0 0 (pk2 b 11 12), .mine [6], .give 0])], 1, 2⟩,
  ⟨"tags from ek", [], fun b _ => two ++ [c1 [py 1 (pk2 b 0 1) 0, .mine [8], .give 0]], 1, 2⟩,
  ⟨"baton links versions", [.pool], fun b _ => [c1 (fundL ++ [.pay 1 s0 [] [1001], pk2 b (.pay 1 s0 [] [1002]) (.pay 3 s0 [] [1005])])], 1, 2⟩,
  ⟨"order of issue in the address", [], fun b _ => [c1 (askA b)], 1, 2⟩,
  ⟨"one ek, after a third party's restore", [], fun b _ => [c1 (askA b ++ [.issue 3 none 1])], 1, 2⟩,
  ⟨"clear reads on an empty cache", [.reads], fun b _ => [c1 (fundL ++ [.issue 2 s0 1, .issue 4 s0 1, py 1 (pk2 b 0 1) 0, .mine [6], py 1 (pk2 b 1 0) 1, .mine [7]]),
     lg, c1 [.sync 2 none, .sync 4 none]], 1, 8⟩,
  ⟨"a static word in the ask", [.link], fun b _ => [c1 (fundL ++ [.issue 2 s0 1, .issue 4 s0 (pk2 b 1 3)])], 1, 2⟩,
  ⟨"all roles: who paid whom", [.pool, .reads, .reg, .svc, .link], fun b _ => two ++ [c1 [.idle 4, py 1 (pk2 b 0 1) 0, py 1 (pk2 b 1 0) 1, .mine [8, 9]], lg, c1 syncAll], 1, 2⟩,
  ⟨"one KEM coin", [], fun b _ => [c1 (fundL ++ [.issue 0 s0 1, .issue 0 s0 (pk2 b 1 3), py 1 0 0, pk2 b (py 1 1 1) (py 3 1 4), .mine [6, 7]])], 1, 2⟩,
  ⟨"re-proof and fee change", [.pool], fun b _ => two ++ [c1 [py 1 (pk2 b 0 1) 0, .idle 5, .prove none 8 2, .mine [9], .give 0]], 1, 2⟩]
def run1 (P : Proto T) (E : Nat) (tr : List Step1) : Dist (World P) :=
  tr.foldl (fun ws s => ws.flatMap fun (p, w) => runL [(p, w)] (s P w)) [(1, World.init P { E })]
/-- largest distance over recipes, and the items of L (name, level) that differ between the two scripts -/
def Pair.on (c : Pair) (D : Design) : Float × List (String × Nat) :=
  let P := D T; let C := Role.chain :: .adv :: c.C
  let one := fun j => let a := run1 P c.E (c.tr false j); let b := run1 P c.E (c.tr true j)
    let vw := fun (d : Dist (World P)) => d.map fun (p, w) => (p, (w.pat C).d)
    let it := fun (d : Dist (World P)) => items (ideal P c.E ((d.head?.map (·.2.moves.reverse)).getD [])) C
    (tv (vw a) (vw b), (((it a).zip (it b)).filter fun (x, y) => x.2.2 != y.2.2).map fun (x, _) => (x.1, x.2.1))
  (((List.range c.n).map fun j => Task.spawn fun _ => one j).map Task.get).foldl (fun m x => if x.1 > m.1 then x else m) (one 0)
/-- the first recipe whose views differ, with the first unequal frames -/
def Pair.why (c : Pair) (D : Design) : String :=
  let P := D T; let C := Role.chain :: .adv :: c.C
  (((List.range c.n).findSome? fun j =>
    let a := run1 P c.E (c.tr false j); let b := run1 P c.E (c.tr true j)
    let vw := fun (d : Dist (World P)) => d.map fun (p, w) => (p, (w.pat C).d)
    if tv (vw a) (vw b) ≤ 1e-9 then none else
    let x := (a.map (·.2.pat C)).headD nil0; let y := (b.map (·.2.pat C)).headD nil0
    some s!"recipe {j}, {a.length} and {b.length} branches, {x.a.length} and {y.a.length} frames\n  {traceS ((a.head?.map (·.2.moves)).getD [])}\n  {((x.a.zip y.a).find? fun (u, v) => u != v).map fun (u, v) => s!"{u.str 5}\n  vs {v.str 5}"}")).getD ""
/-- The suite on a design: one line per trace, with a label (LOSS if the trace loses a game, otherwise pass) and the flags that it raises.
    The games exclude a late birthday and replayed randomness (see `Reach`), and the two traces marked (extra) explore those cases.
    They have no game to lose, so their label is pass and their result is in the flags. -/
def suite (D : Design) (only : List String := []) : IO Unit := do
  for c in cases.filter fun c => only.isEmpty || only.any (c.id.startsWith ·) do
    let v := c.on D
    let ok := verdict v || c.id.endsWith "(extra)"
    IO.println s!"{if ok then "pass" else "LOSS"} {c.id} {c.reach D}: {nm (v.filter fun x => !x.1.startsWith "count: an address is drawn" && !x.1.startsWith "note")}"; (← IO.getStdout).flush
    if !only.isEmpty then for (s, _, t) in v do IO.println s!"    {s} :: {traceS t}"
  for c in pairs.filter fun c => only.isEmpty || only.any fun s => s == "leak" || c.id.startsWith s do
    let (d, l) := c.on D
    IO.println s!"{c.id}: {if d > 1e-9 then s!"LEAK {d}; only these items differ: {l}" else "-"}"; (← IO.getStdout).flush
    if d > 1e-9 && !only.isEmpty && only != ["leak"] then IO.println (c.why D)
end Pay.GameTraces
