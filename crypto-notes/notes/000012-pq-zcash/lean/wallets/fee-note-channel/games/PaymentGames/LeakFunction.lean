import PaymentGames.SmallScope
/-! The leak function L and the game LEAK. L reads the script and an ideal run only, never the protocol.
    Scripts name addresses, approvals and versions by order of request, inputs by 1000 + approval, advice by time. -/
namespace Pay
variable {P : Proto T}
abbrev Mined := List (Nat × Nat)                    -- version, height
/-- what a copy knows: blocks of its last sync, addresses and requests in its history or seen on chain -/
structure ISt where
  (w t : Nat) (ids iss reqs : List Nat) (seen : Mined) (lies : List Nat)
  (idsAny : List Nat) (seenAny : Mined) (vs : List Nat)                 -- the same at its last session of any kind (item send); versions made or seen mined
  deriving Inhabited
structure IReq where
  (p t ht vin : Nat) (to : List (Nat × Nat × Nat)) (ins : List Nat) (st : ISt) (m : Mined)
  deriving Inhabited
structure ISes where
  (kind t tip low : Nat) (st : ISt) (m : Mined) (spoilt lie : Bool) (lowAny : Nat)     -- kind 0 Sync, 1 Send or Prove; low: last height already read; m: as served
structure Ideal where
  E : Nat
  L : Nat := 0
  w : Nat := 2                                      -- the declared flight
  t : Nat := 0
  blks : Array (List Nat × Mined) := #[([0], [])]
  tip : Nat := 0
  addrs : Array (Nat × Nat × Nat × Nat) := #[]      -- owner, asker, time, height
  reqs : Array IReq := #[]
  vers : Array (Nat × Nat × Nat × Nat × Nat) := #[] -- request, anchor height less L, time, fee, anchor block
  ctx : List (Nat × ISt × Mined × Nat) := []        -- of each re-proof: version, state, chain as served, height
  life : Nat := 0
  lag : Nat := 0
  d : Nat := 0                                      -- honest versions are anchored d blocks below the tip shown
  sts : List ISt := []
  sess : List ISes := []
  held : List Nat := []
  rev : List (Nat × Level) := []
  jobs : List Nat := []
  told : List Nat := []
  acks : List (Nat × ISt × Bool × Bool) := []
  acts : List String := []                          -- A's own moves, terms left out
  srv : List String := []
  bad : List Nat := []
  knew : List (Nat × List Nat) := []
namespace Ideal
def ht (I : Ideal) : Nat := I.blks[I.tip]!.1.length - 1
def mined (I : Ideal) : Mined := I.blks[I.tip]!.2
def adv (I : Ideal) (p : Nat) (k : Adv) : ISt :=
  (k.bind fun k => (I.sts.filter fun s => s.w == p && (k < 1000 || s.t + 1000 ≤ k))[if k < 1000 then k else 0]?).getD ⟨p, 0, [0], [], [], [], [], [0], [], []⟩
def save (I : Ideal) (s : ISt) : Ideal := { I with sts := { s with t := I.t } :: I.sts }
def rq (I : Ideal) (v : Nat) : IReq := I.reqs[I.vers[v]!.1]!
def clash (I : Ideal) (u v : Nat) : Bool := (I.rq u).p == (I.rq v).p && (I.rq u).ins.any (I.rq v).ins.contains
def htIn (I : Ideal) (m : Mined) (r : Nat) : Option Nat := (m.find? fun (v, _) => I.vers[v]!.1 == r).map (·.2)
def open' (I : Ideal) (kind : Nat) (st : ISt) (s : Srv) : Ideal × ISes :=
  let (ids, m) := I.blks[s.tip.getD I.tip]!
  let x : ISes := ⟨kind, I.t, s.tip.getD I.tip, ((ids.zip st.ids).takeWhile fun (a, b) => a == b).length - 1, st,
    m.filter (!s.drop.contains ·.1) ++ s.add.map (·, ids.length - 1), s.spoil.isSome, s.spoil.isSome || s.unfiled || !s.drop.isEmpty || !s.add.isEmpty,
    ((ids.zip st.idsAny).takeWhile fun (a, b) => a == b).length - 1⟩
  (if st.w == 0 then I else { I with sess := I.sess ++ [x], srv := (let z := { s with spoil := none, cold := false }.str; if z == "" then z else s!"{I.t}{z}") :: I.srv }, x)
def rel (I : Ideal) (r fee b : Nat) (d := 0) (cold := false) : Ideal :=      -- not provable: an input is off the branch, or spent in closed history
  let b := I.blks[b]!.1[I.blks[b]!.1.length - 1 - d]!
  let (ids, m) := I.blks[b]!; let a := ids.length - 1 - I.L; let q := I.reqs[r]!
  let ok := q.ins.all (fun i => (I.htIn m (i % 1000)).isSome) && m.all fun (u, h) => (I.rq u).p != q.p || !(I.rq u).ins.any q.ins.contains ||
    a / I.E ≤ h / I.E
  { I with vers := I.vers.push (r, a, I.t, fee, if ok && !cold then b else 1000000) }
def block (I : Ideal) (par : Nat) (vs : List Nat) (ok : Bool) : Ideal :=
  let (ids, m) := I.blks[par]!; let h := ids.length
  let m := vs.foldl (fun m v => if v < I.vers.size && (!ok || (ids.contains I.vers[v]!.2.2.2.2 && h / I.E ≤ I.vers[v]!.2.1 / I.E + 1 &&
    (I.htIn m I.vers[v]!.1).isNone && m.all (fun (u, _) => !I.clash u v) &&
    (I.rq v).ins.all fun i => (I.htIn m (i % 1000)).isSome)) then m ++ [(v, h)] else m) m
  { I with blks := I.blks.push (ids ++ [I.blks.size], m), tip := if ok then I.blks.size else I.tip }
def step (I : Ideal) (mv : Move) : Ideal :=
  let I := { I with t := I.t + 1 }
  let act := fun (s : String) => { I with acts := s!"{I.t}{s}" :: I.acts }
  let areq := fun (I : Ideal) p => { I with reqs := I.reqs.push ⟨p, I.t, I.ht, 0, [], [], default, []⟩ }
  let iss := fun p k q => let s := I.adv p k
    { I.save { s with iss := I.addrs.size :: s.iss } with
      addrs := I.addrs.push (p, q, I.t, I.ht), held := if q == 0 then I.addrs.size :: I.held else I.held }
  match mv with
  | .issue p k q .. => iss p k q
  | .askAs p k _ => iss p k 0
  | .addr _ _ q => { act "addr" with addrs := I.addrs.push (0, q, I.t, I.ht) }
  | .pay p k to ins vin s => let st := I.adv p k; let r := I.reqs.size
    if ins.any fun i => (I.htIn st.seen (i % 1000)).isNone || st.seen.any fun (v, _) => (I.rq v).p == p && (I.rq v).ins.contains i then
      { areq I 0 with vers := I.vers.push (r, 0, I.t, 0, 1000000) } else      -- the copy does not hold the input
    let (I, x) := I.open' 1 st s
    rel { I.save { st with reqs := r :: st.reqs, vs := I.vers.size :: st.vs, idsAny := I.blks[x.tip]!.1, seenAny := x.m } with reqs := I.reqs.push ⟨p, I.t, I.blks[x.tip]!.1.length - 1, vin, to, ins, st, x.m⟩ } r 1 x.tip I.d s.cold
  | .prove k r fee s => if I.reqs[r]!.p == 0 then { I with vers := I.vers.push (r, 0, I.t, 0, 1000000) } else
    let st := I.adv I.reqs[r]!.p k; let (I, x) := I.open' 1 st s
    rel { I.save { st with reqs := r :: st.reqs, vs := I.vers.size :: st.vs, idsAny := I.blks[x.tip]!.1, seenAny := x.m } with ctx := (I.vers.size, st, x.m, I.blks[x.tip]!.1.length - 1) :: I.ctx } r fee x.tip I.d
  | .file .. => rel (areq (act "file") 0) I.reqs.size 1 I.tip
  | .forge _ => let J := areq (act "forge") 0; { J with vers := J.vers.push (I.reqs.size, 0, I.t, 0, 1000000) }
  | .raw r u b => rel (act s!"raw{r}") r u.fee (b.getD I.tip)
  | .sync p k s => let st := I.adv p k; let (I, x) := I.open' 0 st s
    if s.failAt.isSome then { I with bad := p :: I.bad } else
    save { I with bad := I.bad.filter (· != p), knew := (p, st.iss) :: I.knew } { st with
      ids := I.blks[x.tip]!.1, seen := x.m, idsAny := I.blks[x.tip]!.1, seenAny := x.m, vs := st.vs ++ x.m.map (·.1), lies := if x.lie then (x.low / I.E * 1000 + x.tip) :: st.lies else      -- ranges read under a lie, until a true Sync two epochs on
        st.lies.filter fun y => (I.blks[x.tip]!.1.length - 1) / I.E < (I.blks[y % 1000]!.1.length - 1) / I.E + 2,
      reqs := st.reqs ++ (x.m.filter fun (v, _) => (I.rq v).p == p).map (I.vers[·.1]!.1)
      iss := (st.iss ++ x.m.flatMap fun (v, _) => ((I.rq v).to.map (·.1)).filter (I.addrs[·]!.1 == p)).eraseDups }
  | .mine vs 1000 => (List.range I.lag).foldl (fun I _ => I.block I.tip [] true) (I.block I.tip vs true)
  | .mine vs back => let ids := I.blks[I.tip]!.1; I.block ids[ids.length - 1 - back]! vs true
  | .fake vs => (act s!"fake{vs}").block I.tip vs false
  | .onto b => { act s!"onto{b}" with tip := b }
  | .idle n => (List.range n).foldl (fun I _ => I.block I.tip [] true) I
  | .give a => { I with held := a :: I.held }
  | .reveal p l => { I with rev := (p, l) :: I.rev }
  | .corrupt p => { I with rev := (p, .host) :: I.rev, held := I.held ++ (List.range I.addrs.size).filter fun a => I.addrs[a]!.1 == p || I.reqs.any fun r => r.p == p && r.to.any (·.1 == a) }
  | .tell r => { I with told := r :: I.told }
  | .job r => { I with jobs := r :: I.jobs }
  | .ack a => let p := I.addrs[a]!.1
    { I with acks := I.acks ++ [(a, I.adv p (some 0), I.bad.contains p, ((I.knew.find? (·.1 == p)).map (·.2.contains a)).getD true)] }
  | .alien p i => let J := act s!"alien{i}"; rel { J with reqs := J.reqs.push ⟨p, I.t, I.ht, 0, [], [i], I.adv p (some 0), I.mined⟩ } I.reqs.size 0 I.tip
  | .press p .. => areq (act "press") p
  | .shown p .. => { act "shown" with addrs := I.addrs.push (p, 0, I.t, I.ht), held := I.addrs.size :: I.held }
  | .note n => act s!"#{n}"
  | .put .. => act "put" | .wipe => act "wipe" | .sim .. => act "sim" | .fetch .. => act "fetch"
  | _ => I
end Ideal
def ns (l : List Nat) : T := tup (l.map num)
def b2n (b : Bool) : Nat := if b then 1 else 0
def classes [BEq α] (l : List α) : List Nat := l.map fun x => l.idxOf x
def srt (l : List T) : T := tup (l.mergeSort (·.d ≤ ·.d))
def strs (l : List String) : T := tup (l.map (H · []))
/-- The items: name, level, value. Level 0 is the base leak; levels 1 to 3 hold named items, which pass only by name. -/
def items (I : Ideal) (C : List Role) : List (String × Nat × T) :=
  let E := I.E; let pool := C.contains .pool; let rd := C.contains .reads
  let vis := if pool then (List.range I.vers.size).filter (I.vers[·]!.2.2.2.2 < 1000000) else (I.blks.toList.flatMap (·.2.map (·.1))).eraseDups
  let own := fun a => I.addrs[a]!.1
  let ro := fun v => I.vers[v]!.1; let ev := fun v => I.vers[v]!.2.1 / E
  let idx := fun (r a : Nat) => ((List.range r).filter fun q => I.reqs[q]!.p == I.reqs[r]!.p && I.reqs[q]!.to.any (·.1 == a))
  let recs := vis.zipIdx.flatMap fun (v, n) => (I.rq v).to.map fun (a, x, t) => (n, ro v, a, x, t)
  let full := fun (f : Nat → Bool) => let l := recs.filter (f ·.2.2.1)
    tup ((l.zip (classes (l.map fun (_, r, a, _) => (a, I.reqs[r]!.p)))).map fun ((n, r, a, x, t), c) => ns [n, a, x, t, c, (idx r a).length, I.reqs[r]!.to.idxOf (a, x, t)])
  let held := fun a => I.held.contains a || (C.contains .reg && own a != 0) || C.contains .link
  let rv := fun (ls : List Level) p => I.rev.any fun (q, l) => q == p && ls.contains l
  let ses := fun k => if rd then I.sess.filter (·.kind == k) else []
  let counts := fun (lvl : Nat) (x : ISes) =>
    let p := x.st.w; let m := x.m; let lo := x.low / E
    let old := fun (y : Nat × Nat) => y.2 ≤ x.low && x.st.seen.contains y
    let mine := m.filter fun (v, _) => (I.rq v).p == p
    let rc := m.flatMap fun y => ((I.rq y.1).to.filter (own ·.1 == p)).map fun (a, _) => ((a, (I.rq y.1).p), y)
    let sn := mine.flatMap fun y => (I.rq y.1).to.map fun (a, _) => ((a, p), y)
    let notes := rc.map (fun (_, y) => (2000 + ro y.1, y)) ++ mine.map fun y => (1000 + ro y.1, y)
    let links := fun (l : List ((Nat × Nat) × Nat × Nat)) => srt ((l.map (·.1)).eraseDups.map fun c => let y := (l.filter (·.1 == c)).map (·.2)
      ns (b2n (y.any old) :: (y.filter (!old ·)).map (·.2 / E)))
    let wait := (List.range I.reqs.size).filter fun r => I.reqs[r]!.p == p && I.reqs[r]!.t < x.t && !mine.any (fun y => ro y.1 == r && old y) &&
      I.vers.any fun v => v.1 == r && v.2.2.1 < x.t && lo ≤ v.2.1 / E + 1
    let J := (I.addrs.filter fun (q, _, u, _) => q == p && u < x.t).size
    match lvl with
    | 0 => ns [x.t, x.tip, lo]
    | 1 => num J
    | 2 => tup [num (notes.filter fun (n, y) => old y && !mine.any fun z => old z && (I.rq z.1).ins.contains n).length,
        srt ((notes.filter (!old ·.2)).map (num <| ·.2.2 / E)), num wait.length]
    | 3 => links rc
    | 4 => links sn
    | 5 => ns [J - x.st.iss.length, (wait.filter (!x.st.reqs.contains ·)).length, b2n (x.st.t == 0)]
    | 6 => num x.low
    | 10 => srt ((mine.filter fun y => !old y && (I.rq y.1).vin > 0).map (num <| ·.2 / E))
    | 9 => srt (((mine.filter (!old ·)).foldl (fun (d : List (Nat × Nat)) y => (ro y.1, 1 + ((I.rq y.1).ins.map fun i =>
        if i ≥ 2000 then b2n (rc.any fun z => ro z.2.1 == i % 1000 && !old z.2) else (d.lookup (i % 1000)).getD 0).foldl max 0) :: d) []).map (num ·.2))
    | 8 => let ls := (rc.map (·.1)).eraseDups.map fun c => (rc.filter (·.1 == c)).map (·.2)
      tup [num (ls.filter (·.any old)).length, srt ((ls.filter (!·.any old)).map (num <| ·.head!.2 / E)), srt ((rc.filter (!old ·.2)).map (num <| ·.2.2 / E))]
    | _ => srt ((mine.filter (!old ·)).map (num <| ·.2 / E))
  let chan := fun v => ((I.rq v).to.map fun (a, _) => (a, (I.rq v).p))
  let pairs := fun (f : Nat → Nat → Bool) => ns (vis.flatMap fun u => vis.map fun v => b2n (f u v))
  let same := fun u v => (chan u).any (chan v).contains && ro u != ro v && u < v
  let qv := fun v => match I.ctx.lookup v with | some (st, m, h) => { I.rq v with st, m, ht := h, t := I.vers[v]!.2.2.1 } | none => I.rq v
  let age := fun v => ev v - ev ((List.range I.vers.size).find? (ro · == ro v)).get!
  let each := fun (f : IReq → List Nat → Nat) => ns (I.reqs.toList.zipIdx.flatMap fun (q, r) => q.to.map fun (a, _) => f q (idx r a))
  let byv := fun (all : Bool) (f : IReq → Nat → List Nat → Nat → Nat) =>      -- by version and record: request as then seen, address, the link's other records, place
    ns ((if all then List.range I.vers.size else vis).flatMap fun v => let q := qv v; q.to.zipIdx.map fun ((a, _), j) =>
      f q a (((List.range I.reqs.size).filter fun r => r != ro v && I.reqs[r]!.p == q.p && I.reqs[r]!.t < q.t).flatMap fun r =>
        (I.reqs[r]!.to.filter (·.1 == a)).map fun _ => r) ((q.to.take j).filter (·.1 == a)).length)
  let seen := fun (f : IReq → List Nat → Nat) => byv false fun q _ l _ => f q l
  let out := fun (q : IReq) x => (I.htIn q.m x).isNone
  let fresh := fun (q : IReq) (l : List Nat) => l.all fun x => (I.htIn q.st.seen x).isNone || out q x
  let dead := fun (q : IReq) x => out q x && I.vers.all fun v => v.1 != x || v.2.2.1 > q.t || v.2.1 / E + 1 < q.ht / E
  let live := fun (q : IReq) (l : List Nat) => l.filter fun x => out q x && !dead q x
  let beside := fun (q : IReq) (l : List Nat) => (live q l).filter fun x => I.reqs[x]!.ins.all fun i =>      -- still minable beside q
    !q.ins.contains i && q.m.all fun (v, _) => (I.rq v).p != q.p || !(I.rq v).ins.contains i
  let up := fun (q : IReq) (l : List Nat) => l.filter fun x => (I.htIn q.m x).any (· + I.d > q.ht)      -- mined above the anchor
  let opened := fun (p i : Nat) => let q := I.reqs[i % 1000]!; i ≥ 2000 && (q.p == 0 || I.jobs.contains (i % 1000) || I.told.contains (i % 1000) || rv [.outview, .host] q.p ||
    rv [.inview, .issue] p)      -- A holds the opening of p's receipt i
  let adr := fun (p i : Nat) => if i < 2000 then [] else (I.reqs[i % 1000]!.to.map (·.1)).filter (own · == p)
  let follow := fun (all : Bool) => tup (vis.map fun v => let p := (I.rq v).p; ns ((I.rq v).ins.filter fun i => opened p i &&
    I.jobs.any fun r => I.reqs[r]!.p == p && I.reqs[r]!.ins.any fun j => all || (adr p j).any (adr p i).contains))
  [("base", 0, tup [tup (I.blks.toList.map fun (ids, m) => ns (ids.dropLast.getLastD 0 :: m.map (vis.idxOf ·.1))), strs I.acts, ns I.held, strs (I.rev.map fun x => s!"{repr x.2}"), num I.jobs.length, num I.t,
      tup (vis.map fun v => let (_, _, t, fee, b) := I.vers[v]!; let r := I.rq v
        ns [if pool then t else 0, if pool then b else ev v, fee, r.vin, if r.vin > 0 || r.p == 0 then r.t else 0, r.ins.length + r.to.length]),
      pairs fun u v => ro u == ro v, pairs fun u v => I.clash u v && ev u ≤ ev v + 1 && ev v ≤ ev u + 1,
      tup ((I.reqs.toList.filter fun r => r.p == 0 && r.vin > 0).map fun r => ns (r.to.flatMap fun (a, x, t) => [a, x, t])),
      if C.contains .svc then tup ((I.vers.toList.filter (·.2.2.2.2 < 1000000)).map fun (r, _, t, _) => ns (t :: (I.reqs[r]!.ins.map fun i => (I.htIn I.reqs[r]!.m (i % 1000)).getD 0 / E).mergeSort (· ≤ ·))) else nil0,
      strs (I.srv.filter (· != ""))]),
   ("records", 0, ns (vis.map fun v => (I.rq v).to.length)),
   ("first", 0, ns (recs.map fun (_, r, y) => b2n ((idx r y.1).isEmpty && I.reqs[r]!.to.find? (·.1 == y.1) == some y))),
   ("opening tag", 0, tup ((recs.filter fun (_, r, a, _) => held a && (idx r a).isEmpty).map fun (n, _, a, _) => ns [n, a])),
   ("payee", 0, full (own · == 0)),
   ("tell", 0, tup ((recs.filter fun (_, r, y) => I.told.contains r && (I.htIn I.mined r).isSome && I.reqs[r]!.to.head? == some y).map fun (n, _, a, x, t) => ns [n, x, t, if held a then a + 1 else 0, (I.told.map fun r => (I.reqs[r]!.to.head?.map (·.1))).idxOf (some a)])),
   ("ack", 0, tup (I.acks.map fun (a, s, f, _) => ns (b2n f :: (s.seen.filter fun (v, _) => (I.rq v).p == 0 && (I.rq v).to.any (·.1 == a)).map (·.1)))),
   ("reg", 0, if C.contains .reg then tup [each fun q l => if l.isEmpty then q.t else 0, ns (I.addrs.toList.map (·.2.2.1))] else nil0),
   ("range", 0, tup ((ses 0).map (counts 0))), ("open", 0, tup ((ses 0).map (counts 1))), ("notes", 0, tup ((ses 0).map (counts 2))), ("links", 0, tup ((ses 0).map (counts 8))),
   ("spoil", 0, if rd then tup ((I.sess.filter (·.spoilt)).map fun s => let v := I.vers.size - 1       -- scripts spoil places of the last version
      if s.m.any (·.1 == v) then num (b2n ((I.rq v).p == s.st.w) + 2 * b2n ((I.rq v).to.any (own ·.1 == s.st.w))) else nil0) else nil0),
   ("revealed keys", 0, tup [full (rv [.inview, .host] ∘ own), ns (I.addrs.toList.map fun (p, _) => b2n (rv [.inview, .host, .issue] p)),
      tup ((recs.filter fun (_, r, _) => rv [.outview, .host] I.reqs[r]!.p).map fun (n, r, a, x, t) => ns [n, a, x, t, (idx r a).length]),
      tup (vis.map fun v => if rv [.host] (I.rq v).p then ns (1 :: (I.rq v).ins) else num (b2n (rv [.outview] (I.rq v).p))),
      tup (I.jobs.map fun r => let q := I.reqs[r]!; tup [ns q.ins, ns (q.ins.flatMap fun i => I.reqs[i % 1000]!.to.map (·.2.1)), ns (q.to.map (·.2.1)),
        ns (q.to.map fun (a, _) => if held a || own a == 0 then a + 1 else 0),
        ns (vis.map fun v => b2n (ro v == r) + 2 * b2n ((I.rq v).p == q.p && (I.rq v).ins.any fun i => i == 1000 + r || q.ins.contains i))]),
      tup ((I.sess.filter (rv [.host] ·.st.w)).flatMap fun s => num s.st.t :: [0, 2, 3, 4, 5, 6].map (counts · s)),
      tup ((I.reqs.toList.filter (rv [.host] ·.p)).map fun q => ns (q.t :: q.ins ++ q.to.flatMap fun (a, x, t) => [a, x, t])),
      ns (classes (I.jobs.map (I.reqs[·]!.p))), ns (classes (I.jobs.flatMap (I.reqs[·]!.to.map (·.1))))]),
   ("follow", 0, follow false),
   ("chans", 1, tup ((ses 0).map (counts 3))), ("owns", 1, tup ((ses 0).map (counts 7))), ("sent", 1, tup ((ses 0 ++ ses 1).map (counts 4))),
   ("window", 1, tup ((ses 0).map (counts 6))), ("send", 1, tup ((ses 1 ++ (ses 0 ++ ses 1).map fun (s : ISes) => { s with low := s.lowAny, st := { s.st with seen := s.st.seenAny } }).flatMap fun s => [0, 1, 2, 3, 6, 7].map (counts · s))),
   ("regall", 1, if C.contains .reg then each fun q _ => q.t else nil0),
   ("probe", 1, if rd then tup (I.reqs.toList.zipIdx.flatMap fun (q, r) => (q.to.filter fun (a, _) => fresh q (idx r a)).map fun (a, _) => ns [q.t, b2n ((idx r a).all (out q)), b2n ((idx r a).any q.st.reqs.contains)]) else nil0),
   ("probe range", 1, if rd then ns (I.reqs.toList.zipIdx.flatMap fun (q, r) => (q.to.filter fun (a, _) => fresh q (idx r a)).map fun (a, _) => I.addrs[a]!.2.2.2 / E) else nil0),
   ("era", 1, ns (((List.range I.addrs.size).filter held ++ I.jobs.flatMap (I.reqs[·]!.to.map (·.1))).map (I.addrs[·]!.2.2.2 / E))),
   ("page", 1, full (rv [.issue] ∘ own)),
   ("reopen", 2, byv rd fun q _ l _ => b2n (fresh q l) + 2 * b2n (l.all (out q)) + 4 * b2n (l.all fun x => out q x || (up q l).contains x)),
   ("twice", 2, pairs fun u v => (I.rq u).p != (I.rq v).p && (I.rq u).to.any fun (a, _) => (idx (ro u) a).isEmpty && (idx (ro v) a).isEmpty && (I.rq v).to.any (·.1 == a)),
   ("overflow", 2, byv rd fun q _ l j => let j := j + (up q l).length; b2n ((live q l).length + j ≥ I.w) + 2 * b2n ((beside q l).length + j ≥ I.w)),
   ("expired", 2, byv rd fun q a l _ => let n := I.addrs[a]!.2.2.2 / E; if I.life > 0 && fresh q l && n + I.life ≤ q.ht / E then n + 1 else 0),
   ("span", 2, ns ((if rd then List.range I.vers.size else vis).map fun v => if age v ≥ 3 then age v else 0)),
   ("depth", 2, tup ((ses 0 ++ ses 1).map (counts 9))),
   ("busy", 2, byv rd fun q _ l _ => 10000 * (up q l).length + 100 * (live q l).length + (beside q l).length),
   ("reuse", 2, if pool then pairs fun u v => same u v && out (qv v) (ro u) && !(beside (qv v) [ro u]).contains (ro u) else nil0),
   ("blind", 2, tup [seen fun q l => b2n (l.all (!q.st.reqs.contains ·)) + 2 * b2n (l.head?.all (!q.st.reqs.contains ·)), pairs fun u v => (same u v || (ro u == ro v && u < v)) && (!(qv v).st.reqs.contains (ro u) || !(qv v).st.vs.contains u)]),
   ("stale", 2, tup ((ses 0 ++ ses 1).map (counts 5))),
   ("late", 2, ns (I.acks.map fun (_, _, _, k) => b2n k)),
   ("idle", 1, seen fun q l => b2n (l.any fun x => (I.htIn q.m x).any (· / E == q.ht / E))),
   ("holder sees reopenings", 3, tup ((recs.filter fun (_, r, a, _) => held a && (idx r a).all fun x => (I.htIn I.reqs[r]!.st.seen x).isNone).map fun (n, _, a, _) => ns [n, a])),
   ("abort names a later payment", 3, if rd then tup ((I.sess.filter (·.spoilt)).map fun s => ns ([I.vers.size - 1].map fun v => b2n ((I.rq v).p == s.st.w) + 2 * b2n ((I.rq v).to.any (own ·.1 == s.st.w)))) else nil0),
   ("coins", 3, tup ((ses 0 ++ ses 1).map (counts 10))),
   ("follow all", 3, follow true),
   ("reread", 3, tup ((ses 0 ++ ses 1).map (ns ·.st.lies))),
   ("reread counts", 3, tup (((ses 0 ++ ses 1).filter fun s => s.lie || !s.st.lies.isEmpty).flatMap fun s => [2, 3, 4, 9].map (counts · { s with low := 0 }))),
   ("probe result", 3, if rd then ns (I.reqs.toList.zipIdx.flatMap fun (q, r) => (q.to.filter fun (a, _) => fresh q (idx r a)).map fun (a, _) =>
      b2n (q.m.any fun (v, _) => (I.rq v).to.any (·.1 == a))) else nil0),
   ("prover sees one index and the root", 3, tup (I.jobs.map fun r => let q := I.reqs[r]!; ns (vis.map fun v => b2n ((chan v).any fun (a, p) => p == q.p && q.to.any (·.1 == a) &&
      (I.vers.any (fun y => y.1 == r && y.2.1 / E == ev v) || fresh (I.rq v) (idx (ro v) a)))))),
   ("prover sees the age of the approval", 3, ns (I.jobs.map fun r => (((List.range I.vers.size).filter (ro · == r)).getLast?.map age).getD 0)),
   ("prover sees the channel", 3, tup (I.jobs.map fun r => ns (vis.map fun v => b2n ((chan v).any fun (a, p) => p == I.reqs[r]!.p && I.reqs[r]!.to.any (·.1 == a))))),
   ("svc sees the age of the link", 3, if C.contains .svc then tup (I.reqs.toList.zipIdx.flatMap fun (q, r) => q.to.map fun (a, _) =>
      ns (I.addrs[a]!.2.2.2 / E :: (idx r a).map fun x => (I.htIn q.m x).getD 0 / E)) else nil0)]
def ideal (P : Proto T) (E : Nat) (s : List Move) : Ideal := s.foldl Ideal.step { E, L := P.L, w := P.flight, life := P.life, lag := P.lag, d := P.depth }

/-- Calm: newest advice, true servers, no Reorg, every request mined. -/
def calm (P : Proto T) (E : Nat) (s : List Move) : Bool :=
  let ok := fun (k : Adv) (x : Srv) => k == some 0 && { x with cold := false }.str == ""
  s.all (fun m => match m with
    | .issue _ k _ ka x => ok k { x with failAt := none } && ka == some 0 | .pay _ k _ _ _ x | .sync _ k x | .prove k _ _ x => ok k x
    | .mine _ b => b % 1000 == 0 | .onto _ | .build .. | .replay _ => false | _ => true) &&
  let I := ideal P E s; (List.range I.reqs.size).all fun r => (I.htIn I.mined r).isSome
/-- A step that keeps the numbering of the script when the protocol refuses. -/
def World.stepL (w : World P) (m : Move) : Tr (World P) := (w.step m).bind fun x =>
  let (a, b, c) := match m with | .issue .. | .addr .. | .askAs .. | .shown .. => (1, 0, 0) | .press .. => (0, 1, 0) | .pay .. | .file .. | .forge _ | .alien .. => (0, 1, 1) | .prove .. | .raw .. => (0, 0, 1) | _ => (0, 0, 0)
  .leaf { x with addrs := x.addrs ++ Array.replicate (w.addrs.size + a - x.addrs.size) default
                 apprs := x.apprs ++ Array.replicate (w.apprs.size + b - x.apprs.size) default
                 vers := x.vers ++ Array.replicate (w.vers.size + c - x.vers.size) ⟨0, default, 1000000, default, true, []⟩ }
def World.pat (w : World P) (C : List Role) : T :=
  let φ := w.frame C; let K := know φ
  let rg := (w.reg.filter (K.ded ·.1)).map (·.2)               -- anyone may read the registry
  let φ := φ ++ rg; let K := (rg.foldl Know.add K).close
  let ψ : List T := (w.rho.filter (K.ded ·.2.1)).map fun (V, x, i) => tup [num V, x, num i]
  tup ((φ ++ ψ).mapM (Pay.pat K) |>.run {}).1
abbrev Dist (α) := List (Float × α)
def runL (ws : Dist (World P)) (ms : List Move) : Dist (World P) := ms.foldl (fun ws m => ws.flatMap fun (p, w) => (w.stepL m).flat p) ws
/-- views, given that no blind copy reissued an address (the other games report the chance and flag a sure reissue) -/
def views (ws : Dist (World P)) (C : List Role) : Dist UInt64 :=
  let l := ws.filter fun (_, w) => !w.flags.contains "count: reissue by a blind copy"
  let l := if l.isEmpty then ws else l
  let s := (l.map (·.1)).foldl (· + ·) 0
  l.map fun (p, w) => (p / s, (w.pat C).d / 2 * 2 + if w.flags.contains "count: void by a blind copy" then 1 else 0)
structure Coal where
  (name : String) (roles : List Role) (fin : List Move)
structure Row where
  (L : List UInt64) (view : Dist UInt64) (script : List Move)
  deriving Inhabited
def tv (a b : Dist UInt64) : Float := let a := a.map fun (p, x) => (p, x / 2); let b := b.map fun (p, x) => (p, x / 2); ((a ++ b).map (·.2)).eraseDups.foldl (fun s x =>
  s + Float.abs (((a.filter (·.2 == x)).map (·.1)).foldl (· + ·) 0 - ((b.filter (·.2 == x)).map (·.1)).foldl (· + ·) 0) / 2) 0
/-- Scripts that spoil, in marked sessions, the j-th key that the last version adds to a table. -/
def spoilt (P : Proto T) (E : Nat) (cs : List Coal) (sc : List Move) : List (List Row) :=
  let set := fun (x : Option T) (junk : Bool) (spoils : List T) => sc.map fun m => match m with | .sync p k { spoil := some _, .. } => Move.sync p k { spoil := x, junk, spoils } | m => m
  let w0 := runL [(1, World.init P { E })] (set none false [])
  (List.range 16).map fun j => cs.map fun c =>
    let C := .chain :: .adv :: c.roles
    ⟨(items (ideal P E (sc ++ [.note j])) C).map (·.2.2.d), w0.flatMap fun (p, w) =>
      let ks := w.newKeys (w.vers.size - 1)
      (runL [(p, { World.init P { E } with rho := w.rho })] (set (some (ks.getD (j % 8) nil0)) (j ≥ 8) (if j % 8 == 7 then ks else []))).map fun (p, w) => (p, (w.pat C).d), sc⟩
/-- Crafted payments to two held addresses: runs are paired by what A sees up to its submission, and compared after the acks. -/
def crafted (P : Proto T) (E : Nat) (cs : List Coal) (ws : Dist (World P)) (sc : List Move) : List (List Row) :=
  let w := ws.take 1; let n := (w.map (·.2.vers.size)).headD 0
  (w.flatMap fun (_, x) => (fileAtk 400 0 [(0, 11, 0)] x ++ fileAtk 400 0 [(0, 11, 0), (1, 12, 0)] x).filter (·.length == 2)).map fun ms => cs.map fun c =>
    let C := .chain :: .adv :: c.roles; let a := runL w ms
    let tl : List Move := [.mine [n], .idle P.lag, .sync 2 (some 0), .sync 4 (some 0), .ack 0, .ack 1]
    let L := (items (ideal P E (sc ++ ms ++ tl)) C).map (·.2.2.d)
    ⟨Term.mix L.head! ((views a C).headD (0, 0)).2 :: L.tail, (views (runL (a.take 1) tl) C), sc ++ ms ++ tl⟩
partial def enum (E : Nat) (cs : List Coal) (st : List (List (List Move))) (top : Nat) (ws : Dist (World P)) (sc : List Move) : List (List Row) :=
  match st with
  | [] => if sc.getLast? matches some (.note 77) then crafted P E cs ws sc else if sc.any (· matches .sync _ _ { spoil := some _, .. }) then spoilt P E cs sc else [cs.map fun c => let C := .chain :: .adv :: c.roles; let s := sc ++ c.fin
      ⟨(items (ideal P E s) C).map (·.2.2.d), views (runL ws c.fin) C, s⟩]
  | o :: r => let go := fun ms => enum E cs r (top - 1) (runL ws ms) (sc ++ ms)
    if top > 0 then (o.map fun ms => Task.spawn fun _ => go ms).flatMap Task.get else o.flatMap go
/-- LEAK for a set of items: the largest distance between views of runs with equal L, and a witness. -/
def gapL (rows : List Row) (S : List Bool) : Float × Option (Row × Row) :=
  (rows.foldl (fun ((m, best) : Std.HashMap UInt64 Row × Float × Option (Row × Row)) r =>
    let k := (r.L.zip S).foldl (fun h (x, b) => if b then Term.mix h x else h) 1
    if r.view.isEmpty then (m, best) else match m[k]? with
    | none => (m.insert k r, best)
    | some q => let d := tv q.view r.view; (m, if d > best.1 + 1e-9 then (d, some (q, r)) else best)) ({}, 0, none)).2
def nclass (rows : List Row) (S : List Bool) : String :=
  let r := rows.filter (!·.view.isEmpty)
  let n := (r.foldl (fun (s : Std.HashSet UInt64) r => s.insert ((r.L.zip S).foldl (fun h (x, b) => if b then Term.mix h x else h) 1)) {}).size
  if n == r.length then " (no pair compared)" else s!" ({r.length} runs, {n} classes)"
def names : List (String × Nat) := (items { E := 1 } []).map fun (n, t, _) => (n, t)
/-- A least subset of S that determines the views, deleting from the last item down. -/
def needed (rows : List Row) (S : List Bool) : List String :=
  let S := (List.range names.length).reverse.foldl (fun S i => let S' := S.set i false; if i > 0 && S[i]! && (gapL rows S').1 ≤ 1e-9 then S' else S) S
  ((names.zip S).filter (·.2)).map (·.1.1)

def s0 : Adv := some 0
def nop : Move := .idle 0
def syncAll : List Move := [.sync 1 s0, .sync 3 s0, .sync 2 s0, .sync 4 s0]
def fundL : List Move := rep 3 [.pay 1 s0 [] [] 40] ++ rep 3 [.pay 3 s0 [] [] 40] ++ [.mine [0, 1, 2, 3, 4, 5] 1000] ++ syncAll
def slot (l _n p a v i : Nat) (k : Nat) (t0 : Nat) (mine : List Nat) (d : Nat) (s : Srv := {}) : List Move :=
  [if k == 1 then .sync p none else nop, .pay p (if k == 2 then some (1000 + t0) else s0) [(a, v, v - 11)] [1000 + i + (if p == 3 then 3 else 0)],
   .mine mine, .idle (l + d), .sync 1 s0, .sync 3 s0, .sync 2 s0 s, .sync 4 s0 s]
structure Tpl where
  (name : String) (st : List (List (List Move))) (cs : List Coal)
/-- mode 0 calm, 1 with Drop, 2 with all advice -/
def templates (P : Proto T) (E mode : Nat) : List Tpl :=
  let l := P.lag; let ks := if mode == 2 then [0, 1, 2] else [0]
  let three := fun (ch1 ch : List (Nat × Nat)) => [
    ch1.flatMap fun (p, a) => (if mode == 0 then [[6]] else [[6], []]).map fun m => slot l 0 p a 11 0 0 0 m 0,
    ch.flatMap fun (p, a) => (if mode == 0 then [(1, [7], 0), (1, [7], 2 * E), (1, [], 0)] else [(1, [7], 0), (1, [], 0), (0, [7], 0), (1, [], 2 * E)]).flatMap fun (i, m, d) => ks.map fun k => slot l 1 p a 11 i k 14 m d,
    ch.flatMap fun (p, a) => [1, 30].flatMap fun v => (if mode == 0 then [[8, 7]] else [[8], [6, 7, 8]]).flatMap fun m => ks.map fun k => slot l 2 p a v 2 k 22 m 0]
  let c := fun n r f => (⟨n, r, f⟩ : Coal)
  let two := fundL ++ [.issue 2 s0 1, .issue 4 s0 1] ++ slot l 0 1 0 11 0 0 0 [6] 0 ++ slot l 0 1 1 11 1 0 0 [7] 0
  [⟨"pay", [[fundL], [2, 4].map fun x => [.issue 2 s0 1, .issue x s0 1, .issue 2 s0 3]] ++ three [(1, 0), (3, 2)] [(1, 0), (1, 1), (3, 2)],
    [c "chain" [] [], c "pool" [.pool] [], c "reads" [.reads] [], c "reads+pool" [.reads, .pool] [], c "registry" [.reg] [], c "holders" [.pool] [.give 0, .give 1],
     c "link" [.link, .pool] [], c "host of a payer" [.pool] [.corrupt 3], c "union" [.pool, .reads, .reg, .svc] [.job 7], c "svc" [.svc, .pool] [], c "provers" [.pool] [.job 6, .job 7], c "later prover" [.pool] [.job 8], c "keys: inview" [] [.reveal 2 .inview], c "keys: outview" [] [.reveal 1 .outview], c "keys: page" [] [.reveal 2 .issue], c "keys: auditor" [] [.tell 7]]⟩,
   ⟨"payee", [[fundL]] ++ [[1, 3].map fun x => [.issue 0 s0 1, .issue 0 s0 x, .issue 2 s0 1]] ++ three [(1, 0), (3, 0)] [(1, 0), (1, 1), (3, 1), (1, 2)],
    [c "payee" [.pool] [], c "payee+reads" [.pool, .reads] []]⟩,
   ⟨"ask", [[fundL], [2, 4].flatMap fun x => [2, 4].flatMap fun y => (if mode == 2 then [s0, none, some 1011] else [s0]).map fun k => [.issue 2 s0 0, .issue x k 0, .issue y s0 1],
      [1, 5].map fun n => rep n [.pay 0 s0 [(0, 11, 0)] [] 40] ++ rep (5 - n) [.pay 0 s0 [] [] 40] ++ [.pay 0 s0 [(1, 11, 0)] [] 40, .pay 1 s0 [(2, 11, 0)] [1000], .mine (List.range 13), .idle l],
      [(2, 4), (4, 2), (2, 2)].flatMap fun (x, y) => (if mode == 2 then [s0, none, some 1011] else [s0]).flatMap fun k =>
        (if mode == 0 then [{}] else [{}, { drop := [6] }, { drop := [12] }, { failAt := some 0 }] : List Srv).map fun s => [.sync x k s, .sync y k s],
      [(2, 4), (4, 2)].flatMap fun (x, y) => [0, E].map fun d => [.ack 0, .ack 1, .idle d, .sync x s0, .sync y s0, .ack 0, .ack 1]],
    [c "askers" [.pool] [], c "askers+reads" [.pool, .reads] []]⟩,
   ⟨"spend", [[fundL], [2, 4].map fun x => [.issue 2 s0 0, .issue x s0 1, .issue 4 s0 3, .issue 1 s0 2, .issue 1 s0 4, .pay 0 s0 [(0, 20, 0)] [] 40, .pay 1 s0 [(1, 20, 0)] [1000],
        .pay 3 s0 [(2, 20, 0)] [1003], .pay 2 s0 [] [] 22, .mine [6, 7, 8, 9], .idle l] ++ syncAll,
      [(2, 3, 2006), (2, 3, 1009), (4, 4, 2008), (1, 1, 1007), (3, 2, 1008), (3, 2, 1004)].flatMap fun (p, a, i) => [0, E].flatMap fun d => ks.map fun k =>
        [.idle d, if k == 1 then .sync p none else nop, .pay p (if k == 2 then some 1026 else s0) [(a, 11, 0)] [i]],
      (if mode == 0 then [[nop, nop, .mine [10]]] else [[nop, nop, .mine [10]], [.idle E, .prove s0 10 2, .mine [11]], [.mine [10], .mine [] 1, .mine [10]]]).map (· ++ .idle l :: syncAll)],
    [c "payer" [.pool] [], c "payer+reads" [.pool, .reads] [], c "keys: inview" [.pool] [.reveal 2 .inview], c "prover of the payer" [.pool] [.job 7], c "keys: outview" [.pool] [.reveal 1 .outview]]⟩,
   ⟨"batch", [[fundL], [2, 4].map fun x => [.issue 2 s0 1, .issue x s0 1, .issue 0 s0 1, .issue 4 s0 1], [0, 1].map fun a => slot l 0 1 a 11 0 0 0 [6] 0,
      [(0, 1), (0, 3), (1, 3), (3, 3), (2, 0), (2, 1), (2, 3)].flatMap fun (a, b) => [(0, 1), (1, 0), (0, 0), (2, 0), (2, 1)].map fun (x, y) =>
        [.pay 1 s0 [(a, 11, 0), (b, 12, 1)] [1001], .mine [7], .idle l] ++ syncAll ++ [.pay 1 s0 [(x, 5, 0)] [1002], .pay 1 s0 [(y, 5, 0)] [1007], .mine [9, 8], .idle l] ++ syncAll],
    [c "co-payee" [.pool] [], c "holder" [.pool] [.give 0]]⟩,
   ⟨"craft", [[fundL], [2, 4].map fun x => [.issue 2 s0 0, .issue x s0 0, .pay 0 s0 [(0, 11, 0)] [] 40, .pay 0 s0 [(1, 11, 0)] [] 40, .mine [6, 7], .idle l] ++ syncAll ++ [.note 77]],
    [c "payer of two" [.pool] []]⟩,
   ⟨"restore", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 3]], [[(1, 0, 1000), (3, 1, 1003)], [(3, 1, 1003), (1, 0, 1000)]].map (·.map fun (p, a, i) => Move.pay p s0 [(a, 11, 0)] [i]),
      (if mode == 0 then [[6, 7]] else [[6, 7], []]).flatMap fun m => (if mode == 2 then [s0, none] else [s0]).map fun k => [.mine m, .idle (2 * E), .sync 1 k, .sync 2 k]],
    [c "reads+pool" [.reads, .pool] []]⟩,
   ⟨"burst", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 1] ++ slot l 0 1 0 11 0 0 0 [6] 0 ++ slot l 0 1 1 11 1 0 0 [7] 0]] ++
      List.replicate 4 ([0, 1].map fun a => [.pay 1 s0 [(a, 11, 0)] [] 40]) ++ [[[.mine [11, 10, 9, 8], .idle l] ++ syncAll]], [c "chain" [] [], c "pool" [.pool] []]⟩,
   ⟨"walk", [[fundL ++ [.issue 2 s0 1] ++ slot l 0 1 0 11 0 0 0 [6] 0], [1001, 1006].flatMap fun i => (if mode == 2 then [s0, none, some 1012] else [s0]).map fun k =>
      [.pay 1 s0 [(0, 11, 0)] [i], .mine [7], .idle l, .sync 1 k]], [c "reads" [.reads, .pool] []]⟩,
   ⟨"cookie", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 1] ++ slot l 0 1 0 11 0 0 0 [6] E ++ slot l 0 1 1 11 1 0 0 [7] (2 * E) ++ [.pay 3 s0 [] [1003], .mine [8], .idle l]],
      [(2, 4), (4, 2)].flatMap fun (x, y) => (if mode == 0 then [([], [])] else [([], []), ([8], []), ([3], []), ([8], [8]), ([3], [3])]).map fun (d, d') => [.sync x s0 { drop := d }, .sync y s0 { drop := d' }],
      [(2, 4), (4, 2)].flatMap fun (x, y) => [1, 2 * E].map fun d => [.idle d, .sync x s0, .sync y s0]], [c "reads" [.reads] []]⟩,
   ⟨"burn", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 1, .give 0, .pay 0 s0 [(0, 11, 0)] [] 40, .mine [6], .idle l] ++ syncAll],
      (if mode == 0 then [1] else [0, 1]).flatMap fun a => [11, 30].map fun v => [.pay 1 s0 [(a, v, 0)] [1000]]], [c "reads" [.reads] []]⟩,
   ⟨"follow", [[fundL ++ [.issue 2 s0 0, .issue 2 s0 0, .issue 1 s0 2, .pay 0 s0 [(0, 20, 0)] [] 40, .pay 0 s0 [(1, 20, 0)] [] 40, .pay 2 s0 [] [] 22, .mine [6, 7, 8], .idle l,
        .sync 0 s0, .pay 0 s0 [(0, 20, 0)] [] 40, .mine [9], .idle l] ++ syncAll ++ [.pay 2 s0 [(2, 11, 0)] [2006], .mine [10], .idle l] ++ syncAll],
      [2007, 1008, 2009].map fun i => [.pay 2 s0 [(2, 11, 0)] [i], .mine [11]]], [c "payer+prover" [.pool] [.job 10], c "keys: inview+prover" [.pool] [.job 10, .reveal 2 .inview]]⟩,
   ⟨"expired", [[fundL], [2, 4, 5, 8].flatMap fun d => [0, 1].map fun a => [.issue 2 s0 1, .idle (d * E), .issue 4 s0 1, .sync 1 s0, .pay 1 s0 [(a, 11, 0)] [1000], .mine [6]]],
    [c "chain" [] [], c "pool" [.pool] []]⟩,
   ⟨"span", [[two], (if mode == 0 then [true] else [true, false]).flatMap fun re => [1, 2, 4].flatMap fun d => [0, 1].flatMap fun a => [false, true].map fun j =>
      let e := Move.pay 1 s0 [(a, 11, 0)] [1002]
      [if re then e else .pay 3 s0 [] [1003], .idle (d * E), .sync 1 s0, if re then .prove s0 8 else e, .mine [9], if j then .job (if re then 8 else 9) else nop]], [c "prover" [] []]⟩,
   ⟨"wide", [[two], [[0, 0, 0], [0, 0, 1], [0, 1, 1], [1, 1, 1]].map fun x => [.pay 1 s0 (x.zipIdx.map fun (a, j) => (a, 5 + j, 0)) [1002], .mine [8]]], [c "chain" [] [], c "pool" [.pool] []]⟩,
   ⟨"unroot", [[two], [0, 1].map fun a => [.pay 1 s0 [(a, 11, 0)] [1002], .mine [] (if mode == 0 then 0 else l + 1), .idle (l + 1), .sync 1 s0, .prove s0 8, .mine [9]]],
    [c "chain" [] [], c "pool" [.pool] []]⟩,
   ⟨"shallow", [[two ++ [.issue 2 s0 1]], [[2], [0, 0], [0, 1]].flatMap fun x => [0, 1, 2].map fun a =>
      x.map (fun a => Move.pay 1 s0 [(a, 11, 0)] [] 40) ++ [.mine [8, 9], .sync 1 s0, .pay 1 s0 [(a, 11, 0)] [] 40, .mine [8 + x.length]]], [c "chain" [] [], c "pool" [.pool] []]⟩,
   ⟨"cold", [[two ++ [.issue 2 s0 1]], [0, 1, 2].flatMap fun a => [0, 2].flatMap fun b => [(8, 9), (9, 8)].map fun (x, y) =>
      [.pay 1 s0 [(b, 11, 0)] [1002] 0 { cold := true }, .pay 1 s0 [(a, 11, 0)] [1006] 0 { cold := true }, .prove s0 x, .prove s0 y, .mine [10, 11]]], [c "chain" [] [], c "pool" [.pool] []]⟩,
   ⟨"split", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 1] ++ slot l 0 1 0 11 0 0 0 [6] 0 ++ slot l 0 1 1 11 1 0 0 [7] 0],
      [[.pay 1 s0 [(0, 5, 0), (1, 5, 0)] [1002], .mine [8]], [.pay 1 s0 [(0, 5, 0)] [1002, 1006], .mine [8]], [.pay 1 s0 [(1, 5, 0)] [1002, 1006], .mine [8]]]], [c "pool" [.pool] []]⟩,
   ⟨"stagger", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 1]]] ++ List.replicate 4 ([2, 4].flatMap fun x => [1, E].map fun d => [.idle d, .sync x s0]), [c "reads" [.reads] []]⟩,
   ⟨"era", [[fundL], [(0, 1), (1, 0)].map fun (a, b) => [.issue 2 s0 1, .idle (2 * E), .issue 4 s0 1, .pay 1 s0 [(a, 11, 0)] [1000], .pay 1 s0 [(b, 11, 0)] [1001], .mine [6, 7]]],
    [c "pool" [.pool] [], c "svc" [.pool, .svc] [], c "prover" [.pool] [.job 6]]⟩,
   ⟨"offline", [[fundL], [(2, 4), (4, 2)].map fun (x, y) => [.idle 1, .sync x s0, .idle E, .sync y s0],
      [2, 4].flatMap fun x => [2, 4].map fun y => [.issue x s0 0 s0 { failAt := some 0 }, .issue y s0 0 s0 { failAt := some 0 }]], [c "askers+reads" [.reads, .reg] []]⟩,
   ⟨"spoil", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 1, .issue 2 s0 3, .issue 4 s0 3] ++ slot l 0 1 0 11 0 0 0 [6] 0 ++ slot l 0 1 1 11 1 0 0 [7] 1 { spoil := some nil0 }],
      [(1, 0), (1, 1), (3, 2), (3, 3)].map fun (p, a) => [.pay p s0 [(a, 11, 0)] [if p == 1 then 1002 else 1005], .mine [8]]], [c "lying reads" [.reads] []]⟩,
   ⟨"spoil-mined", [[fundL ++ [.issue 2 s0 1, .issue 4 s0 3] ++ slot l 0 1 0 11 0 0 0 [6] 0 ++ slot l 0 3 1 11 0 0 0 [7] 0],
      [[(1, 0, 1001), (3, 1, 1004)], [(3, 1, 1004), (1, 0, 1001)]].flatMap fun x => [11, 30].map fun v => x.map (fun (p, a, i) => Move.pay p s0 [(a, v, 0)] [i]) ++
        [.mine [8, 9], .idle l] ++ [1, 3, 2, 4].map fun p => .sync p s0 { spoil := some nil0 }], [c "lying reads" [.reads] []]⟩]
def diffS (P : Proto T) (E : Nat) (C : List Role) (a b : List Move) : String :=
  let f := fun s => ((runL [(1, World.init P { E })] s).map fun (_, w) => w.pat (.chain :: .adv :: C)).headD nil0
  match ((f a).a.zip (f b).a).find? fun (x, y) => x != y with
  | some (x, y) => s!"{String.ofList ((x.str 6).toList.take 420)}\n        vs {String.ofList ((y.str 6).toList.take 420)}" | none => "lengths or chances differ"
/-- never by name; on calm runs also not the items that link mined transactions or show arrivals to holders -/
def barred (n : String) (mode : Nat) : Bool := n == "idle" || (mode == 0 && ["busy", "blind", "late", "stale", "holder sees reopenings"].contains n)
/-- who may stand after @: chain (everybody), a role of the coalition, what it was given, or its name -/
def tags (c : Coal) : List String := "chain" :: c.name :: c.roles.map (fun | .pool => "pool" | .reads => "reads" | .reg => "reg" | .svc => "svc" | _ => "holder") ++
  (if c.roles.contains .reg || c.name.startsWith "ask" || c.name.startsWith "pay" then ["holder"] else []) ++
  c.fin.map fun | .give _ => "holder" | .job _ => "prover" | .corrupt _ => "host" | _ => "keys"
/-- scripts without submitted terms (template craft pairs those by pattern), key rows, positional names or void moves -/
def plain (P : Proto T) (E : Nat) (s : List Move) : Bool :=
  let ok := fun (k : Adv) (x : Srv) => k.all (fun n => n == 0 || n ≥ 1000) && x.spoil.isNone && x.reg.isNone && !x.regDown && x.only.isNone && !x.unfiled && !x.deep && x.failAt.all (· == 0)
  s.all (fun m => m.fair && match m with
    | .issue _ k _ ka x => ok k x && ok ka {} | .pay _ k to i _ x => ok k x && i.all (· ≥ 1000) && to.all (·.2.1 > 0) | .sync _ k x | .prove k _ _ x => ok k x
    | .mine .. | .onto _ | .fake _ | .idle _ | .give _ | .job _ | .corrupt _ | .ack _ | .wipe | .note _ => true | _ => false) &&
  (List.range s.length).all fun n => (runL [(1, World.init P { E })] (s.take (n + 1))).all fun (_, w) => w.res != some "void move" &&
    w.apprs.all (fun a => a.w == 0 || (a.disp.map (·.2)).sum + 2 < (a.d.eff.ins.map (·.note.v)).sum + a.d.eff.vin) &&      -- no zero notes
    (w.res.isNone || s[n]! matches .sync .. || (s.drop (n + 1)).all fun m => !(m matches .issue .. | .pay .. | .prove .. | .sync ..))      -- no call after a refused one
/-- LEAK, quantified. -/
def Private (P : Proto T) : Prop := ∀ (E : Nat) (c : Coal) (s t : List Move), let C := Role.chain :: .adv :: c.roles
  let L := fun x => ((items (ideal P E (x ++ c.fin)) C).filter fun (n, k, _) => k == 0 || (!barred n (if calm P E s && calm P E t then 0 else 2) &&
    (tags c).any fun x => P.named.contains s!"{n}@{x}")).map (·.2.2.d)
  let V := fun x => views (runL [(1, World.init P { E })] (x ++ c.fin)) C
  P.lag + P.L < E → 2 + P.L ≤ E → plain P E (s ++ c.fin) → plain P E (t ++ c.fin) → L s = L t → tv (V s) (V t) ≤ 1e-9
/-- gives the failing rows and the named items used -/
def reportL (P : Proto T) (mode : Nat) (only : List String := []) : IO (List String × List String) := do
  let mut bad : List String := []; let mut used : List String := []
  let E := max 2 (P.lag + 1) + P.L
  for t in templates P E mode do
    if only.isEmpty || only.contains t.name then
      let rows := enum E t.cs t.st 4 [(1, World.init P { E })] []
      IO.println s!"  [{t.name}] {rows.length} scripts"
      for (c, i) in t.cs.zipIdx do
        let rs := rows.map (·[i]!)
        let wit := fun (S : List Bool) => match gapL rs S with
          | (d, some (x, y)) => s!"adv {d}\n      {traceS (x.script.drop 11).reverse}\n      {traceS (y.script.drop 11).reverse}\n        {diffS P E c.roles x.script y.script}" | _ => ""
        let S0 := names.map (·.2 == 0); let S1 := names.map fun (n, k) => k == 0 || (!barred n mode && (tags c).any fun x => P.named.contains s!"{n}@{x}"); let S2 := names.map fun _ => true
        if c.name == "chain" && rs.any (fun r => ((r.view.map (·.2)).filter (· % 2 == 0)).eraseDups.length > 1) then
          IO.println "    chain: FAIL a small value shows on chain"; bad := s!"leak {mode}: a small value on chain" :: bad
        if (gapL rs S0).1 ≤ 1e-9 then IO.println s!"    {c.name}: PASS {needed rs S0}{nclass rs S0}"
        else if (gapL rs S1).1 ≤ 1e-9 then
          let n := needed rs S1; IO.println s!"    {c.name}: NAMED {n}{nclass rs S1}"
          used := used ++ (n.filter fun x => !names.contains (x, 0)).map fun x => s!"{x}@{c.name}/{mode}"
        else
          if !c.name.startsWith "keys" then bad := s!"leak {mode}: {t.name}, {c.name}" :: bad
          IO.println s!"    {c.name}: FAIL {if (gapL rs S2).1 ≤ 1e-9 then s!"(would pass with {needed rs S2}) {wit S1}" else wit S2}"
        (← IO.getStdout).flush
  pure (bad, used.eraseDups)
/-- All rows, one verdict. -/
def full (P : Proto T) (x : Nat) : IO Unit := do
  let v ← report P true x; let c ← costs P
  let l ← [0, 1, 2].mapM (reportL P ·)
  let v := v ++ (c.map ("cost: " ++ ·) ++ l.flatMap (·.1) ++ (l.flatMap (·.2)).map ("note: named " ++ ·)).map (·, 1, [])
  IO.println s!"== {P.name} full: {outcome v} {v.map fun (s, p, _) => if p < 0.999 then s!"{s} ({p})" else s}"
end Pay
