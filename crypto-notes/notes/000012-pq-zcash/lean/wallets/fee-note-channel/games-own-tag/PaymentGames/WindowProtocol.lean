import PaymentGames.ChannelBox
/-! The fee-note protocol with the own tag, in the format of own-tag/: the tag takes the first eight bytes of an unused slot, which the model shows as a third word of the slot. Dials in mu: lk1 = held notes are asked in files only, lk0 = not asked. Mutants of the tag: tagfree (Check ignores it), tagfix (no nonce), notag (lists are not tried for it), noblank (no filler text), noown (a filler word in place of the tag), nochg (no test of the change), nopairs (pairs of own bundles unread), agecap (own batons are watched to their age limit only). The protocol runs on the recursive design with no virtual action. A window is one block; private tables span an epoch.
    The class is a field of j under a keyed permutation (bytes: I(0, j) mod q, redrawn). -/
namespace Pay
variable {W : Type} [Box W]
open ChannelBox
structure FeeParams where
  q : Nat := 3
  draw : Bool := false       -- the class is uniform (else the first free one)
  life : Nat := 40           -- Λ; 0: always fat
  vmin : Nat := 0            -- not in the protocol; > 0 shows why
  bare : Bool := true
  L : Nat := 0
  A : Nat := 0               -- depth of the anchor
  M : Nat := 2               -- a closed file is read M blocks late
  shuf : Nat := 0
  clear : Bool := true       -- list mode: batons are tried on the list of place 0 (key mode: asked as notes)
  flight : Nat := 2
  named : List String := []
  mu : List String := []
namespace FeeNoteProtocol
variable (p : FeeParams)
def c : Cfg := {}
def has (s : String) : Bool := p.mu.contains s
def ks (k : W) : Keys W := keys (nth k 0) (nth k 1)
def isHost (k : W) : Bool := (lst k).length == 2
def iv (k : W) : Ivk W := if isHost k then (ks k).ivk else ⟨nth k 0, nth k 1, nth k 2⟩
/-! ## objects -/
def cls (ik j : W) : Nat := nat (nth (unprp (wI c ik [num 0]) j) 0) % p.q
def tagKey (ik : W) (n : Nat) : W := wI c ik [num 1, num n]
def addr (i : Ivk W) (j : W) : Full W := ChannelBox.issue c i j (tup [j, tagKey i.ik (cls p i.ik j)])
def nn (A : W) (r : Nat) : W := H "fb.N" [A, num r]
def nu (A : W) (r : Nat) : W := cut 64 (if has p "nu0" then nil0 else nn A r)      -- nu0: all ν collide
def tau (k v : W) : W := cut 64 (H "fb.t" [k, v])
def wd (v x : Nat) : W := tup [fix 7 (num v), fix 3 (num x)]
/-- the note, and ε with tx -/
def mk (K : W) (s : Short W) (pad : W) (v x : Nat) (t : W) : Note W × W :=
  let k := nkey c K pad; let n : Note W := ⟨s.pk, v, pad, rcm c k (fp c s) (wd v x) (fix 32 t)⟩
  (n, mask (eKey c k n.cm "") (tup [wd v x, fix 32 t]))
def rd (k : W) (s : Short W) (e cm pad : W) : Option (Note W × Nat × W) :=
  let y := unmask (eKey c k cm "") e; let w := nth y 0; let n : Note W := ⟨s.pk, nat (nth w 0), pad, rcm c k (fp c s) w (nth y 1)⟩
  if n.cm == cm || has p "nocm" then some (n, nat (nth w 1), unfix (nth y 1)) else none
def lb (k : Keys W) (s : Short W) : W := wO k.ck [num 0, fp c s]
def bw (K cm : W) (x i : Nat) : W := wT c K (num i :: if has p "statnk" && i == 0 then [] else if has p "xfree" then [cm] else [cm, num x])
def held (k : Keys W) (bl nk r psi : W) (v : Nat) : Note W × Owner W := (⟨pkOf k.au bl (H "nk" [nk]), v, psi, r⟩, ⟨k.au, nk, bl, nil0, none⟩)
def bat (k : Keys W) (s : Short W) (cm : W) (x : Nat) := held k (lb k s) (bw p (chanOf c k.ovk s) cm x 0) (bw p (chanOf c k.ovk s) cm x 1)
def own (k : Keys W) (i : Nat) (g : W) := let j := wO k.ck [num i, g]; held k (keyK k.vr 1 j) (keyK k.vr 2 j) (wO k.ck [num (i + 1), g])
def coinR (k : Keys W) (rest : W) (i : Nat) : W := wO k.ck [num 5, rest, num i]
def shortOf (a : W) : Option (Short W) := (((Full.of? a).map (short c)).or (Short.of? a)).filter (size ·.toW == 512)
def last (f : Eff W) : W := ((cells f).getLastD default).2
/-- the notes (payees, change), the fee note and the memo that effects f must have; to = (address, text) -/
def want (k : Keys W) (f : Eff W) (to : List (W × W)) (x : Nat) (thin : Bool) : Option (List (Note W) × Note W × W) := do
  let A := (labels f).getLastD nil0; let g ← f.outs.getLast?
  let pl := fun i => (fix 2 (num (f.ord.idxOf (f.ins.length + i))) : W)
  let ns ← (to.zip f.outs).zipIdx.mapM fun (((a, t), o), i) => do
    let s ← shortOf a; pure (a, s, i, mk (chanOf c k.ovk s) s o.note.psi o.note.v (if i == 0 then x else 0) t)
  let fat ← (ns.drop thin.toNat).zipIdx.mapM fun ((a, s, i, n, e), r) => do
    let a ← Full.of? a; let (m, u, o, y) ← wrap c k.ovk (kap c k.ovk (fp c s)) a n.cm; let N := nn A (r + 1)
    guard (size (nth a.aux 0) == 144)
    pure (tup [tau (nth a.aux 1) (nu p A (r + 1)), mask (H "fb.j" [nth a.aux 1, N]) (nth a.aux 0), mask (H "fb.b" [m, N]) (pl i), mask (H "fb.o" [k.ovk, N]) (pl i),
      e, mask (wT c (chanOf c k.ovk s) [num 3, n.cm]) (handle k.au (lb k s)), u, o, y])
  let bare := fat.isEmpty && !has p "noblank"      -- no long payee: 512 bytes of filler text list the tag
  let fat := fat ++ ((f.ext.toList.filter fun _ => thin).map fun _ => tup [tau k.ck (nu p A (fat.length + 1)), fix 1760 (num 0)])      -- a short payment with id keeps the mark
  let fill := tup [mask (wO k.ck [num 7, A]) (fix 2 (num 0)), mask (wO k.ck [num 8, A]) (tup [wd 0 0, if bare then fix 512 (num 0) else fix 32 (fix 32 (num 0))]),
    if has p "noown" then cut 64 (wO k.ck [num 9, A]) else tau k.ck (if has p "tagfix" then nil0 else nu p A 1)]
  let (fc, th) ← match ns with
    | (_, s, _, n, e) :: _ => some (bat p k s n.cm x nil0 f.fc.v, tup [mask (wT c (chanOf c k.ovk s) [num 2, A]) (pl 0), e, cut 64 (wT c (chanOf c k.ovk s) [num 4, A])])
    | [] => if x == 0 && !thin then some (default, fill) else none
  pure (ns.map (·.2.2.2.1) ++ [(own k 1 g.note.psi g.note.psi g.note.v).1], (if x == 0 then own k 3 g.note.psi nil0 f.fc.v else fc).1,
    tup [fix 2 (num fat.length), if thin then th else fill, mask (wO k.ck [num 6, A]) (tup [fix 7 (num f.fc.v), fix 7 (num g.note.v), pl to.length, last f]), tup fat])
def toOf (ev : W) : List (W × W) := (lst (nth ev 0)).map fun e => (nth e 0, nth e 1)
/-- ev = [payees, x, [] or [cm', x', γ, the ak's, β, rest']] -/
def check (sd : W) (f : Eff W) (ev : W) : Option (List (W × Nat)) := do
  let k := keysOf sd nil0; let to := toOf ev; let x := nat (nth ev 1); let e := nth ev 2; let thin := e != nil0
  let t := fun s (b : Bool) => (guard (b || has p s) : Option Unit)
  let (ns, fc, m) ← want p k f to x thin
  guard (f.ord.length == f.acts && x < 2 ^ 24 && f.outs.length == to.length + 1)      -- fixed widths
  t "C1" (f.outs.dropLast.map (·.note) == ns.dropLast); t "C1c" (f.outs.getLast?.map (·.note) == ns.getLast?)
  guard ((lst f.memo).length == 4); for i in [0, 1, 2, 3] do t s!"C2{i}" (nth f.memo i == nth m i || i == 1 && !thin && has p "tagfree" && (lst (nth f.memo 1)).take 2 == (lst (nth m 1)).take 2)
  t "C3" (f.fc == fc); t "C3w" (x == 0 || f.fc.v == f.cap); t "C3v" (x == 0 || thin || p.vmin ≤ (ns.headD default).v)
  let ss ← to.mapM (shortOf ·.1)
  if thin then
    let s ← ss.head?; let x' := nat (nth e 1); let A := cellA (nth e 2) (lst (nth e 3)) (nth e 5)
    t "C45" ((if has p "C4p" then f.ins else f.ins[f.ord.headD 0]?.toList).any fun i => (has p "C4" || i.note == (bat p k s (nth e 0) x' i.note.psi i.note.v).1) && (has p "C5" || i.note.psi == A))
    t "C5a" ((lst (nth e 3)).contains (handle k.au (nth e 4))); t "C6" (f.win.any (· < x' + (has p "C6e").toNat))
  pure ((ss.zip f.outs).map fun (s, o) => (fp c s, o.note.v))
/-! ## Index. A row is [height, key, head, place or r, entry]; head = [A, n, pair 0, memo bits, fee, change commitment, f, thin slot, record]; cel: [height, key, pair] -/
def clip (n : Nat) (w : W) : W := if size w ≤ n then w else nil0
def head (t : PTx W) : W := tup [t.desc.getLastD nil0, num t.pairs.length, tup (t.words.take 2), num (size t.memo), num t.fee, t.chg,
  clip 16 (nth t.memo 0), clip 4256 (nth t.memo 1), clip 384 (nth t.memo 2)]
def fOf (hd : W) : Nat := let f := nat (nth hd 6); if f ≤ nat (nth hd 1) && f * 12800 ≤ nat (nth hd 3) then f else 0
def wide (hd : W) : Bool := fOf hd == 0 && size (nth hd 7) == 4256      -- no listed entry, 512 bytes of slot text: the list shows the slot's word all the same
def filed (r : W) : Bool := nat (nth r 3) ≤ fOf (nth r 2) || wide (nth r 2) && nth r 3 == num 1 && nth r 4 == nil0
def ents (b : Block W) : List W := b.txs.flatMap fun t => if wide (head t) then [tup [num b.ht, tup [nth (head t) 0, num 1], head t, num 1, nil0]] else ((epochs 1 (min (nat (nth t.memo 0)) (t.pairs.length + 2))).map fun r => tup [num b.ht, tup [nth (head t) 0, num r], head t, num r,
  clip 16000 (nth (nth t.memo 3) (r - 1))]).filter fun r => filed r || has p "loose"
def prt (g : W) : W := cut 64 (if has p "nu0" then nil0 else g)
def lead (r : W) : Bool := nth r 3 == num 0 && 3 ≤ nat (nth (nth r 2) 1)
/-- the list word of a row: (ν, τ), or the print of place 0 -/
def nuOf (r : W) : W := if lead r then prt p (nth r 1) else tup ([nu p (nth (nth r 1) 0) (nat (nth r 3)), clip 64 (nth (nth r 4) 0)] ++ if nth r 3 == num 1 then [clip 64 (nth (nth (nth r 2) 7) 2)] else [])
def nfs (E : Nat) (b : Block W) : List W := b.txs.flatMap fun t => t.pairs.zipIdx.map fun (y, i) => tup [num b.ht, if t.epoch == b.ht / E then y.1 else y.2, head t, num i]
def rows (E : Nat) (b : Block W) : List W := ents p b ++ (nfs E b).filter (p.clear && lead ·)
def list (E : Nat) (b : Block W) : List (W × W) := (rows p E b).map (nuOf p ·, nil0)
def digT (l : List W) : W := H "dig" (l.map fun k => tup [k, nil0])
def index (E : Nat) (d : Db) (bs : List (Block W)) : List (W × W) :=
  let m := d.arg.headD 0; let ep := bs.filter (·.ht / E == m)
  match d.name with
  | "D" => bs.map fun b => (digT ((list p E b).map (·.1)), nil0)
  | "lst" => list p E (bs.getLastD default)
  | "cel" => ep.flatMap fun b => b.txs.flatMap fun t => t.pairs.zipIdx.map fun (y, i) => let g := tup [t.desc.getLastD nil0, num i]; (g, tup [num b.ht, g, y.1, y.2])
  | x => ep.flatMap fun b => (if x == "nf" then nfs E b else ents p b).map (fun r => (nth r 1, r)) ++      -- by key, and by list place
      ((rows p E b).zipIdx.filter (lead ·.1 == (x == "nf"))).map fun (r, i) => (tup [num b.ht, num i], r)
/-! ## Sync: the advice is a set of proved rows; the record is a function of it -/
/-- a link at its baton; j = none: as payer -/
structure Lk (W : Type) where
  s : Short W
  j : Option W
  (K o cm A : W)
  (x h : Nat)
def Lk.key (l : Lk W) : W := H "mk" [bw p l.K l.cm l.x 0, l.o, bw p l.K l.cm l.x 1, l.A]
/-- the payer's last epoch for a baton -/
def Lk.till (E : Nat) (l : Lk W) : Nat := min l.x (l.h / E + 2 + p.life)
abbrev Need (W : Type) := String × Nat × W
structure Rd (W : Type) where
  r : Record W := {}
  lk : List (Lk W) := []
  old : List (Lk W × Nat) := []                -- retired, with the height of the hit
  bats : List (Lk W × Credit W × W) := []      -- own batons whose opening is rebuilt, with the evidence
  paid : List Nat := []
  told : List (W × W) := []
  need : List (Need W) := []
def mkOf (g : Credit W) : W := (g.toIn nil0).mk'
/-- one bundle; hk = [ovk]: the outgoing view -/
def step (hk : W) (E : Nat) (F : List (String × W)) (s : Rd W) (z : Nat × W) : Rd W := Id.run do
  let (h, hd) := z; let m := h / E; let A := nth hd 0; let n := nat (nth hd 1); let i := iv hk; let k := ks hk; let out := (lst hk).length == 1
  let ovk := if out then nth hk 0 else k.ovk
  let get := fun d g => (F.find? fun y => y.1 == d && nth y.2 1 == g && nat (nth y.2 0) == h && (d == "cel" || nth y.2 2 == hd)).map (·.2)
  let es := (F.filter fun y => y.1 == "ent" && nth y.2 2 == hd && nat (nth y.2 0) == h).map fun y => (nat (nth y.2 3), nth y.2 4)
  let at0 := fun mk => (lst (nth hd 2)).contains (nfOf mk m)
  let ins := if isHost hk then s.r.got.filterMap fun g => if at0 (mkOf g) && s.lk.any (·.key p == mkOf g) then some (0, g) else (get "nf" (nfOf (mkOf g) m)).map fun r => (nat (nth r 3), g) else []
  let mine := out || (isHost hk && (!ins.isEmpty || es.any fun (r, e) => nth e 0 == tau k.ck (nu p A r) || r == 1 && nth (nth hd 7) 2 == tau k.ck (if has p "tagfix" then nil0 else nu p A 1)))
  let rc0 := unmask (wO k.ck [num 6, A]) (nth hd 8); let q0 := nat (nth rc0 2)
  let chg := has p "nochg" || (get "cel" (tup [A, num (if q0 < n then q0 else 0)])).any fun y => (own k 1 (nth y 3) (nth y 3) (nat (nth rc0 1))).1.cm == nth y 2
  let all := if mine && !out && chg && !has p "nopairs" then List.range n else []      -- every pair of an own bundle is read and tested
  let ins := (ins ++ all.flatMap fun u => (get "cel" (tup [A, num u])).toList.flatMap fun y => (s.r.got.filter fun g => [nth y 2, nth y 3].contains (nfOf (mkOf g) m)).map (u, ·)).eraseDups
  let hit := s.lk.filter fun l => at0 (l.key p) && 3 ≤ n && l.h < h && (l.j.isNone || m ≤ if has p "capx" then l.till p E else l.x)
  let box := fun (e : W) => (⟨nth e 6, nth e 7, nth e 8⟩ : Rec W)
  let lk := fun s j K (e cm : W) => (⟨s, j, K, unmask (wT c K [num 3, cm]) (nth e 5), cm, A, 0, h⟩ : Lk W)
  -- readings: r, place, ε, the link given cm
  let jobs : List (Nat × W × W × (W → Option (Lk W))) :=
    hit.map (fun l => (0, unmask (wT c l.K [num 2, A]) (nth (nth hd 7) 0), nth (nth hd 7) 1, fun (_ : W) => some l)) ++
    es.flatMap fun (r, e) => let N := nn A r
      (((List.range p.q).filter fun u => !out && tau (tagKey i.ik u) (nu p A r) == nth e 0).map fun u => let j := unmask (H "fb.j" [tagKey i.ik u, N]) (nth e 1); let a := addr p i j
        (r, unmask (H "fb.b" [decap (dk c i j) (nth e 8), N]) (nth e 2), nth e 4, fun (cm : W) => if cls p i.ik j != u && !has p "nocls" then none else some (lk (short c a) (some j) (accKey c i j a (box e) cm) e cm))) ++
      if mine && nth e 0 != nil0 && nth e 0 != tau k.ck (nu p A r) then [(r, unmask (H "fb.o" [ovk, N]) (nth e 3), nth e 4, fun (cm : W) => (unout c ovk (box e) cm).map fun a => lk a none (chanOf c ovk a) e cm)] else []
  let cel := fun (q : W) => (tup [A, num (if nat q < n then nat q else 0)] : W)
  let rc := unmask (wO k.ck [num 6, A]) (nth hd 8); let rest := nth rc 3
  let nd : List (Need W) := ((jobs.map (fun y => ("cel", m, cel y.2.1)) ++ if mine && !out then ("cel", m, cel (nth rc 2)) :: (epochs 1 (fOf hd)).map (fun r => ("ent", m, tup [A, num r])) ++ all.map (fun u => ("cel", m, tup [A, num u])) else []).filter fun y => (get y.1 y.2.2).isNone)
  let mut s := { s with r.spent := s.r.spent ++ ins.map (·.2.note.cm), need := s.need ++ nd, old := hit.map (·, h) ++ s.old, lk := s.lk.filter fun l => !hit.any (·.key p == l.key p) }
  let add := fun (s : Rd W) (g : Credit W) => if s.r.got.any (·.note == g.note) then s else { s with r.got := s.r.got ++ [g] }
  for (r, q, e, f) in jobs do
    let some y := get "cel" (cel q) | continue
    let some l := f (nth y 2) | continue
    let some (nt, x, t) := rd p (nkey c l.K (nth y 3)) l.s e (nth y 2) (nth y 3) | continue
    match l.j with
    | some j => s := { add s ⟨nt, ⟨i.au, if isHost hk then k.nk else nil0, bl c i j, nil0, none⟩, h, some (fp c l.s), t⟩ with paid := cls p i.ik j :: s.paid }
    | none => s := { s with r.sent := s.r.sent ++ [⟨fp c l.s, nt.v, t, h, none⟩], told := (nt.cm, tup [l.s.toW, nkey c l.K nt.psi, num m, cel q, e]) :: s.told }
    let l := { l with cm := nt.cm, x, A, h }
    if x != 0 && (r == 0 || p.vmin ≤ nt.v) && !s.lk.any (fun y => y.key p == l.key p && y.j == l.j) then s := { s with lk := s.lk ++ [l] }
  let some y := if mine && !out then get "cel" (cel (nth rc 2)) else none | return s
  let g := nth y 3; let w := nat (nth rc 0) - nat (nth hd 4); let cr := fun (a : Note W × Owner W) => (⟨a.1, a.2, h, none, nil0⟩ : Credit W)
  for a in [own k 1 g g (nat (nth rc 1)), own k 3 g A w] do
    if a.1.cm == nth y 2 || a.1.cm == nth hd 5 then s := add s (cr a)
  let bs := (epochs ((n - 1) / 4 * 4) (n - 1)).map fun u => ((ins.lookup u).map (·.own.bl)).getD (coinR k rest 1); let os := bs.map (handle k.au)
  for l in s.lk do
    let a := bat p k l.s l.cm l.x A w
    if l.j.isNone && a.1.cm == nth hd 5 then
      s := add s (cr a)
      if cellA (coinR k rest 0) os rest == A then s := { s with bats := (l, cr a, tup [l.cm, num l.x, coinR k rest 0, tup os, bs.headD nil0, rest]) :: s.bats }
  return s
def derive (hk : W) (E : Nat) (F : List (String × W)) : Rd W :=
  ((((F.filter (·.1 != "cel")).map fun y => (nat (nth y.2 0), nth y.2 2)).eraseDups).mergeSort (·.1 ≤ ·.1)).foldl (step p hk E F) {}
/-- what the user is shown: batons are known notes (the games owe them, close spends them) but no balance -/
def balance (d : Rd W) : Nat := ((d.r.got.filter fun g => !d.r.spent.contains g.note.cm && d.lk.all (·.key p != mkOf g)).map (·.note.v)).sum
structure St (W : Type) [Box W] where
  who : W := tup []
  hdr : Array W := #[]
  digs : List W := []                 -- of each window as read
  F : List (String × W) := []
  aud : Nat := 0                      -- the files below it are read for the keys in marked
  marked : List W := []
  (used paid : List Nat := [])        -- classes
  locks : List (W × W × Nat) := []    -- the recursive design's locks: input, plan, the largest allowed e
def ix (v : View W) (h : Nat) : Nat := (h - p.L) / v.E
def shut (v : View W) : Nat := if p.bare && !has p "openonly" then ix p v (v.tip - p.A - p.M) else v.epoch
/-- what of the advice stands -/
def stand (hk : W) (v : View W) (s : St W) : St W :=
  let who := tup [hk, num v.birth]; let f := if s.who != who then 0 else if has p "nohash" then s.hdr.size else common s.hdr v.hdr
  { s with who, hdr := v.hdr.extract 0 f, digs := s.digs.take f, F := s.F.filter (fun y => nat (nth y.2 0) < f), aud := max (v.birth / v.E) (min s.aud (ix p v (f - 1))) }
/-- held and watched notes: mk, height, first epoch not asked -/
def notes (hk : W) (v : View W) (d : Rd W) : List (W × Nat × Nat) :=
  ((d.r.got.filter fun g => isHost hk && !d.r.spent.contains g.note.cm && !has p "lk0").map fun g => (mkOf g, g.ht,      -- own batons: closed files only
    ((d.lk.find? fun l => p.clear && !has p "eager" && l.key p == mkOf g).map fun l => min (l.till p v.E + 1) (shut p v)).getD (if has p "lk1" then shut p v else v.epoch + 1))) ++ (d.lk.filter (·.j.isSome && !p.clear)).map fun l => (l.key p, l.h, min l.x v.epoch + 1)
/-- a row, absence (some none), or owed (none) -/
def box (v : View W) (qs : List (Need W)) : Host W (List (Option (Option W))) := do
  let ask := fun ((d, m, g) : Need W) => Query.get (edb d v m) (if (lst g).length == 3 then tup [nth g 0, nth g 2] else g)      -- a list place; (ν, τ) is local
  if !p.bare then return (← round! (qs.map ask)).map (some ·.rows.head?)
  let cl := qs.filter fun (d, m, g) => d == "nf" && (lst g).isEmpty && m < shut p v && !has p "openonly"
  let hs := cl.zip (← round (cl.map fun (_, m, g) => .get { name := "#hist", arg := [m], top := (m + 1) * v.E + p.L } g))
  let go := qs.filter fun y => (hs.lookup y).all (!·.rows.isEmpty)
  let as := go.zip (← round (go.map ask))
  pure (qs.map fun y => match as.lookup y with
    | none => if (hs.lookup y).all (·.ok) then some none else none
    | some a => match a.rows.head? with
      | none => if a.ok && (lst y.2.2).isEmpty && !cl.contains y then some none else none
      | some r => if (a.cert.isSome || has p "nopath") && (nth r 1 == y.2.2 || tup [nth r 0, nuOf p r, nth y.2.2 2] == y.2.2 || has p "nokey") && (y.1 != "ent" || filed r || has p "nofiled") then some (some r) else none)
def walk (hk : W) (v : View W) (s : St W) (l : Rd W → List (Need W)) : Nat → List (Need W) → Bool → List (String × W) → Host W (List (String × W) × Bool × Rd W)
  | 0, _, _, _ => stop "fuel"
  | n + 1, seen, owed, F => do
    let d := derive p hk v.E F
    let qs := (l d ++ d.need ++ (notes p hk v d).flatMap fun (k, h, x) => ((List.range x).drop (max (if s.marked.contains (tup [k, num h]) then s.aud else 0) (h / v.E))).map
      fun m => ("nf", m, nfOf k m)).eraseDups.filter (!seen.contains ·)
    if qs.isEmpty then return (F, owed, d)
    let as ← box p v qs
    walk hk v s l n (seen ++ qs) (owed || as.any (·.isNone)) (F ++ (qs.zip as).filterMap fun (y, a) => a.join.map (y.1, ·)).eraseDups
def sync (hk : W) (v : View W) (s : St W) : Host W (Record W × St W) := do
  let s := stand p hk v s; let n := max s.digs.length v.birth; let db : Db := { name := "D", top := n - 1 }
  let ds ← if !p.bare || n == 0 || v.tip < n - 1 || has p "nodig" then pure s.digs else do
    if (← round! [.dig db]).flatMap (·.rows) == [digT s.digs] then pure s.digs else pure (((← round! [.all db]).flatMap (·.rows)).map (nth · 0))
  let hs := (epochs v.birth v.tip).filter fun h => n ≤ h || if p.clear && !has p "norewind" then (s.digs.take (h + 1)).drop v.birth != (ds.take (h + 1)).drop v.birth else s.digs[h]? != ds[h]?
  let ls := hs.zip ((← round! (hs.map fun h => .all { name := "lst", top := h })).map (·.rows.map (nth · 0)))
  let keys := (List.range p.q).map (tagKey (iv hk).ik)
  let l := ls.flatMap fun (h, rs) => (rs.zipIdx.filter fun (r, _) => keys.any (tau · (nth r 0) == nth r 1) || isHost hk && (tau (ks hk).ck (nth r 0) == nth r 1 || !has p "notag" && tau (ks hk).ck (if has p "tagfix" then nil0 else nth r 0) == nth r 2)).map fun (r, i) => ("ent", h / v.E, tup [num h, r, num i])
  let w := fun (d : Rd W) => (d.lk.map (·, v.tip) ++ if has p "live" then [] else d.old).flatMap fun (y, t) => ls.flatMap fun (h, rs) => (rs.zipIdx.filter fun (r, _) => (if y.j.isSome then h / v.E ≤ y.x else !has p "agecap" || h / v.E ≤ y.till p v.E) && y.h < h && h ≤ t && r == prt p (nfOf (y.key p) (h / v.E))).map
    fun (r, i) => ("nf", h / v.E, tup [num h, r, num i])
  let (F, owed, d) ← walk p hk v s (l ++ w ·) (3 * v.tip + 6) [] false s.F
  let s := { s with F, hdr := v.hdr, paid := d.paid }
  let two := fun (y : W) => (lst y).take 2; let fs := (F.filter (·.1 != "cel")).map fun y => [nth y.2 0, nuOf p y.2]      -- equal list rows need distinct rows
  if (owed || !(d.need.isEmpty || has p "anyht") || (l ++ w d).eraseDups.any fun y => !has p "nokey" && fs.count (two y.2.2) < ((l ++ w d).eraseDups.map (two ·.2.2)).count (two y.2.2)) && !has p "noowe" then return (d.r, s)
  pure (d.r, { s with digs := (List.range v.hdr.size).map fun h => ((ls.lookup h).map digT).getD (ds.getD h nil0), aud := shut p v
                      marked := (notes p hk v d).map fun (k, h, _) => tup [k, num h], locks := s.locks.filter (shut p v ≤ ·.2.2 + 1) })
def scan (ovk : W) (v : View W) : Host W (Rd W) := do
  let qs := ["ent", "nf", "cel"].flatMap fun d => (epochs 0 v.epoch).map (d, ·)
  pure (derive p (tup [ovk]) v.E ((qs.zip (← round! (qs.map fun (d, m) => .all (edb d v m)))).flatMap fun (y, a) => a.rows.map (y.1, nth · 1)).eraseDups)
def shuffle (n : Nat) (l : List α) : Host W (List α) := if p.shuf < n then pure l else
  (·.1) <$> l.foldlM (fun (a, b) _ => do let i ← (if b.length < 2 then pure 0 else pick b.length); pure (a ++ b[i]?.toList, b.eraseIdx i)) ([], l)
/-- notes, coins of the last cell and memo; g: a hostile change (traces only) -/
def seal' (k : Keys W) (f : Eff W) (to : List (W × W)) (x : Nat) (thin : Bool) (g : Eff W → Eff W := id) : Option (Eff W) := do
  let (ns, fc, _) ← want p k f to x thin
  let f := g { f with outs := (f.outs.zip ns).map (fun ((o, a) : Out W × Note W) => { o with note := a }), fc }
  let f := { f with al := coinR k (last f) 0, au.bl := coinR k (last f) 1 }
  pure { f with memo := (← want p k f to x thin).2.2 }
def send (hk : W) (v : View W) (r : Req W) (s : St W) : Host W (Draft W × St W) := do
  let k := ks hk; let d := derive p hk v.E (stand p hk v s).F; let em := v.epoch + 2
  let (pl, bs) := r.ins.partition fun g => has p "sweep" || d.lk.all (·.key p != mkOf g); let ok := fun (g : Credit W) => has p "nolock" || !s.locks.any (·.1 == g.note.cm)
  let fr := d.bats.filter fun (l, g, _) => bs.all (· == g) && l.h + p.A ≤ v.tip && !d.r.spent.contains g.note.cm && em < l.till p v.E && ok g
  let to ← shuffle p r.to.length r.to
  let b := to.findSome? fun t => (fr.find? (some ·.1.s == shortOf t.1)).map (t, ·)
  let to := match b with | some (t, l, _) => (l.s.toW, t.2) :: to.erase t | none => to
  let x := if p.life == 0 then 0 else if b.isSome || to.head?.any (p.vmin ≤ ·.2.1) then (if p.clear then 2 ^ 24 - 1 else em + p.life) else 0
  let bs := (b.toList.map (·.2.2.1) ++ bs).eraseDups      -- one baton a bundle, unlocked, at place 0, beside a note or id
  need ((bs.length ≤ 1 || has p "many") && (bs.all ok || has p "locked") && (!pl.isEmpty || r.ext.isSome || has p "alone")) "baton"
  let ins := (bs ++ pl).eraseDups; let tw := to.map fun t => (t.1, t.2.2)
  let ev : W := tup [tup (tw.map fun t => tup [t.1, t.2]), num x, (b.map (·.2.2.2)).getD nil0]
  let y := H "fb.y" [k.ck, ← coin, ev, tup (to.map (num ·.2.1)), tup (ins.map (·.note.cm)), opt r.ext, num r.vin, num r.cap]; let co := fun i j => H "fb.c" [y, num i, num j]
  let is := ins.zipIdx.map fun (g, i) => g.toIn (co 0 i)
  let rho := match r.ext, is with | some o, _ => rhoIn (co 1 0) (rhoExt o) | _, g :: _ => rhoIn g.th g.note.cm | _, _ => nil0
  let outs : List (Out W) := (to.map (·.2.1) ++ [Req.change { r with ins }]).zipIdx.map fun (u, i) => ⟨⟨nil0, u, padK rho (co 2 i), nil0⟩, rho, co 2 i⟩
  let n := is.length + outs.length
  let f : Eff W := { ins := is, au := ⟨k.au, nil0, nil0, nil0, none⟩, ext := r.ext, vin := r.vin, outs, fc := ⟨nil0, r.cap, nil0, nil0⟩, cap := r.cap, theta := co 1 0, al := nil0
                     memo := nil0, win := some em, ord := List.range bs.length ++ (← shuffle p (if to.isEmpty then 99 else n) ((List.range n).drop bs.length)) }
  pure (⟨← some! (seal' p k f tw x b.isSome) "address", ev, opt (bs.head?.map (·.note.cm))⟩, { s with locks := ins.map (·.note.cm, f.theta, em) ++ s.locks })
end FeeNoteProtocol
open FeeNoteProtocol in
def fb (p : FeeParams := {}) : Design := fun W _ => {
  name := "fb", L := p.L, tv := !p.bare
  St := St W, nil := {}
  key := fun l s => let k := keysOf s nil0
    match l with | .host => tup [k.au, vrOf s nil0] | .outview => k.ovk | _ => tup [k.au, k.ivk.nh, k.ik]
  ask := askOf
  issue := fun hk _ _ s => do
    let fr := (([s.used ++ s.paid, s.paid, []].map fun l => (List.range p.q).filter (!l.contains ·)).find? (!·.isEmpty)).getD []
    let u := fr.getD (← if p.draw && fr.length > 1 then pick fr.length else pure 0) 0; let ik := (iv hk).ik
    let j := prp (wI c ik [num 0]) (tup [fix 2 (num u), cut 128 (wI c ik [num 2, ← coin])]); let a := addr p (iv hk) j
    pure (⟨a.toW, fp c (short c a), j⟩, { s with used := u :: s.used })
  shown := fun sd j => do need (size j == 144) "index"; pure (fp c (short c (addr p (keysOf sd nil0).ivk j)))
  send := send p
  prove := fun _ v d fee s => do
    need (has p "noprove" || s.locks.all fun l => tup [l.1] != d.aux || l.2.1 == d.eff.theta) "baton locked"
    pure (⟨v.tip - p.A, fee⟩, { s with locks := d.eff.ins.map (·.note.cm, d.eff.theta, d.eff.win.getD 0) ++ s.locks })
  sync := fun l hk v s => if l == .outview then do pure ((← scan p hk v).r, s) else FeeNoteProtocol.sync p hk v s
  tell := fun ovk v e _ => do let d ← scan p ovk v; some! (e.cm.bind (d.told.lookup ·)) "none"
  verify := fun v d => do
    let a ← some! (Short.of? (nth d 0)) "form"
    let [y] := (← round! [.clr (edb "cel" v (nat (nth d 2))) (nth d 3)]).flatMap (·.rows) | stop "row"
    pure (fp c a, (← some! (rd p (nth d 1) a (nth d 4) (nth y 2) (nth y 3)) "differs").1.v)
  check := fun sd f ev => do pure ⟨← some! (check p sd f ev) "differs", none⟩
  loc := (["ent", "nf", "cel"].contains ·.name)
  loose := some (index { p with mu := "loose" :: p.mu })
  width := fun d => if d.name == "ent" then 2500 else 400
  flight := p.flight, lag := p.A, named := p.named
  index := index p }
end Pay
