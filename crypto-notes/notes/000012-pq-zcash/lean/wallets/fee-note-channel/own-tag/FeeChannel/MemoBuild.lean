import FeeChannel.FeeNoteChannel
/-! The fee-note protocol: the memo's bytes, Check (no parser), Build, evidence, Send. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
namespace PS
variable (Y : PS W)
/-- little-endian words before r; k words of a number -/
def wN (l : List W) (r : Nat) : Nat := l.foldr (fun x n => Y.un x + 2 ^ 256 * n) r
def nW : Nat → Nat → List W | 0, _ => [] | k + 1, n => o.num (n % 2 ^ 256 : Nat) :: nW k (n / 2 ^ 256)
/-- tau 8, j 16, p 2, p' 2, e 10, then words -/
def eN (e : Fat W) (r : Nat) : Nat := e.tau + 2 ^ 64 * e.j + 2 ^ 192 * e.p + 2 ^ 208 * e.p' + 2 ^ 224 * e.bx.1 + 2 ^ 304 * Y.wN (e.om :: e.u :: (e.ov ++ (e.bx.2 ++ e.y))) r
def nE (t : Nat) : Nat → Nat → List (Fat W)
  | 0, _ => []
  | f + 1, n => let l := nW o (4 + t + Y.len) (n / 2 ^ 304)
    ⟨n % 2 ^ 64, n / 2 ^ 64 % 2 ^ 128, n / 2 ^ 192 % 2 ^ 16, n / 2 ^ 208 % 2 ^ 16, l.getD 0 (zero o), l.getD 1 (zero o), (l.drop 2).take 2,
      (n / 2 ^ 224 % 2 ^ 80, (l.drop 4).take t), (l.drop 4).drop t⟩ :: nE t f (n / 2 ^ 304 / 2 ^ (256 * (4 + t + Y.len)))
/-- words of text by class -/
def tw (c : Nat) : Nat := [0, 1, 4, 16].getD c 0
def tc (t : Nat) : Nat := [0, 1, 4, 16].idxOf t
def tail (t f : Nat) : Nat := (f * (166 + 32 * (t + Y.len)) + 31) / 32
def fw (m : Memo W) : Nat := (m.fat.head?.map (·.bx.2.length)).getD 0
/-- ver 1, classes 1, f 2, p 2, e 10, record 16; rest; thin text; entries; zeros -/
def putF (m : Memo W) : List W :=
  o.num (Y.ver + 2 ^ 8 * (tc m.bx.2.length + 4 * tc (fw m)) + 2 ^ 16 * m.fat.length + 2 ^ 32 * m.p + 2 ^ 48 * m.bx.1 + 2 ^ 128 * m.rc : Nat) :: m.rest ::
    (m.bx.2 ++ nW o (Y.tail (fw m) m.fat.length) (m.fat.foldr Y.eN 0))
def parseF (h : Hd W) : Option (Memo W) := match h.memo with
  | a :: rest :: l => let n := Y.un a; let t := tw (n / 2 ^ 8 % 4); let u := tw (n / 2 ^ 10 % 4); let f := n / 2 ^ 16 % 2 ^ 16
    if n % 2 ^ 8 = Y.ver then some ⟨n / 2 ^ 32 % 2 ^ 16, (n / 2 ^ 48 % 2 ^ 80, l.take t), n / 2 ^ 128, rest,
      if f ≤ h.n.toNat ∧ l.length = t + Y.tail u f then Y.nE o u f (Y.wN (l.drop t) 0) else []⟩ else none
  | _ => none
/-- fixed widths, and filed -/
def fitsF (n : Nat) (m : Memo W) : Bool := m.p < 2 ^ 16 && m.bx.1 < 2 ^ 80 && m.rc < 2 ^ 128 && tc m.bx.2.length < 4 && tc (fw m) < 4 &&
  m.fat.length ≤ n && m.fat.length < 2 ^ 16 && m.fat.all fun e => e.tau < 2 ^ 64 && e.j < 2 ^ 128 && e.p < 2 ^ 16 && e.p' < 2 ^ 16 && e.bx.1 < 2 ^ 80 &&
    e.ov.length == 2 && e.bx.2.length == fw m && e.y.length == Y.len
def pf (q : W → Nat) (mv : PS W := Y) : FeePay W := { Y with q, mv, prs := Y.parseF o, prf := fun k n => Y.un (FeePay.F o k 0 [o.num n]) }
end PS
/-- the byte format, around any KEM code; ver only tells this memo form from the other forms -/
def pfB (o : Ops W4) (K : PS W4) (q : W4 → Nat) : FeePay W4 := PS.pf o { psB 1 0 K with ver := 7 } q (ps1 K)
namespace FeePay
open PS (pad)
variable (X : FeePay W)
def rest (au : W) (q : SReq W) : W := (q.cells.getLast?.map fun c => (c.link o P au 0 0).rest (val o) P).getD (zero o)
def isChg (au vr : W) (n : Note W) : Bool := n == X.innN o P au vr n.psi 8 n.psi n.v
abbrev Ln (W : Type) := (Note W × Nat) × Option (PyF W)
/-- the output at c's place is the change, each other a payee's note -/
def lines (ys : List (PyF W)) (au vr : W) (q : SReq W) (c : Note W × Nat) : Option (List (Ln W)) := (q.outsAt P).mapM fun x =>
  if x.2 == c.2 && x.1 == X.innN o P au vr x.1.psi 8 x.1.psi c.1.v then some (x, none) else (ys.find? fun y => x.1 == X.note o (X.go o au vr y x.1.psi)).map fun y => (x, some y)
def gs (au vr : W) (ls : List (Ln W)) : List (GoF W × Nat × (AdF W ⊕ Ev W)) := ls.filterMap fun l => l.2.map fun y => (X.go o au vr y l.1.1.psi, l.1.2, y.how)
/-- fat entries: the lead, then an order drawn under ck -/
def order (k : W) (l : List (GoF W × Nat × (AdF W ⊕ Ev W))) := let s := (l.filterMap fun y => y.2.2.getLeft?.map (y, ·)).foldr (insBy o fun y => F o k 13 [X.cm o y.1.1]) []
  s.filter (·.1.1.x != 0) ++ s.filter (!·.1.1.x != 0)
/-- the memo, recomputed -/
def want (au vr : W) (q : SReq W) (w : U) (c : Note W × Nat) (l : List (GoF W × Nat × (AdF W ⊕ Ev W))) : Memo W :=
  let k := X.ck o vr; let A := q.hd.A o; let z := zero o
  let es := ((X.order o k l).zipIdx 1).map fun y => X.fatE o (X.ovk o vr) (N o q.hd y.2) y.1.2 y.1.1.1 y.1.1.2.1
  let th := ((l.find? (·.2.2.isRight)).map fun y => (X.hide o 2 7 y.1.l.K A y.2.1, X.box o y.1)).getD (X.cut 2 (pad o 7 2 [k, A]), X.cut 10 (pad o 7 3 [k, A]), [])
  ⟨th.1, th.2, X.hide o 16 7 k A (w.toNat + 2 ^ 56 * c.1.v.toNat + 2 ^ 112 * c.2), X.xor (rest o P au q) (pad o 7 1 [k, A]), es ++ if q.hd.coin = 0 then [] else
    [⟨X.tag o k (X.cut 8 (N o q.hd (es.length + 1))), 0, 0, 0, z, z, [z, z], (0, .replicate ((es.head?.map (·.bx.2.length)).getD 0) z), .replicate X.len z⟩]⟩
/-- address tests of the memo check, and the remaining clauses of Check -/
def how (au : W) (q : SReq W) (g : GoF W) : AdF W ⊕ Ev W → Bool
  | .inl a => a.pk == g.l.pk && dg o a == g.l.dg && (a.j < 2 ^ 128 && X.ok a.ek)
  | .inr e => e.x < 2 ^ 24 && q.cells.any (·.x1.toNat < endE e.x) && e.os.contains (owOf (val o) au e.bl) && 3 ≤ q.hd.n &&
      q.first.toList.any fun n => n == bat o g.l e.cm e.x n.psi n.v && n.psi == cellOf (val o) (rkOf (val o) P e.al e.os) e.rest
/-- CHECK. The lead is the one line that is thin or has x != 0. -/
def chkS (ys : List (PyF W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let n ← q.chg o P; let c ← (q.outsAt P).find? (X.isChg o P au vr ·.1); let ls ← X.lines o P ys au vr q c
  let l := X.gs o au vr ls; let m := X.want o P au vr q n.v c l
  guard (q.plain && (n.v.toNat < 2 ^ 56 && c.1.v.toNat < 2 ^ 56) && X.fitsF q.hd.n.toNat m && q.hd.memo == X.putF o m && l.all (fun y => X.how o P au q y.1 y.2.2) &&
    (l.filter fun y => y.2.2.isRight || y.1.x != 0).length ≤ 1 &&
    (l.find? (·.1.x != 0)).elim (n == X.innN o P au vr c.1.psi 10 (q.hd.A o) n.v) fun y =>
      n == bat o y.1.l (X.cm o y.1) y.1.x (q.hd.A o) n.v && n.v.toNat == (q.display o P).cap)
  pure (ls.map (fun l => X.face o (l.2.map (X.go o au vr · l.1.1.psi))) ++
    [⟨zero o, zero o, false, ls.any fun l => l.2.isNone && n == X.innN o P au vr l.1.1.psi 10 (q.hd.A o) n.v⟩])
structure Ask (W : Type) where
  ins : List (PK W × Note W)
  to : List (PyF W)
  pub : Int
  (cap chg : U)
  ext : Ext
  (lane z : W)
def Ask.ks (au vr : W) (r : Ask W) (i : Nat) : PK W := (r.ins[i]?.map (·.1)).getD (pakV o au vr 0)
def coin (vr rest : W) (i : Nat) : W := F o (X.ck o vr) 12 [rest, o.num i]
/-- notes from the pads, then the fee note -/
def fill (au vr : W) (r : Ask W) (d : Draft W) : Draft W :=
  let k := r.ins.length; let psi (i : Nat) := ((d.outs[i]?).map (·.psi)).getD au
  let f := ((r.to.zipIdx 1).find? fun y => (X.go o au vr y.1 au).x != 0).elim (X.innN o P au vr (psi 0) 10 au 0) fun y =>
    let g := X.go o au vr y.1 (psi y.2); bat o g.l (X.cm o g) g.x au 0
  { d with chg := f.pk, rc := some f.rcm, acts := d.acts.mapIdx fun i => Option.map fun a =>
      let n := if i = k then X.innN o P au vr a.1.nt.psi 8 a.1.nt.psi r.chg else (r.to[i - k - 1]?).elim a.1.nt fun y => X.note o (X.go o au vr y a.1.nt.psi)
      if a.1.sp then a else ({ a.1 with nt.pk := n.pk, nt.rcm := n.rcm }, a.2) }
/-- cell words anew -/
def relink (p : Plan W) : Plan W := let lks := p.q.cells.map (·.link o P p.au 0 (.ofNat p.q.cells.length))
  { p with q.hd.As := lks.map (·.cell (val o) P), prev := lks.getLast?.getD p.prev }
/-- coins of the last cell from rest; own: under au -/
def recoin (au vr : W) (own : Bool) (p : Plan W) : Plan W := let s := rest o P au p.q
  relink o P { p with au := if own then au else p.au, q.tau := if own then none else p.q.tau, q.cells := p.q.cells.mapIdx fun j c =>
    if j + 1 < p.q.cells.length then c else { c with z := X.coin o vr s 0, blinds := c.blinds.mapIdx fun i b => if c.acts[i]?.any (·.sp) then b else X.coin o vr s (i + 1) } }
def memo (au vr : W) (ys : List (PyF W)) (p : Plan W) : Option (Plan W) := do
  let n ← p.q.chg o P; let c ← (p.q.outsAt P).find? (X.isChg o P au vr ·.1)
  pure (p.withMemo (X.putF o (X.want o P au vr p.q n.v c (X.gs o au vr (← X.lines o P ys au vr p.q c)))))
/-- if thin, input 0 (the baton) takes place 0 -/
def Ask.at0 (vr : W) (r : Ask W) : Bool := r.to.any (·.how.isRight) || r.ins.head?.any (·.1.hk == ChainCircuits.key o vr 3 1)      -- thin, or a close
def front (b : Bool) (l : List Nat) : List Nat := if b && l.contains 0 then 0 :: l.erase 0 else l
def req (au : W) (r : Ask W) : Req (Note W) W := ⟨r.ins.zipIdx.map fun y => ((0, y.2), y.1.2), (zero o, r.chg.toNat, zero o) :: r.to.map fun y =>
  (X.fp o y.pk y.dg, y.bx.1 % 2 ^ 56, o.H DomainTagNumber.stx (o.num y.how.isLeft.toNat :: o.num y.bx.1 :: y.bx.2)), r.pub, r.cap.toNat, au, [X.par o], r.ext⟩
/-- the wallet's draft (coins bound to the ask) and its close; ed: the identity, or a hostile host's edit -/
def plan (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) (ed : Draft W → Draft W := id) : Option (Plan W) := do
  let ks (a : Acct) := r.ks o au vr a.2; let q := X.req o au r
  let w := wired q (front (r.at0 o vr) ((← draft o P live ks x q r.z [] none r.lane).shuffle o))
  let p ← (ed (X.fill o P au vr r (← draft o P live ks x w.1 r.z [] none r.lane))).close o P Au low w.2
  pure (X.recoin o P au vr (r.to.any fun y => (X.go o au vr y au).x != 0) (p.shut o))
def build (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W) :=
  ((X.plan o P Au low live au vr x r).bind (X.memo o P au vr r.to)).filter fun p => (X.chkS o P r.to au vr p.q).isSome
/-- the opening of b's last word, from keys, b and the notes found -/
def evid (au vr : W) (held : List (PK W × Note W)) (b : Body W) (g : GoF W) : Option (Ev W) := do
  let s := (X.mine o vr b.toHd (← X.prs b.toHd)).2.2.2; let c := b.As.length
  let blinds := (List.range P.C).map fun i => ((b.pairs[(c - 1) * P.C + i]?.bind fun u =>
    held.find? fun y => u.1 == Hs.Nf (val o) (y.1.mkk o P y.2) b.x).map (·.1.bl)).getD (X.coin o vr s (i + 1))
  let e : Ev W := ⟨X.cm o g, g.x, alOf o P (X.coin o vr s 0) 0 (.ofNat c), blinds.headD au, blinds.map (owOf (val o) au), s⟩
  guard (b.A o == cellOf (val o) (rkOf (val o) P e.al e.os) e.rest); pure e
/-- Send: the newest free baton of a (ok: under the anchor, young, unspent, unlocked) is input 0, else fat; x1 is the largest allowed e -/
def lead (au vr : W) (bs : List (Nat × Body W)) (ms : List (Nat × Nat × W × U)) (ok : PK W × Note W → Bool) (x1 : Nat) (a : AdF W) (bx : Box W) :
    PyF W × List (PK W × Note W) := let held := X.found o P Hs au vr bs ms
  ((X.walk o P Hs (X.outgoing o P (X.ovk o vr)) bs).reverse.findSome? fun y => do
    let n ← held.find? fun n => x1 < endE y.2.x && n.2 == bat o (X.lnk o au vr a.pk (dg o a)) (X.cm o y.2) y.2.x (y.1.2.A o) n.2.v && ok n
    pure (⟨a.pk, dg o a, bx, .inr (← X.evid o P Hs au vr held y.1.2 y.2)⟩, [n])).getD (⟨a.pk, dg o a, bx, .inl a⟩, [])
end FeePay
end LedgerRules.ChainCircuits
