import Acceptance.Payment
import Acceptance.WalletRows.Fill
/-! The statement of the payment, as a tree of calls; the wallet's witness; the tests of net and numbers. -/
namespace ByteValidator
def goQ (a n : Nat) : Nat → Nat → Nat → Nat → Str → Str → Str → List Pt → Q (Str × List Pt)
  | 0, _, f, r, c, p, _, o => let q := gpt a (f + 2) r 0 c p; .ask q none fun y => .done ((y 0).1.take n, q :: o)
  | k + 1, i, f, r, c, p, d, o => let q := gpt a f r i c p; .ask q none fun y => goQ a n k (i + 1) 0 0 ((y 0).1.take 40) (d.take 80) (d.drop 80) (q :: o)
def digQ (a : Nat) (ro d : Str) (n : Nat := 32) : Q (Str × List Pt) := let k := (d.length - 1) / 80; let r := d.length - 80 * k; goQ a n k 0 1 r ro (d.take r) (d.drop r) []
def zcQ (r pl : Nat) (d : Str) : Q Str := (digQ 2 (rZ.getD r []) (le 8 pl ++ d) 40).bind (.done ·.1)
def zidQ (l : Nat) (lw fw : Str) : Q Str := (zcQ 3 (min l (2 ^ 25)) (lw ++ fw)).bind (.done <| ·.take 32)
def foldQ {α β : Type} (f : β → α → Q β) : List α → β → Q β
  | [], b => .done b
  | a :: l, b => (f b a).bind (foldQ f l)
def FS.addQ (F : FS) (r fw : Str) (N : Nat) : Q FS := ((digQ 1 rRec r).bind fun y => (digQ 1 rNr (le 4 F.recs.length ++ F.nr.1 ++ y.1)).bind fun u =>
  .done (u.1, u.2 ++ y.2 ++ F.nr.2)).bind (.done ⟨F.recs ++ [r], ·, fw, N⟩)
/-- For at most two names. -/
def FS.closeQ (F : FS) (f : Nat) (k : List Nat) : Q FS := (zcQ 1 f (F.fw ++ le 8 k.length)).bind fun w =>
  (if k = [] then .done w else zcQ 2 (f * 2 ^ 32) (w ++ k.flatMap (le 32))).bind (F.addQ (record f k) · k.length)
instance : Inhabited FS := ⟨⟨[], ([], []), [], 0⟩⟩
def pushQ (a : Array FS) (f : FS → Q FS) : Q (Array FS) := (f a.back!).bind (.done <| a.push ·)
/-- What a block adds, and the words of its header. -/
structure Nx where
  r : List Str × Str × Str
  fs : Array FS
  F : FS
  zd : Str
def LS.born (c : Cfg) (s : LS) (ms : List Mint) (fs : List Form) : List Str := ((s.ms ++ ms).filter (·.t + c.delay = s.len)).map (·.cm c) ++ fs.flatMap (·.cms)
def LS.next (c : Cfg) (s : LS) (ms : List Mint) (fs : List Form) (nm : Std.HashSet (Nat × Option Str)) (x : Nx) (p : Purse) : LS :=
  ⟨s.len + 1, (s.ms ++ ms).filter (s.len + 1 ≤ ·.t + c.delay), prune c (s.len + 1) nm, if (s.len + 1) % c.E = 0 then [] else fs.flatMap (·.filed c) :: s.cur,
    x.r.1, x.r.2 :: s.anc.take (c.life - 1), x.fs, p⟩
def nxQ (c : Cfg) (s : LS) (ms : List Mint) (fo : List Form) : Q Nx := let t := s.len; let e := c.era t; let lv := (s.born c ms fo).map (wd · e)
  let r := rise 15 t ((ups 23 (empT.getD · []) lv 15).getD 0 (empT.getD 15 [])) s.fr
  ((foldQ (fun w z => zcQ 0 (t * 2 ^ 15 + z.2) (w ++ z.1)) lv.zipIdx s.anc.head!.2).bind fun w => .done (r.2, r.1, w)).bind fun r =>
  (if (t + 1) % c.E = 0 ∧ e < 1023 then pushQ s.files (·.closeQ e ((fo.flatMap (·.filed c) :: s.cur).reverse.flatten.map val).mergeSort) else .done s.files).bind fun fs =>
  let F := fs[min (c.ix (t + 1)) 1023]!; (zidQ (t + 1) r.2.2 F.fw).bind (.done ⟨r, fs, F, ·⟩)
def initQ (c : Cfg) : Q LS := let w := zf 40 c.pid
  (digQ 1 rNr (zf 32 c.pid)).bind fun z =>
  .done ⟨0, [], ∅, [], (List.range' 15 25).map emp, [(emp 40, w)], #[⟨[], z, w, 0⟩], ∅, 0⟩
def body (cs : List Str) : Str := cs.flatMap fun x => lebE 5 x.length ++ x
/-- The block at height y after the header hh, with the columns cs. -/
def block (y : Nat) (hh : Str) (x : Nx) (cs : List Str) : Str :=
  le 4 y ++ (hh ++ (x.r.2.1 ++ (x.F.nr.1 ++ (x.zd ++ (hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) ++ body cs)))))
/-- No coin, then the mints es; a block with no form. -/
def col0 (es : List Str) : Str := lebE 5 0 ++ (lebE 5 es.length ++ es.flatten)
def quiet (es : List Str) : List Str := [col0 es, [], [], [], [], [], [], [], [], [], [], []]
def ptl (p : Str) : Str := p.drop (p.length - 20)
def phd (p : Str) : Str := p.take (p.length - 20)
def recs0 (e : Nat) : List Str := (List.range e).map (record · [])
namespace Wal
variable (W : Wal) (c : Cfg) (net : Net)
def place (c : Cfg) : Nat := c.delay * 2 ^ 15
def path (c : Cfg) (h : Nat) : Bool × Str := ((place c).testBit h, emp h)
def leaf : Str := wd (W.note.cm c) (c.era c.delay)
def core (zd : Str) : Core := let f := W.form c
  ⟨2, 1, W.l, 0, W.fee, 0, c.b0.bd, [], climb 23 (path c) (W.leaf c) 40, zd, f.as, f.cms, [W.p0, W.p1].map fun p => le 4 p.length ++ fmd p.length p, f.nf⟩
def stmt (zd : Str) (y z : Str × List Pt) : Stmt := let k := W.core c zd
  {k.grp c net (k.m c) k.A k.enc (recs0 (c.ix W.l)) y.1 z.1 0 with deps := y.2 ++ z.2}
def cols (c0 st sl : Str) : List Str := let f := W.form c
  [c0, le 9 f.w ++ (lebE 5 W.p0.length ++ lebE 5 W.p1.length), f.as.flatten, f.cms.flatten, f.nf.flatten, ptl W.p0 ++ ptl W.p1, phd W.p0 ++ phd W.p1, [], st,
    [1, 0, 0, 0, 0, 1, 1], lebE 5 sl.length ++ sl, []]
/-- The first n blocks, the state and the last header's hash. -/
def upTo : Nat → Q (List Str × LS × Str)
  | 0 => (initQ c).bind fun s => .done ([], s, zero 32)
  | n + 1 => (upTo n).bind fun z => let ms := if n = 0 then [W.mint c] else []; (nxQ c z.2.1 ms []).bind fun x =>
    let b := block (n + 1) z.2.2 x (quiet (if n = 0 then [(W.mint c).ow ++ W.mr ++ le 7 W.v] else []))
    .done (z.1 ++ [b], z.2.1.next c ms [] z.2.1.names x (∅, 0), hc 13 (c.b0.bd ++ b.take 196))
/-- The statement, and the chain as a function of stub, approval and seal. -/
def led : Q (Stmt × (Str → Str → Str → List Str)) := (W.upTo c W.t).bind fun z => let F := z.2.1.files[c.ix W.l]!
  (zidQ W.l z.2.1.anc[W.t - W.l]!.2 F.fw).bind fun zd => (digQ 1 rNx (W.core c zd).enc).bind fun y => (nxQ c z.2.1 [] [W.form c]).bind fun x =>
  .done (W.stmt c net zd y F.nr, fun st as sl => z.1 ++ [block (W.t + 1) z.2.2 x (W.cols c (col0 []) (st ++ as) sl)])
def wit : Wit := let q := W.plan c; let u := le 2 (2 ^ W.ps) ++ le 2 0 ++ zero 20
  ⟨W.th, u, W.th, u, H q.fe, q.kd, H q.D3, 0, 0, fun j => if j = 0 then W.ow0 else W.ow1, fun j => if j = 0 then W.v - W.v1 - W.fee else W.v1,
    fun j => if j = 0 then ⟨true, W.note, c.era c.delay, []⟩ else ⟨false, {W.note with v := 0}, c.ix W.l, W.s⟩⟩
def seat : Seat := ⟨fun _ => W.a.bl, W.v - W.v1, W.cap, W.lmax, 2 ^ W.ps, 0, 2 ^ W.ps, 0, 1, W.ps, H (W.plan c).D2, W.a.node 4 0, W.a.hv, W.Y, W.uw, W.k, true⟩
def more : More := ⟨W.ke, W.nu, fun n => W.a.node n (W.ps / 2 ^ n ^^^ 1), fun _ => path c, fun _ _ => idle⟩
/-- The ports: names, B twice, the salt, the masked witness, pc. -/
def po (hm : Str) : Nat := let e := c.ix W.l; let y := fun f j => val (H (((W.wit c).ins j).yc c f)); let p := (c.pb W.l).toNat; let B := val (H (W.plan c).B)
  cat [(512, y e 0), (512, y e 1), (512, p * y (e + 1) 0), (512, p * y (e + 1) 1), (512, B), (512, B), (256, val W.nu),
    (10176, fldB (b2B ∘ stream (two 22 1 W.ke W.nu)) 0 10176 ^^^ cat (sw c (W.wit c) (W.seat c) (W.more c))), (64, 0), (896, val (lk hm W.k W.Y))]
end Wal
/-- The statement's wallet, with the free words set to 0 and empty parts. -/
def Wallet.wal (w : Wallet) : Wal := ⟨w.acct, 0, w.v, w.pay, w.fee, w.fee, w.l, w.l, w.t, w.Y, w.uw, w.nk, w.rcm, zero 12, w.s, w.own, w.dest, [], [], zero 32, zero 32, zero 32, zero 32⟩
def led {X : Type} (c : Cfg) (fl : Nets X) (w : Wallet) := w.wal.led c fl.net
/-- The least fee and the last height (first branch, first step). -/
def rdy {X : Type} (c : Cfg) (fl : Nets X) : Option (Nat × Nat) := let fee := max 1 (fl.k0.rules.r[5]! * 899)
  let t := c.brs.foldl (min · ·.t0) (min (min (2 ^ 25) (1023 * c.E) - c.delay) ((fl.k0.tb.K + 1) * c.E + c.lag)) - 1
  if (c.life ≤ 2 ^ 15 ∧ t + c.delay < 2 ^ 25 ∧ c.era (t + c.delay) < 1023) ∧ Wal.NetOk c fl t ∧ Wal.Caps c fl (2 ^ 20) fee t t 899 ∧
    ∀ z ∈ c.brs, t < z.t0 then some (fee, t) else none
end ByteValidator
