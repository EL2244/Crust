import Acceptance.WalletRows.PaymentStatement
import NextBlock.Code.OwnerAsks
/-! After any chain: the dummies' seeds, witnesses, the next block, the limits. -/
namespace ByteValidator
def zf2Q (f : Nat) : Nat → Str → List Nat → Q Str
  | i, w, a :: b :: l => (zcQ 2 (f * 2 ^ 32 + i) (w ++ le 32 a ++ le 32 b)).bind fun w => zf2Q f (i + 2) w l
  | i, w, [a] => zcQ 2 (f * 2 ^ 32 + i) (w ++ le 32 a)
  | _, w, [] => .done w
def FS.shutQ (F : FS) (f : Nat) (k : List Nat) : Q FS := (zcQ 1 f (F.fw ++ le 8 k.length)).bind fun w => (zf2Q f 0 w k).bind (F.addQ (record f k) · k.length)
variable (c : Cfg) (net : Net)
/-- nxQ for files of any size. -/
def nextQ (s : LS) (ms : List Mint) (fo : List Form) : Q Nx := let t := s.len; let e := c.era t; let lv := (s.born c ms fo).map (wd · e)
  let r := rise 15 t ((ups 23 (empT.getD · []) lv 15).getD 0 (empT.getD 15 [])) s.fr
  ((foldQ (fun w z => zcQ 0 (t * 2 ^ 15 + z.2) (w ++ z.1)) lv.zipIdx s.anc.head!.2).bind fun w => .done (r.2, r.1, w)).bind fun r =>
  (if (t + 1) % c.E = 0 ∧ e < 1023 then pushQ s.files (·.shutQ e ((fo.flatMap (·.filed c) :: s.cur).reverse.flatten.map val).mergeSort) else .done s.files).bind fun fs =>
  let F := fs[min (c.ix (t + 1)) 1023]!; (zidQ (t + 1) r.2.2 F.fw).bind (.done ⟨r, fs, F, ·⟩)
/-- tn, but where z says that all below is pad. -/
def tnS (t : Nat) (lf pad : Nat → Str) (z : Nat → Nat → Bool) : Nat → Nat → Str
  | 0, p => lf p
  | d + 1, p => if z (d + 1) p then pad (d + 1) else H (two t (d + 1) (tnS t lf pad z d (2 * p)) (tnS t lf pad z d (2 * p + 1)))
def side (nd : Nat → Nat → Str) (p h : Nat) : Bool × Str := (p.testBit h, nd h (p / 2 ^ h ^^^ 1))
def Chain.path (ch : Chain) (l p : Nat) : Nat → Bool × Str := side (tnS 23 (ch.leaf c l) emp fun d q => l * 2 ^ 15 ≤ q * 2 ^ d ∨
  d ≤ 15 ∧ (ch.born c (q * 2 ^ d / 2 ^ 15)).length ≤ q * 2 ^ d % 2 ^ 15) p
def Chain.gap (ch : Chain) (f : Nat) (y : Str) : Gap := let k := ch.file c f; let j := ((k.map val).mergeSort.takeWhile (· < val y)).length
  ⟨fun i => ch.key c f (3 * (j / 3) + i), j % 3, j / 3 / 2 ^ 19, side (tnS 25 (H ∘ ch.flc c f) padN fun _ q => k.length < q) (j / 3)⟩
/-- The first block below l that bears cm. -/
def Chain.seek (ch : Chain) (l : Nat) (cm : Str) : Nat := ((List.range l).find? (cm ∈ ch.born c ·)).getD 0
def dname (s j f : Nat) : Str := name (H (dmc c (le 32 (s + j)) f))
def least (p : Nat → Bool) : Nat → Nat → Nat
  | 0, j => j
  | n + 1, j => if p j then j else least p n (j + 1)
/-- n seeds, each the least whose names of eras e, e + 1 are neither filed nor shown before. -/
def Wish.seeds (w : Wish) (ch : Chain) : Nat → List Nat
  | 0 => []
  | n + 1 => let l := seeds w ch n; let bad := fun f => ch.file c f ++ (w.ins.map (·.1.nf c f) ++ l.map (dname c w.salt · f)); let e := c.ix w.l
    let a := bad e; let b := bad (e + 1); l ++ [least (fun j => dname c w.salt j e ∉ a ∧ dname c w.salt j (e + 1) ∉ b) (2 ^ 32) 0]
/-- A wish with the numbers of the dummies' seeds; free words of a group: 0 th, 1 k, 2 ke, 3 nu, 4 key, 5, 6 the keys if no seat signs, 7-9 aux,
10, 11 what cap and lmax add. -/
structure Ord extends Wish where
  sd : List Nat
def Wish.ord (w : Wish) (ch : Chain) : Ord := ⟨w, w.seeds c ch (w.parts.length - w.ins.length)⟩
namespace Ord
variable (O : Ord) (ch : Chain)
def n : Nat := O.parts.length
def C : Nat := (O.n + 1) / 2
def R : Nat := max O.a.t (min O.C (c.br ch.len).rs)
def inp (i : Nat) : InW := match O.ins[i]? with
  | some z => ⟨true, z.1, c.era (ch.seek c O.l (z.1.cm c)), []⟩
  | none => ⟨false, ⟨H O.a.akc, zero 32, zero 32, zero 32, 0, 0⟩, c.ix O.l, le 32 (O.salt + O.sd.getD (i - O.ins.length) 0)⟩
def out (i : Nat) : Str × Nat := ((O.own, O.rest) :: O.outs).getD i (O.own, 0)
def key (g : Nat) : Str × Str := match O.seats[g]?.map O.a.pl with | some (.key Y r) => (Y, r) | _ => (vk (O.fr g 5), zero 64)
def acc : Nat → Nat
  | 0 => 0
  | g + 1 => (if g < O.a.t then 2 ^ O.seats.getD g 0 else 0) ^^^ acc g
def rem (g : Nat) : Nat := (2 ^ O.a.t - 1) / 2 ^ (g + 1)
def tot (f : Nat → Nat) (n : Nat) : Nat := ((List.range n).map f).sum
def sm (g : Nat) : Nat := (2 ^ 64 + tot (O.inp c ch · |>.o.v) (2 * g + 2) - tot (O.out · |>.2) (2 * g + 2) - O.fee) % 2 ^ 64
def cost (g : Nat) : Nat := if g = 0 then O.fee else 0
def cap (g : Nat) : Nat := O.cost g + val (O.fr g 10) % ((O.out (2 * g + 0)).2 + 1)
def lmax (g : Nat) : Nat := O.l + val (O.fr g 11) % 2 ^ 55
def plan (g : Nat) : Plan := ⟨O.fr g 0 ++ le 8 (O.sm c ch g) ++ (le 2 (O.acc (g + 1)) ++ le 2 (O.rem g)), if g = 0 then O.own else zero 64, zero 64,
  (O.inp c ch (2 * g + 0)).cw c, (O.inp c ch (2 * g + 1)).cw c, H O.a.po, O.n, g, (O.out (2 * g + 0)).2 + O.cost g, O.cap g, O.lmax g⟩
def names (f : Nat) : List Str := (List.range O.n).map fun i => name (H ((O.inp c ch i).yc c f))
def form : Form := let as := (List.range O.C).map fun g => name (H (O.plan c ch g).B); let A := H (bn as.length as.flatten); let e := c.ix O.l
  let s := O.n < 5 ∧ O.R c ch = min O.C (c.br ch.len).rs
  ⟨ch.len, O.l, O.n, O.fee, O.l % 2 ^ 15 + 2 ^ 15 * O.fee + 2 ^ 66 * (if s then O.n - 2 else 3), if s then O.n else O.n + 4096 * (O.R c ch - 1), 0, 0, 0,
    O.parts.map List.length, as, (List.range O.n).map fun i => (H (cmc c (O.out i).1 ((H (bn (2 ^ 39 + i / 2) A)).take 32) (i % 2) (O.out i).2)).take 62,
    O.names c ch e ++ if c.pb O.l then O.names c ch (e + 1) else []⟩
def wit (g : Nat) : Wit := let p := prev O.n g; let u := fun g => le 2 (O.acc (g + 1)) ++ le 2 (O.rem g) ++ zero 20
  ⟨O.fr g 0, u g, O.fr p 0, u p, H (O.plan c ch g).fe, H O.a.po, H (O.plan c ch p).D3, O.sm c ch g, O.sm c ch p, fun j => (O.out (2 * g + j)).1,
    fun j => (O.out (2 * g + j)).2, fun j => O.inp c ch (2 * g + j)⟩
def seat (g : Nat) : Seat := let p := prev O.n g
  ⟨fun j => O.ins[2 * g + j]?.elim O.a.bl (·.2), (O.out (2 * g + 0)).2 + O.cost g, O.cap g, O.lmax g, O.acc (g + 1), O.rem g, O.acc (p + 1), O.rem p, 2 ^ O.a.t - 1,
    O.seats.getD g 0, H (O.plan c ch p).D2, O.a.node 4 0, O.a.hv, (O.key g).1, (O.key g).2, O.fr g 1, g < O.a.t⟩
def more (g : Nat) : More := ⟨O.fr g 2, O.fr g 3, fun n => O.a.node n (O.seats.getD g 0 / 2 ^ n ^^^ 1), fun j => let y := (O.inp c ch (2 * g + j)).o.cm c; let u := ch.seek c O.l y
  ch.path c O.l (u * 2 ^ 15 + (ch.born c u).idxOf y), fun j f => ch.gap c f ((O.inp c ch (2 * g + j)).o.nf c f)⟩
def po (hm : Str) (g : Nat) : Nat := let e := c.ix O.l; let y := fun f j => val (H ((O.inp c ch (2 * g + j)).yc c f)); let p := (c.pb O.l).toNat
  cat [(512, y e 0), (512, y e 1), (512, p * y (e + 1) 0), (512, p * y (e + 1) 1), (512, val (H (O.plan c ch g).B)), (512, val (H (O.plan c ch (prev O.n g)).B)), (256, val (O.fr g 3)),
    (10176, fldB (b2B ∘ stream (two 22 1 (O.fr g 2) (O.fr g 3))) 0 10176 ^^^ cat (sw c (O.wit c ch g) (O.seat c ch g) (O.more c ch g))), (64, 0), (896, val (lk hm (O.fr g 1) (O.key g).1))]
end Ord
/-- The core of a form with no clear part; its statements; its columns, with one seal over all groups. -/
def Form.kern (f : Form) (R : Nat) (ps : List Str) (rt zd : Str) : Core :=
  ⟨f.n, R, f.l, 0, f.fee, 0, (c.br f.t).bd, [], rt, zd, f.as, f.cms, ps.map fun p => le 4 p.length ++ fmd p.length p, f.nf⟩
def Core.st (k : Core) (F : FS) (y : Str × List Pt) (g : Nat) : Stmt := {k.grp c net (k.m c) k.A k.enc F.recs y.1 F.nr.1 g with deps := y.2 ++ F.nr.2}
def Form.cols (f : Form) (ps : List Str) (c0 st sl : Str) : List Str := let C := lebE 5 ((f.n + 1) / 2)
  [c0, piece f, f.as.flatten, f.cms.flatten, f.nf.flatten, ps.flatMap ptl, ps.flatMap phd, [], st, [1, 0, 0, 0, 0] ++ (C ++ C), lebE 5 sl.length ++ sl, []]
/-- The order, the chain, the statements (no stubs), the block on stubs and approvals by group and the seal. -/
structure Deal where
  (O : Ord) (ch : Chain) (x : Nat → Stmt) (blk : (Nat → Str) → (Nat → Str) → Str → Str)
def dealAt (s : LS) (hh : Str) (ch : Chain) (O : Ord) : Q Deal := let f := O.form c ch; let an := s.anc[ch.len - O.l]!; let F := s.files[c.ix O.l]!
  (zidQ O.l an.2 F.fw).bind fun zd => let k := f.kern c (O.R c ch) O.parts an.1 zd; (digQ 1 rNx k.enc).bind fun y => (nextQ c s [] [f]).bind fun x =>
  .done ⟨O, ch, k.st c net F y, fun st as sl => block (ch.len + 1) hh x (f.cols O.parts (col0 [])
    (((List.range ((O.C + 7) / 8)).map (st <| 8 * ·)).flatten ++ ((List.range (O.R c ch)).map as).flatten) sl)⟩
def tipOf (bs : List Str) : Str := bs.getLast?.elim (zero 32) fun b => hc 13 ((c.br (bs.length - 1)).bd ++ b.take 196)
/-- g is a log on which V takes bs. -/
def stateOf (g : Log) (bs : List Str) : LS := (ledgerV c net g bs).elim ⟨0, [], ∅, [], [], [], #[], ∅, 0⟩ (·.1)
def quietQ (g : Log) (bs : List Str) : Q Str := let s := stateOf c net g bs; (nextQ c s [] []).bind fun x => .done (block (s.len + 1) (tipOf c bs) x (quiet []))
def deal (g : Log) (bs : List Str) (w : Wish) : Q Deal := let ch := (parse c bs).getD ⟨0, [], [], [], []⟩
  dealAt c net (stateOf c net g bs) (tipOf c bs) ch (w.ord c ch)
variable {X : Type} (nf : Nets X)
/-- Whatever V took fits: blocks in their 2^15 places, files in 342 tops. -/
def Roomy : Prop := c.E ≤ 2 ^ 15 ∧ ∀ k ∈ nf.k0 :: nf.ks, k.rules.r[7]! ≤ 2 ^ 14
instance : Decidable (Roomy c nf) := by unfold Roomy; infer_instance
/-- The ledger's limits on a branch, for a seal of L bytes. -/
def limL (L : Nat) (br : Br) : Option Lim := let b := c.no br.bd; let k := nf.kit b; let R := fun i => k.rules.r[i]!
  let st := nf.net.steps.getD b []; let K := (st.getLastD (0, [])).1; let T := 342 * K
  let one := R 21 + R 22 + R 23 + R 24 + R 27 + R 28 + cd T (R 25) + cd T (R 29) + cd T (R 30); let fix := R 26 + cd (2 ^ 14 * c.E * (R 36 + R 37)) (1000 * c.lag)
  if Roomy c nf ∧ (b ≤ nf.ks.length ∧ br.bd.length = 32 ∧ br.rs ≤ 16 ∧ L < 2 ^ 27 ∧ (0 < R 11 ∧ 1024 < R 7 ∧ 246 ≤ R 9) ∧ fix ≤ R 14) ∧ (st ≠ [] ∧ st.length ≤ 2) ∧
      ∀ z ∈ st.zipIdx, z.1.1 = (k.at z.2).tb.K ∧ z.1.1 ≤ K ∧ K < 1023 ∧ z.1.2.length = 32 then
    some ⟨R 5, K, min (R 7 - 1025) (2 * min (min (min (R 10) (R 12)) (min (R 15) 2047)) ((R 14 - fix) / one)), min (2 ^ 27) (R 9 - (280 + L))⟩ else none
end ByteValidator
