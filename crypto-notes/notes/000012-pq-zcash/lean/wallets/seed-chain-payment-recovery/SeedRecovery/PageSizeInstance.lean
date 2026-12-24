import SeedRecovery.VersionKit
import SeedRecovery.FloorRowTree
import SeedRecovery.TreeIndex
import SeedRecovery.TreeFloorInstance
import LedgerRules.ByteHash
/-! The hypotheses of funds_T at the page's sizes: groups of 4 actions, epochs of 4,096 blocks, trees of depth 14 + 32, 32 labels, 64 bytes of text,
    keys and ciphertexts of 49 words, a channel life of 2^19 blocks, prefixes on the grid of 8 blocks, expiry 56 above the prefix.
    The KEM is a correct stand-in of the right lengths, and each group carries 2 history rows. The run is generic in the word type. -/
namespace LedgerRules.Safe.PageSizes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.TxidNoteTree LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Lean
set_option maxRecDepth 100000
def PN : Par := { C := 4, lag := 511 }
theorem okN : PN.Ok := by constructor <;> first | exact fun _ => rfl | decide
abbrev HN := hQuad PN false false 13 8 2
/-- words with a hash, their reading as numbers and xor -/
structure Wd (W : Type) [DecidableEq W] where
  k : Kit W
  xor : W → W → W
  inv : ∀ a b, xor (xor a b) b = a
  un : ∀ n : Nat, n < 2 ^ 256 → k.nat (k.o.num n) = n
variable {W : Type} [DecidableEq W] (w : Wd W)
abbrev Wd.o := w.k.o
def Wd.n (n : Nat) : W := w.o.num n
def NN : Slot w.o PN HN := .plain (hQuad_sound (two := false) (cv := false) w.o okN nofun 13 8 2 w.k.ord w.k.num (split_plain w.o PN)) rfl
abbrev FN : Fam w.o PN HN := Fam.const box (NN w) okN
def ekN (s : W × W) : List W := (range 49).map fun i => w.o.H 155 [s.1, w.n i]
def encN (e : List W) (m : W) : List W × W := (w.xor m (w.o.H 156 e) :: (range 48).map fun i => w.o.H 158 [m, w.n i], w.o.H 157 [m])
def msgN (s : W × W) (c : List W) : W := w.xor (c.headD (zero w.o)) (w.o.H 156 (ekN w s))
def XN : Ver W where
  par := w.n 77
  C := 4
  V := 32
  t := 2
  len := 49
  Lam := 2 ^ 19
  v0 := 40000
  ek := ekN w
  ok e := e.length == 49
  enc := encN w
  dec s c := if c = (encN w (ekN w s) (msgN w s c)).1 then w.o.H 157 [msgN w s c] else w.o.H 159 (s.2 :: c)
  re s c := c = (encN w (ekN w s) (msgN w s c)).1
  xor := w.xor
  un := w.k.nat
  cut b x := w.n (w.k.nat x % 2 ^ (8 * b))
  low _ x := w.n (w.k.nat x % 2 ^ 24)
  top x := w.n (w.k.nat x % 2 ^ 64 / 2 ^ 48)
  join a b := w.n (w.k.nat a % 2 ^ 40 * 2 ^ 24 + w.k.nat b % 2 ^ 24)
  flag x := w.k.nat x % 2 == 1
  sec _ := false
theorem lawN : Law w.o PN (XN w) :=
  ⟨fun _ => rfl, w.inv, w.un, fun _ _ _ => by simp [XN, encN], by simp only [XN, Wd.n]; rw [w.un 77 (by decide)]; rfl, by decide⟩
theorem noFailN {s m} : ¬ Fails (XN w) s m := fun f => f (by simp [XN, msgN, encN, w.inv])
def au (sd : Nat) : W := box.au w.o (w.n sd)
def vr (sd : Nat) : W := ChainCircuits.key w.o (w.n sd) 4 0
def kj (sd j : Nat) : PK W := pakV w.o (au w sd) (vr w sd) j
inductive Sl (W : Type) | sp (j : Nat) (n : Note W) | out (f : W → Note W)
abbrev Ev' (W : Type) := Evd W (List (W × W)) (ClT W)
structure Ak (W : Type) (γ : Type := ClT W) where
  (sd salt h : Nat)
  sl : List (Sl W)
  y : Option (Pay W γ)
  coin : Nat := 0
  press : Bool := true
def void : Sl W := .out fun psi => ⟨zero w.o, psi, w.o.H 160 [psi], 0⟩
def zOf (salt : Nat) : W := (XN w).cut 16 (w.o.H DomainTagNumber.co [w.n salt, w.n 99])
def plan {γ} (a : Ak W γ) (R : W) : Option (Plan W × Evd W (List (W × W)) γ) := do
  let o := w.o; let X := { XN w with off := fun _ => true }; let pub : Int := if a.coin = 0 then 0 else -1000000
  let hd : Hd W := ⟨.ofNat a.sl.length, [], ofInt pub, 1, .ofNat (a.h + 56), a.coin, zero o, []⟩
  let ins := a.sl.filterMap fun | .sp _ n => some n | _ => none
  let gr ← if a.coin = 0 then ins.head?.map (·.cm o) else some (hd.u o)
  let tr := o.H 144 [w.n a.salt, R]; let rho := o.H DomainTagNumber.r [tr, gr]; let co (i : Nat) := o.H DomainTagNumber.co [w.n a.salt, w.n i]
  let acts : List (Act W × W × HX W) := a.sl.zipIdx.map fun y => match y.1 with
    | .sp j n => (⟨true, n, co (3 * y.2), none⟩, (kj w a.sd j).bl, zero o, j, a.coin == 0 && n.cm o == gr)
    | .out f => (⟨false, f (o.H DomainTagNumber.pad [rho, co (3 * y.2 + 1)]), co (3 * y.2), none⟩, co (3 * y.2 + 2), co (3 * y.2 + 1), 0, false)
  let v := sumV ins - sumV ((acts.filter (!·.1.sp)).map (·.1.nt)) - pub
  let z := zOf w a.salt; let f := X.feeN o PN (au w a.sd) (vr w a.sd) z (zero o) 0
  let p ← Draft.close o PN box (fun x => .ofNat (w.k.nat x)) ⟨hd, acts.map some, w.n a.salt, au w a.sd, tr, gr, rho, f.pk, ofInt v, 10000, 0 - 1, some f.rcm⟩ (range a.sl.length)
  let ev : Evd W (List (W × W)) γ := ⟨R, z, [(w.n a.salt, gr)], [a.y]⟩
  let es ← (p.q.cells.zip ev.ys).zipIdx.mapM (X.cellE o PN HN (⟨fun (_ : Unit) _ _ => true, fun _ _ _ _ => none⟩ : Bs W Unit γ) (au w a.sd) (vr w a.sd) p.q R)
  pure (p.withMemo (X.put o (X.rcd o (X.chg o (vr w a.sd)) (← p.q.hd.As.getLast?) [putV o (ofInt v), z]) (es.map (·.1))), ev)
def runN : List (TB W) → Option (List (Anc W) × ChainCircuits.St W (HN.S W))
  | [] => some ((Arch.init w.o PN HN).ancs, genesis w.o PN HN)
  | l :: r => (runN r).bind fun a => (applyT w.o PN HN 14 13 a.2 l).toOption.map fun s => (a.1 ++ [newAnc w.o PN HN a.2 (viewT w.o PN 14 l) s.hs], s)
theorem runN_ok : ∀ {ch a}, runN w ch = some a → ChainF (FN w) 14 (fun _ => 13) ch a.1 a.2
  | [], _, e => by cases e; exact .nil
  | l :: r, _, e => by
    obtain ⟨b, q, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨s, p, rfl⟩ := Option.map_eq_some_iff.1 e
    refine .cons (runN_ok q) ?_
    show applyT w.o PN HN 14 13 b.2 l = .ok s
    cases u : applyT w.o PN HN 14 13 b.2 l <;> rw [u] at p <;> cases p; rfl
def dp (l : List W) := (2 * l.length - 1).log2
def np0 : NP W := let z := zero w.o; ⟨0, [], z, z, z, z, z, z, [], [], .replicate (14 + PN.dH) (false, z)⟩
def paths (c : List (List (TxidNoteTree.Mem W))) : List (W × NP W) := let o := w.o; c.zipIdx.flatMap fun (b, h) => b.zipIdx.flatMap fun (y, j) =>
  y.bodies.zipIdx.flatMap fun (x, u) =>
    let q := quads o (x.pairs.map (·.1)); let v := wIn o PN x; let hq := q.map (o.H DomainTagNumber.wc); let z := zero o
    let mk (kind i : Nat) : NP W := { np0 w with
      p2 := pathOf o DomainTagNumber.wb (dp (y.ids o PN)) (y.ids o PN) u, p3 := pathOf o DomainTagNumber.nd 14 (b.map (Mem.word o PN)) j ++ pathOf o DomainTagNumber.nd PN.dH (c.map (blkR o PN 14)) h
      kind, q := q.getD (i / 4) [], ef := v.getD 0 z, chg := v.getD 1 z, m := v.getD 3 z, t0 := v.getD 4 z, t1 := v.getD 5 z, p1 := pathOf o DomainTagNumber.wt (dp hq) hq (i / 4) }
    (x.cmF, mk 1 0) :: x.pairs.zipIdx.map fun (g, i) => (g.1, mk 0 i)
abbrev Fm (W : Type) := (Body W × Nat × W) × List (CW W)
def proveN (ch : List (TB W)) (sd : Nat) (p : Plan W) : Option (Fm W) := do
  let o := w.o; let an ← (← runN w ch).1.getLast?; let tb := paths w (bsOf o ch)
  let ws ← p.wits o PN (fun j => (kj w sd j).nk) an (fun x => (tb.lookup x).map fun n => .replicate PN.dI (false, zero o) ++ n.p3.drop 14) (HN.build o (viewsT o PN 14 ch)) []
  pure ((p.body o PN HN (PN.x an.n) 10000 ws, an.n, an.word o PN),
    ws.map fun (v, s) => ⟨[], v, v.pos.map fun y => (y, if y.sp then (tb.lookup (y.cm (val o) PN v.rho)).getD (np0 w) else np0 w), s⟩)
abbrev PT (W : Type) := SReq W × Ev' W
structure ST (W : Type) where
  ch : List (TB W) := []
  fm : List (Fm W) := []
  prs : List (PT W) := []
  fl : List (FRow W Bool) := []
  oth : List (W × W) := []   -- signatures of other accounts
def ST.idle (s : ST W) (n : Nat) : ST W := { s with ch := replicate n ([], []) ++ s.ch }
/-- plan on the chain on (the tip's own by default), prove on the tip and mine -/
def go (s : ST W) (a : Ak W) (on := s.ch) : Option (Plan W × ST W) := do
  let o := w.o; let (p, ev) ← plan w a (rtT o PN 14 (bsOf o on) a.h); let f ← proveN w s.ch a.sd p; let bs := (bsOf o s.ch).map (blkR o PN 14)
  pure (p, ⟨([[f.1]], []) :: s.ch, f :: s.fm, if a.press then (p.q, ev) :: s.prs else s.prs, ⟨w.n a.salt, bs.getD (a.h - 1) (zero o), true, pathOf o DomainTagNumber.nd PN.dH bs (a.h - 1)⟩ :: s.fl,
    if a.press then s.oth else (p.q.tau.getD (au w a.sd), p.q.msg o PN) :: s.oth⟩)
/-- the index of the payee's address: 56 bits -/
def jN : Nat := 2 ^ 56 - 5
def fatN {γ} : Pay W γ := .fat ((XN w).adr w.o PN (au w 2) (vr w 2) jN) 31 [w.n 1000, w.n 1001]
def payN {γ} (salt h : Nat) (i : Sl W) (y : Pay W γ) (v : U) : Ak W γ := let X := XN w; let o := w.o
  { sd := 1, salt, h, y := some y, sl := [void w, i, .out fun psi => let f := Ver.Pay.face o X (vr w 1) psi y; X.note o f.1 (X.fp o f.1 f.2.1) f.2.2.1 psi v (X.ht o f.2.2.2), void w] }
def chg {γ} (a : Ak W γ) (p : Plan W) : Option (Nat × Note W) := (p.q.chg w.o PN).map fun n => ((XN w).jF w.o ((XN w).chg w.o (vr w a.sd)) (zOf w a.salt), atFee n 10000)
def outN (p : Plan W) : Option (Note W) := (p.q.acts false).find? (·.pk != zero w.o)
/-- a deposit at height 18 on the prefix of 8 blocks, a fat payment at 34 on 24, a thin one at 50 on 40 -/
def story : Option (ST W) := do
  let o := w.o; let X := XN w
  let a : Ak W := { sd := 1, salt := 11, h := 8, sl := replicate 4 (void w), y := none, coin := 11 }
  let (p, s) ← go w (ST.idle {} 18) a
  let i ← chg w a p; let a : Ak W := payN w 12 24 (.sp i.1 i.2) (fatN w) 300000
  let (p, s) ← go w (s.idle 15) a
  let n ← outN w p; let x ← (paths w ((bsOf o (s.idle 15).ch).take 40)).lookup (n.cm o); let c ← chg w a p
  let f := Ver.Pay.face o X (vr w 1) n.psi (fatN w : Pay W (ClT W))
  let y : Pay W (ClT W) := .thin f.1 f.2.1 f.2.2.1 ⟨n.psi, X.ht o f.2.2.2, n.v, i.1, i.2.rcm, i.2.psi, 0, ⟨(x.q, x.p1), (x.q, x.p1), x.ef, x.chg, x.sd, x.m, x.t1, x.p2, x.p3⟩⟩ [w.n 2000, w.n 2001]
  pure (← go w (s.idle 15) (payN w 13 40 (.sp c.1 c.2) y 40000)).2
variable (s : ST W)
def wI : WT W := fun _ y k => ((s.fm.lookup y).getD []).getD k ⟨[], vwOf w.o (fun _ => none) (y.1.vpub w.o PN (zero w.o) 0), [], swOf w.o (fun _ => none) (y.1.spub w.o PN 0)⟩
def lI := s.prs.map (fun p => (p.1.tau.getD (au w 1), p.1.msg w.o PN)) ++ s.oth
def aI := ((runN w s.ch).map (·.1)).getD []
def cI := s.ch.flatMap fun l => l.1.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)
def lsI (B : Bs W (List (W × W)) (ClT W)) (p : PT W) := (XN w).check w.o PN HN B (au w 1) (vr w 1) p.1 p.2
def dI := clearF (FN w) 14 s.ch (aI w s) ++ ((cI s).flatMap (fun y => cellCT 14 (NN w).sc (lvOf w.o (bsOf w.o s.ch)) y.1 y.2 (wI w s 0 y.1 y.2)) ++ (s.fl.flatMap (flrC w.o) ++
  (s.prs.flatMap (fun p => devC (NN w).sc (au w 1) p.1 ++ chkC w.o PN (XN w) (bcT w.o) (NN w).nfC (au w 1) (vr w 1) p.1 p.2) ++ shwC w.o PN (XN w) (au w 2) (vr w 2) jN)))
def mI : List (PT W × Nat × Nat × Body W) := (blocks s.ch).zipIdx.flatMap fun B => B.1.zipIdx.flatMap fun b => (s.prs.filter fun p => p.1.hd == b.1.toHd).map (·, B.2, b.2, b.1)
/-- the chain is valid with witnesses and, if fl, floor rows -/
def valid (fl := true) : Bool := (runN w s.ch).isSome && (cI s).all (fun y => let x := wI w s 0 y.1 y.2
    cellOk w.o PN HN box 14 10 13 y.1 y.2 x && (lI w s).contains (x.s.au, x.s.msg (val w.o) PN (y.1.1.spub w.o PN y.2)) &&
    (!fl || s.fl.any fun r => r.p.length == 32 && PN.ok (flr (val w.o) (y.1.1.vpub w.o PN y.1.2.2 y.2) (x.v w.o PN 14) r))) &&
  s.ch.all (·.2.isEmpty) && ((bodies (s.ch.map (·.1))).map (·.coin)).Pairwise fun a b => a ≠ 0 → a ≠ b
/-- each approval passes the ledger's device and Check over B, and each payee is the address shown -/
def pressed (B : Bs W (List (W × W)) (ClT W)) : Bool := s.oth.all (·.1 != au w 1) && s.prs.all fun p => (sign w.o PN box (fun _ _ => true) (w.n 1) p.1).isSome && (p.1.tau.getD (au w 1) != au w 1 || p.1.tau.isNone) &&
  (lsI w B p).any (·.all fun a => (XN w).shw w.o PN (au w 2) (vr w 2) jN == some (lfp w.o (XN w) a))
def shape := (mI s).map fun y => (y.2.1, y.2.2.2.memo.length, ((lsI w (bsT w.o PN 14) y.1).getD []).map fun a => (a.fat, a.nt.v.toNat))
/-! The reader of ledger I, on units of 8 blocks. -/
def ZN : Bits W := ⟨fun k x => w.n (w.k.nat x % 2 ^ 64 / 2 ^ (64 - k) * 2 ^ (64 - k)), fun x => w.n (w.k.nat x % 2 ^ 24)⟩
theorem Wd.nn {n} (h : n < 2 ^ 64) : w.k.nat (w.n n) = n := w.un n (by omega)
theorem bitsN : (ZN w).Law w.o (XN w) := by
  refine ⟨fun k l a b => ?_, fun k l n => ?_⟩ <;> simp only [ZN, XN]
  · have z : w.k.nat (zero w.o) = 0 := w.un 0 (by decide)
    have h (x y : Nat) : x % 2 ^ 40 * 2 ^ 24 + y % 2 ^ 24 < 2 ^ 64 := by omega
    rw [w.nn (h ..), w.nn (h ..), z, Nat.mod_eq_of_lt (h ..), Nat.mod_eq_of_lt (h ..), show 64 - k = 24 + (40 - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact congrArg (fun x => w.n (x / _ * _)) (by omega)
  · have h : w.k.nat n % 2 ^ 64 / 2 ^ (64 - k) * 2 ^ (64 - k) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (by omega)
    rw [w.nn h, Nat.mod_eq_of_lt h, show 48 = 64 - k + (48 - (64 - k)) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
abbrev bsN := bsOf w.o s.ch
def lstN (k : Nat) := ((XN w).span w.o (chT (bsN w s)) (k * 8) ((k + 1) * 8)).map (cutOf w.o (XN w) (ZN w) (chT (bsN w s)) 8 k)
def szN (k : Nat) := (range 8).map fun i => ((bsN w s).getD (k * 8 + i) []).map (·.bodies.length)
/-- Listing, as a test against the chain's own lists -/
def pfN (k : Nat) (f : FdT W Unit) : Bool := f.R == rtT w.o PN 14 (bsN w s) ((k + 1) * 8) && f.list == lstN w s k && f.sz == szN w s k
def rsN (k : Nat) := ((bsN w s).take ((k + 1) * 8)).map (blkR w.o PN 14)
def fdN (k : Nat) : FdT W Unit := let e (n : Nat) := ((rsN w s k).getD (n - 1) (zero w.o), pathOf w.o DomainTagNumber.nd PN.dH (rsN w s k) (n - 1))
  ⟨rtT w.o PN 14 (bsN w s) ((k + 1) * 8), lstN w s k, szN w s k, (), e (k * 8), e ((k + 1) * 8)⟩
/-- the answer for a row; each block of the run holds one bundle -/
def anN (ρ : ChainCircuits.SeedWallet.Rw W) : List (AnT W) := let o := w.o; let B := (bsN w s).getD ρ.t []; (B.flatMap (·.bodies)).map fun z =>
  let x := ansB o (XN w) PN 0 ⟨[(z, zero o)], [], 0⟩ 0 (z, zero o) ρ.r; let sd (φ : W × W → W) := tp o DomainTagNumber.wt ((quads o (z.pairs.map φ)).map (o.H DomainTagNumber.wc)) ρ.r
  ⟨{ x with cell := (x.cell.1, sd (·.1)), p := tp o DomainTagNumber.wb ((TxidNoteTree.Mem.stamp [z]).ids o PN) 0 }, sd (·.2),
    pathOf o DomainTagNumber.nd 14 (B.map (Mem.word o PN)) 1 ++ pathOf o DomainTagNumber.nd PN.dH (rsN w s (ρ.t / 8)) ρ.t⟩
abbrev rdN := treeR w.o PN (XN w) (ZN w) 14 8 (pfN w s) (vr w 1)
def srvN (q : Nat × Cut W) := ((rdN w s).cls w.o (XN w) (chT (bsN w s)) (cutOf w.o (XN w) (ZN w) (chT (bsN w s)) 8) 0 q).flatMap (anN w s)
/-- one pass of the payer's reader over five units -/
def passN := (rdN w s).sync w.o PN HN (XN w) (au w 1) (vr w 1) ⟨0, zero w.o, [], [], []⟩ ((range 5).map (fdN w s)) (srvN w s)
def rdC := (range 5).flatMap (fun k => fdTC w.o (fdN w s k)) ++ ((XN w).rows w.o (chT (bsN w s))).flatMap fun ρ => (anN w s ρ).flatMap (anTC w.o)
def dN := dI w s ++ rdC w s
def vals (l : List (ChainCircuits.SeedWallet.Ev W)) := (Ver.crs l).map (·.nt.v.toNat)
def synced : Bool := (passN w s).any fun c => c.k == 5 && vals c.log == [990000, 680000] && (mI s).any fun y => y.2.1 == 50 && y.1.2.X == c.R
def good (t : BT W) : Bool := t.ok w.k (dN w s) && valid w s && pressed w s (bsT w.o PN 14) && synced w s &&
  shape w s == [(18, 9, []), (34, 63, [(true, 300000)]), (50, 9, [(false, 40000)])]
variable {w s}
theorem mI_ok {y} (m : y ∈ mI s) : y.1 ∈ s.prs ∧ At (blocks s.ch) y.2.1 y.2.2.1 y.2.2.2 ∧ y.1.1.hd = y.2.2.2.toHd := by
  simp only [mI, mem_flatMap, mem_map, mem_filter, beq_iff_eq] at m
  obtain ⟨l, a, b, c, p, ⟨d, e⟩, rfl⟩ := m; exact ⟨d, ⟨_, mem_zipIdx_iff_getElem?.1 a, mem_zipIdx_iff_getElem?.1 c⟩, e⟩
theorem fsub' {α β} {l : List α} {g : α → List β} {D} (h : l.flatMap g ⊆ D) {a} (m : a ∈ l) : g a ⊆ D := fun _ y => h (mem_flatMap.2 ⟨a, m, y⟩)
variable (w s) in
/-- the premises of funds_T on the run -/
structure Prem (D : List (Call W)) : Prop where
  chain : ∃ st, ChainF (FN w) 14 (fun _ => 13) s.ch (aI w s) st
  clear : clearF (FN w) 14 s.ch (aI w s) ⊆ D
  wit : ∀ l r, l :: r <:+ s.ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let x := wI w s r.length y k; let t := r.length
    (cellOk w.o ((FN w).at' t) (upH HN ((FN w).h t)) ((FN w).Au t) 14 10 13 y k x = true ∧ cellCT 14 ((FN w).N t).sc (lvOf w.o (bsOf w.o s.ch)) y k x ⊆ D ∧
      (x.s.au, x.s.msg (val w.o) ((FN w).at' t) (y.1.spub w.o ((FN w).at' t) k)) ∈ lI w s) ∧ FlrW w.o D ((FN w).at' t) 0 (.v (y.1.vpub w.o ((FN w).at' t) y.2.2 k)) (.v x.ls (x.v w.o PN 14))
  fresh : Fresh s.ch
  none : mints s.ch = []
theorem prem {D} (v : valid w s = true) (d : dI w s ⊆ D) : Prem w s D := by
  simp only [valid, Bool.and_eq_true, all_eq_true, any_eq_true, beq_iff_eq, contains_iff_mem, decide_eq_true_eq, List.isEmpty_iff, Bool.not_true, Bool.false_or] at v
  obtain ⟨⟨⟨r, v⟩, n⟩, u⟩ := v; obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 r
  obtain ⟨k1, k⟩ := append_subset.1 d; obtain ⟨k2, k⟩ := append_subset.1 k; obtain ⟨k3, _⟩ := append_subset.1 k
  have z : mints s.ch = [] := flatMap_eq_nil_iff.2 fun l m => n l (mem_reverse.1 m)
  refine ⟨⟨a.2, by rw [aI, e]; exact runN_ok w e⟩, k1, fun l r e y my j lt => ?_, ⟨pairwise_map.1 u, by rw [z]; exact .nil⟩, z⟩
  have m : (y, j) ∈ cI s := mem_flatMap.2 ⟨l, e.subset (.head _), mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 lt)⟩⟩
  obtain ⟨⟨u, v⟩, r, mr, f1, f2⟩ := v _ m
  exact ⟨⟨u, fun _ q => fsub' k2 m q, v⟩, r, f1, f2, fsub' k3 mr⟩
theorem presses {D} {B : Bs W (List (W × W)) (ClT W)} (g : pressed w s B = true) (d : dI w s ⊆ D) :
    (∀ p ∈ s.prs, Press w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC (au w 1) (vr w 1) p.1 p.2 ((lsI w B p).getD []) ∧
      ∀ a ∈ (lsI w B p).getD [], (XN w).shw w.o PN (au w 2) (vr w 2) jN = some (lfp w.o (XN w) a)) ∧
    Safe.SeedWalletLaws.H1 w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC (· ∈ lI w s) (au w 1) (vr w 1) ∧ shwC w.o PN (XN w) (au w 2) (vr w 2) jN ⊆ D := by
  obtain ⟨_, k⟩ := append_subset.1 d; obtain ⟨_, k⟩ := append_subset.1 k; obtain ⟨_, k⟩ := append_subset.1 k; obtain ⟨k4, k5⟩ := append_subset.1 k
  simp only [pressed, all_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Option.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at g
  obtain ⟨g0, g⟩ := g
  have pr : ∀ p ∈ s.prs, Press w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC (au w 1) (vr w 1) p.1 p.2 ((lsI w B p).getD []) ∧
      ∀ a ∈ (lsI w B p).getD [], (XN w).shw w.o PN (au w 2) (vr w 2) jN = some (lfp w.o (XN w) a) := fun p m => by
    obtain ⟨⟨a, _⟩, ls, e, b⟩ := g p m; obtain ⟨_, sg⟩ := Option.isSome_iff_exists.1 a; obtain ⟨u, v⟩ := append_subset.1 (fsub' k4 m)
    rw [e]; exact ⟨⟨⟨PN, HN, NN w, box, _, _, _, okN, sg, u, rfl⟩, e, v⟩, b⟩
  exact ⟨pr, fun m l => let ⟨p, mp, e⟩ := mem_map.1 ((mem_append.1 l).resolve_right fun z => g0 _ z rfl); ⟨_, _, _, (pr p mp).1, (g p mp).1.2.resolve_left (· (congrArg Prod.fst e)), congrArg Prod.snd e⟩, k5⟩
variable (w s) in
/-- H1 and Funds hold; both payments are credited; the thin payment's view is the record of its prefix -/
def Gives : Prop := let D := dN w s; let B := bsT w.o PN 14; let Sg := (· ∈ lI w s)
  Safe.SeedWalletLaws.H1 w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC Sg (au w 1) (vr w 1) ∧ (∃ ins, Funds w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC Sg (blocks s.ch) ins) ∧
  (∀ y ∈ mI s, ∀ a ∈ (lsI w B y.1).getD [], .cr (lcr w.o (XN w) a jN y.2.1) ∈ (XN w).Rec w.o PN HN (au w 2) (vr w 2) ((blocks s.ch).take (y.2.1 + 1))) ∧
  shape w s = [(18, 9, []), (34, 63, [(true, 300000)]), (50, 9, [(false, 40000)])] ∧
  ∃ c ∈ passN w s, vals c.log = [990000, 680000] ∧ ∃ b, (b = 40 ∨ b + 1 = 40) ∧ cutTo 40 c.log = (XN w).Rec w.o PN HN (au w 1) (vr w 1) ((blocks s.ch).take b)
theorem gives {t} (g : good w s t = true) : Gives w s := by
  simp only [good, Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, run⟩ := g
  have nc := BT.nc g1; have c : Cx w.o PN (dN w s) := ⟨nc, w.k.num, okN⟩
  have d : dI w s ⊆ dN w s := subset_append_left ..
  obtain ⟨⟨st, h⟩, cl, wt, fr, mt⟩ := prem g2 d; obtain ⟨pr, G, sh⟩ := presses g3 d
  have mi : ∀ m ∈ mints s.ch, m.2.2 ≤ PN.MAX ∧ m.1 < 2 ^ 256 := by rw [mt]; nofun
  have e : dN w s ++ ([] : List Unit).flatMap (fun _ => []) = dN w s := append_nil _
  obtain ⟨ins, _, f⟩ := (funds_T (X := XN w) (Sg := (· ∈ lI w s)) (C := dN w s) (us := ([] : List Unit)) (f := fun _ => []) (j1 := fun _ => 10) (g := 0) (wt := wI w s) okN w.k.num (lawN w) h
    (e.symm ▸ cl) (e.symm ▸ wt) fr mi fun _ _ _ _ => rfl).of_nc (e.symm ▸ nc)
  rw [e] at f
  refine ⟨G, ⟨ins, f⟩, fun y m a ma => ?_, eq_of_beq run, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := mI_ok m
    exact (f.line ⟨(pr _ m1).1, m2, congrArg _ m3⟩ ma (.inr G) ((pr _ m1).2 a ma) sh).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ => noFailN w x
  simp only [synced, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, any_eq_true] at g4
  obtain ⟨k, ek, ⟨k5, v⟩, y, my, t50, x⟩ := g4; obtain ⟨m1, m2, m3⟩ := mI_ok my
  obtain ⟨ins, F, A⟩ := endT (j1 := fun _ => 10) c h cl wt fr mi fun _ _ _ _ => rfl
  have TT := tree_T (linkF (j1 := fun _ => 10) c h cl (fun l r e y m k lt => (wt l r e y m k lt).1) fr.1 ⟨fr.2, mi⟩ fun _ _ _ _ => rfl) (caps_F h)
  have bl : blocks s.ch = chT (bsN w s) := (blocks_T s.ch).symm
  obtain ⟨r1, r2⟩ := append_subset.1 (show rdC w s ⊆ dN w s from subset_append_right ..)
  rw [bl] at F A m2 ⊢
  obtain ⟨b, hb, vw, _⟩ := view_true_tree (ok := fun _ => True) (pf := pfN w s) (b := 40) (view := cutTo 40 k.log) c TT (bitsN w) rfl (by decide)
    (fun n => ⟨_, _, told_of c (fun m => take_take ▸ TT (min m n)) fun j f _ p => by
      simp only [pfN, Bool.and_eq_true, beq_iff_eq] at p
      exact ⟨_, TT _, p.1.1, p.1.2 ▸ .refl _, fun i l => by rw [p.2, szN]; simp [l]⟩⟩) (lawN w) F A
    ⟨0, zero w.o, k, 5, _, _, .inl rfl, rfl, .sync .init (forall_mem_map.2 fun j mj => ⟨⟨trivial, fsub' r1 mj⟩, fun q a ma => by
      obtain ⟨ρ, u, z⟩ := mem_flatMap.1 ma; exact fsub' (fsub' r2 (mem_filter.1 (mem_filter.1 u).1).1) z⟩) ek, by rw [x, ← k5]; exact .head _, rfl, rfl, (pr _ m1).1⟩ m2 (congrArg _ m3)
  exact ⟨k, ek, v, b, hb, vw⟩
def wN : Wd Nat := ⟨kitL, (· ^^^ ·), fun a b => by simp [Nat.xor_assoc], fun _ _ => rfl⟩
def x4 (a b : W4) : W4 := ⟨a.a ^^^ b.a, a.b ^^^ b.b, a.c ^^^ b.c, a.d ^^^ b.d⟩
def wB : Wd W4 := ⟨kitB false, x4, fun a b => by simp [x4, UInt64.xor_assoc], fun n h => by
  show W4.toNat (numW n) = n
  rw [numW, show Int.toNat ((n : Int) % 2 ^ 256) = n by omega, W4.toNat_ofNat h]⟩
deriving instance ToExpr for ST
@[irreducible] def sN : ST Nat := eval% (story wN).getD {}
/-- words are numbers, under a hash that has collisions -/
theorem page_run : Gives wN sN := gives (t := eval% BT.of wN.k (dN wN sN)) (by decide +kernel)
-- the same test on 32-byte words under BLAKE3, evaluated
#guard (story wB).any fun s => good wB s (BT.of wB.k (dN wB s))
#print axioms page_run
end LedgerRules.Safe.PageSizes
