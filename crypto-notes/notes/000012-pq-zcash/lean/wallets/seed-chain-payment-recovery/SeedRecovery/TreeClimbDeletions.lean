import SeedRecovery.PageSizeInstance
/-! Ledger I, with the sizes of PageSizeInstance on a short chain: without one test of the parent's climb, or without the floor edit, an approved payment is mined and never credited. -/
namespace LedgerRules.Safe.PageSizes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
variable {W : Type} [DecidableEq W] (w : Wd W)
/-- showsT without test k. 1: the own nullifier; 2: one wtxid; 3: the climb ends at X -/
def showsOff (k : Nat) (y : ClT W) (R a b : W) : Option Nat := let o := w.o
  if a != zero o && b != zero o && y.c1.1.contains a && (k == 1 || y.c2.1.contains b) && (k == 2 || ClT.rt o y.c2 == ClT.rt o y.c1) && y.p3.length == 14 + PN.dH &&
    (k == 3 || (val o).climb DomainTagNumber.nd (y.mem o) y.p3 == R) then some (ofBits ((y.p3.drop 14).map (·.1))) else none
def bsOff (k : Nat) : Bs W (List (W × W)) (ClT W) := ⟨opnF w.o, showsOff w k⟩
theorem bsOff_zero : bsOff w 0 = bsT w.o PN 14 := rfl
/-- 1 to 3: a stranger's output on a key of the host's choice, with no ciphertext, serves as parent. 0: the true parent lies on another fork. -/
def attack (k : Nat) : Option (ST W) := do
  let o := w.o; let X := XN w; let dep (sd salt : Nat) (sl : List (Sl W)) : Ak W := { sd, salt, h := 2, sl, y := none, coin := salt, press := sd == 1 }
  let a := dep 1 11 (replicate 4 (void w)); let (p, s) ← go w (ST.idle {} 2) a; let i ← chg w a p
  let a := dep 1 14 (replicate 4 (void w)); let (p, s) ← go w s a; let c ← chg w a p
  let ad := X.adr o PN (au w 2) (vr w 2) jN; let fp := X.fp o ad.pk (X.hr o ad); let ht := X.ht o [w.n 1000, w.n 1001]
  let (r, s) ← go w s (dep 3 15 [.out fun psi => X.note o ad.pk fp (w.n 666) psi 40000 ht, void w, void w, void w])
  let (p, u) ← go w s (payN w 12 5 (.sp i.1 i.2) (fatN w) 300000)
  let tb := paths w (bsOf o u.ch); let n ← outN w (if k = 0 then p else r)
  let x ← tb.lookup (n.cm o); let z ← tb.lookup ((← outN w p).cm o)
  let g : ClT W := ⟨(if k = 3 then n.cm o :: z.q else x.q, x.p1), if k = 2 then (z.q, z.p1) else (if k = 3 then n.cm o :: z.q else x.q, x.p1), x.ef, x.chg, x.sd, x.m, x.t1, x.p2, x.p3⟩
  let ch := if k = 0 then (Ver.Pay.face o X (vr w 1) n.psi (fatN w : Pay W (ClT W))).2.2.1 else w.n 666
  let y : Pay W (ClT W) := .thin ad.pk (X.hr o ad) ch ⟨n.psi, ht, n.v, i.1, i.2.rcm, i.2.psi, 0, g⟩ [w.n 2000, w.n 2001]
  pure (← go w (if k = 0 then { s.idle 1 with prs := u.prs } else u) (payN w 13 6 (.sp c.1 c.2) y 40000) u.ch).2
variable (s : ST W)
def strand (k : Nat) : Bool := (mI s).any fun y => ((lsI w (bsOff w k) y.1).getD []).any fun a => !((XN w).Rec w.o PN HN (au w 2) (vr w 2) (blocks s.ch)).contains (.cr (lcr w.o (XN w) a jN y.2.1))
/-- clean calls, H1 over the weakened test, and a mined approval whose payment to a shown address is not credited; Decaps never errs (noFailN) -/
def Strands (k : Nat) : Prop := let D := dI w s; let B := bsOff w k
  NC w.o.H (zero w.o) D ∧ Safe.SeedWalletLaws.H1 w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC (· ∈ lI w s) (au w 1) (vr w 1) ∧
  ∃ q ev ls t i b, Mn w.o PN HN (XN w) B D (bcT w.o) (NN w).nfC (blocks s.ch) (au w 1) (vr w 1) q ev ls t i b ∧ ∃ a ∈ ls,
    (XN w).shw w.o PN (au w 2) (vr w 2) jN = some (lfp w.o (XN w) a) ∧ shwC w.o PN (XN w) (au w 2) (vr w 2) jN ⊆ D ∧ .cr (lcr w.o (XN w) a jN t) ∉ (XN w).Rec w.o PN HN (au w 2) (vr w 2) (blocks s.ch)
variable {w s}
theorem strands {k} {t : BT W} (g : (t.ok w.k (dI w s) && pressed w s (bsOff w k) && strand w s k) = true) : Strands w s k := by
  simp only [strand, Bool.and_eq_true, any_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at g
  obtain ⟨⟨g1, g2⟩, y, m, a, ma, e⟩ := g; obtain ⟨pr, G, sh⟩ := presses g2 (Subset.refl _); obtain ⟨m1, m2, m3⟩ := mI_ok m
  exact ⟨BT.nc g1, G, _, _, _, _, _, _, ⟨(pr _ m1).1, m2, congrArg _ m3⟩, a, ma, (pr _ m1).2 a ma, sh, e⟩
@[irreducible] def a0 : ST Nat := eval% (attack wN 0).getD {}
@[irreducible] def a1 : ST Nat := eval% (attack wN 1).getD {}
@[irreducible] def a2 : ST Nat := eval% (attack wN 2).getD {}
@[irreducible] def a3 : ST Nat := eval% (attack wN 3).getD {}
/-- every premise of funds_T holds, the device without test k strands a payment, and the full device refuses it -/
theorem climb_tree_falls : ∀ y ∈ [(1, a1), (2, a2), (3, a3)], Prem wN y.2 (dI wN y.2) ∧ Strands wN y.2 y.1 ∧ pressed wN y.2 (bsT wN.o PN 14) = false := by
  simp only [forall_mem_cons]
  exact ⟨⟨prem (by decide +kernel) (Subset.refl _), strands (t := eval% BT.of wN.k (dI wN a1)) (by decide +kernel), by decide +kernel⟩,
    ⟨prem (by decide +kernel) (Subset.refl _), strands (t := eval% BT.of wN.k (dI wN a2)) (by decide +kernel), by decide +kernel⟩,
    ⟨prem (by decide +kernel) (Subset.refl _), strands (t := eval% BT.of wN.k (dI wN a3)) (by decide +kernel), by decide +kernel⟩, nofun⟩
/-- the full device, on a chain that is valid but for the floor rows -/
theorem floor_tree_falls : valid wN a0 false = true ∧ valid wN a0 = false ∧ Strands wN a0 0 :=
  ⟨by decide +kernel, by decide +kernel, strands (t := eval% BT.of wN.k (dI wN a0)) (by decide +kernel)⟩
#print axioms climb_tree_falls
#print axioms floor_tree_falls
end LedgerRules.Safe.PageSizes
