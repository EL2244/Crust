import SeedRecovery.LedgerInterface
import SignedFloor.FloorSafety
/-! The ledger with native extra leaves (IX): the witnessed chain OkX, its layout by blocks, the extra-leaf rule IX, the pin rule Pin, call lists. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- Fam.Ok with a third kind of leaf (ex h, tag tlx), and the node facts that the wallet uses -/
structure Fam.OkY (F : Fam o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (lv : List (List W)) (vs : List (View W)) (Z : List (WB W))
    (M : List (Nat × Mk W)) (ex : Nat → List W) : Prop where
  body : ∀ z ∈ Z, F.B Sg D z ∧ Anch o P Hs lv vs z
  run : ∃ s, Run o P Hs vs s
  actsT : actsT vs = Z.flatMap fun z => z.b.pairs.map (z.t, z.b.x.toNat, ·)
  leaf : ∀ h l, lv[h]? = some l → ∀ y, y ∈ l → (∃ z ∈ Z, z.t = h ∧ y ∈ z.b.leaves) ∨ (∃ n, (h, n) ∈ M ∧ n.cm o = y) ∨ y ∈ ex h
  extra : ∀ h < lv.length, ∀ y ∈ ex h, Tag o D tlx y
  mint : ∀ m ∈ M, cmC o m.2.k m.2.psi m.2.v ∈ D ∧ m.2.b = m.1 / P.E ∧ m.2.v ≤ P.MAX ∧ Tag o D DomainTagNumber.mt m.2.psi
  mintN : (M.map (·.2.psi)).Nodup
  sorted : Z.Pairwise fun y z => y.t ≤ z.t
  coins : Z.Pairwise fun y z => y.b.coin ≠ 0 → y.b.coin ≠ z.b.coin
  tree : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ D
  file : ∀ z ∈ Z, (F.N z.t).fileC vs ⊆ D
  till : ∀ z ∈ Z, z.b.till = 0 ∨ z.t ≤ z.b.till.toNat
  age : ∀ z ∈ Z, z.t / P.E ≤ z.b.x.toNat + 1
structure Fam.OkX (F : Fam o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (lv : List (List W)) (vs : List (View W)) (Z : List (WB W))
    (M : List (Nat × Mk W)) (ex : Nat → List W) : Prop extends F.OkY Sg D lv vs Z M ex where
  has : ∀ z ∈ Z, ∃ l, lv[z.t]? = some l ∧ z.b.leaves ⊆ l
  hasX : ∀ h l, lv[h]? = some l → ex h ⊆ l
  room : lv.length < 2 ^ P.dH ∧ ∀ l ∈ lv, l.length ≤ 2 ^ P.dI
namespace SeedWalletLaws
/-- witnessed bodies by block, oldest first -/
def Lay (ZB : List (List (WB W))) : Prop := ∀ (t : Nat) (l : List (WB W)), ZB[t]? = some l → ∀ z ∈ l, z.t = t
def chOf (ZB : List (List (WB W))) : List (List (Body W)) := ZB.map (·.map (·.b))
def insOfZ (F : Fam o P Hs) (ZB : List (List (WB W))) (t i : Nat) : List (Note W) := (((ZB.getD t [])[i]?).map fun z => (F.mv z).ins).getD []
variable (o) (Pt : Nat → Par)
/-- H_head by block; Pt t: the dials at height t -/
def heads (bk : List (Bk W)) : List W := bk.zipIdx.map fun y => y.1.head o (Pt y.2)
def unitHs (u : Nat) (bk : List (Bk W)) (h : Nat) : List W := ((heads o Pt bk).take (h + 1)).drop (h + 1 - u)
/-- the extra leaf of block h (IX) -/
def exX (u : Nat) (ix ln : Nat → W) (bk : List (Bk W)) (h : Nat) : List W :=
  if (h + 1) % u = 0 then [lxOf o (ix h) (ln h) (unitHs o Pt u bk h)] else []
def wtxC (P : Par) (y : Body W × W) : List (Call W) := (DomainTagNumber.wtx, y.1.wtxIn o P y.2) :: (trC o DomainTagNumber.wt (y.1.cellW o P) ++
  (chunks P.C y.1.As.length y.1.pairs).map fun l => (DomainTagNumber.wc, l.flatMap fun g => [g.1, g.2]))
def headC (P : Par) (B : Bk W) : List (Call W) :=
  (DomainTagNumber.wh, [(val o).pk (.ofNat (B.ws o P).length) (.ofNat B.ms.length) (.ofNat B.nl) 0, tree o DomainTagNumber.wb (B.ws o P ++ B.ms)]) ::
    (trC o DomainTagNumber.wb (B.ws o P ++ B.ms) ++ B.bs.flatMap (wtxC o P))
/-- the node's calls for headers and lx -/
def ixC (u : Nat) (ix ln : Nat → W) (bk : List (Bk W)) : List (Call W) := bk.zipIdx.flatMap fun y =>
  headC o (Pt y.2) y.1 ++ if (y.2 + 1) % u = 0 then [(tlx, ix y.2 :: ln y.2 :: unitHs o Pt u bk y.2)] else []
variable {o}
/-- a valid chain with extra leaves: OkX with the leaves of IX; bk are its blocks as the headers commit them -/
structure IX (F : Fam o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (lv : List (List W)) (vs : List (View W)) (ZB : List (List (WB W)))
    (M : List (Nat × Mk W)) (u : Nat) (ix ln : Nat → W) (bk : List (Bk W)) : Prop where
  ok : F.OkX Sg D lv vs ZB.flatten M (exX o F.at' u ix ln bk)
  lay : Lay ZB
  bs : bk.map (·.bs.map (·.1)) = chOf ZB
  len : lv.length = bk.length
  u0 : 0 < u
  size : ∀ B ∈ bk, B.bs.length < 2 ^ 64 ∧ B.ms.length < 2 ^ 64 ∧ B.nl < 2 ^ 64
  calls : ixC o F.at' u ix ln bk ⊆ D
variable (o P)
def rtOf (lv : List (List W)) (h : Nat) : W := rt2 o P (lv.take h)
/-- the device's calls -/
def clC (y : Cl W) : List (Call W) := let w := o.H DomainTagNumber.wtx (y.f ++ [Cl.rt o y.c1])
  [y.c1, y.c2].flatMap (fun c => (DomainTagNumber.wc, c.1.flatMap fun g => [g.1, g.2]) :: climbC o DomainTagNumber.wt (cellW o c.1) c.2) ++
  [(DomainTagNumber.wtx, y.f ++ [Cl.rt o y.c1]), (DomainTagNumber.wh, [(val o).pk (.ofNat y.nw.toNat) (.ofNat y.nm.toNat) (.ofNat y.nl.toNat) 0, (val o).climb DomainTagNumber.wb w y.p]),
   (tlx, y.ix :: y.ln :: y.hs)] ++ climbC o DomainTagNumber.wb w y.p ++ climbC o DomainTagNumber.nd (lxOf o y.ix y.ln y.hs) y.q
def opnFC (e : List (W × W)) (_ : SReq W) (R : W) : List (Call W) := e.flatMap fun y => [(DomainTagNumber.fl, [y.1, R]), (DomainTagNumber.r, [o.H DomainTagNumber.fl [y.1, R], y.2])]
def pinC (e : W × W × U × W × W) (R : W) : List (Call W) :=
  [(tpin, [e.1, e.2.1, ancOf (val o) P e.2.2.1 R e.2.2.2.1 e.2.2.2.2]), ancC o e.2.2.1 R e.2.2.2.1 e.2.2.2.2]
def bsF (off : Nat → Bool) (u : Nat) : Bs W (List (W × W)) (Cl W) := ⟨opnF o, showsX o P off u⟩
def bcF : BC W (List (W × W)) (Cl W) := ⟨opnFC o, clC o⟩
def bsP (off : Nat → Bool) (u : Nat) : Bs W (W × W × U × W × W) (Cl W) := ⟨opnP o P, showsX o P off u⟩
def bcP : BC W (W × W × U × W × W) (Cl W) := ⟨fun e _ R => pinC o P e R, clC o⟩
/-- Pin, on the signed lane word: a plain lane digest (0, or a call under another tag), or flags f with back f = some k and the node's own
    anchor of length expiry - k, at most the height -/
def Pin (D : List (Call W)) (back : W → Option Nat) (lv : List (List W)) (z : WB W) : Prop :=
  z.b.lane = zero o ∨ (∃ t, t ≠ tpin ∧ Tag o D t z.b.lane) ∨ ∃ e : W × W × U × W × W, ∃ k, back e.2.1 = some k ∧ k ≤ z.b.till.toNat ∧ z.b.till.toNat - k ≤ z.t ∧
    let R := rtOf o P lv (z.b.till.toNat - k); z.b.lane = pinW o e.1 e.2.1 (ancOf (val o) P e.2.2.1 R e.2.2.2.1 e.2.2.2.2) ∧ pinC o P e R ⊆ D
end SeedWalletLaws
end LedgerRules.Safe
