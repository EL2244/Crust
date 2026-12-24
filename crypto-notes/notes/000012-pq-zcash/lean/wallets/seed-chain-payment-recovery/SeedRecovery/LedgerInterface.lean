import SeedRecovery.WalletDefinition
import LedgerRules.SafeNode
import LedgerRules.SafeDevice
/-! What the wallet's theorems take from the ledger and from Base, as two structures; the calls that must not collide. -/
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List
variable {W β γ : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (B : Bs W β γ) (D : List (Call W))
structure Law : Prop where
  on : ∀ i, X.off i = false
  xor : ∀ a k, X.xor (X.xor a k) k = a
  un : ∀ n : Nat, n < 2 ^ 256 → X.un (o.num n) = n
  len : ∀ ek m, X.ok ek = true → (X.enc ek m).1.length = X.len
  flag : X.flag X.par = true
  max : P.MAX.toNat < 2 ^ 56
/-- Decaps errs on key seed s and coin m -/
def Fails (s : W × W) (m : W) : Prop := ¬ (X.dec s (X.enc (X.ek s) m).1 = (X.enc (X.ek s) m).2 ∧ X.re s (X.enc (X.ek s) m).1 = true)
/-- a run of the ledger's device under any dials and authority; au is its authority word -/
def DRun (au : W) (q : SReq W) : Prop := ∃ (P' : Par) (Hs' : Hist) (N' : Slot o P' Hs') (Au' : Auth), ∃ chk sd out,
  P'.Ok ∧ ChainCircuits.sign o P' Au' chk sd q = some out ∧ devC N'.sc (Au'.au o sd) q ⊆ D ∧ Au'.au o sd = au
def At (ch : List (List (Body W))) (t i : Nat) (b : Body W) : Prop := ∃ l, ch[t]? = some l ∧ l[i]? = some b
def fsts (b : Body W) : List W := b.pairs.map (·.1)
/-- the calls behind a nullifier key -/
def mkC (k : PK W) (n : Note W) : List (Call W) := [(DomainTagNumber.ow, [k.au, k.bl]), (DomainTagNumber.mk, [k.nk, k.hd o, n.rcm, n.psi])]
/-- ch: the bodies of a valid chain, by block; ins t i: the notes that body (t, i) spends; nfC: the calls of Nf; Sg: signatures passed -/
structure Facts (Sg : W × W → Prop) (nfC : W → U → List (Call W)) (ch : List (List (Body W))) (ins : Nat → Nat → List (Note W)) : Prop where
  hd : ∀ {t i b au q}, At ch t i b → DRun o D au q → q.hd.m o P = b.m o P → q.hd = b.toHd
  len : ∀ {t i b}, At ch t i b → b.pairs.length = b.n.toNat ∧ b.leaves.Nodup
  out : ∀ {t i b au q r x n}, At ch t i b → DRun o D au q → q.hd = b.toHd → q.lo = 0 → q.cells[r]? = some x → n ∈ outsOfCell x →
    (n.cm o, n.psi) ∈ (b.pairs.drop (r * x.blinds.length)).take x.blinds.length ∧ n.v ≤ P.MAX ∧ noteC o n ⊆ D
  all : ∀ {t i b au q n}, At ch t i b → DRun o D au q → q.hd = b.toHd → q.lo = 0 → q.cells.length = b.As.length → noteC o n ⊆ D →
    n.cm o ∈ fsts b → n ∈ q.acts false
  fee : ∀ {t i b au q n}, At ch t i b → DRun o D au q → q.hd = b.toHd → q.chg o P = some n → b.cmF = (atFee n b.fee.toNat).cm o ∧ n.v ≤ P.MAX
  inp : ∀ {t i b au q}, At ch t i b → DRun o D au q → q.hd = b.toHd → q.lo = 0 → q.cells.length = b.As.length → q.acts true = ins t i
  life : ∀ {t i b au q lim}, At ch t i b → DRun o D au q → q.hd = b.toHd → Ver.ends P q lim = true → t ≤ lim
  sig : ∀ {t i b k n e}, At ch t i b → mkC o k n ⊆ D → nfC (k.mkk o P n) e ⊆ D → Hs.Nf (val o) (k.mkk o P n) e ∈ fsts b →
    ∃ m, Sg (k.au, m) ∧ ∀ au q, DRun o D au q → q.tau = none → q.msg o P = m → q.hd = b.toHd
  shows : ∀ {t i b k n}, At ch t i b → n ∈ ins t i → openC o k n ⊆ D → n.pk = k.pk o P →
    Hs.Nf (val o) (k.mkk o P n) b.x ∈ fsts b ∧ nfC (k.mkk o P n) b.x ⊆ D
  born : ∀ {t i b t' i' b' n}, At ch t i b → n ∈ ins t i → At ch t' i' b' → n.cm o ∈ b'.leaves → t' < t
  burn : ∀ {t i b t' i' b' k n e}, At ch t i b → At ch t' i' b' → openC o k n ⊆ D → n.pk = k.pk o P → n.cm o ∈ b'.leaves →
    nfC (k.mkk o P n) e ⊆ D → Hs.Nf (val o) (k.mkk o P n) e ∈ fsts b → n ∈ ins t i
  once : ∀ {t i b t' i' b' n}, At ch t i b → At ch t' i' b' → noteC o n ⊆ D → n.cm o ∈ b.leaves → n.cm o ∈ b'.leaves → t = t' ∧ i = i'
  spend : ∀ {t i b t' i' b' n}, At ch t i b → At ch t' i' b' → n ∈ ins t i → n ∈ ins t' i' → t = t' ∧ i = i'
/-- the calls of the two tests of B -/
structure BC (W β γ : Type) where
  opn : β → SReq W → W → List (Call W)
  shows : γ → List (Call W)
/-- rt h: the root of the first h blocks -/
structure Base (bc : BC W β γ) (ch : List (List (Body W))) (rt : Nat → W) : Prop where
  bind : ∀ {t i b au q e R}, At ch t i b → DRun o D au q → q.hd = b.toHd → q.lo = 0 → q.cells.length = b.As.length → B.opn e q R = true →
    bc.opn e q R ⊆ D → ∃ h ≤ t, R = rt h
  climb : ∀ {g h x y t}, B.shows g (rt h) x y = some t → bc.shows g ⊆ D → t < h ∧ ∃ i b, At ch t i b ∧ x ∈ fsts b ∧ y ∈ fsts b
/-- the calls under a note on a link -/
def lnkC (pk fp ch psi : W) (v : U) (ht : W) : List (Call W) := noteC o (X.note o pk fp ch psi v ht) ++
  [(DomainTagNumber.rcm, [o.H tsd (X.sdIn o (X.kk o ch psi) fp v ht), psi]), (tsd, X.sdIn o (X.kk o ch psi) fp v ht), (tk, [X.par, ch, psi])]
def payC (bc : BC W β γ) (nfC : W → U → List (Call W)) (au vr : W) (n : Note W) (y : Pay W γ) : List (Call W) := let f := Ver.Pay.face o X vr n.psi y
  (tfp, [X.par, f.1, f.2.1]) :: lnkC o X f.1 (X.fp o f.1 f.2.1) f.2.2.1 n.psi n.v (X.ht o f.2.2.2) ++ match y with
  | .fat s _ _ => [(thr, X.hrIn s)]
  | .thin pk hr ch y _ => let m : Note W := ⟨zero o, y.psi', y.rcm, 0⟩
    lnkC o X pk (X.fp o pk hr) ch y.psi y.v y.ht ++ mkC o (pakV o au vr y.j) m ++ nfC ((pakV o au vr y.j).mkk o P m) y.e ++ bc.shows y.g
def chkC (bc : BC W β γ) (nfC : W → U → List (Call W)) (au vr : W) (q : SReq W) (ev : Evd W β γ) : List (Call W) :=
  bc.opn ev.b q ev.X ++ (q.cells.zip ev.ys).flatMap fun a => a.2.toList.flatMap fun y => (outsOfCell a.1).flatMap (payC o P X bc nfC au vr · y)
/-- a press: the ledger's device ran, Check passed with lines ls -/
structure Press (bc : BC W β γ) (nfC : W → U → List (Call W)) (au vr : W) (q : SReq W) (ev : Evd W β γ) (ls : List (Line W)) : Prop where
  run : DRun o D au q
  chk : X.check o P Hs B au vr q ev = some ls
  calls : chkC o P X bc nfC au vr q ev ⊆ D
/-- H1: each message signed under au is a press -/
def H1 (bc : BC W β γ) (nfC : W → U → List (Call W)) (Sg : W × W → Prop) (au vr : W) : Prop :=
  ∀ m, Sg (au, m) → ∃ q ev ls, Press o P Hs X B D bc nfC au vr q ev ls ∧ q.tau = none ∧ q.msg o P = m
/-- the calls of SHOW -/
def shwC (au vr : W) (j : Nat) : List (Call W) := [(tfp, [X.par, pkJ o P au vr j, X.hr o (X.adr o P au vr j)]), (thr, X.hrIn (X.adr o P au vr j))]
end LedgerRules.Safe.SeedWalletLaws
