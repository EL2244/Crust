/-! Symbolic model of the scan-stateless wallet layer: terms, keys, addresses, labels, notes, Build, the Dolev-Yao attacker.
Every hash/PRF call is a free constructor with its own tag (injective, disjoint ranges, one way). -/
namespace WalletSymbolic

inductive Tag
  | sk | ak | uw | vb | hk                                   -- from the seed
  | vs | vsd | l15 | fill | kr | pol | nk0 | nk | ow | iv | chg | ovk | dk | dt | sd   -- key chain
  | dv | bl | pk | sg | au                                   -- address: diversifier, blind, blinded owner, address tag, fingerprint
  | ad | adm | rcm | cm | pad | own | blo | mu | note | out | leaf | nf | mem   -- label, note, delivery
  | vv | hsalt | non | drho | drcm | dbl | flc | flo | fs | salt | lk     -- Build, Prove
  deriving DecidableEq, Repr

inductive Tm
  | nm (n : Nat)                 -- a name: fresh coins z, random d, a secret value or text
  | num (n : Nat)                -- public constant
  | seed (a : Nat)
  | pair (a b : Tm)
  | h (t : Tag) (x : Tm)
  | msk (m p : Tm)               -- m xor p
  | siv (k m : Tm)               -- SIV(k; ad, text), m = (ad, text)
  | ek (sd r : Tm)               -- DK Addr(sd, d, sg), r = (d, sg) or a scope
  | enc (e mu d r : Tm)          -- DK Enc(d, sg, ek, mu, ad), r = (sg, ad)
  deriving DecidableEq, Repr
open Tm
infixr:67 " ⊗ " => Tm.pair

/-! ## Keys -/
structure Acct where
  ros : Tm   -- t and the ak of the members
  uw : Tm    -- upgrade word
  vw : Tm    -- view bytes
  deriving DecidableEq
namespace Acct
def Z (A : Acct) : Tm := A.ros ⊗ A.uw ⊗ A.vw
def vs (A : Acct) : Tm := h .vs A.Z
def l15 (A : Acct) : Tm := h .l15 (h .vsd A.vs)
def fill (A : Acct) : Tm := h .fill A.vs
def pol (A : Acct) : Tm := h .pol (h .kr (A.ros ⊗ A.uw ⊗ A.l15 ⊗ A.fill))
def nk (A : Acct) : Tm := h .nk (h .nk0 A.vs ⊗ A.pol)
def ow (A : Acct) : Tm := h .ow (A.nk ⊗ A.pol)
def iv (A : Acct) : Tm := h .iv A.vs
def chg (A : Acct) : Tm := h .chg A.vs
def ovk (A : Acct) : Tm := h .ovk A.vs
end Acct
def dkOf (iv ow : Tm) : Tm := h .dk (iv ⊗ ow)
def dtOf (iv ow : Tm) : Tm := h .dt (iv ⊗ ow)
def sdOf (dt : Tm) : Tm := h .sd dt
def skOf (a : Nat) : Tm := h .sk (seed a)
def hkOf (a : Nat) : Tm := h .hk (seed a)
/-- the single account of seed a -/
def acct (a : Nat) : Acct := ⟨h .ak (skOf a), h .uw (seed a), h .vb (seed a)⟩

/-! ## Address -/
/-- bl = F(F(dk; bk, d); bl, ow); Tag.bl computes bk, Tag.blo computes bl (shared with own notes) -/
def bkOf (iv ow d : Tm) : Tm := h .bl (dkOf iv ow ⊗ d)
def blOf (iv ow d : Tm) : Tm := h .blo (bkOf iv ow d ⊗ ow)
def pkOf (ow bl : Tm) : Tm := h .pk (ow ⊗ bl)
def sgOf (dt d : Tm) : Tm := h .sg (dt ⊗ d)
/-- The KEM that delivers notes, DK in these comments. An address's key ek depends on the KEM seed sd and on one of two things.
For a diversified KEM it is the address's (d, sg). For wrapped ML-KEM (MK) it is a number, the address's class, which these files call its scope.
The map from addresses to classes is arbitrary. -/
class Sc where
  rr : Tm → Tm → Tm
  ok : ∀ dt d, rr dt d = d ⊗ sgOf dt d ∨ ∃ n, rr dt d = num n
/-- a diversified DK -/
@[reducible] def scDiv : Sc := ⟨fun dt d => d ⊗ sgOf dt d, fun _ _ => .inl rfl⟩
/-- MK with a sample scope map, g = 8 -/
@[reducible] def scMK : Sc := ⟨fun _ d => num (match d with | nm n | num n | h _ (_ ⊗ num n) => n % 8 | _ => 0), fun _ _ => .inr ⟨_, rfl⟩⟩
def ekOf [Sc] (dt d : Tm) : Tm := ek (sdOf dt) (Sc.rr dt d)
structure Addr where
  pk : Tm
  d : Tm
  sg : Tm
  e : Tm
  deriving DecidableEq
def Addr.body (A : Addr) : Tm := A.d ⊗ A.sg ⊗ A.e
def Addr.au (A : Addr) : Tm := h .au (A.pk ⊗ A.body)
def Addr.adr (A : Addr) : Tm := A.pk ⊗ A.au
def mkAddr [Sc] (ow iv d : Tm) : Addr := ⟨pkOf ow (blOf iv ow d), d, sgOf (dtOf iv ow) d, ekOf (dtOf iv ow) d⟩
def Acct.addr [Sc] (B : Acct) (d : Tm) : Addr := mkAddr B.ow B.iv d

/-! ## Label, note, leaf, nullifier -/
def adOf (nf N : Tm) (j : Nat) : Tm := h .ad (nf ⊗ N ⊗ num j)
def adMint (ctx : Tm) (mu : Nat) (N : Tm) : Tm := h .adm (ctx ⊗ num mu ⊗ N)
def rcmOf (k pk v rho : Tm) : Tm := h .rcm (k ⊗ pk ⊗ v ⊗ rho)
def cmRaw (v rho rcm pk : Tm) : Tm := h .cm (v ⊗ rho ⊗ rcm ⊗ pk)
def cmOf (k pk v rho : Tm) : Tm := cmRaw v rho (rcmOf k pk v rho) pk
def padOf (k cm : Tm) : Tm := h .pad (k ⊗ cm)
def hdrOf (k pk v rho : Tm) : Tm := msk v (padOf k (cmOf k pk v rho))
def memOf (k ad cm text : Tm) : Tm := siv (h .mem k) ((ad ⊗ cm) ⊗ text)
def lamOf (cm w : Tm) : Tm := h .leaf (cm ⊗ w)
def nfOf (nk rcm lam bl : Tm) : Tm := h .nf (nk ⊗ rcm ⊗ lam ⊗ bl)
def kOwn (chg ad : Tm) : Tm := h .own (chg ⊗ ad)
def blOwn (k ow : Tm) : Tm := h .blo (k ⊗ ow)
def pkOwn (chg ow ad : Tm) : Tm := pkOf ow (blOwn (kOwn chg ad) ow)
def muOf (ovk ad adr fs : Tm) : Tm := h .mu (ovk ⊗ ad ⊗ adr ⊗ fs)
def kNote (mu ad d pk : Tm) : Tm := h .note (mu ⊗ ad ⊗ d ⊗ pk)
def encOf (A : Addr) (mu ad : Tm) : Tm := enc A.e mu A.d (A.sg ⊗ ad)
def kPay (ovk : Tm) (A : Addr) (ad fs : Tm) : Tm := kNote (muOf ovk ad A.adr fs) ad A.d A.pk
def opad (ovk ad cm fs : Tm) : Tm := h .out (ovk ⊗ ad ⊗ cm ⊗ fs)

/-! ## Build -/
/-- a held note, as Scan returns it: note key, bl, value, rho, leaf words w (mode, amt and two further words) -/
structure Real where
  k : Tm
  bl : Tm
  v : Tm
  rho : Tm
  w : Tm
  deriving DecidableEq
def Real.nf (n : Real) (A : Acct) : Tm :=
  nfOf A.nk (rcmOf n.k (pkOf A.ow n.bl) n.v n.rho) (lamOf (cmOf n.k (pkOf A.ow n.bl) n.v n.rho) n.w) n.bl
def nonce (r : Tm) (i : Nat) : Tm := h .non (r ⊗ num i)
/-- (rho, rcm, bl) = F(chg; dum, ow, N, j) -/
def dumNf (A : Acct) (r : Tm) (i j : Nat) : Tm :=
  let x := A.chg ⊗ A.ow ⊗ nonce r i ⊗ num j
  nfOf A.nk (h .drcm x) (lamOf (cmRaw (num 0) (h .drho x) (h .drcm x) (pkOf A.ow (h .dbl x))) (num 0)) (h .dbl x)
def inNf (A : Acct) (r : Tm) (i j : Nat) : Option Real → Tm
  | some n => n.nf A
  | none => dumNf A r i j
inductive Out1
  | own (v text : Tm)
  | pay (A : Addr) (v text : Tm) (keep : Bool)
  deriving DecidableEq
/-- what request and chain fix for one cell: owners of the inputs, inputs, accounts whose keys make the outputs
(the wallet builds with b0 = a0, b1 = a1; the model is more general) -/
structure Plan where
  a0 : Acct
  a1 : Acct
  i0 : Option Real
  i1 : Option Real
  b0 : Acct
  b1 : Acct
  v0 : Tm
  o1 : Out1
  deriving DecidableEq
inductive Fld | nf0 | nf1 | cm0 | cm1 | N | hdr0 | hdr1 | c | out | mem
  deriving DecidableEq, Repr
def fsOf (r : Tm) (i : Nat) : Bool → Tm
  | true => num 0
  | false => h .fs (r ⊗ num i)
namespace Plan
variable (p : Plan) (r : Tm) (i : Nat)
def nf0 : Tm := inNf p.a0 r i 0 p.i0
def nf1 : Tm := inNf p.a1 r i 1 p.i1
def ad0 : Tm := adOf (p.nf0 r i) (nonce r i) 0
def ad1 : Tm := adOf (p.nf1 r i) (nonce r i) 1
def k0 : Tm := kOwn p.b0.chg (p.ad0 r i)
def pk0 : Tm := pkOwn p.b0.chg p.b0.ow (p.ad0 r i)
def k1 : Tm := match p.o1 with
  | .own _ _ => kOwn p.b1.chg (p.ad1 r i)
  | .pay A _ _ kp => kPay p.b1.ovk A (p.ad1 r i) (fsOf r i kp)
def pk1 : Tm := match p.o1 with
  | .own _ _ => pkOwn p.b1.chg p.b1.ow (p.ad1 r i)
  | .pay A _ _ _ => A.pk
def v1 : Tm := match p.o1 with | .own v _ => v | .pay _ v _ _ => v
def text : Tm := match p.o1 with | .own _ t => t | .pay _ _ t _ => t
def cm1 : Tm := cmOf (p.k1 r i) (p.pk1 r i) p.v1 (p.nf1 r i)
/-- the ten effecting fields of cell i -/
def fld : Fld → Tm
  | .nf0 => p.nf0 r i
  | .nf1 => p.nf1 r i
  | .cm0 => cmOf (p.k0 r i) (p.pk0 r i) p.v0 (p.nf0 r i)
  | .cm1 => p.cm1 r i
  | .N => nonce r i
  | .hdr0 => hdrOf (p.k0 r i) (p.pk0 r i) p.v0 (p.nf0 r i)
  | .hdr1 => hdrOf (p.k1 r i) (p.pk1 r i) p.v1 (p.nf1 r i)
  | .c => match p.o1 with
    | .own _ _ => h .flc (r ⊗ num i)
    | .pay A _ _ kp => encOf A (muOf p.b1.ovk (p.ad1 r i) A.adr (fsOf r i kp)) (p.ad1 r i)
  | .out => match p.o1 with
    | .own _ _ => h .flo (r ⊗ num i)
    | .pay A _ _ kp => msk A.adr (opad p.b1.ovk (p.ad1 r i) (p.cm1 r i) (fsOf r i kp))
  | .mem => memOf (p.k1 r i) (p.ad1 r i) (p.cm1 r i) p.text
end Plan
def hedgedSalt (z hk V : Tm) : Tm := h .hsalt (z ⊗ hk ⊗ V)

/-! ## Attacker -/
/-- w : PadLeak holds if a mask also yields its pad to whoever has the plaintext. -/
abbrev PadLeak := Prop
inductive D (w : PadLeak) (K : Tm → Prop) : Tm → Prop
  | ax {t} : K t → D w K t
  | num n : D w K (num n)
  | pair {a b} : D w K a → D w K b → D w K (a ⊗ b)
  | h t {x} : D w K x → D w K (h t x)
  | msk {a b} : D w K a → D w K b → D w K (msk a b)
  | siv {a b} : D w K a → D w K b → D w K (siv a b)
  | ek {a b} : D w K a → D w K b → D w K (ek a b)
  | enc {a b c d} : D w K a → D w K b → D w K c → D w K d → D w K (enc a b c d)
  | fst {a b} : D w K (a ⊗ b) → D w K a
  | snd {a b} : D w K (a ⊗ b) → D w K b
  | unm {m p} : D w K (msk m p) → D w K p → D w K m
  | unp {m p} : w → D w K (msk m p) → D w K m → D w K p
  | uns {k m} : D w K (siv k m) → D w K k → D w K m
  | dec {s r mu d q} : D w K (enc (ek s r) mu d q) → D w K s → D w K mu      -- sd alone decodes mu
  | lab {e mu d q} : D w K (enc e mu d q) → D w K mu → D w K d

theorem D.cut {w K K' t} (hk : ∀ s, K s → D w K' s) (d : D w K t) : D w K' t := by
  induction d with
  | ax a => exact hk _ a
  | num n => exact .num n
  | pair _ _ a b => exact .pair a b
  | h t _ a => exact .h t a
  | msk _ _ a b => exact .msk a b
  | siv _ _ a b => exact .siv a b
  | ek _ _ a b => exact .ek a b
  | enc _ _ _ _ a b c d => exact .enc a b c d
  | fst _ a => exact .fst a
  | snd _ a => exact .snd a
  | unm _ _ a b => exact .unm a b
  | unp x _ _ a b => exact .unp x a b
  | uns _ _ a b => exact .uns a b
  | dec _ _ a b => exact .dec a b
  | lab _ _ a b => exact .lab a b

/-- Ideal of a policy H (H t = atom or hash value t is withheld). First component: Bad; second: Locked (an ek with a bad sd). -/
def B (w : PadLeak) (H : Tm → Prop) : Tm → Prop × Prop
  | nm n => (H (nm n), False)
  | Tm.num _ => (False, False)
  | seed a => (H (seed a), False)
  | Tm.pair a b => ((B w H a).1 ∨ (B w H b).1, False)
  | Tm.h t x => ((B w H x).1 ∧ H (Tm.h t x), False)
  | Tm.msk m p => (((B w H m).1 ∧ ¬ (B w H p).1) ∨ (w ∧ (B w H p).1 ∧ ¬ (B w H m).1), False)
  | Tm.siv k m => (¬ (B w H k).1 ∧ (B w H m).1, False)
  | Tm.ek s _ => (False, (B w H s).1)
  | Tm.enc e mu d _ => ((¬ (B w H mu).1 ∧ (B w H d).1) ∨ ((B w H mu).1 ∧ ¬ (B w H e).2), False)
def Bad (w : PadLeak) (H : Tm → Prop) (t : Tm) : Prop := (B w H t).1
def Locked (w : PadLeak) (H : Tm → Prop) (t : Tm) : Prop := (B w H t).2
section
variable {w : PadLeak} {H : Tm → Prop}
@[simp] theorem bad_nm {n} : Bad w H (nm n) = H (nm n) := rfl
@[simp] theorem bad_num {n} : Bad w H (num n) = False := rfl
@[simp] theorem bad_seed {n} : Bad w H (seed n) = H (seed n) := rfl
@[simp] theorem bad_pair {a b} : Bad w H (a ⊗ b) = (Bad w H a ∨ Bad w H b) := rfl
@[simp] theorem bad_h {t x} : Bad w H (h t x) = (Bad w H x ∧ H (h t x)) := rfl
@[simp] theorem bad_msk {m p} : Bad w H (msk m p) = ((Bad w H m ∧ ¬ Bad w H p) ∨ (w ∧ Bad w H p ∧ ¬ Bad w H m)) := rfl
@[simp] theorem bad_siv {k m} : Bad w H (siv k m) = (¬ Bad w H k ∧ Bad w H m) := rfl
@[simp] theorem bad_ek {s r} : Bad w H (ek s r) = False := rfl
@[simp] theorem bad_enc {e mu d q} : Bad w H (enc e mu d q) = ((¬ Bad w H mu ∧ Bad w H d) ∨ (Bad w H mu ∧ ¬ Locked w H e)) := rfl
@[simp] theorem locked_ek {s r} : Locked w H (ek s r) = Bad w H s := rfl

/-- the co-ideal is closed under the attacker, for every policy H -/
theorem closed {K : Tm → Prop} (hk : ∀ t, K t → ¬ Bad w H t) {t} (d : D w K t) : ¬ Bad w H t := by
  induction d <;> first | (apply hk; assumption) | (simp_all; done) | grind [bad_enc, bad_pair, bad_msk, bad_ek, locked_ek, bad_siv]
end
end WalletSymbolic
