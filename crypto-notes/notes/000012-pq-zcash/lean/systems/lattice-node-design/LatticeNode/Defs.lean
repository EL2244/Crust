import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals
/-! Ideal fact system: shared definitions. -/
namespace LatticeNode
open Polynomial

inductive Tag
  | st | op | ep | ec | leaf | node | ch | mint | msg | ed | x (k : Nat)
  | kd | kn | pol | ow | pk | pad | cm | mk | nf (r : Nat) | th
  | sp | ou | fs | fo | D | dg | fee | bd
  deriving DecidableEq

/-- One run: an arbitrary hash, the set Q of pairs used by anyone, no collision on Q. -/
structure Env (F : Type) [Field F] where
  H : Tag → List F → F
  Q : Tag → List F → Prop
  nocoll : ∀ t x t' x', Q t x → Q t' x' → H t x = H t' x' → t = t' ∧ x = x'
  cast : ∀ a b : Nat, a < 2^253 → b < 2^253 → (a : F) = (b : F) → a = b
  Named : F → F[X] → Prop
  named_fn : ∀ nm S S', Named nm S → Named nm S' → S = S'
  /-- alg, key digest, policy digest ak named by the signature, message word -/
  Sig : F → F → F → F → Prop
  /-- epoch length in blocks -/
  EL : Nat
  EL_pos : 0 < EL

variable {F : Type} [Field F]

def Env.Hs (E : Env F) (t : Tag) (x : List F) (y : F) : Prop := E.Q t x ∧ E.H t x = y

theorem Env.Hs.inj {E : Env F} {t t' x x' y} (h : E.Hs t x y) (h' : E.Hs t' x' y) :
    t = t' ∧ x = x' := E.nocoll _ _ _ _ h.1 h'.1 (h.2.trans h'.2.symm)
theorem Env.Hs.fn {E : Env F} {t x y y'} (h : E.Hs t x y) (h' : E.Hs t x y') : y = y' :=
  h.2.symm.trans h'.2

def MAXM : Nat := 2100000000000000

/-- What the ledger half needs from history. The evidence half defines the anchor chain and
instantiates: Inc j y P = y lies in an index-j chunk ticked below position P;
Out j y = y lies in no index-j chunk of the whole chain. With both True, facts are the local checks only. -/
structure Hist (F : Type) where
  Inc : Nat → F → Nat → Prop
  Out : Nat → F → Prop

variable {E : Env F}

def Env.nfv (E : Env F) (mk : F) (e : Nat) : F := E.H (.nf (e % 4)) [mk, ((e - e % 4 : Nat) : F)]
def Env.Nf (E : Env F) (mk : F) (e : Nat) (y : F) : Prop :=
  E.Hs (.nf (e % 4)) [mk, ((e - e % 4 : Nat) : F)] y

structure Note (F : Type) where
  (rcm nk ak bl psi ow pk cm mky : F)
  (v e0 : Nat)

def Env.NoteOK (E : Env F) (n : Note F) : Prop :=
  E.Hs .ow [n.ak, n.nk] n.ow ∧ E.Hs .pk [n.ow, n.bl] n.pk ∧
  E.Hs .cm [n.rcm, n.pk, (n.v : F), n.psi] n.cm ∧
  E.Hs .mk [n.rcm + n.bl, n.nk, n.cm, (n.e0 : F)] n.mky ∧ n.v ≤ MAXM

/-- the chain-free part of a spend (what the Act step itself checks) -/
def Env.SpendLoc (E : Env F) (a tg0 tg1 : F) (x : Nat) (n : Note F) (dl : Nat) : Prop :=
  E.NoteOK n ∧ (∃ th th0, E.Hs .th [th0, (dl : F)] th ∧ E.Hs .sp [th, n.mky, n.ak, (n.v : F)] a) ∧
  x < 2^32 ∧ x ≤ dl ∧ dl < 2^64 ∧ E.Nf n.mky (x / E.EL) tg0 ∧ E.Nf n.mky (x / E.EL + 1) tg1 ∧
  n.e0 ≤ x / E.EL

def Env.SpendRel (E : Env F) (C : Hist F) (P : Nat) (a tg0 tg1 : F) (x : Nat) (n : Note F) (dl : Nat) : Prop :=
  E.SpendLoc a tg0 tg1 x n dl ∧ C.Inc n.e0 n.cm P ∧
  ∀ j, n.e0 ≤ j → j + 2 ≤ x / E.EL → C.Out j (E.nfv n.mky j)

def Env.OutRel (E : Env F) (a cm pad au : F) (v : Nat) : Prop :=
  ∃ th th' rcm pk, E.Hs .pad [th', au] pad /- th' = th in the circuit; not needed -/ ∧ E.Hs .cm [rcm, pk, (v : F), pad] cm ∧
    E.Hs .ou [th, cm, au, (v : F)] a ∧ v ≤ MAXM

/-- xw is the version's expiry word; the deadline word is xw plus a ranged gap -/
def Env.FeeRel (E : Env F) (a cmF au : F) (fee cap w : Nat) (xw : F) : Prop :=
  ∃ th rcm pk fo, (∃ g : Nat, g < 2^64 ∧ E.Hs .fo [rcm, pk, (cap : F), xw + g] fo) ∧
    E.Hs .fs [th, fo, au, (w : F)] a ∧
    E.Hs .cm [rcm, pk, ((w - fee : Nat) : F), a] cmF ∧ fee ≤ cap ∧ cap ≤ w ∧ w ≤ MAXM

def Env.KPath (E : Env F) (kr : F) (i : Nat) (kd : F) : Prop :=
  ∃ l1 l2 : List F, E.Hs .kn l1 kr ∧ E.Hs .kn l2 (l1.getD (i / 4) 0) ∧ l2.getD (i % 4) 0 = kd

/-- what a finished OK chain shows; uw is the upgrade word -/
def Env.Approved (E : Env F) (ak msg : F) : Prop :=
  ∃ (alg kr uw : F) (I : Finset Nat), I.Nonempty ∧ E.Hs .pol [alg, (I.card : F), kr, uw] ak ∧
    ∀ i ∈ I, i < 16 ∧ ∃ kd, kd ≠ 0 ∧ E.KPath kr i kd ∧ E.Sig alg kd ak msg

inductive Kind | sp | ou | fs deriving DecidableEq
def Kind.tag : Kind → Tag | .sp => .sp | .ou => .ou | .fs => .fs
structure Opn (F : Type) where
  k : Kind
  (th id au v : F)
def Opn.val (o : Opn F) : F := if o.k = .sp then o.v else - o.v
def Env.Opens (E : Env F) (a : F) (o : Opn F) : Prop := E.Hs o.k.tag [o.th, o.id, o.au, o.v] a

/-- k links of the list chain over the words L 0, L 1, .. starting from d0 -/
inductive Env.DCh (E : Env F) (d0 : F) (L : Nat → F) : Nat → F → Prop
  | zero : Env.DCh E d0 L 0 d0
  | succ {k d d'} : Env.DCh E d0 L k d → E.Hs .D [d, L (3*k), L (3*k+1), L (3*k+2)] d' →
      Env.DCh E d0 L (k+1) d'

def maskOf (s : Finset Nat) : Nat := ∑ i ∈ s, 2^i

/-- one executed part: positions, com, flo, signed message -/
structure Prt (F : Type) where
  s : Finset Nat
  (com flo msg : F)

def Env.PrtOK (E : Env F) (m : F) (L : Nat → F) (o : Nat → Opn F) (q : Prt F) : Prop :=
  E.Hs .msg [m, (maskOf q.s : F), q.com, q.flo] q.msg ∧
  ∀ i ∈ q.s, E.Opens (L i) (o i) ∧ E.Approved (o i).au q.msg

/-- the positions 0..n1-1 are partitioned into signed masks, and the values add to vb -/
def Env.BundleRel (E : Env F) (m : F) (L : Nat → F) (n1 : Nat) (vb : F) : Prop :=
  ∃ (o : Nat → Opn F) (Ps : Multiset (Prt F)), (∑ i ∈ Finset.range n1, (o i).val) = vb ∧
    (Ps.map (fun q => q.s.val)).sum = (Finset.range n1).val ∧ ∀ q ∈ Ps, E.PrtOK m L o q

def Env.SpendFact (E : Env F) (C : Hist F) (P : Nat) (r : F) : Prop :=
  ∃ a tg0 tg1 x n dl, E.Hs .dg [a, tg0, tg1, ((x : Nat) : F)] r ∧ E.SpendRel C P a tg0 tg1 x n dl
def Env.OutFact (E : Env F) (r : F) : Prop :=
  ∃ a cm pad xw au v, E.Hs .dg [a, cm, pad, xw] r ∧ E.OutRel a cm pad au v
def Env.FeeFact (E : Env F) (r : F) : Prop :=
  ∃ a cmF xw au fee cap w, E.Hs .fee [a, ((fee : Nat) : F), cmF, xw] r ∧ E.FeeRel a cmF au fee cap w xw
def Env.BundleFact (E : Env F) (r : F) : Prop :=
  ∃ m D vb, ∃ n1 : Nat, E.Hs .bd [m, D, vb, (n1 : F)] r ∧ n1 ≤ 244 ∧
    (∃ L, E.DCh 0 L ((n1 + 2) / 3) D) ∧ ∀ L, E.DCh 0 L ((n1 + 2) / 3) D → E.BundleRel m L n1 vb
def Env.FreeFact (E : Env F) (r : F) : Prop := E.OutFact r ∨ E.FeeFact r ∨ E.BundleFact r
/-- target of the fact-root theorem: a derivable stamp (a, S), a canonical at P, and S.eval r = 0 give Fact -/
def Env.Fact (E : Env F) (C : Hist F) (P : Nat) (r : F) : Prop := E.SpendFact C P r ∨ E.FreeFact r

end LatticeNode
