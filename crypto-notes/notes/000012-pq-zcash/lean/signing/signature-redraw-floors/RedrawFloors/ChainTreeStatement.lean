import RedrawFloors.TreeSchemeStatement
/-! # Statement of Proposition 23: the chain tree and its one-time slot

L levels, arity 2^h, chains K of w steps, and a bottom key with groups K' of 2^c secrets.
V holds the values, and Y the oracle's answers, which are read as values, indices and digests. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- A bound err T on every late forger with qs signatures and T queries, in all three games. -/
def Scheme.ForgeBound {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (qs : ℕ) (err : ℕ → ℝ) : Prop :=
  ∀ T, (∀ A : PK → EarlyR X Y M S, (∀ pk, (A pk).Calls qs T) →
      sc.advT A ≤ err T ∧ sc.advR sc.verPay A ≤ err T) ∧
    ∀ A : PK → Early X Y M S, (∀ pk, (A pk).Calls qs T) → sc.adv A ≤ err T

namespace Chain
open Tree (rdL Node pre Balanced)

abbrev Word (h : ℕ) := Fin h → Bool
abbrev Idx (L h : ℕ) := Fin L → Word h
/-- The first i bits of s, then zeros: the ancestor at depth i of the Merkle leaf s. -/
def cut {h : ℕ} (i : ℕ) (s : Word h) : Word h := fun j => if (j : ℕ) < i then s j else false
/-- The sibling, at depth i + 1, of the ancestor of s. -/
def sib {h : ℕ} (i : Fin h) (s : Word h) : Word h := Function.update (cut i s) i (!s i)

/-- ch: height i on chain g of slot s of node u (0 is the secret, w the end).  mt: depth i in the Merkle
tree of u (h is a slot's leaf).  fs, fm, fr: a secret, a Merkle node and the root of a bottom key. -/
inductive Pos (L h w c : ℕ) (K K' : Type)
  | ch (u : Node L (Word h)) (s : Word h) (g : K) (i : Fin (w + 1))
  | mt (u : Node L (Word h)) (i : Fin (h + 1)) (n : Word h)
  | fs (idx : Idx L h) (g : K') (n : Word c)
  | fm (idx : Idx L h) (g : K') (i : Fin (c + 1)) (n : Word c)
  | fr (idx : Idx L h)

inductive Inp (K K' V : Type)
  | one (x : V)
  | two (x y : V)
  | ends (x : K → V)
  | roots (x : K' → V)

inductive Cell (L h w c : ℕ) (K K' V M : Type)
  | node (p : Pos L h w c K K') (x : Inp K K' V)
  | salt (z : V) (m : M)
  | ix (z : V) (m : M)
  | dig (R : V) (idx : Idx L h) (m : M)

variable {L h w c : ℕ} {K K' C V Y M α : Type} [Fintype K] [Fintype K'] [Fintype V] [Inhabited V]
  [Fintype Y] [Nonempty Y] [Fintype M]

set_option synthInstance.maxSize 2000 in
instance : Fintype (Pos L h w c K K') := derive_fintype% _
instance : Fintype (Inp K K' V) := derive_fintype% _
set_option synthInstance.maxSize 2000 in
instance : Fintype (Cell L h w c K K' V M) := derive_fintype% _

/-- What is hashed at a position, from the seed z and the values below. -/
def inp (z : V) (val : Pos L h w c K K' → V) : Pos L h w c K K' → Inp K K' V
  | .ch u s g i => .one (Fin.cases z (fun i => val (.ch u s g i.castSucc)) i)
  | .mt u i n => Fin.lastCases (.ends fun g => val (.ch u n g (Fin.last w)))
      (fun i => .two (val (.mt u i.succ (Function.update n i false)))
        (val (.mt u i.succ (Function.update n i true)))) i
  | .fs _ _ _ => .one z
  | .fm idx g i n => Fin.lastCases (.one (val (.fs idx g n)))
      (fun i => .two (val (.fm idx g i.succ (Function.update n i false)))
        (val (.fm idx g i.succ (Function.update n i true)))) i
  | .fr idx => .roots fun g => val (.fm idx g 0 fun _ => false)

/-- Inputs have lower rank. -/
def rank : Pos L h w c K K' → ℕ
  | .ch _ _ _ i => i
  | .mt _ i _ => w + 1 + (h - i)
  | .fs _ _ _ => 0
  | .fm _ _ i _ => 1 + (c - i)
  | .fr _ => c + 2

/-- Hash at each position of the list in turn, and record the value. -/
def evL (rV : Y → V) (z : V) (k : (Pos L h w c K K' → V) → Q (Cell L h w c K K' V M) Y α) :
    List (Pos L h w c K K') → (Pos L h w c K K' → V) → Q (Cell L h w c K K' V M) Y α
  | [], val => k val
  | p :: l, val => .ask (.node p (inp z val p)) fun y => evL rV z k l (Function.update val p (rV y))
/-- Hash at each position of S, from the bottom up, starting from the values val. -/
def ev (rV : Y → V) (z : V) (S : Finset (Pos L h w c K K')) (val : Pos L h w c K K' → V)
    (k : (Pos L h w c K K' → V) → Q (Cell L h w c K K' V M) Y α) : Q (Cell L h w c K K' V M) Y α :=
  evL rV z k (S.toList.mergeSort fun p q => rank p ≤ rank q) val

/-- All positions of the node u. -/
def tree (u : Node L (Word h)) : Finset (Pos L h w c K K') :=
  univ.image (fun a : Word h × K × Fin (w + 1) => .ch u a.1 a.2.1 a.2.2) ∪
    univ.image fun a : Fin (h + 1) × Word h => .mt u a.1 (cut a.1 a.2)
/-- All positions of the bottom key at idx. -/
def fors (idx : Idx L h) : Finset (Pos L h w c K K') :=
  univ.image (fun a : K' × Word c => .fs idx a.1 a.2) ∪
    univ.image (fun a : K' × Fin (c + 1) × Word c => .fm idx a.1 a.2.1 (cut a.2.1 a.2.2)) ∪ {.fr idx}
/-- The positions above the values that slot s opens at depths e, up to the root of u.
Depth e is height (e g).rev = w - e g. -/
def path (u : Node L (Word h)) (s : Word h) (e : K → Fin (w + 1)) : Finset (Pos L h w c K K') :=
  (univ.filter fun a : K × Fin (w + 1) => (e a.1).rev < a.2).image (fun a => .ch u s a.1 a.2) ∪
    univ.image fun i : Fin (h + 1) => .mt u i (cut i s)
/-- The positions above the secrets that the digest d opens. -/
def fpath (idx : Idx L h) (d : K' → Word c) : Finset (Pos L h w c K K') :=
  univ.image (fun a : K' × Fin (c + 1) => .fm idx a.1 a.2 (cut a.2 (d a.1))) ∪ {.fr idx}
/-- The root of the node at level j on the path idx, and of the bottom key for j = L. -/
def root (j : ℕ) (idx : Idx L h) : Pos L h w c K K' :=
  if j < L then .mt (pre j idx) 0 fun _ => false else .fr idx

/-- No depth vector lies below another. -/
def Anti (enc : V → K → Fin (w + 1)) : Prop := ∀ x y, (∀ g, enc x g ≤ enc y g) → x = y

variable (rV : Y → V) (rI : Y → Idx L h) (rD : Y → K' → Word c) (enc : V → K → Fin (w + 1))

def gen (z : Y) : Q (Cell L h w c K K' V M) Y (V × V) :=
  ev rV (rV z) (tree fun _ => none) default fun val => .ret (rV z, val (.mt (fun _ => none) 0 fun _ => false))

/-- Read the salt, the index and the digest, build the L nodes and the bottom key, and output. -/
def sign {S : Type} (out : V → Idx L h → (K' → Word c) → (Pos L h w c K K' → V) → S) (z : V) (m : M) :
    Q (Cell L h w c K K' V M) Y S :=
  .ask (.salt z m) fun R => .ask (.ix z m) fun i => .ask (.dig (rV R) (rI i) m) fun d =>
    ev rV z (univ.biUnion (fun j : Fin L => tree (pre j (rI i))) ∪ fors (rI i)) default fun val =>
      .ret (out (rV R) (rI i) (rD d) val)

/-! ## (i) The adaptive verifier -/

/-- Salt, index, opened secrets and their siblings, and for each level chain values and siblings. -/
abbrev Sig (L h c : ℕ) (K K' V : Type) :=
  V × Idx L h × ((K' → V) × (K' → Fin c → V)) × (Fin L → (K → V) × (Fin h → V))

def opening (R : V) (idx : Idx L h) (d : K' → Word c) (val : Pos L h w c K K' → V) : Sig L h c K K' V :=
  (R, idx, (fun g => val (.fs idx g (d g)), fun g i => val (.fm idx g i.succ (sib i (d g)))),
    fun j => (fun g => val (.ch (pre j idx) (idx j) g (enc (val (root (j + 1) idx)) g).rev),
      fun i => val (.mt (pre j idx) i.succ (sib i (idx j)))))

/-- The verifier's starting values: a chain holds its opened value, and a depth its sibling. -/
def put (x : (K → V) × (Fin h → V)) : Pos L h w c K K' → V
  | .ch _ _ g _ => x.1 g
  | .mt _ i _ => Fin.cases default x.2 i
  | _ => default
def putF (x : (K' → V) × (K' → Fin c → V)) : Pos L h w c K K' → V
  | .fs _ g _ => x.1 g
  | .fm _ g i _ => Fin.cases default (x.2 g) i
  | _ => default

/-- From the root r at level j, compute the roots above, and compare the top one with pk. -/
def climb (pk : V) (idx : Idx L h) (x : Fin L → (K → V) × (Fin h → V)) :
    ℕ → V → Q (Cell L h w c K K' V M) Y Bool
  | 0, r => .ret (decide (r = pk))
  | j + 1, r => if hj : j < L then
      ev rV default (path (pre j idx) (idx ⟨j, hj⟩) (enc r)) (put (x ⟨j, hj⟩)) fun val =>
        climb pk idx x j (val (root j idx))
    else .ret false

def CHAIN (M : Type) : Scheme (Cell L h w c K K' V M) Y M Y Unit V V (Sig L h c K K' V) where
  μ _ := Law.unif Y
  coin0 := Law.unif Y
  coin := Law.unif Unit
  Gen := gen rV
  Sign z m _ := sign rV rI rD (opening enc) z m
  Ver pk m s := .ask (.dig s.1 s.2.1 m) fun d =>
    ev rV default (fpath s.2.1 (rD d)) (putF s.2.2.1) fun val =>
      climb rV enc pk s.2.1 s.2.2.2 L (val (.fr s.2.1))

/-- Queries to build a node and a bottom key, and of a verifier whose depths add up to at most D. -/
def nodeCost (h w k : ℕ) : ℕ := 2 ^ h * (k * (w + 1) + 2)
def keyCost (c k' : ℕ) : ℕ := 3 * k' * 2 ^ c + 1
def verCost (L h c k' D : ℕ) : ℕ := 2 + k' * (c + 1) + L * (D + h + 1)

/-- The conditions on the shape: values are guessed, a bottom key with r digests is covered, and an
index gets more than r messages, each with probability at most 1 / |V|. -/
structure Shape (D r : ℕ) : Prop where
  val : Balanced rV
  idx : Balanced rI
  dig : Balanced rD
  anti : Anti enc
  depth : ∀ x, ∑ g, (enc x g : ℕ) ≤ D
  level : 1 ≤ L
  cover : Fintype.card V * r ^ Fintype.card K' ≤ (2 ^ c) ^ Fintype.card K'
  load : Fintype.card V * (2 ^ h) ^ L ≤ (2 ^ h) ^ r

def ChainForgeBound : Prop :=
  ∀ (L h w c : ℕ) (K K' V Y M : Type) [Fintype K] [Fintype K'] [Fintype V] [Inhabited V] [Fintype Y]
    [Nonempty Y] [Fintype M] [Nonempty M] (rV : Y → V) (rI : Y → Idx L h) (rD : Y → K' → Word c)
    (enc : V → K → Fin (w + 1)) (D r k k' v : ℕ),
    Shape rV rI rD enc D r → k = Fintype.card K → k' = Fintype.card K' → v = verCost L h c k' D →
    (CHAIN rV rI rD enc M).Bounds (nodeCost h w k) (3 + L * nodeCost h w k + keyCost c k') v ∧
    Fintype.card (Sig L h c K K' V)
      = Fintype.card V ^ (1 + k' * (c + 1) + L * (k + h)) * 2 ^ (h * L) ∧
    (∀ z f ρ, (CHAIN rV rI rD enc M).Acc z f ρ f) ∧
    ∀ qs ≤ (2 ^ h) ^ (L - 1), (CHAIN rV rI rD enc M).ForgeBound qs
      fun T => (T + v : ℕ) * (2 / Fintype.card V) + 1 / Fintype.card V

/-- When |V| (|K| w + 1) ≤ (w + 1)^|K|, a largest set of depth vectors with a constant sum holds |V| of them. -/
def ConstSumExists : Prop :=
  ∀ (w : ℕ) (K V : Type) [Fintype K] [Fintype V],
    Fintype.card V * (Fintype.card K * w + 1) ≤ (w + 1) ^ Fintype.card K →
    ∃ (enc : V → K → Fin (w + 1)) (D : ℕ), Anti enc ∧ ∀ x, ∑ g, (enc x g : ℕ) = D
end Chain
end PlainSigFloors
