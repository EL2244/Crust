import RedrawFloors.ChainTreeStatement
import RedrawFloors.AnytimeGame
/-! # Statement of Proposition 23 (ii) and (iii): fixed queries, and a single slot -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (rdL Node pre Balanced)
variable {L h w c : ℕ} {K K' C V Y M : Type} [Fintype K] [Fintype K'] [Fintype V] [Inhabited V]
  [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty C]

/-- Read a fixed set of cells, and test the answers. -/
def check {X : Type} (S : Finset X) (ok : (X → Y) → Prop) : Q X Y Bool :=
  rdL id (fun y => .ret (decide (ok y))) S.toList fun _ => Classical.arbitrary Y

/-- The cells at which the listed values val are tested, and the test. -/
def cells (M : Type) (S : Finset (Pos L h w c K K')) (val : Pos L h w c K K' → V) :
    Finset (Cell L h w c K K' V M) := S.image fun p => .node p (inp default val p)
def Fits (rV : Y → V) (S : Finset (Pos L h w c K K')) (val : Pos L h w c K K' → V)
    (y : Cell L h w c K K' V M → Y) : Prop := ∀ p ∈ S, val p = rV (y (.node p (inp default val p)))

/-- lst x lists, by places in C, exactly the chain positions at and above those that enc x opens. -/
def Lists (enc : V → K → Fin (w + 1)) (lst : V → C → K × Fin (w + 1)) : Prop :=
  ∀ x g i, (enc x g).rev ≤ i ↔ ∃ a, lst x a = (g, i)

variable (rV : Y → V) (rI : Y → Idx L h) (rD : Y → K' → Word c) (enc : V → K → Fin (w + 1))
  (lst : V → C → K × Fin (w + 1))

/-! ## (ii) Fixed queries -/

/-- The values of one level: on the chains, at the siblings, and on the Merkle path. -/
abbrev Lev (h : ℕ) (C V : Type) := (C → V) × (Fin h → V) × (Fin (h + 1) → V)
/-- The values of the bottom key: secrets, siblings, Merkle paths and the root. -/
abbrev Bot (c : ℕ) (K' V : Type) := (K' → V) × (K' → Fin c → V) × (K' → Fin (c + 1) → V) × V
abbrev SigF (L h c : ℕ) (C K' V : Type) := V × Idx L h × (K' → Word c) × Bot c K' V × (Fin L → Lev h C V)

def listing (R : V) (idx : Idx L h) (d : K' → Word c) (val : Pos L h w c K K' → V) : SigF L h c C K' V :=
  (R, idx, d, (fun g => val (.fs idx g (d g)), fun g i => val (.fm idx g i.succ (sib i (d g))),
      fun g i => val (.fm idx g i (cut i (d g))), val (.fr idx)),
    fun j => (fun a => val (.ch (pre j idx) (idx j) (lst (val (root (j + 1) idx)) a).1
        (lst (val (root (j + 1) idx)) a).2),
      fun i => val (.mt (pre j idx) i.succ (sib i (idx j))), fun i => val (.mt (pre j idx) i (cut i (idx j)))))

/-- The listed values of slot s, which signs r, by position. -/
def lev (r : V) (s : Word h) (x : Lev h C V) : Pos L h w c K K' → V
  | .ch _ _ g i => x.1 (Function.invFun (lst r) (g, i))
  | .mt _ i n => if n = cut i s then x.2.2 i else Fin.cases default x.2.1 i
  | _ => default
def bot (d : K' → Word c) (x : Bot c K' V) : Pos L h w c K K' → V
  | .fs _ g _ => x.1 g
  | .fm _ g i n => if n = cut i (d g) then x.2.2.1 g i else Fin.cases default (x.2.1 g) i
  | .fr _ => x.2.2.2
  | _ => default
/-- The listed root at level j. -/
def top (s : SigF L h c C K' V) (j : ℕ) : V := if hj : j < L then (s.2.2.2.2 ⟨j, hj⟩).2.2 0 else s.2.2.2.1.2.2.2

def CHAINF (M : Type) : Scheme (Cell L h w c K K' V M) Y M Y Unit V V (SigF L h c C K' V) where
  μ _ := Law.unif Y
  coin0 := Law.unif Y
  coin := Law.unif Unit
  Gen := gen rV
  Sign z m _ := sign rV rI rD (listing lst) z m
  Ver pk m := fun s@(R, idx, d, b, x) =>
    check ({.dig R idx m} ∪ cells M (fpath idx d) (bot d b) ∪ univ.biUnion fun j : Fin L =>
        cells M (path (pre j idx) (idx j) (enc (top s (j + 1)))) (lev lst (top s (j + 1)) (idx j) (x j)))
      fun y => rD (y (.dig R idx m)) = d ∧ Fits rV (fpath idx d) (bot d b) y ∧ top s 0 = pk ∧ ∀ j : Fin L,
        Fits rV (path (pre j idx) (idx j) (enc (top s (j + 1)))) (lev lst (top s (j + 1)) (idx j) (x j)) y

def ChainFixedBound : Prop :=
  ∀ (L h w c : ℕ) (K K' C V Y M : Type) [Fintype K] [Fintype K'] [Fintype C] [Nonempty C] [Fintype V]
    [Inhabited V] [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M] (rV : Y → V) (rI : Y → Idx L h)
    (rD : Y → K' → Word c) (enc : V → K → Fin (w + 1)) (lst : V → C → K × Fin (w + 1)) (D r k k' v : ℕ),
    Shape rV rI rD enc D r → Lists enc lst →
    k = Fintype.card K → k' = Fintype.card K' → v = verCost L h c k' D →
    (CHAINF rV rI rD enc lst M).Bounds (nodeCost h w k) (3 + L * nodeCost h w k + keyCost c k') v ∧
    (CHAINF rV rI rD enc lst M).DetQuery ∧
    Fintype.card (SigF L h c C K' V) = Fintype.card V ^ (2 + k' * (2 * c + 2) + L * (Fintype.card C + 2 * h + 1))
      * 2 ^ (h * L + c * k') ∧
    (∀ z f ρ, (CHAINF rV rI rD enc lst M).Acc z f ρ f) ∧
    ∀ qs ≤ (2 ^ h) ^ (L - 1), (CHAINF rV rI rD enc lst M).ForgeBound qs
      fun T => (T + v : ℕ) * (2 / Fintype.card V) + 1 / Fintype.card V

/-- With depths that add up to at most D, a list of |K| + D places is enough. -/
def ListsExist : Prop :=
  ∀ (w D : ℕ) (K C V : Type) [Fintype K] [Nonempty K] [Fintype C] (enc : V → K → Fin (w + 1)),
    (∀ x, ∑ g, (enc x g : ℕ) ≤ D) → Fintype.card K + D ≤ Fintype.card C →
    ∃ lst : V → C → K × Fin (w + 1), Lists enc lst

/-- At least half of the depth vectors that add up to k fit on chains of w steps, once 2 k ≤ 2 ^ w, so V has an anti encoding by such vectors when 2 |V| ≤ C(2k − 1, k). -/
def SumKShort : Prop :=
  ∀ (k w : ℕ) (V : Type) [Fintype V], 2 * k ≤ 2 ^ w → 2 * Fintype.card V ≤ (2 * k - 1).choose k →
    ∃ enc : V → Fin k → Fin (w + 1), Anti enc ∧ ∀ x, ∑ g, (enc x g : ℕ) = k

/-! ## (iii) One signature: a node with a single slot, whose leaf is the key -/

abbrev Cell1 (w : ℕ) (K V M : Type) := Cell 1 0 w 0 K Empty V M
/-- The node, its slot and its index. -/
abbrev u0 : Node 1 (Word 0) := fun _ => none
abbrev s0 : Word 0 := fun _ => false
abbrev i0 : Idx 1 0 := fun _ => s0

def chains : Finset (Pos 1 0 w 0 K Empty) := univ.image fun a : K × Fin (w + 1) => .ch u0 s0 a.1 a.2

/-- Read the salt and the digest, build the chains, and output. -/
def sign1 {S : Type} (out : V → V → (Pos 1 0 w 0 K Empty → V) → S) (z : V) (m : M) : Q (Cell1 w K V M) Y S :=
  .ask (.salt z m) fun R => .ask (.dig (rV R) i0 m) fun d =>
    ev rV z chains default fun val => .ret (out (rV R) (rV d) val)

def SLOT (M : Type) : Scheme (Cell1 w K V M) Y M Y Unit V V (V × (K → V)) where
  μ _ := Law.unif Y
  coin0 := Law.unif Y
  coin := Law.unif Unit
  Gen := gen rV
  Sign z m _ := sign1 rV (fun R d val => (R, fun g => val (.ch u0 s0 g (enc d g).rev))) z m
  Ver pk m s := .ask (.dig s.1 i0 m) fun d =>
    ev rV default (path u0 s0 (enc (rV d))) (put (s.2, default)) fun val =>
      .ret (decide (val (.mt u0 0 s0) = pk))

def SLOTF (M : Type) : Scheme (Cell1 w K V M) Y M Y Unit V V (V × V × (C → V)) where
  μ _ := Law.unif Y
  coin0 := Law.unif Y
  coin := Law.unif Unit
  Gen := gen rV
  Sign z m _ := sign1 rV (fun R d val => (R, d, fun a => val (.ch u0 s0 (lst d a).1 (lst d a).2))) z m
  Ver pk m := fun (R, d, x) =>
    check ({.dig R i0 m} ∪ cells M (path u0 s0 (enc d)) (lev lst d s0 (x, default, fun _ => pk)))
      fun y => rV (y (.dig R i0 m)) = d ∧ Fits rV (path u0 s0 (enc d)) (lev lst d s0 (x, default, fun _ => pk)) y

def SlotForgeBound : Prop :=
  ∀ (w : ℕ) (K V Y M : Type) [Fintype K] [Fintype V] [Inhabited V] [Nontrivial V]
    [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M] (rV : Y → V) (enc : V → K → Fin (w + 1)) (D k : ℕ),
    Balanced rV → Anti enc → (∀ x, ∑ g, (enc x g : ℕ) ≤ D) → k = Fintype.card K →
    ((SLOT rV enc M).Bounds (k * (w + 1) + 2) (k * (w + 1) + 2) (D + 2) ∧
      (∀ z f ρ, (SLOT rV enc M).Acc z f ρ f) ∧
      ((SLOT rV enc M).ForgeBound 1 fun T => (T + (D + 2) : ℕ) * (2 / Fintype.card V)) ∧
      (SLOT rV enc M).AnyBound 1 fun T => (T + (D + 2) : ℕ) * (2 / Fintype.card V)) ∧
    (∀ (C : Type) [Nonempty C] (lst : V → C → K × Fin (w + 1)), Lists enc lst →
      (SLOTF rV enc lst M).Bounds (k * (w + 1) + 2) (k * (w + 1) + 2) (D + 2) ∧
      (SLOTF rV enc lst M).DetQuery ∧
      (∀ z f ρ, (SLOTF rV enc lst M).Acc z f ρ f) ∧
      ((SLOTF rV enc lst M).ForgeBound 1 fun T => (T + (D + 2) : ℕ) * (2 / Fintype.card V)) ∧
      (SLOTF rV enc lst M).AnyBound 1 fun T => (T + (D + 2) : ℕ) * (2 / Fintype.card V))
end Chain
end PlainSigFloors
