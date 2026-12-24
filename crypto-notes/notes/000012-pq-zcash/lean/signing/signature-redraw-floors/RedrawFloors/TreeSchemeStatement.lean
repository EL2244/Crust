import RedrawFloors.RewindStatements
import Mathlib.Tactic.DeriveFintype
/-! # Statement of `TreeForgeBound`: TREE is sound in the late-redraw game -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-! ## The late-redraw game with the full Rewind -/
namespace Scheme
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable (sc : Scheme X Y M R0 R SK PK S)

/-- tab is the table: every pair ever answered, by Query or by Sample. -/
def winLateT (pk : PK) (signed : List M) : LateR X Y M S → (X → Y) → List (X × Y) → ℝ
  | .giveup, _, _ => 0
  | .out m s, f, _ => ind (m ∉ signed ∧ (sc.Ver pk m s).run f = true)
  | .query x k, f, tab => winLateT pk signed (k (f x)) f ((x, f x) :: tab)
  | .sample x k, f, tab =>
      (sc.μ x).E fun y => winLateT pk signed (k y) (Function.update f x y) ((x, y) :: tab)
  | .rewind x y k, f, tab =>
      if (x, y) ∈ tab then winLateT pk signed (k true) (Function.update f x y) tab
      else winLateT pk signed (k false) f tab
  | @LateR.coin _ _ _ _ _ _ L k, f, tab => L.E fun ω => winLateT pk signed (k ω) f tab

/-- The calls of Sign (and of Gen, in advT) enter the table too. -/
def winEarlyT (sk : SK) (pk : PK) (f : X → Y) : EarlyR X Y M S → List M → List (X × Y) → ℝ
  | .late a, signed, tab => sc.winLateT pk signed a f tab
  | .query x k, signed, tab => winEarlyT sk pk f (k (f x)) signed ((x, f x) :: tab)
  | .sign m k, signed, tab =>
      sc.coin.E fun r => winEarlyT sk pk f (k ((sc.Sign sk m r).run f)) (m :: signed)
        ((((sc.Sign sk m r).calls f).map fun x => (x, f x)) ++ tab)
  | @EarlyR.coin _ _ _ _ _ _ L k, signed, tab => L.E fun ω => winEarlyT sk pk f (k ω) signed tab

def advT (A : PK → EarlyR X Y M S) : ℝ :=
  sc.EW fun r0 f => sc.winEarlyT (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) []
    (((sc.Gen r0).calls f).map fun x => (x, f x))
end Scheme

/-! ## The scheme TREE(L, k, b): B = [b], K = [k], Y = the answers -/
namespace Tree

/-- Read the cells ad i, i in the list, then go on. -/
def rdL {X Y α ι : Type} (ad : ι → X) (k : (ι → Y) → Q X Y α) : List ι → (ι → Y) → Q X Y α
  | [], acc => k acc
  | i :: l, acc => .ask (ad i) fun y => rdL ad k l (Function.update acc i y)
def rd {X Y α ι : Type} [Fintype ι] [Nonempty Y] (ad : ι → X) (k : (ι → Y) → Q X Y α) : Q X Y α :=
  rdL ad k univ.toList fun _ => Classical.arbitrary Y

/-- a node is a word of length j, written as a word of length L with none from place j on -/
abbrev Node (L : ℕ) (B : Type) := Fin L → Option B
def pre {L : ℕ} {B : Type} (j : ℕ) (idx : Fin L → B) : Node L B :=
  fun i => if (i : ℕ) < j then some (idx i) else none
/-- (a, g, c) -/
abbrev Pos (B K : Type) := B × K × B

inductive Addr (L : ℕ) (B K Y M : Type)
  | c0 (z : Y) (u : Node L B) (p : Pos B K)
  | c1 (u : Node L B) (p : Pos B K) (x : Y)
  | c2 (u : Node L B) (pk : Pos B K → Y)
  | c3 (z : Y) (m : M)
  | c4 (R : Y) (idx : Fin L → B) (m : M)
  | c5 (z : Y) (m : M)

/-- d j is d_(j+1); p j is pk_(u_j) (p 0 is not used by Ver) -/
structure Sig (L : ℕ) (B K Y : Type) where
  R : Y
  idx : Fin L → B
  d : Fin L → K → B
  p : Fin L → Pos B K → Y
  x : Fin L → K → Y

variable {L : ℕ} {B K Y M : Type} [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M]

set_option synthInstance.maxSize 2000 in
instance : Fintype (Addr L B K Y M) := derive_fintype% _

/-- the cell whose value is the digest d_(j+1) -/
def dcell (m : M) (R : Y) (idx : Fin L → B) (p : Fin L → Pos B K → Y) (j : Fin L) : Addr L B K Y M :=
  if h : (j : ℕ) + 1 < L then .c2 (pre (j + 1) idx) (p ⟨j + 1, h⟩) else .c4 R idx m

def vcell (m : M) (s : Sig L B K Y) : Fin L × Option K → Addr L B K Y M
  | (j, none) => dcell m s.R s.idx s.p j
  | (j, some g) => .c1 (pre j s.idx) (s.idx j, g, s.d j g) (s.x j g)

/-- rI, rD read an answer as a word of [b]^L, [b]^k. -/
def TREE (M : Type) (rI : Y → Fin L → B) (rD : Y → K → B) :
    Scheme (Addr L B K Y M) Y M Y Unit Y (Pos B K → Y) (Sig L B K Y) where
  μ _ := Law.unif Y
  coin0 := Law.unif Y
  coin := Law.unif Unit
  Gen z := rd (fun p => .c0 z (fun _ => none) p) fun x =>
    rd (fun p => .c1 (fun _ => none) p (x p)) fun pk => .ret (z, pk)
  Sign z m _ := .ask (.c3 z m) fun R => .ask (.c5 z m) fun i =>
    rd (fun a : Fin L × Pos B K => .c0 z (pre a.1 (rI i)) a.2) fun x =>
    rd (fun a : Fin L × Pos B K => .c1 (pre a.1 (rI i)) a.2 (x a)) fun y =>
    rd (dcell m R (rI i) fun j p => y (j, p)) fun d =>
    .ret ⟨R, rI i, fun j => rD (d j), fun j p => y (j, p), fun j g => x (j, rI i j, g, rD (d j) g)⟩
  Ver pk m s := rd (vcell m s) fun y => .ret (decide (∀ j, rD (y (j, none)) = s.d j ∧
    ∀ g, y (j, some g) = (if (j : ℕ) = 0 then pk else s.p j) (s.idx j, g, s.d j g)))

/-- a uniform answer reads as a uniform word -/
def Balanced {D : Type} [Fintype D] (r : Y → D) : Prop :=
  ∀ d, ((Law.unif Y).E fun y => ind (r y = d)) = 1 / Fintype.card D

/-- Such readings exist when |D| divides |Y| (b a power of 2, n ≥ max(k, L) log b). -/
def BalancedExists : Prop := ∀ (Y D : Type) [Fintype Y] [Nonempty Y] [Fintype D],
  Fintype.card D ∣ Fintype.card Y → ∃ r : Y → D, Balanced r

/-- `TreeForgeBound`, used with |Y| = 2^n.  The bound holds in three games: full Rewind (advT),
Rewind to own samples (advR, the game of `KeySigLenFloor`), no Rewind (adv; plain forgers too). -/
def TreeForgeBound : Prop :=
  ∀ (L : ℕ) (B K Y M : Type) [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M]
    (rI : Y → Fin L → B) (rD : Y → K → B) (b k e r : ℕ),
    b = Fintype.card B → k = Fintype.card K → Balanced rI → Balanced rD →
    1 ≤ e → e < L → r = ⌈((L + k : ℕ) : ℝ) / e⌉₊ →
    (TREE M rI rD).Bounds (2 * k * b ^ 2) (L * (2 * k * b ^ 2 + 1) + 2) (L * (k + 1)) ∧
    (TREE M rI rD).DetQuery ∧
    (∀ z f ρ, (TREE M rI rD).Acc z f ρ f) ∧
    ∀ (qs T : ℕ) (err : ℝ), qs ≤ b ^ (L - e) →
      err = (T + L * (k + 1) : ℕ) * (2 / Fintype.card Y + (r / b : ℝ) ^ k) + 1 / (b : ℝ) ^ (k + 1) →
      (∀ A : _ → EarlyR _ _ _ _, (∀ pk, (A pk).Calls qs T) → (TREE M rI rD).advT A ≤ err ∧
        (TREE M rI rD).advR (TREE M rI rD).verPay A ≤ err) ∧
      ∀ A : _ → Early _ _ _ _, (∀ pk, (A pk).Calls qs T) → (TREE M rI rD).adv A ≤ err
end Tree
end PlainSigFloors
