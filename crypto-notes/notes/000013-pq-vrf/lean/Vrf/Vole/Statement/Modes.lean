import Vrf.Vole.Statement.Trees
/-! # The proof system on random oracles

One family of points serves all hashed forms: each constructor is an oracle of its own. A form is a choice of trees (lean, or one
tree), of challenges (digests, or a running transcript) and of coins (from the witness, from a key of their own, or fresh). -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget
variable {S : Shape} (R : Rel S.K S.Wit S.Pad)

/-- The types of a hashed form. N addresses the inner nodes and NO is what one gives. A counter passes with chance num/den. -/
structure Space where
  (Salt Sent D N NO Tops Tag Key : Type) (counters num den : ℕ)
  [finSalt : Fintype Salt] [finSent : Fintype Sent] [finD : Fintype D] [finNO : Fintype NO] [finTops : Fintype Tops]
  [finKey : Fintype Key] [neSalt : Nonempty Salt] [neSent : Nonempty Sent] [neD : Nonempty D] [neNO : Nonempty NO]
  [neTops : Nonempty Tops] [neKey : Nonempty Key] [pos : NeZero den]
  /-- What the hash of a label covers of the commitments: nothing, or all. -/
  tag : S.Leaves S.Com → Tag
  /-- The first digest and derived coins also hash the statement. -/
  binds : Bool
attribute [instance] Space.finSalt Space.finSent Space.finD Space.finNO Space.finTops Space.finKey Space.neSalt Space.neSent
  Space.neD Space.neNO Space.neTops Space.neKey Space.pos
variable {R} (X : Space (S := S))
variable (R) in
inductive Pt
  | salt (s : R.St) (r : X.Sent)
  | coins (s : Option R.St) (σ : X.Salt) (δ : Bits S.Label)
  | keyed (κ : X.Key) (s : R.St)
  | node (σ : X.Salt) (p : X.N) (s : S.Seed)
  | leaf (σ : X.Salt) (i : Fin S.τ) (j : Idx (S.n i)) (s : S.Seed)
  | label (σ : X.Salt) (t : X.Tag) (e : S.E) (l : Bits S.Label)
  | first (s : Option R.St) (σ : X.Salt) (f : S.First) (m : R.M0)
  | second (h : X.D) (α β : Fin S.ln → S.K) (m : R.Msg)
  | next (k : Fin (R.more + 1)) (h : X.D) (m : R.Msg)
  | third (h : X.D) (a : Fin S.dm → S.K) (a0 : S.K)
  | one (h : X.D)
  | ask (k : Fin (R.more + 1)) (h : X.D)
  | chi (h : X.D)
  | grind (h : X.D) (i : Fin X.counters)
  | delta (h : X.D) (i : Fin X.counters)
variable {X}
abbrev Pt.Ans : Pt R X → Type
  | .salt .. => X.Salt
  | .coins .. | .keyed .. => X.Tops × (S.Mask → Bits S.Spare)
  | .node .. => X.NO
  | .leaf _ i .. => S.Tape i
  | .label .. => Bits S.Mask
  | .first .. | .second .. | .next .. | .third .. => X.D
  | .one _ => R.Mat × R.Ch
  | .ask .. => R.Ch
  | .chi _ => R.NH → S.K
  | .grind .. => Fin X.den
  | .delta .. => S.Chal
instance (z : Pt R X) : Fintype z.Ans := by cases z <;> infer_instance
instance (z : Pt R X) : Nonempty z.Ans := by cases z <;> infer_instance
/-- All answers are uniform. -/
def Pt.law (z : Pt R X) : PMF z.Ans := unif z.Ans
abbrev Run (X : Space (S := S)) (R : Rel S.K S.Wit S.Pad) := Prog (Pt R X) Pt.Ans
def at' (z : Pt R X) : Run X R z.Ans := call z

/-- A counter passes if one hash falls below num, and a second hash gives the challenge. -/
def lastCall (h : X.D) (i : Fin X.counters) : Run X R (Option S.Chal) := do
  if (← at' (.grind h i)).val < X.num then some <$> at' (.delta h i) else pure none
variable (R X)
/-- Each message is hashed with the digest before it. The statement enters through the salt or the first digest. -/
def digests : Chain R (Pt.Ans (R := R) (X := X)) X.Salt S.First where
  D := X.D
  counters := X.counters
  first s σ f m := at' (.first (if X.binds then some s else none) σ f m)
  one h := at' (.one h)
  second h α β m := at' (.second h α β m)
  ask k h := at' (.ask (Fin.ofNat _ k) h)
  next k h m := at' (.next (Fin.ofNat _ k) h m)
  chi h := at' (.chi h)
  third h a a0 := at' (.third h a a0)
  last := lastCall
/-- A whole transcript. -/
abbrev Script (Salt : Type) := (R.St × Salt × S.First × R.M0) × Option ((Fin S.ln → S.K) × (Fin S.ln → S.K) × R.Msg) ×
  (Fin (R.more + 1) → Option R.Msg) × Option ((Fin S.dm → S.K) × S.K)
/-- Each challenge is a hash of the statement and all messages so far, which e writes one to one into D. -/
def running (e : Script R X.Salt ↪ X.D) : Chain R (Pt.Ans (R := R) (X := X)) X.Salt S.First where
  D := Script R X.Salt
  counters := X.counters
  first s σ f m := pure ((s, σ, f, m), none, fun _ => none, none)
  one h := at' (.one (e h))
  second h α β m := pure (h.1, some (α, β, m), h.2.2)
  ask k h := at' (.ask (Fin.ofNat _ k) (e h))
  next k h m := pure (h.1, h.2.1, Function.update h.2.2.1 (Fin.ofNat _ k) (some m), h.2.2.2)
  chi h := at' (.chi (e h))
  third h a a0 := pure (h.1, h.2.1, h.2.2.1, some (a, a0))
  last h := lastCall (e h)

/-- The coins are a hash of the salt and the cut witness, or of the statement under a key, or fresh with a fresh part of the salt. -/
inductive Coins (Key Sent : Type) | derived (r : Sent) | keyed (r : Sent) (κ : Key) | fresh
/-- The salt is a hash of the statement and the sent part, or those two themselves, or the sent part alone, written by e. -/
inductive Salting (St Sent Salt : Type) | hashed | direct (e : St × Sent ↪ Salt) | bare (e : Sent ↪ Salt)
variable {R X}
def hashed (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (e : X.Tops ≃ T.Tops) (C : Chain R (Pt.Ans (R := R) (X := X)) X.Salt S.First)
    (sa : Salting R.St X.Sent X.Salt) (co : Coins X.Key X.Sent) : Ops R (Pt R X) Pt.Ans where
  Salt := X.Salt
  Sent := X.Sent
  T := T
  C := C
  nonce := match co with | .derived r | .keyed r _ => pure r | .fresh => sample (unif _)
  salt s r := match sa with | .hashed => at' (.salt s r) | .direct e => pure (e (s, r)) | .bare e => pure (e r)
  coins s σ w := Prod.map e id <$> match co with
    | .derived _ => at' (.coins (if X.binds then some s else none) σ (S.cut w)) | .keyed _ κ => at' (.keyed κ s) | .fresh => sample (unif _)
  leaf σ i j s := at' (.leaf σ i j s)
  hash σ c e l := at' (.label σ (X.tag c) e l)

section Forms
variable (G : Gadget) {Head Tail Pad Seed Com : Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] {dm ln : ℕ}
/-- The sizes that all forms choose: salts, the sent part, digests, keys for coins, the proof of work. -/
structure Sizes where
  (Salt Sent D Key : Type) (counters num den : ℕ) (covers binds : Bool)
  [finSalt : Fintype Salt] [finSent : Fintype Sent] [finD : Fintype D] [finKey : Fintype Key]
  [neSalt : Nonempty Salt] [neSent : Nonempty Sent] [neD : Nonempty D] [neKey : Nonempty Key] [pos : NeZero den]
attribute [instance] Sizes.finSalt Sizes.finSent Sizes.finD Sizes.finKey Sizes.neSalt Sizes.neSent Sizes.neD Sizes.neKey Sizes.pos
@[reducible] def Sizes.space (z : Sizes) (S : Shape) (N NO Tops : Type) [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops] :
    Space (S := S) :=
  { z with N, NO, Tops, Tag := Option (S.Leaves S.Com), tag := fun c => if z.covers then some c else none }
variable (z : Sizes)
variable (Head Tail Pad Seed Com dm ln)
abbrev leanSpace := z.space (G.lean Head Tail Pad Com dm ln) (Σ i : Fin G.τ, Σ t : Fin (G.n i), Idx t) (Bits Head) (Fin G.τ → Bits Head)
abbrev wholeSpace (P : Type) := z.space (G.whole Tail Pad Seed Com dm ln) P (Seed × Seed) (Seed × Seed)
variable {Head Tail Pad Seed Com dm ln}
/-- A chain of challenges on the points of a space. -/
abbrev Space.Chain {S : Shape} (X : Space (S := S)) (R : Rel S.K S.Wit S.Pad) := Vole.Chain R (Pt.Ans (R := R) (X := X)) X.Salt S.First
/-- The slim proof with hashed trees. With digests, a hashed salt and derived coins it is lean.py, except that lean.py
has no third hash at degree 2 and numbers the turns from the last. -/
def leanOps {R : Rel G.K (Head ⊕ Tail) Pad} (C : (leanSpace G Head Tail Pad Com dm ln z).Chain R)
    (sa : Salting R.St z.Sent z.Salt) (co : Coins z.Key z.Sent) :=
  hashed (X := leanSpace G Head Tail Pad Com dm ln z) (leanTrees G fun σ i n p s =>
    if h : n < G.n i then at' (X := leanSpace G Head Tail Pad Com dm ln z) (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else pure 0) (.refl _) C sa co
/-- The proof of section 1, on one tree. ref.py grows the two halves from a root, accepts Δ = 0, takes the ground bits and Δ from
one hash, and pads the opening. -/
def wholeOps {P : Type} (t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) {R : Rel G.K (Empty ⊕ Tail) Pad}
    (C : (wholeSpace G Tail Pad Seed Com dm ln z P).Chain R) (sa : Salting R.St z.Sent z.Salt) (co : Coins z.Key z.Sent) :=
  hashed (X := wholeSpace G Tail Pad Seed Com dm ln z P) (wholeTree G t cap fun σ p s =>
    at' (X := wholeSpace G Tail Pad Seed Com dm ln z P) (.node σ p s)) (.refl _) C sa co
end Forms
end Vrf.Vole
