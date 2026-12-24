import ThreeXors.Compression.RunningTime.GridsAndAtoms
import ThreeXors.IndependentFactors.RunningTime.NamesOfFixedLength
import ThreeXors.IndependentFactors.Share.ConditionsOnWindows
import ThreeXors.ThinTables.RunningTime.SpanningThinSpaces

/-! # Computing the ingredients of a sharing

This file says what it means for a mask system (`UPadTree`), a family of products (`UPairs`), a filtration (`ULevels`)
and descent data (`UFall`) to be computable in polynomial time. It proves the first row of Table 4: the truncated trees
of a computable set system are computable, and so are their row schemes. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Unif

/-- Encodings of the two index sets of a mask system, which index the products and the masks of a pad. -/
class PadTree.IsCoded {X : Type} (T : PadTree X) : Type where
  [node : Coded T.Node]
  [leaf : Coded T.Leaf]

attribute [instance_reducible, instance] PadTree.IsCoded.node PadTree.IsCoded.leaf

instance {Nd X J : Type} {C : Codes} [Fintype Nd] [DecidableEq X] [Fintype J] [Coded Nd] [Coded J]
    (σ : System Nd C X) (d lam : ℕ) : (σ.padTree J d lam).IsCoded where
  node := inferInstanceAs (Coded (σ.Inner d × J))
  leaf := inferInstanceAs (Coded {ν // σ.depth ν = d})

end Pke.Keys

namespace Pke.IndependentFactors

open Pke.Keys Unif

/-- Encodings of the origins and of the left and right components of a family of products. -/
class Pairs.IsCoded {X : Type} (P : Pairs X) : Type where
  [origin : Coded P.O]
  [left : Coded P.A]
  [right : Coded P.B]

/-- Encodings of the three index sets in descent data, for the products at a node, the hidden bits and the gates. -/
class Fall.IsCoded {Nd X : Type} {C : Codes} [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ) : Type where
  [index : Coded F.J]
  [hidden : Coded F.V]
  [gate : Coded F.Jx]

attribute [instance_reducible, instance] Pairs.IsCoded.origin Pairs.IsCoded.left Pairs.IsCoded.right
  Fall.IsCoded.index Fall.IsCoded.hidden Fall.IsCoded.gate

noncomputable instance {X Name Col Mask : Type} [Coded X] [Coded Name] [Coded Col] [Coded Mask] [Finite Name]
    [Finite Col] [Finite Mask] : Coded (Rows X Name Col Mask) :=
  .comap (fun G => (G.base, G.common, G.own, G.mask)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all

namespace Time

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (ι a)]

/-- Generators are computable for the sums of tables blind to the windows `W i` with `f i = c`. -/
theorem uSpan_fiber [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Finite (ι a)] {κ : α → Type}
    [∀ a, Coded (κ a)] {f : ∀ a, ι a → κ a} {W : ∀ a, ι a → Finset (X a)} {c : ∀ a, κ a} (hX : Unif.Listed e X)
    (bd : PBound e fun a => 2 ^ Fintype.card (X a)) (hf : PTime e f) (hW : PTime e W) (hc : PTime e c) :
    USpan e fun a => ⨆ (i) (_ : f a i = c a), Bl (W a i) :=
  have := hf.listed
  (USpan.iSup (ι := fun a => {i // f a i = c a}) (U := fun a i => Bl (W a i)) (by ptime)
    (uSpan_Bl (by ptime) (bd.pull _ ptree_ext) (by ptime))).congr fun _ => iSup_subtype'

/-! ## Mask systems -/
section Pad
variable {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded]

/-- A mask system is computable in polynomial time: the set of each product and the set of each mask. -/
structure UPadTree (e : α → Unif.Tree) (T : ∀ a, PadTree (X a)) [∀ a, (T a).IsCoded] : Prop where
  lam : PTime e fun a => (T a).lam
  leaf : PTime e fun a => (T a).leaf

namespace UPadTree
variable (h : UPadTree e T)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPadTree e' fun a => T (φ a) :=
  ⟨h.lam.pull φ hφ, h.leaf.pull φ hφ⟩

attribute [ptime] lam leaf

@[ptime] theorem nodes : Unif.Listed e fun a => (T a).Node := h.lam.listed
@[ptime] theorem leaves : Unif.Listed e fun a => (T a).Leaf := h.leaf.listed

/-- The windows of the two factors of a product in a pad, at the cuts `S`. -/
@[ptime] theorem win [∀ a, DecidableEq (X a)] {D : ∀ a, Finset (X a)} {S : ∀ a, (T a).Node → Finset (X a)}
    {y : ∀ a, (T a).Node} {i : α → Fin 2} (hD : PTime e D) (hS : PTime e fun a => S a (y a)) (hy : PTime e y)
    (hi : PTime e i) : PTime e fun a => (T a).win (D a) (S a) (y a) (i a) := by
  unfold PadTree.win
  ptime
end UPadTree

end Pad

/-! ## Families of products -/
section Pairs
variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded]

/-- A family of products (Definition 20.1) is computable in polynomial time: the origins can be listed, and the origin
and window of each component are computable. -/
structure UPairs (e : α → Unif.Tree) (P : ∀ a, Pairs (X a)) [∀ a, (P a).IsCoded] : Prop where
  origins : Unif.Listed e fun a => (P a).O
  orgA : PTime e fun a => (P a).orgA
  orgB : PTime e fun a => (P a).orgB
  left : PTime e fun a => (P a).α
  right : PTime e fun a => (P a).β

namespace UPairs
variable (h : UPairs e P)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPairs e' fun a => P (φ a) :=
  ⟨h.origins.pull φ hφ, h.orgA.pull φ hφ, h.orgB.pull φ hφ, h.left.pull φ hφ, h.right.pull φ hφ⟩

attribute [ptime] origins orgA orgB left right

@[ptime] theorem lefts : Unif.Listed e fun a => (P a).A := h.orgA.listed
@[ptime] theorem rights : Unif.Listed e fun a => (P a).B := h.orgB.listed
end UPairs

end Pairs

/-! ## Row schemes -/
section Rows
variable {Name Col Mask : α → Type} [∀ a, Coded (Name a)] [∀ a, Coded (Col a)] [∀ a, Coded (Mask a)]
  [∀ a, Finite (Name a)] [∀ a, Finite (Col a)] [∀ a, Finite (Mask a)]
  {G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)}

@[ptime] theorem ptime_rowsBase (h : PTime e G) : PTime e fun a => (G a).base := PTree.fst h
@[ptime] theorem ptime_rowsCommon (h : PTime e G) : PTime e fun a => (G a).common := (PTree.snd h).fst
@[ptime] theorem ptime_rowsOwn (h : PTime e G) : PTime e fun a => (G a).own := (PTree.snd h).snd.fst
@[ptime] theorem ptime_rowsMask (h : PTime e G) : PTime e fun a => (G a).mask := (PTree.snd h).snd.snd

/-- A row scheme is computable if its four kinds of windows are. -/
theorem ptime_rows_of (base : PTime e fun a => (G a).base) (common : PTime e fun a => (G a).common)
    (own : PTime e fun a => (G a).own) (mask : PTime e fun a => (G a).mask) : PTime e G :=
  base.pair (common.pair (own.pair mask))

/-- The row scheme of Definition 20.10 is computable from the tree and the cuts. -/
@[ptime] theorem ptime_rows [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {T : ∀ a, PadTree (X a)}
    [∀ a, (T a).IsCoded] {V Jx : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (Jx a)] [∀ a, Finite (V a)]
    [∀ a, Finite (Jx a)] {D Sg : ∀ a, Finset (X a)} {S : ∀ a, RowName (T a) (V a) (Jx a) → Finset (X a)}
    (hX : Unif.Listed e X) (hT : UPadTree e T) (hV : Unif.Listed e V) (hJx : Unif.Listed e Jx) (hD : PTime e D)
    (hSg : PTime e Sg) (hS : PTime e S) : PTime e fun a => rows (T a) (V a) (Jx a) (D a) (Sg a) (S a) := by
  refine ptime_rows_of hD ?_ ?_ ?_ <;> unfold rows <;> ptime
end Rows

/-! ## Filtrations -/

variable {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] {σ : ∀ a, System (Nd a) (C a) (X a)} {b d : α → ℕ}

/-- A filtration (Definition 18.6) is computable in polynomial time: its length, and the set and depth of each level. -/
structure ULevels (e : α → Unif.Tree) (Λ : ∀ a, Levels (σ a)) : Prop where
  B : PTime e fun a => (Λ a).B
  lows : PTime (ext e fun _ => ℕ) fun p => (Λ p.1).low p.2
  deps : PTime (ext e fun _ => ℕ) fun p => (Λ p.1).dep p.2

namespace ULevels
variable {Λ : ∀ a, Levels (σ a)} (h : ULevels e Λ)
include h

omit [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : ULevels e' fun a => Λ (φ a) :=
  ⟨h.B.pull φ hφ, h.lows.pull _ (hφ.ext_map _), h.deps.pull _ (hφ.ext_map _)⟩

attribute [ptime] B

@[ptime] theorem low (hb : PTime e b) : PTime e fun a => (Λ a).low (b a) := h.lows.subst (f := fun a => (Λ a).low) hb
@[ptime] theorem dep (hb : PTime e b) : PTime e fun a => (Λ a).dep (b a) := h.deps.subst (f := fun a => (Λ a).dep) hb
end ULevels

variable [∀ a, Fintype (Nd a)]

/-- The tree truncated at depth `d` is computable. The key length `lam` enters no window, and need not be computable. -/
@[ptime] theorem uPadTree_padTree {J : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {lam : α → ℕ}
    (h : USystem e σ) (hJ : Unif.Listed e J) (hd : PTime e d) :
    UPadTree e fun a => (σ a).padTree (J a) (d a) (lam a) := by
  have := h.nodes
  have := h.depth
  have := h.la
  have := h.path
  exact ⟨show PTime e fun a (y : (σ a).Inner (d a) × J a) => (σ a).la y.1 by ptime,
    show PTime e fun a (ν : {ν // (σ a).depth ν = d a}) => (σ a).path ν by ptime⟩

/-! ## Descent data -/

/-- Descent data (Definition 20.21) are computable in polynomial time: the set system with its filtration, the index
sets, the sources of each stage, and words for the nodes and indices. -/
structure UFall (e : α → Unif.Tree) (F : ∀ a, Fall (σ a)) [∀ a, (F a).IsCoded] : Prop where
  sys : USystem e σ
  levels : ULevels e fun a => (F a).Λ
  J : Unif.Listed e fun a => (F a).J
  V : Unif.Listed e fun a => (F a).V
  Jx : Unif.Listed e fun a => (F a).Jx
  /-- The four region codes of each stage. -/
  codes : PTime (ext e fun _ => ℕ) fun p => (F p.1).code p.2
  /-- The bipartition of each stage. -/
  halves : PTime (ext e fun _ => ℕ) fun p => (F p.1).half p.2
  /-- A numbering of the regions. -/
  area : PTime e fun a => ⇑(F a).area
  /-- Two different chunks, which stand for the bits in a word. -/
  tag : PTime e fun a => ⇑(F a).tag
  wordNd : UNaming e fun a => (F a).wordNd
  wordJ : UNaming e fun a => (F a).wordJ
  wordV : UNaming e fun a => (F a).wordV
  wordJx : UNaming e fun a => (F a).wordJx

namespace UFall
variable {F : ∀ a, Fall (σ a)} [∀ a, (F a).IsCoded] (h : UFall e F)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UFall e' fun a => F (φ a) :=
  ⟨h.sys.pull φ hφ, h.levels.pull φ hφ, h.J.pull φ hφ, h.V.pull φ hφ, h.Jx.pull φ hφ, h.codes.pull _ (hφ.ext_map _),
    h.halves.pull _ (hφ.ext_map _), h.area.pull φ hφ, h.tag.pull φ hφ, h.wordNd.pull φ hφ, h.wordJ.pull φ hφ,
    h.wordV.pull φ hφ, h.wordJx.pull φ hφ⟩

attribute [ptime] levels J V Jx wordNd wordJ wordV wordJx

/-- The length of the basic words. -/
@[ptime] theorem m : PTime e fun a => (F a).m := h.wordNd.len
@[ptime] theorem code (hb : PTime e b) : PTime e fun a => (F a).code (b a) :=
  h.codes.subst (f := fun a => (F a).code) hb
@[ptime] theorem half (hb : PTime e b) : PTime e fun a => (F a).half (b a) :=
  h.halves.subst (f := fun a => (F a).half) hb

/-- The whole tree. -/
@[ptime] theorem full : UPadTree e fun a => (F a).full := uPadTree_padTree h.sys h.J h.sys.last

/-- The truncated tree of stage `b`. -/
@[ptime] theorem cut (hb : PTime e b) : UPadTree e fun a => (F a).cut (b a) :=
  uPadTree_padTree h.sys h.J (h.levels.dep hb.succ)

/-- The two halves of the bipartition of stage `b`. -/
@[ptime] theorem sign {s : α → Bool} (hb : PTime e b) (hs : PTime e s) : PTime e fun a => (F a).sign (b a) (s a) :=
  h.sys.real.app _ _ (.litPlain hs (h.half hb))

/-- The five sources of a stage. -/
@[ptime] theorem src {i : α → ℕ × Option (Fin 4)} (hi : PTime e i) : PTime e fun a => (F a).src (i a) := by
  unfold Fall.src
  ptime

/-- The pool of the stages below `b` is decidable. -/
@[ptime] theorem ownBelow {l : ∀ a, Lit (Nd a) (C a)} (hb : PTime e b) (hl : PTime e l) :
    PDec e fun a => (F a).OwnBelow (b a) (l a) :=
  PDec.congr (p := fun a => ∃ (k : Fin (b a)) (r : Option (Fin 4)), source (l a) = some ((F a).src (k, r)))
    (by ptime) fun _ => ⟨fun ⟨i, hi, eq⟩ => ⟨⟨i.1, hi⟩, i.2, eq⟩, fun ⟨k, r, eq⟩ => ⟨(k, r), k.2, eq⟩⟩
@[ptime] theorem wordBool : UNaming e fun a => (F a).wordBool := .ofEmbedding h.tag.unlam
@[ptime] theorem wordF2 : UNaming e fun a => (F a).wordF2 := .comap h.wordBool (.of_finite _)
@[ptime] theorem wordNode : UNaming e fun a => (F a).wordNode (d a) := h.wordNd.subtype.prod h.wordJ
end UFall

end Time

end Pke.IndependentFactors
