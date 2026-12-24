import Mathlib
import ThreeXors.ThinTables.Windows.DimensionBound
import Foundations.PolyTime.Calculus.Finset

/-! # Computing with set systems

A form of Proposition 29.9(a). Here and in the neighboring files, objects come in families indexed by an input a, and
polynomial time is measured in the size of its encoding `e a`. `USystem` says that the data of a family of set systems
are computable in polynomial time. Then so are the sets of literals, terms and names, and for constant κ one can decide
whether the system is κ-wise w-intersecting (`USystem.meets`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Unif

/-- The elements of the six sets of the signature have encodings, so that algorithms can handle them. -/
class Codes.IsCoded (C : Codes) : Type where
  [region : Coded C.Region]
  [area : Coded C.Area]
  [chunk : Coded C.Chunk]
  [plain : Coded C.Plain]
  [part : Coded C.Part]
  [cell : Coded C.Cell]

attribute [instance_reducible, instance] Codes.IsCoded.region Codes.IsCoded.area Codes.IsCoded.chunk
  Codes.IsCoded.plain Codes.IsCoded.part Codes.IsCoded.cell

instance {Nd : Type} {C : Codes} [Coded Nd] [C.IsCoded] : Coded (Lit Nd C) := .comap _ Lit.equivSum.injective

noncomputable instance {C : Codes} [C.IsCoded] : Coded C.Label :=
  .comap (fun ω => (ω.area, ω.half, ω.plain, ω.cell)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all

noncomputable instance : Coded Zone := .ofFinite Zone

end Pke.Keys

namespace Pke.Unif

open Pke.Keys

variable {α : Type} {e : α → Tree} {Nd β : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Coded (β a)]

/-! ## Literals -/
section Lit
variable {s : α → Bool} {l l' : ∀ a, Lit (Nd a) (C a)}

@[ptime] theorem PTime.litNode {ν : ∀ a, Nd a} (hν : PTime e ν) :
    PTime e fun a => (.node (ν a) : Lit (Nd a) (C a)) := PTree.node (.const _) hν
@[ptime] theorem PTime.litReg {c : ∀ a, (C a).Region} {j : ∀ a, (C a).Area} {k : ∀ a, (C a).Chunk} (hs : PTime e s)
    (hc : PTime e c) (hj : PTime e j) (hk : PTime e k) :
    PTime e fun a => (.reg (s a) (c a) (j a) (k a) : Lit (Nd a) (C a)) :=
  show PTime e fun a => Lit.equivSum (Nd := Nd a) (.reg (s a) (c a) (j a) (k a)) from
    (hs.pair (hc.pair (hj.pair hk))).inl.inr
@[ptime] theorem PTime.litPlain {y : ∀ a, (C a).Plain} (hs : PTime e s) (hy : PTime e y) :
    PTime e fun a => (.plain (s a) (y a) : Lit (Nd a) (C a)) :=
  show PTime e fun a => Lit.equivSum (Nd := Nd a) (.plain (s a) (y a)) from (hs.pair hy).inl.inr.inr
@[ptime] theorem PTime.litPart {p : ∀ a, (C a).Part} {i : ∀ a, (C a).Cell} (hs : PTime e s) (hp : PTime e p)
    (hi : PTime e i) : PTime e fun a => (.part (s a) (p a) (i a) : Lit (Nd a) (C a)) :=
  show PTime e fun a => Lit.equivSum (Nd := Nd a) (.part (s a) (p a) (i a)) from (hs.pair (hp.pair hi)).inr.inr.inr

/-- A function of a literal is computable in polynomial time if it is for each of the four kinds of literals. -/
theorem PTime.litCases {f : ∀ a, Lit (Nd a) (C a) → β a} (hl : PTime e l)
    (node : PTime (ext e Nd) fun p => f p.1 (.node p.2))
    (reg : PTime (ext e fun a => Bool × (C a).Region × (C a).Area × (C a).Chunk) fun p =>
      f p.1 (.reg p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (plain : PTime (ext e fun a => Bool × (C a).Plain) fun p => f p.1 (.plain p.2.1 p.2.2))
    (part : PTime (ext e fun a => Bool × (C a).Part × (C a).Cell) fun p => f p.1 (.part p.2.1 p.2.2.1 p.2.2.2)) :
    PTime e fun a => f a (l a) := by
  have code : PTime e fun a => Lit.equivSum (l a) := hl
  have : PTime e fun a => Sum.elim (fun ν => f a (.node ν)) (Sum.elim (fun x => f a (.reg x.1 x.2.1 x.2.2.1 x.2.2.2))
      (Sum.elim (fun x => f a (.plain x.1 x.2)) fun x => f a (.part x.1 x.2.1 x.2.2))) (Lit.equivSum (l a)) :=
    code.sumElim node <| PTime.var.sumElim reg⟪fun p => ⟨p.1.1, p.2⟩⟫ <|
      PTime.var.sumElim plain⟪fun p => ⟨p.1.1.1, p.2⟩⟫ part⟪fun p => ⟨p.1.1.1, p.2⟩⟫
  exact this.congr fun a => by cases l a <;> rfl

/-- The same for deciding a property of a literal. -/
theorem PDec.litCases {f : ∀ a, Lit (Nd a) (C a) → Prop} (hl : PTime e l)
    (node : PDec (ext e Nd) fun p => f p.1 (.node p.2))
    (reg : PDec (ext e fun a => Bool × (C a).Region × (C a).Area × (C a).Chunk) fun p =>
      f p.1 (.reg p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (plain : PDec (ext e fun a => Bool × (C a).Plain) fun p => f p.1 (.plain p.2.1 p.2.2))
    (part : PDec (ext e fun a => Bool × (C a).Part × (C a).Cell) fun p => f p.1 (.part p.2.1 p.2.2.1 p.2.2.2)) :
    PDec e fun a => f a (l a) :=
  open Classical in PTime.litCases (f := fun a l => decide (f a l)) hl node reg plain part

@[ptime] theorem PDec.clash (hl : PTime e l) (hl' : PTime e l') : PDec e fun a => (l a).Clash (l' a) := by
  refine .litCases (f := fun a l => l.Clash (l' a)) hl (.const False) ?_ ?_ ?_
  · exact .litCases (f := fun p : Σ a, Bool × (C a).Region × (C a).Area × (C a).Chunk =>
      (Lit.reg (Nd := Nd p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).Clash) hl'.weaken
      (.const False) (by unfold Lit.Clash; ptime) (.const False) (.const False)
  · exact .litCases (f := fun p : Σ a, Bool × (C a).Plain => (Lit.plain (Nd := Nd p.1) p.2.1 p.2.2).Clash) hl'.weaken
      (.const False) (.const False) (by unfold Lit.Clash; ptime) (.const False)
  · exact .litCases (f := fun p : Σ a, Bool × (C a).Part × (C a).Cell =>
      (Lit.part (Nd := Nd p.1) p.2.1 p.2.2.1 p.2.2.2).Clash) hl'.weaken
      (.const False) (.const False) (.const False) (by unfold Lit.Clash; ptime)

/-- Whether a term is consistent is decidable in polynomial time. -/
@[ptime] theorem PDec.noClash {L : ∀ a, Finset (Lit (Nd a) (C a))} (hL : PTime e L) :
    PDec e fun a => NoClash (L a) := by
  unfold NoClash
  ptime
end Lit

/-! ## Labels -/
section Label
variable {ω : ∀ a, (C a).Label}

/-- A label is coded as the tuple of its fields. -/
theorem PTime.label_iff :
    PTime e ω ↔ PTime e fun a => ((ω a).area, (ω a).half, (ω a).plain, (ω a).cell) := .rfl
@[ptime] theorem PTime.labelArea (hω : PTime e ω) : PTime e fun a => (ω a).area := (label_iff.1 hω).fst
@[ptime] theorem PTime.labelHalf (hω : PTime e ω) : PTime e fun a => (ω a).half := (label_iff.1 hω).snd.fst
@[ptime] theorem PTime.labelPlain (hω : PTime e ω) : PTime e fun a => (ω a).plain := (label_iff.1 hω).snd.snd.fst
@[ptime] theorem PTime.labelCell (hω : PTime e ω) : PTime e fun a => (ω a).cell := (label_iff.1 hω).snd.snd.snd
@[ptime] theorem PTime.labelMk {area : ∀ a, (C a).Region → (C a).Area}
    {half : ∀ a, (C a).Region → (C a).Area → (C a).Chunk → Bool} {plain : ∀ a, (C a).Plain → Bool}
    {cell : ∀ a, (C a).Part → Option (C a).Cell} (harea : PTime e area) (hhalf : PTime e half)
    (hplain : PTime e plain) (hcell : PTime e cell) :
    PTime e fun a => (⟨area a, half a, plain a, cell a⟩ : (C a).Label) :=
  label_iff.2 (harea.pair (hhalf.pair (hplain.pair hcell)))

/-- Whether a label satisfies a literal is decidable in polynomial time. -/
@[ptime] theorem PDec.holds {l : ∀ a, Lit (Nd a) (C a)} (hω : PTime e ω) (hl : PTime e l) :
    PDec e fun a => (l a).Holds (ω a) := by
  refine .litCases (f := fun a l => l.Holds (ω a)) hl (.const True) ?_ ?_ ?_ <;> unfold Lit.Holds <;> ptime
end Label

end Pke.Unif

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- The six sets of the signature can be listed in polynomial time. -/
structure UCodes (e : α → Unif.Tree) (C : α → Codes) [∀ a, (C a).IsCoded] : Prop where
  region : Listed e fun a => (C a).Region
  area : Listed e fun a => (C a).Area
  chunk : Listed e fun a => (C a).Chunk
  plain : Listed e fun a => (C a).Plain
  part : Listed e fun a => (C a).Part
  cell : Listed e fun a => (C a).Cell

/-- The signature can still be listed when its input is first computed from another input. -/
theorem UCodes.pull (h : UCodes e C) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCodes e' fun a => C (φ a) :=
  ⟨h.region.pull φ hφ, h.area.pull φ hφ, h.chunk.pull φ hφ, h.plain.pull φ hφ, h.part.pull φ hφ, h.cell.pull φ hφ⟩

/-- If the signature and the nodes can be listed, then so can all literals. -/
theorem UCodes.lit (h : UCodes e C) (nodes : Listed e Nd) : Listed e fun a => Lit (Nd a) (C a) :=
  have ⟨_, _, _, _, _, _⟩ := h
  .of_range (φ := fun _ => Lit.equivSum) (l := fun _ => allOf _) (fun _ _ => rfl) (.allOf (by ptime)) fun _ b =>
    iff_of_true (mem_allOf b) (Lit.equivSum.surjective b)

/-- The data of the set system (signature, labels, lower zone, and the paths, lower coordinates and depths of the nodes)
are computable in polynomial time. -/
structure USystem (e : α → Unif.Tree) (σ : ∀ a, System (Nd a) (C a) (X a)) : Prop where
  codes : UCodes e C
  label : PTime e fun a => (σ a).label
  low : PTime e fun a => (σ a).low
  path : PTime e fun a => (σ a).path
  below : PTime e fun a => (σ a).below
  depth : PTime e fun a => (σ a).depth
  root : PTime e fun a => (σ a).root
  mid : PTime e fun a => (σ a).mid
  last : PTime e fun a => (σ a).last

namespace USystem

variable {σ : ∀ a, System (Nd a) (C a) (X a)} (h : USystem e σ)
include h

omit [∀ a, DecidableEq (X a)] in
/-- The system is still computable when its input is first computed from another input. -/
theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USystem e' fun a => σ (φ a) :=
  ⟨h.codes.pull φ hφ, h.label.pull φ hφ, h.low.pull φ hφ, h.path.pull φ hφ, h.below.pull φ hφ, h.depth.pull φ hφ,
    h.root.pull φ hφ, h.mid.pull φ hφ, h.last.pull φ hφ⟩

omit [∀ a, DecidableEq (X a)] in
/-- The coordinates can be listed. -/
theorem points : Listed e X := h.label.listed

omit [∀ a, DecidableEq (X a)] in
/-- The nodes can be listed. -/
theorem nodes : Listed e Nd := h.path.listed

omit [∀ a, DecidableEq (X a)] in
/-- The literals can be listed. -/
theorem lit : Listed e fun a => Lit (Nd a) (C a) := h.codes.lit h.nodes

/-- The sets of all nodes are computable. -/
theorem la : PTime e fun a => (σ a).la := .lam h.nodes (h.path.unlam.union h.below.unlam)

/-- The three zones are computable. -/
theorem zone : PTime e fun a => (σ a).zone :=
  .pi_const fun
    | .low => h.low
    | .high => .compl h.points h.low
    | .all => .univ h.points

/-- The sets of all literals are computable. -/
theorem real : PTime e fun a => (σ a).real := by
  have := h.points
  have := h.label
  refine .lam h.lit (.litCases (f := fun p : Σ _, _ => (σ p.1).real) .var h.la.weaken.unlam ?_ ?_ ?_) <;>
    unfold System.real <;> ptime

/-- The set of a term is computable. -/
theorem meet {L : ∀ a, Finset (Lit (Nd a) (C a))} (hL : PTime e L) : PTime e fun a => (σ a).meet (L a) := by
  classical
  have := h.points
  have := h.real
  exact PTime.congr (f := fun a => Finset.univ.filter fun x => ∀ l ∈ L a, x ∈ (σ a).real l) (by ptime) fun _ =>
    Finset.ext fun _ => by simp [System.mem_meet]

/-- The part of the set of a term in a zone is computable. -/
theorem ptime_basicSet {z : α → Zone} {L : ∀ a, Finset (Lit (Nd a) (C a))} (hz : PTime e z) (hL : PTime e L) :
    PTime e fun a => (σ a).basicSet (z a) (L a) := (h.zone.app _ _ hz).inter (h.meet hL)

/-- The set of a name is computable. -/
theorem coded {s : α → Bool} {c : ∀ a, (C a).Region} {y : ∀ a, (C a).Area → (C a).Chunk} (hs : PTime e s)
    (hc : PTime e c) (hy : PTime e y) : PTime e fun a => (σ a).coded (s a) (c a) (y a) := by
  have := h.codes.area
  have := h.real
  unfold System.coded
  ptime

/-- For constant κ, one can decide whether the system is κ-wise w-intersecting, by going through all terms of at most κ
literals. -/
theorem meets (ka : ℕ) {w : α → ℕ} (hw : PTime e w) : PDec e fun a => (σ a).Meets ka (w a) := by
  have sets := h.lit.card_le_const ka
  have size : PDec (ext (ext e fun _ => Zone) fun p => {L : Finset (Lit (Nd p.1) (C p.1)) // L.card ≤ ka}) fun p =>
      NoClash p.2.1 → w p.1.1 ≤ ((σ p.1.1).basicSet p.1.2 p.2.1).card :=
    have := ((h.pull _ ptree_ext).pull _ ptree_ext).ptime_basicSet PTime.var.weaken PTime.var.subtypeVal
    by ptime
  exact (PDec.all (p := fun a z => ∀ L : {L : Finset (Lit (Nd a) (C a)) // L.card ≤ ka},
    NoClash L.1 → w a ≤ ((σ a).basicSet z L.1).card) (.const Zone) (.all (sets.pull _ ptree_ext) size)).congr
    fun _ => by simp [System.Meets]

end USystem

end Pke.IndependentFactors
