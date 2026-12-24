import ThreeXors.IndependentFactors.Shifts.NoiseFactors.BranchingProgramOfStacks
import Foundations.PolyTime.Calculus.Tagged
import Foundations.PolyTime.Search.Few

/-! # Listing the stacks of a program

The branching program for a product of two wires (Definition 25.3) moves between stacks of wires. Its vertices can be
listed (`UWires.fewVertex`), and its edges computed (`UWires.next`), in polynomial time. A stack can be as long as the
circuit is deep, so this is where the running time needs a shallow circuit (`UWires.few`). -/

open scoped Classical

noncomputable section

namespace Pke

open Unif

/-- A function of a computable list is computable if it is so for the empty list and for a head and a tail. -/
theorem Unif.PTime.listCases {α : Type} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]
    {l : ∀ a, List (β a)} {f : ∀ a, List (β a) → γ a} (hl : PTime e l) (nil : PTime e fun a => f a [])
    (cons : PTime (ext e fun a => β a × List (β a)) fun p => f p.1 (p.2.1 :: p.2.2)) : PTime e fun a => f a (l a) :=
  PTime.congr (f := fun a => (l a).head?.elim (f a []) fun x => f a (x :: (l a).tail))
    (hl.head?.optionElim nil cons⟪fun p => ⟨p.1, p.2, (l p.1).tail⟩⟫) fun a => by cases l a <;> rfl

/-- Encodings of the wires and the edges. -/
class IndependentFactors.Wires.IsCoded {X V : Type} (W : IndependentFactors.Wires X V) : Type where
  [wire : Coded W.Wire] [edge : Coded W.Ed]

attribute [instance_reducible, instance] IndependentFactors.Wires.IsCoded.wire IndependentFactors.Wires.IsCoded.edge

namespace IndependentFactors.Time

open Lane

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X V : α → Type} [∀ a, Coded (V a)] {L n : α → ℕ}

/-- A wire system (Definition 25.1) is computable in polynomial time: the level, input bit, tails and descendants of
each wire, and the list of edges. -/
structure UWires (e : α → Unif.Tree) {W : ∀ a, Wires (X a) (V a)} [∀ a, (W a).IsCoded]
    (B : ∀ a, (W a).Below (L a) (n a)) : Prop where
  edges : Unif.Listed e fun a => (W a).Ed
  top : PTime e L
  level : PTime (ext e fun a => (W a).Wire) fun p => (W p.1).level p.2
  inp : PTime (ext e fun a => (W a).Wire) fun p => (W p.1).inp p.2
  kid : PTime (ext e fun a => (W a).Wire) fun p => (W p.1).kid p.2
  desc : PTime (ext e fun a => (W a).Wire) fun p => (B p.1).desc p.2
  /-- There are polynomially many stacks, for depth `L` and at most `n` descendants of a wire. -/
  few : PBound e fun a => (2 * n a + 2) ^ (L a + 2)

namespace UWires

variable {W : ∀ a, Wires (X a) (V a)} [∀ a, (W a).IsCoded] {B : ∀ a, (W a).Below (L a) (n a)}
  {ρ : ∀ a, Head (W a) (L a)} {x : ∀ a, Option (List (W a).Wire)} {y : ∀ a, Option (W a).Ed}

omit [∀ a, Coded (V a)] in
@[ptime] theorem push {g : ∀ a, Option (W a).Wire} {r : ∀ a, List (W a).Wire} (hg : PTime e g) (hr : PTime e r) :
    PTime e fun a => push (g a) (r a) := by
  unfold Lane.push
  ptime

variable (h : UWires e B)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UWires e' fun a => B (φ a) :=
  ⟨h.edges.pull φ hφ, h.top.pull φ hφ, h.level.pull _ (hφ.ext_map _), h.inp.pull _ (hφ.ext_map _),
    h.kid.pull _ (hφ.ext_map _), h.desc.pull _ (hφ.ext_map _), h.few.pull φ hφ⟩

/-- The hidden bit that an edge of the program reads, if any. -/
theorem scal (hx : PTime e x) (hy : PTime e y) : PTime e fun a => scal (x a) (y a) := by
  have := h.level
  have := h.inp
  unfold Lane.scal
  ptimes

variable (hρ : PTime e fun a => (ρ a).wire)
include hρ

/-- The wires below the two wires of the product, of which the stacks are made. -/
theorem headDesc : PTime e fun a => (ρ a).desc (B a) := by
  have := h.desc
  unfold Head.desc
  ptime

/-- The vertex at the tail of an edge of the program. -/
theorem next (hx : PTime e x) (hy : PTime e y) : PTime e fun a => (ρ a).next (x a) (y a) := by
  have := h.level
  have := h.kid
  have : PTime e fun a => (ρ a).tail (x a) (y a) := by
    unfold Head.tail
    ptimes
  unfold Head.next
  ptime

/-- The vertices of the program can be listed: go through all short lists of descendants and keep the stacks. -/
theorem fewVertex : UFew e fun a => (ρ a).IsVertex (B a) := by
  have := h.level
  have := h.top
  have desc := h.headDesc hρ
  have lists := (UFew.mem desc).lists (n := fun a => L a + 2) (by ptime) (h.few.of_le fun a =>
    Nat.pow_le_pow_left (by simpa using Head.card_desc_le.trans (Nat.le_succ _)) _)
  have valid : UFew e fun a r => r ≠ [] ∧ IsStack ((ρ a).desc (B a)) (L a) r :=
    lists.of_imp (by simp only [IsStack, Fin.getElem_fin]; ptime) fun _ _ hr => ⟨hr.2.1, fun _ => hr.2.mem⟩
  exact valid.option.congr fun _ x => by cases x <;> simp [Head.IsVertex]

end UWires

end IndependentFactors.Time

end Pke
