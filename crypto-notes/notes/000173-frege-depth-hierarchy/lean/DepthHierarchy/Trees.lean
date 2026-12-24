import DepthHierarchy.Formulas.ThreeCNF
import Shared.Complexity.Boolean.DecisionTree
/-!
# Partial assignments, decision trees and projections (Sections 10 and 11.2)

A partial assignment is the set of the literals that it makes true.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {U V W G β : Type}

/-- `π` gives no variable both values, and falsifies no clause of `τ`. -/
structure LocallyConsistent (τ : CNF V) (π : Set (Literal V)) : Prop where
  one_value : ∀ l ∈ π, negate l ∉ π
  safe : ∀ C ∈ τ, ∃ l ∈ C, negate l ∉ π

theorem LocallyConsistent.subset {τ : CNF V} {π π'} (h : LocallyConsistent τ π') (hs : π ⊆ π') : LocallyConsistent τ π where
  one_value l hl hn := h.one_value l (hs hl) (hs hn)
  safe C hC := (h.safe C hC).imp fun _ hl => ⟨hl.1, fun hn => hl.2 (hs hn)⟩

theorem LocallyConsistent.unique {τ : CNF V} {π} (h : LocallyConsistent τ π) {y b c} (hb : (y, b) ∈ π) (hc : (y, c) ∈ π) :
    b = c := by
  have := h.one_value _ hb
  cases b <;> cases c <;> simp_all

/-! ## Decision trees -/

/-- `T(π) = b`: the answers in `π` lead to a leaf with the label `b`. -/
def Reaches : DecisionTree V β → Set (Literal V) → β → Prop
  | .leaf a, _, b => a = b
  | .query y next, π, b => ∃ c, (y, c) ∈ π ∧ Reaches (next c) π b

theorem Reaches.mono {T : DecisionTree V β} {π π' b} (h : Reaches T π b) (hs : π ⊆ π') : Reaches T π' b := by
  induction T with
  | leaf a => exact h
  | query y next ih => exact h.imp fun c hc => ⟨hs hc.1, ih c hc.2⟩

theorem Reaches.unique {τ : CNF V} {T : DecisionTree V β} {π a b} (hπ : LocallyConsistent τ π) (ha : Reaches T π a)
    (hb : Reaches T π b) : a = b := by
  induction T with
  | leaf x => exact ha.symm.trans hb
  | query y next ih =>
    obtain ⟨c, hc, ha⟩ := ha
    obtain ⟨c', hc', hb⟩ := hb
    cases hπ.unique hc hc'
    exact ih c ha hb

/-- Whenever `T` has a value on a locally consistent `π`, that value tells whether `π` has the property `P`. If `P` is
"satisfies a term of `G`", this says that `T` locally represents `G` (Definition 14.1). -/
def LocallyDecides (τ : CNF V) (T : DecisionTree V Bool) (P : Set (Literal V) → Prop) : Prop :=
  ∀ π, LocallyConsistent τ π → ∀ b, Reaches T π b → (b = true ↔ P π)

/-- `P` is the property of satisfying a term of a `k`-DNF: whenever it holds, at most `k` literals are the reason. -/
def Narrow (k : ℕ) (P : Set (Literal V) → Prop) : Prop :=
  ∀ π, P π → ∃ t : List (Literal V), t.length ≤ k ∧ (∀ l ∈ t, l ∈ π) ∧ ∀ π', (∀ l ∈ t, l ∈ π') → P π'

theorem Narrow.mono {k k'} {P : Set (Literal V) → Prop} (h : Narrow k P) (hk : k ≤ k') : Narrow k' P :=
  fun π hπ => (h π hπ).imp fun _ ht => ⟨ht.1.trans hk, ht.2⟩

/-- A tree is a DNF whose terms are its branches. -/
theorem narrow_reaches (T : DecisionTree V β) (b : β) : Narrow T.depth (Reaches T · b) := by
  induction T with
  | leaf a => exact fun π h => ⟨[], le_rfl, by simp, fun _ _ => h⟩
  | query y next ih =>
    rintro π ⟨c, hc, h⟩
    obtain ⟨t, short, sub, enough⟩ := ih c π h
    exact ⟨(y, c) :: t, short.trans_lt (DecisionTree.depth_next_lt y next c), List.forall_mem_cons.2 ⟨hc, sub⟩,
      fun π' h' => ⟨c, h' _ (.head _), enough π' fun l hl => h' l (.tail _ hl)⟩⟩

/-- What a family of trees has found out on `π`. -/
def known (T : G → DecisionTree V Bool) (π : Set (Literal V)) : Set (Literal G) := {l | Reaches (T l.1) π l.2}

/-- A `w`-DNF of trees of height `k` is a `wk`-DNF. -/
theorem Narrow.comp_known {w k} {P : Set (Literal G) → Prop} (h : Narrow w P) {T : G → DecisionTree V Bool}
    (hT : ∀ g, (T g).depth ≤ k) : Narrow (w * k) fun π => P (known T π) := by
  intro π hπ
  obtain ⟨t, short, sub, enough⟩ := h _ hπ
  suffices ∃ u : List (Literal V), u.length ≤ t.length * k ∧ (∀ l ∈ u, l ∈ π) ∧
      ∀ π', (∀ l ∈ u, l ∈ π') → ∀ l ∈ t, l ∈ known T π' by
    obtain ⟨u, h₁, h₂, h₃⟩ := this
    exact ⟨u, h₁.trans (Nat.mul_le_mul_right k short), h₂, fun π' h' => enough _ (h₃ π' h')⟩
  clear short enough
  induction t with
  | nil => exact ⟨[], by simp⟩
  | cons l t ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.1 sub
    obtain ⟨u, u₁, u₂, u₃⟩ := ih ht
    obtain ⟨v, v₁, v₂, v₃⟩ := narrow_reaches (T l.1) l.2 π hl
    refine ⟨v ++ u, ?_, List.forall_mem_append.2 ⟨v₂, u₂⟩, fun π' h' => ?_⟩
    · have := hT l.1
      rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
    · obtain ⟨hv, hu⟩ := List.forall_mem_append.1 h'
      exact List.forall_mem_cons.2 ⟨v₃ π' hv, u₃ π' hu⟩

/-! ## Projections -/

/-- What a projection substitutes for a variable. -/
inductive Image (V : Type)
  | const (b : Bool)
  | lit (l : Literal V)

/-- `π` gives the constant or literal the value `b`. -/
def Image.Is (π : Set (Literal V)) : Image V → Bool → Prop
  | .const c, b => c = b
  | .lit l, b => (l.1, l.2 == b) ∈ π

abbrev Projection (W V : Type) := W → Image V

namespace Projection

/-- The partial assignment `π ∘ ρ`. -/
def pull (ρ : Projection W V) (π : Set (Literal V)) : Set (Literal W) := {l | (ρ l.1).Is π l.2}

theorem mem_pull {ρ : Projection W V} {π l} : l ∈ ρ.pull π ↔ (ρ l.1).Is π l.2 := Iff.rfl

theorem pull_mono (ρ : Projection W V) {π π'} (h : π ⊆ π') : ρ.pull π ⊆ ρ.pull π' := by
  intro l
  rw [mem_pull, mem_pull]
  cases ρ l.1 with
  | const c => exact id
  | lit l => exact fun hl => h hl

/-- Definition 11.2. -/
def Preserves (ρ : Projection W V) (τ' : CNF W) (τ : CNF V) : Prop :=
  ∀ π, LocallyConsistent τ π → LocallyConsistent τ' (ρ.pull π)

def rename (f : W → V) : Projection W V := fun w => .lit (f w, true)

@[simp] theorem mem_pull_rename {f : W → V} {π l} : l ∈ (rename f).pull π ↔ (f l.1, l.2) ∈ π := by
  simp [mem_pull, rename, Image.Is]

/-- First `σ`, then `ρ`. -/
def andThen (σ : Projection U W) (ρ : Projection W V) : Projection U V := fun u =>
  match σ u with
  | .const c => .const c
  | .lit (w, s) => match ρ w with
    | .const c => .const (s == c)
    | .lit (v, s') => .lit (v, s == s')

@[simp] theorem pull_andThen (σ : Projection U W) (ρ : Projection W V) (π) : (σ.andThen ρ).pull π = σ.pull (ρ.pull π) := by
  ext ⟨u, b⟩
  simp only [mem_pull, andThen]
  rcases σ u with c | ⟨w, s⟩
  · rfl
  · simp only [Image.Is, mem_pull]
    rcases ρ w with c | ⟨v, c⟩ <;> cases s <;> cases b <;> cases c <;> simp

/-- The tree `T^ρ`. -/
def tree (ρ : Projection W V) : DecisionTree W β → DecisionTree V β
  | .leaf b => .leaf b
  | .query w next => match ρ w with
    | .const c => tree ρ (next c)
    | .lit l => .query l.1 fun c => tree ρ (next (l.2 == c))

theorem depth_tree (ρ : Projection W V) (T : DecisionTree W β) : (ρ.tree T).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | query w next ih =>
    have := ih false
    have := ih true
    rw [tree]
    rcases ρ w with (_ | _) | ⟨v, _ | _⟩ <;> simp [DecisionTree.depth] <;> omega

/-- Equation (11.2). -/
theorem reaches_tree (ρ : Projection W V) (T : DecisionTree W β) (π b) : Reaches (ρ.tree T) π b ↔ Reaches T (ρ.pull π) b := by
  induction T with
  | leaf b => rfl
  | query w next ih =>
    simp only [tree, Reaches, mem_pull]
    rcases ρ w with (_ | _) | ⟨v, _ | _⟩ <;> simp [Reaches, Image.Is, ih, or_comm]

end Projection

/-- Any `S` DNFs of width `k` over `τ'` collapse, under one projection to `τ`, to decision trees of height `D`. -/
def Switches (τ' : CNF W) (τ : CNF V) (S k D : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (P : ι → Set (Literal W) → Prop), s.card ≤ S → (∀ j ∈ s, Narrow k (P j)) →
    ∃ ρ : Projection W V, ρ.Preserves τ' τ ∧ ∀ j ∈ s, ∃ T, T.depth ≤ D ∧ LocallyDecides τ T fun π => P j (ρ.pull π)

theorem Switches.mono {τ' : CNF W} {τ : CNF V} {S k D D'} (h : Switches τ' τ S k D) (hD : D ≤ D') : Switches τ' τ S k D' := by
  intro ι s P few narrow
  obtain ⟨ρ, hρ, trees⟩ := h ι s P few narrow
  exact ⟨ρ, hρ, fun j hj => (trees j hj).imp fun _ hT => ⟨hT.1.trans hD, hT.2⟩⟩

end DepthHierarchy
