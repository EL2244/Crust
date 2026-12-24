import ThreeXors.ThinTables.Windows.SetSystems

/-! # The tree

Construction 18.13, with the sizes left open (`Shape`). The coordinates are divided into segments (`Floor`), which are
grouped into tiers. A node is a sequence of steps down the tiers, each of which picks `t` columns of a new segment.
Giving every coordinate a segment, a label and a column for each node defines a set system (`Shape.system`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

/-- The sizes of a tree. It has `2 * half` tiers of `steps + h` segments each, the segment `φ` has `cols φ` columns, and
a step picks `t` of them. Construction 18.13 has `half = κ + 1`, `steps = p`, `h = 5` and `t = z`. -/
structure Shape : Type where
  /-- How many tiers a zone has. -/
  half : ℕ
  /-- How many segments of a tier a path leaves out. -/
  h : ℕ
  /-- How many steps a path takes within a tier. -/
  steps : ℕ
  /-- How many columns a step chooses. -/
  t : ℕ
  /-- How many columns a segment has. -/
  cols : Fin (2 * half) × Fin (steps + h) → ℕ
  steps_pos : 0 < steps
  t_pos : 0 < t
  t_le : ∀ φ, t ≤ cols φ

namespace Shape

variable (τ : Shape)

/-- A segment, given by its tier and its position in that tier. -/
abbrev Floor : Type := Fin (2 * τ.half) × Fin (τ.steps + τ.h)

/-- The rank of a segment: its number when the segments are counted from the bottom up. -/
def rank (φ : τ.Floor) : ℕ := φ.1 * (τ.steps + τ.h) + φ.2

/-- A step consists of a segment and `t` of its columns. -/
abbrev Step : Type := Σ φ : τ.Floor, {T : Finset (Fin (τ.cols φ)) // #T = τ.t}

/-- The sequences of steps that are nodes, listed with the latest step first. No segment occurs twice, and the sequence
goes through the tiers from the top down, with `steps` steps in each. -/
inductive Valid : List τ.Step → Prop
  | nil : Valid []
  | cons {s : τ.Step} {l : List τ.Step} : Valid l → s.1 ∉ l.map Sigma.fst →
      s.1.1 + l.length / τ.steps + 1 = 2 * τ.half → Valid (s :: l)

/-- A node of the tree is the sequence of steps that leads to it from the root. -/
def Node : Type := {l : List τ.Step // τ.Valid l}

variable {τ}

/-- The depth of the tree is at most the number of tiers times the number of steps in a tier. -/
theorem Valid.length_le {l : List τ.Step} (h : τ.Valid l) : l.length ≤ 2 * τ.half * τ.steps := by
  cases h with
  | nil => exact Nat.zero_le _
  | cons _ _ e => exact (Nat.div_lt_iff_lt_mul τ.steps_pos).1 (by omega)

/-- An ancestor of a node is a node. -/
theorem Valid.suffix {l l' : List τ.Step} (h : τ.Valid l) (e : l' <:+ l) : τ.Valid l' := by
  induction h with
  | nil => exact List.suffix_nil.1 e ▸ .nil
  | cons h hs hb ih => exact (List.suffix_cons_iff.1 e).elim (· ▸ .cons h hs hb) ih

/-- The entries of a path at the positions below the maximal length determine the node. -/
theorem getElem?_injective :
    Function.Injective fun (ν : τ.Node) (i : Fin (2 * τ.half * τ.steps)) => ν.1[i.1]? := fun ν ν' e =>
  Subtype.ext <| List.ext_getElem? fun i => by
    rcases Nat.lt_or_ge i (2 * τ.half * τ.steps) with hi | hi
    · exact congrFun e ⟨i, hi⟩
    · rw [List.getElem?_eq_none (ν.2.length_le.trans hi), List.getElem?_eq_none (ν'.2.length_le.trans hi)]

instance : Finite τ.Node := .of_injective _ getElem?_injective

noncomputable instance : Fintype τ.Node := .ofFinite _

/-- The bound on the number of nodes that is behind Theorem 18.14(a). -/
theorem card_node_le : Fintype.card τ.Node ≤ (Fintype.card τ.Step + 1) ^ (2 * τ.half * τ.steps) := by
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using
    Fintype.card_le_of_injective _ (getElem?_injective (τ := τ))

/-- At the node `μ`, the path leading to `ν` continues with the step `s`. -/
def Takes (ν μ : τ.Node) (s : τ.Step) : Prop := s :: μ.1 <:+ ν.1

/-- The segment `φ` lies in a tier that the node `ν` has not reached. -/
def Below (φ : τ.Floor) (ν : τ.Node) : Prop := φ.1 + ν.1.length / τ.steps + 1 < 2 * τ.half

section Takes

variable {ν μ : τ.Node} {s : τ.Step}

theorem Takes.valid (h : Takes ν μ s) : τ.Valid (s :: μ.1) := ν.2.suffix h

theorem Takes.length_lt (h : Takes ν μ s) : μ.1.length < ν.1.length := h.length_le

/-- The depth at which a step is taken determines its tier. -/
theorem Takes.block (h : Takes ν μ s) : s.1.1 + μ.1.length / τ.steps + 1 = 2 * τ.half := by
  cases h.valid with
  | cons _ _ hb => exact hb

/-- The node obtained by extending the path of `ν` with the step `s`. -/
def child (ν : τ.Node) (s : τ.Step) (hs : s.1 ∉ ν.1.map Sigma.fst)
    (hb : s.1.1 + ν.1.length / τ.steps + 1 = 2 * τ.half) : τ.Node := ⟨s :: ν.1, .cons ν.2 hs hb⟩

@[simp] theorem length_child (hs hb) : (child ν s hs hb).1.length = ν.1.length + 1 := rfl

theorem takes_child (hs hb) : Takes (child ν s hs hb) ν s := List.suffix_refl _

theorem Takes.child {s' : τ.Step} (h : Takes ν μ s') (hs hb) : Takes (child ν s hs hb) μ s' :=
  List.suffix_cons_iff.2 (.inr h)

end Takes

variable {C : Codes} {X : Type} [Fintype X]

open Classical in
/-- The set system of the tree (Theorem 18.14(b)), given the segment and the label of each coordinate and its column at
each node. The path of a node is the union of the columns that its steps have picked. -/
noncomputable def system (floor : X → τ.Floor) (label : X → C.Label) (col : X → τ.Node → ∀ φ, Fin (τ.cols φ)) :
    System τ.Node C X where
  label := label
  low := {x | (floor x).1 < τ.half}
  path ν := {x | ∃ μ T, Takes ν μ ⟨floor x, T⟩ ∧ col x μ (floor x) ∈ T.1}
  below ν := {x | Below (floor x) ν}
  depth ν := ν.1.length
  root := ⟨[], .nil⟩
  mid := τ.half * τ.steps
  last := 2 * τ.half * τ.steps
  path_root := filter_false_of_mem fun _ _ ⟨_, _, h, _⟩ => Nat.not_lt_zero _ h.length_lt
  depth_root := rfl
  mid_le_last := Nat.mul_le_mul_right _ (by omega)
  low_subset_below ν h := monotone_filter_right _ fun x _ hx => by
    have := (Nat.div_lt_iff_lt_mul τ.steps_pos).2 h
    unfold Below
    omega
  disjoint_path_low ν h := disjoint_filter.2 fun x _ ⟨μ, T, hμ, _⟩ => by
    have := (Nat.div_lt_iff_lt_mul τ.steps_pos).2 (hμ.length_lt.trans_le h)
    have : ((floor x).1 : ℕ) + _ + 1 = _ := hμ.block
    omega
  below_subset_low ν h := monotone_filter_right _ fun x _ hx => by
    have := (Nat.le_div_iff_mul_le τ.steps_pos).2 h
    unfold Below at hx
    omega
  below_last ν h := filter_false_of_mem fun x _ => by
    have := (Nat.le_div_iff_mul_le τ.steps_pos).2 h.ge
    unfold Below
    omega

variable {floor : X → τ.Floor} {label : X → C.Label} {col : X → τ.Node → ∀ φ, Fin (τ.cols φ)} {x : X} {ν : τ.Node}

@[simp] theorem mem_system_low : x ∈ (system floor label col).low ↔ (floor x).1 < τ.half :=
  open Classical in mem_filter_univ x

@[simp] theorem mem_system_path :
    x ∈ (system floor label col).path ν ↔ ∃ μ T, Takes ν μ ⟨floor x, T⟩ ∧ col x μ (floor x) ∈ T.1 :=
  open Classical in mem_filter_univ x

@[simp] theorem mem_system_below : x ∈ (system floor label col).below ν ↔ Below (floor x) ν :=
  open Classical in mem_filter_univ x

@[simp] theorem system_label : (system floor label col).label = label := rfl

@[simp] theorem system_depth : (system floor label col).depth ν = ν.1.length := rfl

@[simp] theorem system_last : (system floor label col).last = 2 * τ.half * τ.steps := rfl

/-- A coordinate lies on the path of a child exactly when it lies on the path of the node or in one of the
columns of the step. -/
theorem mem_path_child {s : τ.Step} (hs hb) : x ∈ (system floor label col).path (child ν s hs hb) ↔
    x ∈ (system floor label col).path ν ∨ floor x = s.1 ∧ col x ν s.1 ∈ s.2.1 := by
  simp only [mem_system_path]
  refine ⟨fun ⟨μ, T, h, hx⟩ => (List.suffix_cons_iff.1 h).elim (fun e => .inr ?_) fun h => .inl ⟨μ, T, h, hx⟩, ?_⟩
  · obtain ⟨rfl, e'⟩ := List.cons.inj e
    obtain rfl : μ = ν := Subtype.ext e'
    exact ⟨rfl, hx⟩
  · obtain ⟨φ, T⟩ := s
    rintro (⟨μ, T', h, hx⟩ | ⟨rfl, hx⟩)
    exacts [⟨μ, T', h.child hs hb, hx⟩, ⟨ν, T, takes_child hs hb, hx⟩]

end Shape

end Pke.Keys
