import ThreeXors.Paper.Definitions

/-! # Pads

A *mask*, or thin table, is a sum of tables that each ignore one of a few large windows of coordinates. A *pad* is a
short sum of products of tables that makes a random mask look like a uniform table. The windows come from a tree. This
file has the definitions of Sections 18.2 and 18.3.

Pads are the conclusion of some theorems and the hypothesis of others. A reader who wants only their composition may
treat `HasPads` as an unspecified proposition, and skip the tree. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography
variable {n : ℕ}

/-! ## Tables and mask systems -/

/-- **Definition 12.44.** A table on n coordinates. Tables are added and multiplied entry by entry, and a circuit reads
all 2^n entries. -/
abbrev Table (n : ℕ) : Type := Str n → F2

/-- The tables that are blind to the window W. -/
def blind (W : Set (Fin n)) : Submodule F2 (Table n) where
  carrier := {f | DependsOn f Wᶜ}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg _ _ same := congrArg₂ (· + ·) (hf same) (hg same)
  smul_mem' c _ hf _ _ same := congrArg (c • ·) (hf same)

/-- **Definition 18.10.** The mask system with the sets Ω and the windows π has pads of width v.

Cut each set `Ω η` in two, in any way. Then there are keyed tables P and Q, each blind to one side of the cut, such that
a uniform mask plus the sum of their products looks uniform. This is asked of a whole array of 2^v × 2^v tables, and
with every table blind to a further window D. Nothing is asked of the cost of computing P and Q. -/
def HasPadsOfWidth {Y E : Type} [Fintype Y] (Ω : Y → Set (Fin n)) (π : E → Set (Fin n)) (v S : ℕ) (ε : ℝ) : Prop :=
  ∀ (D : Set (Fin n)) (cut : Y → Set (Fin n)),
    ∃ (Key : Type) (_ : Finite Key) (_ : Nonempty Key) (P Q : Key → Y → Str v → Table n),
      (∀ k η α, P k η α ∈ blind (D ∪ Ω η \ cut η) ∧ Q k η α ∈ blind (D ∪ Ω η ∩ cut η)) ∧
      let masks : Submodule F2 (Table n) := ⨆ ϑ, blind (D ∪ π ϑ)
      (law fun ((k, ζ) : Key × (Str v → Str v → masks)) α β => (ζ α β : Table n) + ∑ η, P k η α * Q k η β) ≈[S, ε]
        law fun (f : Str v → Str v → blind D) α β => (f α β : Table n)

/-! ## The tree

The coordinates are divided into segments of rapidly growing size, and the segments into tiers. A step sorts one segment
into columns and picks z of them. A node is a sequence of steps that descends through the tiers. -/

/-- The number B of tiers. -/
def tiers (κ : ℕ) : ℕ := 2 * (κ + 1)

/-- The number p of steps that a node takes in each tier. A tier has p + 5 segments. -/
def stepsPerTier (κ : ℕ) : ℕ := κ * (κ + 5) + 1

/-- The number R of segments. -/
def segments (κ : ℕ) : ℕ := tiers κ * (stepsPerTier κ + 5)

/-- The exponent E. The tree needs ω^E z coordinates. -/
def exponent (κ : ℕ) : ℕ := (fun e => κ * (e + 2) + 8)^[segments κ] 6

/-- The numbers that determine the tree of **Construction 18.13,** on n coordinates. -/
structure PadTree where
  (κ j z n : ℕ)

namespace PadTree
variable (t : PadTree)

/-- The factor ω separates a large quantity from a small one. It is also the number of products at each node. -/
abbrev ω : ℕ := 2 ^ t.j

/-- There will be at most 2^u nodes. -/
abbrev u : ℕ := t.ω * t.z

/-- The pads will have the width 4ℓ. -/
abbrev ℓ : ℕ := t.ω * t.u

/-- The hypothesis of Theorem 18.14, under which the tree fits on its coordinates. -/
def Fits : Prop := 0 < t.κ ∧ segments t.κ * (segments t.κ + exponent t.κ * t.j + 2) ≤ t.ω ∧
  0 < t.z ∧ t.ω ^ exponent t.κ * t.z ≤ t.n

/-- Segment number r starts at the coordinate z · `start r`. -/
def start : ℕ → ℕ
  | 0 => 0
  | r + 1 => start r + 24 * t.ω ^ 2 * (t.ω * (10 * t.ω ^ 2 + start r)) ^ t.κ

/-- The coordinates of segment number r. The last segment takes all that remain. -/
def segment (r : Fin (segments t.κ)) : Set (Fin t.n) :=
  {x | t.z * t.start r ≤ x.val ∧ (x.val < t.z * t.start (r.val + 1) ∨ r.val + 1 = segments t.κ)}

/-- The number of columns of segment number r. -/
def columns (r : ℕ) : ℕ := t.z * (t.ω * (10 * t.ω ^ 2 + t.start r))

/-- A step consists of a segment and z of its columns. -/
abbrev Step : Type := Σ r : Fin (segments t.κ), {T : Finset (Fin (t.columns r)) // T.card = t.z}

/-- The tier of segment number r. -/
def tier (r : Fin (segments t.κ)) : ℤ := (r.val / (stepsPerTier t.κ + 5) : ℕ)

/-- The tier that is reached after the steps ν. It falls from B - 1 to -1. -/
def tierAfter (ν : List t.Step) : ℤ := tiers t.κ - 1 - (ν.length / stepsPerTier t.κ : ℕ)

/-- A node is a list of steps on different segments, each in the tier that the earlier steps have reached. The last step
is written first, so the ancestors of a node are its suffixes. -/
def IsNode (ν : List t.Step) : Prop := (ν.map (·.1)).Nodup ∧ ∀ τ μ, τ :: μ <:+ ν → t.tier τ.1 = t.tierAfter μ

/-- The nodes whose depth satisfies a condition. -/
abbrev Nodes (depth : ℕ → Prop) : Type := {ν // t.IsNode ν ∧ depth ν.length}

instance (depth : ℕ → Prop) : Fintype (t.Nodes depth) :=
  .ofInjective _ (Subtype.impEmbedding _ List.Nodup fun _ h => h.1.1.of_map _).injective

/-- A choice of columns: at each node, the coordinates of each segment are sorted into its columns. -/
abbrev Columns : Type := List t.Step → ∀ r, t.segment r → Fin (t.columns r)

variable {t}

/-- The path π(ν) of a node consists of the coordinates in the columns that its steps have picked. -/
def path (col : t.Columns) (ν : List t.Step) : Set (Fin t.n) :=
  {x | ∃ τ μ, τ :: μ <:+ ν ∧ ∃ h : x ∈ t.segment τ.1, col μ τ.1 ⟨x, h⟩ ∈ τ.2.val}

/-- The set of a node consists of its path and the tiers that it has not reached. -/
def nodeSet (col : t.Columns) (ν : List t.Step) : Set (Fin t.n) :=
  path col ν ∪ {x | ∃ r, x ∈ t.segment r ∧ t.tier r < t.tierAfter ν}

/-- **The tree has pads.** Choose any columns, and truncate the tree at any depth e. The paths of the nodes of depth e
are the windows of the masks, and each node above them contributes ω products. -/
def HasPads (t : PadTree) (S : ℕ) (ε : ℝ) : Prop := ∀ col : t.Columns, ∀ e ≤ tiers t.κ * stepsPerTier t.κ,
  HasPadsOfWidth (fun η : t.Nodes (· < e) × Fin t.ω => nodeSet col η.1) (fun ν : t.Nodes (· = e) => path col ν)
    (4 * t.ℓ) S ε

end PadTree
end ThreeXors.Paper
