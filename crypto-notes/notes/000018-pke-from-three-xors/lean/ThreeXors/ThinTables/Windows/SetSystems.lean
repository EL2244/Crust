import ThreeXors.ThinTables.Tables.BlindTables
import ThreeXors.ThinTables.Windows.Literals

/-! # Set systems

Definition 18.3 and Lemma 18.4(a), (b). A set system (`System`) gives each literal a set of coordinates (`real`), and
each term the intersection of the sets of its literals (`meet`). A κ-basic set is the part, in one zone, of the set of a
consistent term of at most κ literals. `Meets` says that all these sets are large, and `space` is the thin code U_κ
spanned by the tables that are blind to one of them. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

/-- The three zones: the lower zone X₀, its complement X₁, and the set of all coordinates. -/
inductive Zone : Type
  | low
  | high
  | all
  deriving DecidableEq

instance : Fintype Zone := ⟨{.low, .high, .all}, fun z => by cases z <;> simp⟩

/-- A set system (Definition 18.3) on the coordinates X, for the signature C and the nodes `Nd`. The paper's X₀, d₁ and
d₂ are `low`, `mid` and `last`. -/
structure System (Nd : Type) (C : Codes) (X : Type) : Type where
  /-- The label carried by each coordinate. -/
  label : X → C.Label
  /-- The coordinates that form the lower zone. -/
  low : Finset X
  /-- The coordinates picked on the way from the root to a node. -/
  path : Nd → Finset X
  /-- The coordinates below a node. In the tree, they are the tiers that it has not yet reached. -/
  below : Nd → Finset X
  /-- How far a node is from the root. -/
  depth : Nd → ℕ
  /-- The root node. -/
  root : Nd
  /-- The depth where paths pass into the lower zone. -/
  mid : ℕ
  /-- The depth at which the leaves lie. -/
  last : ℕ
  path_root : path root = ∅
  depth_root : depth root = 0
  mid_le_last : mid ≤ last
  /-- At depths less than `mid`, the whole lower zone is still below a node. -/
  low_subset_below : ∀ ν, depth ν < mid → low ⊆ below ν
  /-- Up to the depth `mid`, paths stay in the upper zone. -/
  disjoint_path_low : ∀ ν, depth ν ≤ mid → Disjoint (path ν) low
  /-- From the depth `mid` on, only coordinates of the lower zone are below a node. -/
  below_subset_low : ∀ ν, mid ≤ depth ν → below ν ⊆ low
  /-- Nothing is below a leaf. -/
  below_last : ∀ ν, depth ν = last → below ν = ∅

namespace System

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- The set of a node: its path together with the coordinates below it. -/
def la (ν : Nd) : Finset X := σ.path ν ∪ σ.below ν

/-- The set of coordinates that lie in a zone. -/
def zone : Zone → Finset X
  | .low => σ.low
  | .high => σ.lowᶜ
  | .all => univ

open Classical in
/-- The set of a literal: the set of the node, or else the coordinates whose label satisfies the literal. -/
noncomputable def real : Lit Nd C → Finset X
  | .node ν => σ.la ν
  | l => {x | l.Holds (σ.label x)}

/-- The set of the term L: the intersection of the sets of its literals. -/
noncomputable def meet (L : Finset (Lit Nd C)) : Finset X := L.inf σ.real

/-- The part of the set of the term L that lies in the zone z. It is κ-basic if L is consistent and has at most κ
literals. -/
noncomputable def basicSet (z : Zone) (L : Finset (Lit Nd C)) : Finset X := σ.zone z ∩ σ.meet L

open Classical in
/-- The set of sign s of the name y in the region code c. In each region the name picks one chunk, and the set takes the
side s of that chunk. So few literals give very many cuts. -/
noncomputable def coded (s : Bool) (c : C.Region) (y : C.Area → C.Chunk) : Finset X :=
  univ.biUnion fun j => σ.real (.reg s c j (y j))

/-- The system is κ-wise w-intersecting, for κ = `ka`: every κ-basic set has at least w coordinates. -/
def Meets (ka w : ℕ) : Prop := ∀ z L, #L ≤ ka → NoClash L → w ≤ #(σ.basicSet z L)

/-- The thin code U_κ, for κ = `ka`: the sum of the spaces Bl(W) over all κ-basic sets W. -/
noncomputable def space (ka : ℕ) : Submodule F2 (Table X) :=
  ⨆ (z : Zone) (L : Finset (Lit Nd C)) (_ : #L ≤ ka ∧ NoClash L), Bl (σ.basicSet z L)

variable {σ} {x : X} {L L' : Finset (Lit Nd C)}

@[simp] theorem real_node (ν : Nd) : σ.real (.node ν) = σ.la ν := rfl
theorem mem_real_reg {s c j a} :
    x ∈ σ.real (.reg s c j a) ↔ (σ.label x).area c = j ∧ (σ.label x).half c j a = s :=
  open Classical in mem_filter_univ x
theorem mem_real_plain {s y} : x ∈ σ.real (.plain s y) ↔ (σ.label x).plain y = s :=
  open Classical in mem_filter_univ x
theorem mem_real_part {s p i} : x ∈ σ.real (.part s p i) ↔ ((σ.label x).cell p = some i ↔ s = true) :=
  open Classical in mem_filter_univ x

/-- Membership in the set of a literal, for all four kinds of literals at once. -/
theorem mem_real {l : Lit Nd C} : x ∈ σ.real l ↔ l.Holds (σ.label x) ∧ ∀ ν, l = .node ν → x ∈ σ.la ν := by
  cases l <;> simp [mem_real_reg, mem_real_plain, mem_real_part, Lit.Holds]
theorem mem_meet : x ∈ σ.meet L ↔ ∀ l ∈ L, x ∈ σ.real l := by
  rw [← singleton_subset_iff, meet, Finset.le_inf_iff]
  simp

/-- Whether x lies in the set of a name is decided by the chunk that the name picks in the region of x. -/
theorem mem_coded {s c y} :
    x ∈ σ.coded s c y ↔ (σ.label x).half c ((σ.label x).area c) (y ((σ.label x).area c)) = s := by
  simp [coded, mem_real_reg]

@[simp] theorem meet_empty : σ.meet ∅ = univ := inf_empty
@[simp] theorem meet_singleton (l : Lit Nd C) : σ.meet {l} = σ.real l := inf_singleton
@[simp] theorem meet_insert (l : Lit Nd C) : σ.meet (insert l L) = σ.real l ∩ σ.meet L := inf_insert
theorem meet_union : σ.meet (L ∪ L') = σ.meet L ∩ σ.meet L' := inf_union
theorem meet_antitone (h : L ⊆ L') : σ.meet L' ⊆ σ.meet L := inf_mono h
@[simp] theorem basicSet_all : σ.basicSet .all L = σ.meet L := univ_inter _

/-- The two sides of a bipartition are complementary (Lemma 18.4(a)). -/
theorem compl_real_plain (s y) : (σ.real (.plain s y))ᶜ = σ.real (.plain (!s) y) := by
  ext x
  cases s <;> simp [mem_real_plain]

/-- The sets of the two signs of a name are complementary (Lemma 18.4(a)). -/
theorem compl_coded (s c y) : (σ.coded s c y)ᶜ = σ.coded (!s) c y := by
  ext x
  cases s <;> simp [mem_coded]

/-- In each region, the set of a name contains the set of one literal (Lemma 18.4(c)). -/
theorem real_reg_subset_coded (s c) (y : C.Area → C.Chunk) (j) : σ.real (.reg s c j (y j)) ⊆ σ.coded s c y :=
  open Classical in subset_biUnion_of_mem (fun j => σ.real (.reg s c j (y j))) (mem_univ j)

/-- Conflicting literals have disjoint sets (Lemma 18.4(a)). -/
theorem disjoint_real_of_clash {l l' : Lit Nd C} (h : l.Clash l') : Disjoint (σ.real l) (σ.real l') :=
  disjoint_left.2 fun _ hx hx' => Lit.not_clash_of_holds (mem_real.1 hx).1 (mem_real.1 hx').1 h

omit [Fintype X] in
/-- The set of a leaf is its path (Lemma 18.4(b)). -/
theorem la_last {ν : Nd} (h : σ.depth ν = σ.last) : σ.la ν = σ.path ν := by
  rw [la, σ.below_last ν h, union_empty]

/-- At the depth d₁, the part of the set of a node in the upper zone is its path (Lemma 18.4(b)). -/
theorem la_inter_high {ν : Nd} (h : σ.depth ν = σ.mid) : σ.la ν ∩ σ.lowᶜ = σ.path ν := by
  ext x
  have : x ∈ σ.path ν → x ∉ σ.low := fun hx => disjoint_left.1 (σ.disjoint_path_low ν h.le) hx
  have := @σ.below_subset_low ν h.ge x
  simp only [la, mem_inter, mem_union, mem_compl]
  tauto

omit [Fintype X] in
/-- The set of a node of depth less than d₁ contains the lower zone (Lemma 18.4(b)). -/
theorem low_subset_la {ν : Nd} (h : σ.depth ν < σ.mid) : σ.low ⊆ σ.la ν :=
  (σ.low_subset_below ν h).trans subset_union_right

/-- A table that is blind to a κ-basic set lies in U_κ. -/
theorem Bl_basicSet_le_space {ka : ℕ} (z : Zone) (hL : #L ≤ ka) (h : NoClash L) : Bl (σ.basicSet z L) ≤ σ.space ka :=
  le_iSup_of_le z (le_iSup₂_of_le L ⟨hL, h⟩ le_rfl)

end System

end Pke.Keys
