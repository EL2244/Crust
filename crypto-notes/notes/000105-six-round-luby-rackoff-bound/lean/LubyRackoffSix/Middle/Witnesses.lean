import LubyRackoffSix.Middle.Imposing
import LubyRackoffSix.Middle.Weights

/-!
# Chains and witnesses (Section 6.3)

A chain records how the switching gets from one ball to another. It carries a value `λ` along, such that the ball where it
stands lies in the bin `λ · g₀` or `λ · g₁`. This value depends on the route only, and not on `X` and `Y`. A witness is a
pair of chains at whose ends something goes wrong.

The paper finds a witness first, and then shortens it until its steps are independent. Here the search stops as soon as it
meets two related queries, so the witnesses that occur are independent by construction. For the same reason a chain is not
asked to visit distinct classes: that only matters for independence, and leaving it out can only increase the count.
-/

noncomputable section
namespace LubyRackoffSix
open Finset
open scoped Pointwise

variable {G H ι : Type}

/-- A step is an equation on `Y` or on `X`. -/
inductive Step (ι G : Type)
  /-- A step of type `Y`, which says `Y u = Y i`. -/
  | tie (u i : ι)
  /-- A step of type `ε`, which says `X i = value · g ε`. -/
  | jump (ε : Bool) (i : ι) (value : G)
  deriving Fintype

/-- The type of a step is `none` for a tie and `some ε` for a jump. -/
abbrev StepType := Option Bool

/-- Chains from `t` have steps of all three types. Chains from `j` stay in the cluster of `j`. -/
def allowedTypes : Bool → Finset StepType
  | false => univ
  | true => {none}

/-- The step of a given type from a query with its value to the query `i`. -/
def stepTo (x : ι × G) (i : ι) : StepType → Step ι G
  | none => .tie x.1 i
  | some ε => .jump ε i x.2

/-- Something that can go wrong at the ends of two chains, each a query with its value. It may need a step of its own. -/
abbrev Accident (ι G : Type) := ι × G → ι × G → Family (Step ι G)

/-- The values are equal: the ties along the way add up to the new equation. -/
def Accident.sameValue : Accident ι G := fun x x' => {S | x.2 = x'.2 ∧ S = 0}

/-- The two queries collide at `Y`, which closes a cycle. -/
def Accident.cycle : Accident ι G := fun x x' => {{.tie x.1 x'.1}}

namespace Words
variable [Group G] (w : Words ι G H) (K K' : Finset StepType)

/-- Where that step leads. -/
def arrive (x : ι × G) (i : ι) (σ : StepType) : ι × G := (i, if σ = none then w.r i * (w.r x.1)⁻¹ * x.2 else x.2)

/-- Passing to another query of the same `l`-class takes no step. -/
def slide (x : ι × G) (u : ι) : ι × G := (u, w.a u * (w.a x.1)⁻¹ * x.2)

/-- Definition 6.5. `w.Chain K x y S`: a chain with the steps `S`, of types in `K`, enters its first class at `x` and its
last at `y`. -/
inductive Chain (x : ι × G) : ι × G → Multiset (Step ι G) → Prop
  | nil : Chain x x 0
  | snoc {y S σ u} (i : ι) : Chain x y S → σ ∈ K → w.l y.1 = w.l u →
      Chain x (w.arrive (w.slide y u) i σ) (stepTo (w.slide y u) i σ ::ₘ S)

/-- The family of all chains from `x` to `y`. -/
def chains (x y : ι × G) : Family (Step ι G) := {S | w.Chain K x y S}

/-- A chain from `x` to any query of its last class, followed by a member of `Q` for that query and its value. -/
def reaching (x : ι × G) (Q : ι × G → Family (Step ι G)) : Family (Step ι G) :=
  ⋃ y, w.chains K x y + ⋃ (v) (_ : w.l y.1 = w.l v), Q (w.slide y v)

/-- Chains from `x` and from `x'` with an accident at their ends. -/
def twoChains (x x' : ι × G) (Q : Accident ι G) : Family (Step ι G) := w.reaching K x fun y => w.reaching K' x' (Q y)

/-- A path witness has a chain from `t` and a chain from `j`. -/
def paths (t j : ι) (Q : Accident ι G) : Family (Step ι G) :=
  w.twoChains (allowedTypes false) (allowedTypes true) (t, w.r t) (j, w.r j) Q

/-- A fork witness has a chain from `t` that branches in two. -/
def forks (t : ι) (Q : Accident ι G) : Family (Step ι G) := ⋃ y, w.chains K (t, w.r t) y + w.twoChains K K y y Q

/-- The two queries collide at `r`, so their words `Y` are dependent. -/
def related : Accident ι G := fun x x' => {S | (x.1 ≠ x'.1 ∧ w.r x.1 = w.r x'.1) ∧ S = 0}

/-- The values satisfy `λ g₀ = λ' g₁`, which is one more equation on `X t`. -/
def overlap (t : ι) : Accident ι G := fun x x' => {{.jump true t (w.r t * x.2⁻¹ * x'.2)}}

/-- Definition 6.6: the ways in which the switching for the equation between `t` and `j` can fail. The letters are those of
the list in Section 6.4. -/
inductive Witness (t j : ι) (S : Multiset (Step ι G)) : Prop
  /-- (a) The two queries are tied from the start. -/
  | sameClass : w.l t = w.l j ∧ S = 0 → Witness t j S
  /-- (a) A chain from `t` is tied to the cluster of `j`. -/
  | cycle : S ∈ w.paths t j .cycle → Witness t j S
  /-- (b) Related queries, one on each side. -/
  | relatedPath : S ∈ w.paths t j w.related → Witness t j S
  /-- (c) Related queries on the same side. -/
  | relatedFork (side : Bool) : S ∈ w.forks (allowedTypes side) (anchor t j side) w.related → Witness t j S
  /-- (d) The switching reaches the cluster of `j` whatever `g₀` and `g₁` are. -/
  | sameValue : S ∈ w.paths t j .sameValue → Witness t j S
  /-- (e) The switching reaches the cluster of `j` by chance. -/
  | overlapPath : S ∈ w.paths t j (w.overlap t) → Witness t j S
  /-- (f) Two swaps overlap. -/
  | overlapFork : S ∈ w.forks (allowedTypes false) t (w.overlap t) → Witness t j S

/-- The family of all witnesses for the equation between `t` and `j`. -/
def witnesses (t j : ι) : Family (Step ι G) := {S | w.Witness t j S}

/-! ## Trees of chains -/

variable {w K} {x y z root : ι × G} {A B S : Multiset (Step ι G)} {T : Set (ι × G)}

theorem Chain.trans (h : w.Chain K x y A) (h' : w.Chain K y z B) : w.Chain K x z (A + B) := by
  induction h' with
  | nil => simpa using h
  | snoc i _ allowed same ih => rw [Multiset.add_cons]; exact ih.snoc i allowed same

theorem Chain.add_mem_reaching (h : w.Chain K x y A) {v : ι} (same : w.l y.1 = w.l v) {Q : ι × G → Family (Step ι G)}
    (last : B ∈ Q (w.slide y v)) : A + B ∈ w.reaching K x Q :=
  Set.mem_iUnion_of_mem y (Set.add_mem_add h (Set.mem_iUnion₂.2 ⟨v, same, last⟩))

variable (w K root S T) in
/-- Any two points of `T` are the ends of a fork from `root` whose steps are among `S`. -/
def Spans : Prop :=
  ∀ x ∈ T, ∀ x' ∈ T, ∃ y A B B', w.Chain K root y A ∧ w.Chain K y x B ∧ w.Chain K y x' B' ∧ A + (B + B') ≤ S

theorem spans_root : w.Spans K root 0 {root} := by
  rintro _ rfl _ rfl
  exact ⟨_, 0, 0, 0, .nil, .nil, .nil, le_rfl⟩

theorem Spans.chain (h : w.Spans K root S T) (hx : x ∈ T) : ∃ A ≤ S, w.Chain K root x A := by
  obtain ⟨y, A, B, B', stem, branch, -, le⟩ := h x hx x hx
  exact ⟨A + B, (add_le_add le_rfl le_self_add).trans le, stem.trans branch⟩

/-- A tree can grow by one step from any of its points. -/
theorem Spans.grow (h : w.Spans K root S T) (hx : x ∈ T) {σ : StepType} {u : ι} (i : ι) (allowed : σ ∈ K)
    (same : w.l x.1 = w.l u) : w.Spans K root (stepTo (w.slide x u) i σ ::ₘ S) (insert (w.arrive (w.slide x u) i σ) T) := by
  rintro z (rfl | hz) z' (rfl | hz')
  · obtain ⟨A, le, stem⟩ := h.chain hx
    exact ⟨_, _, 0, 0, stem.snoc i allowed same, .nil, .nil, by simpa using le⟩
  · obtain ⟨y, A, B, B', stem, left, right, le⟩ := h x hx z' hz'
    exact ⟨y, A, _, B', stem, left.snoc i allowed same, right, by simpa using le⟩
  · obtain ⟨y, A, B, B', stem, left, right, le⟩ := h z hz x hx
    exact ⟨y, A, B, _, stem, left, right.snoc i allowed same, by simpa using le⟩
  · obtain ⟨y, A, B, B', stem, left, right, le⟩ := h z hz z' hz'
    exact ⟨y, A, B, B', stem, left, right, le.trans (Multiset.le_cons_self _ _)⟩

end Words
end LubyRackoffSix
