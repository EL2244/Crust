import DecodingToLWE.LongLists.BranchingPrograms

/-! # The tree of a pass (Definition 9.4)

Each summand of a pad is cancelled by an entry of the step before, and that entry has a pad of its own. So the seeds of one
pass are linked into a tree of depth `g`.

The summands of a pad are indexed by `H`. A *seed* `H → V` chooses a *label* for each. A *node* is a vertex with a label, and a
*table* holds a seed for each node. The child `none` of a vertex, the paper's child 0, inherits its label. The child `h` gets
entry `h` of the seed that the table assigns to the parent. -/

noncomputable section
namespace DecodingToLWE.Garbling
open Classical
local prefix:max "#" => Fintype.card
variable {g : ℕ} {H V M : Type} [AddCommMonoid M]

/-! ## Vertices -/

variable (g H) in
/-- A vertex is given by the path to it from the root. A path shorter than `g` is filled up with `none`. -/
abbrev Vertex := Fin g → Option H

/-- The root, and the first vertex of every level. -/
def leftmost : Vertex g H := fun _ => none

/-- The ancestor of `π` on level `l`. -/
def ancestor (l : ℕ) (π : Vertex g H) : Vertex g H := fun k => if k.val < l then π k else none

theorem ancestor_update (π : Vertex g H) (k : Fin g) (o : Option H) {l : ℕ} (h : l ≤ k.val) :
    ancestor l (Function.update π k o) = ancestor l π := by
  funext j
  unfold ancestor
  split
  exacts [Function.update_of_ne (by rintro rfl; omega) .., rfl]

section
variable [Fintype H] {l : ℕ} {π : Vertex g H}

theorem card_vertex : #(Vertex g H) = (#H + 1) ^ g := by rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- The number of leaves bounds the number of children and the depth. -/
theorem le_of_card_vertex [NeZero g] [Nonempty H] {z : ℕ} (h : #(Vertex g H) ≤ z) : 2 ≤ z ∧ #H ≤ z ∧ g ≤ z := by
  have pos := Fintype.card_pos (α := H)
  have children : #H + 1 ≤ (#H + 1) ^ g := Nat.le_self_pow (NeZero.ne g) _
  have depth : g ≤ (#H + 1) ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) g)
  rw [card_vertex] at h
  omega

variable (g H) in
/-- The vertices on level `l`. -/
def level (l : ℕ) : Finset (Vertex g H) := Finset.univ.filter fun π => ∀ k : Fin g, l ≤ k.val → π k = none

theorem mem_level : π ∈ level g H l ↔ ∀ k : Fin g, l ≤ k.val → π k = none := by simp [level]

theorem level_zero : level g H 0 = {leftmost} := by ext π; simp [mem_level, funext_iff, leftmost]

theorem level_last : level g H g = Finset.univ := Finset.eq_univ_of_forall fun _ => mem_level.2 fun k h => by omega

theorem ancestor_level (h : π ∈ level g H l) : ancestor l π = π := by
  funext k
  unfold ancestor
  split
  exacts [rfl, (mem_level.1 h k (by omega)).symm]

theorem update_level {k : Fin g} (h : π ∈ level g H k) : Function.update π k none = π := by
  rw [← mem_level.1 h k le_rfl, Function.update_eq_self]

/-- A level consists of the children of the level before. -/
theorem sum_level (k : Fin g) (F : Vertex g H → M) :
    ∑ π ∈ level g H (k.val + 1), F π = ∑ π ∈ level g H k, ∑ o, F (Function.update π k o) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun π _ => (Function.update π k none, π k)) (fun p _ => Function.update p.1 k p.2) (fun π h => ?_)
    (fun p h => ?_) (by simp) (fun p h => by simp [update_level (Finset.mem_product.1 h).1]) (by simp)
  · refine Finset.mem_product.2 ⟨mem_level.2 fun j hj => ?_, Finset.mem_univ _⟩
    by_cases e : j = k
    · simp [e]
    · exact (Function.update_of_ne e _ _).trans (mem_level.1 h j (by have := Fin.val_ne_of_ne e; omega))
  · refine mem_level.2 fun j hj => ?_
    exact (Function.update_of_ne (by rintro rfl; omega) _ _).trans (mem_level.1 (Finset.mem_product.1 h).1 j (by omega))

end

/-! ## Labels -/

variable (g H V) in
abbrev Node := Vertex g H × V

variable (g H V) in
/-- One table for each level. -/
abbrev Tables := Fin g → Node g H V → H → V

/-- Child `o` of the node `a` on level `k`, if `a` has the given seed. -/
def child (k : Fin g) (seed : H → V) (a : Node g H V) (o : Option H) : Node g H V := (Function.update a.1 k o, o.elim a.2 seed)

variable [Nonempty V] (T : Tables g H V)

/-- The root has the same label in every tree. -/
def root : Node g H V := (leftmost, Classical.arbitrary V)

/-- The label of the ancestor of `π` on a given level. -/
def label (π : Vertex g H) : ℕ → V
  | 0 => Classical.arbitrary V
  | l + 1 => if h : l < g then (π ⟨l, h⟩).elim (label π l) (T ⟨l, h⟩ (ancestor l π, label π l)) else Classical.arbitrary V

/-- The vertex `π` of level `l` with its label. -/
def node (l : ℕ) (π : Vertex g H) : Node g H V := (π, label T π l)

theorem label_succ (π : Vertex g H) (k : Fin g) :
    label T π (k.val + 1) = (π k).elim (label T π k) (T k (ancestor k π, label T π k)) := by rw [label, dite_eq_left k.2]

theorem node_leftmost (l : ℕ) : node T l leftmost = root := by
  refine congrArg (Prod.mk leftmost) ?_
  induction l with
  | zero => rfl
  | succ l ih => rw [label]; split; exacts [ih, rfl]

theorem label_update (π : Vertex g H) (k : Fin g) (o : Option H) {l : ℕ} (h : l ≤ k.val) :
    label T (Function.update π k o) l = label T π l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have lt : l < g := by omega
    rw [label, label, dite_eq_left lt, dite_eq_left lt, ih (by omega), ancestor_update π k o (by omega), Function.update_of_ne]
    rintro rfl
    simp at h

/-- The nodes of a level are the children of those on the level before. This is the paper's linear map Φ. -/
theorem sum_children [Fintype H] (k : Fin g) (F : Node g H V → M) :
    ∑ π ∈ level g H k, ∑ o, F (child k (T k (node T k π)) (node T k π) o) =
      ∑ π ∈ level g H (k.val + 1), F (node T (k.val + 1) π) := by
  rw [sum_level]
  refine Finset.sum_congr rfl fun π h => Finset.sum_congr rfl fun o _ => congrArg (fun z => F (_, z)) ?_
  rw [label_succ, label_update T π k o le_rfl, ancestor_update π k o le_rfl, ancestor_level h, Function.update_self]
  rfl

/-- **Decrypting the tree.** If branching programs compute the entries of the tables, then a leaf can work out its own label, from
the root downwards. -/
theorem label_branching [Fintype V] {J Seg Ct : Type} [Layout Ct] {T : Ct → (J → Seg) → Tables g H V} {w m : ℕ} [NeZero w]
    [Nonempty H] (entries : ∀ k a h, Branching w m (T · · k a h)) (π : Vertex g H) {l : ℕ} (le : l ≤ g) :
    Branching (#V * w) (l * m) fun ct x => label (T ct x) π l := by
  induction l with
  | zero => rw [Nat.zero_mul]; exact ⟨_, fun _ _ => rfl⟩
  | succ l ih =>
    simp only [Nat.succ_mul, label_succ _ π ⟨l, le⟩]
    refine (ih (by omega)).bind (h := fun z ct x => (π ⟨l, le⟩).elim z (T ct x ⟨l, le⟩ (ancestor l π, z))) (fun z => ?_) le_rfl
    cases π ⟨l, le⟩ with
    | none => exact (entries ⟨l, le⟩ root (Classical.arbitrary H)).map fun _ => z
    | some h => exact entries _ _ h

end DecodingToLWE.Garbling
