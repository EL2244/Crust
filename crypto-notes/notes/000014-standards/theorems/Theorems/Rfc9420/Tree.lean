import Standards.Rfc9420

/-! What the text asserts of ratchet trees. `⟨x⟩ ∈ P.subtree` says that the subtree with the head `P` contains `x`. -/
namespace Standards.Rfc9420
open Rfc9846 (uint32)

variable {d i j k : Nat}

/-! ## Nodes -/

namespace Place

/-- 4.1: a subtree contains its head. -/
theorem self_mem_subtree (x : Place d k) : ⟨x⟩ ∈ x.subtree := by cases k <;> simp [subtree]

private theorem mem_subtree_succ {y : AnyPlace d} {P : Place d (k + 1)} :
    y ∈ P.subtree ↔ y ∈ P.left.subtree ∨ y = ⟨P⟩ ∨ y ∈ P.right.subtree := by simp [subtree]

private theorem level_le {y : Place d j} {P : Place d k} (h : ⟨y⟩ ∈ P.subtree) : j ≤ k := by
  induction k with
  | zero => simp [subtree] at h; omega
  | succ k ih =>
    rcases mem_subtree_succ.1 h with h | h | h
    · have := ih h; omega
    · cases h; omega
    · have := ih h; omega

private theorem children_mem {y : Place d (j + 1)} {P : Place d k} (h : ⟨y⟩ ∈ P.subtree) :
    ⟨y.left⟩ ∈ P.subtree ∧ ⟨y.right⟩ ∈ P.subtree := by
  induction k with
  | zero => have := level_le h; omega
  | succ k ih =>
    rcases mem_subtree_succ.1 h with h | h | h
    · simp [mem_subtree_succ, ih h]
    · cases h; simp [mem_subtree_succ, self_mem_subtree]
    · simp [mem_subtree_succ, ih h]

/-- 4.1: the descendants of a node that a subtree contains are in the subtree. -/
theorem subtree_trans {z : AnyPlace d} {y : Place d j} {P : Place d k} (h : z ∈ y.subtree) (h' : ⟨y⟩ ∈ P.subtree) :
    z ∈ P.subtree := by
  induction j with
  | zero => simp [subtree] at h; exact h ▸ h'
  | succ j ih =>
    rcases mem_subtree_succ.1 h with h | rfl | h
    · exact ih h (children_mem h').1
    · exact h'
    · exact ih h (children_mem h').2

/-- 4.1: the tree contains every node. -/
theorem mem_subtree_root (x : Place d k) : ⟨x⟩ ∈ (root : Place d d).subtree := by
  induction x with
  | root => exact self_mem_subtree _
  | left P ih => exact (children_mem ih).1
  | right P ih => exact (children_mem ih).2

private theorem le_depth (x : Place d k) : k ≤ d := level_le x.mem_subtree_root

/-- A node in a subtree is its head, or its parent is in the subtree. -/
private theorem parent_mem {y : Place d (j + 1)} {P : Place d k}
    (h : ⟨y.left⟩ ∈ P.subtree ∨ ⟨y.right⟩ ∈ P.subtree) : j = k ∨ ⟨y⟩ ∈ P.subtree := by
  induction k with
  | zero => left; rcases h with h | h <;> (have := level_le h; omega)
  | succ k ih =>
    have step {Q : Place d k} (hQ : Q = P.left ∨ Q = P.right)
        (h : ⟨y.left⟩ ∈ Q.subtree ∨ ⟨y.right⟩ ∈ Q.subtree) : j = k + 1 ∨ ⟨y⟩ ∈ P.subtree := by
      right
      by_cases e : j = k
      · subst e
        have one {a b : Place d j} (h : ⟨a⟩ ∈ b.subtree) : a = b := by
          cases j with
          | zero => simpa [subtree] using h
          | succ j =>
            rcases mem_subtree_succ.1 h with h | h | h
            · have := level_le h; omega
            · cases h; rfl
            · have := level_le h; omega
        rcases hQ with rfl | rfl <;> rcases h with h | h <;> cases one h <;> exact self_mem_subtree _
      · rcases hQ with rfl | rfl <;> simp [mem_subtree_succ, (ih h).resolve_left e]
    rcases h with h | h <;> rcases mem_subtree_succ.1 h with h | h | h
    · exact step (.inl rfl) (.inl h)
    · left; injection h
    · exact step (.inr rfl) (.inl h)
    · exact step (.inl rfl) (.inr h)
    · left; injection h
    · exact step (.inr rfl) (.inr h)

private theorem eq_of_mem {a b : Place d k} (h : ⟨a⟩ ∈ b.subtree) : a = b := by
  cases k with
  | zero => simpa [subtree] using h
  | succ k =>
    rcases mem_subtree_succ.1 h with h | h | h
    · have := level_le h; omega
    · cases h; rfl
    · have := level_le h; omega

/-- 4.1: a node has one ancestor on a level. -/
theorem ancestor_unique {y : Place d j} {P Q : Place d k} (h : ⟨y⟩ ∈ P.subtree) (h' : ⟨y⟩ ∈ Q.subtree) : P = Q := by
  induction y with
  | root =>
    obtain rfl : d = k := Nat.le_antisymm (level_le h) P.le_depth
    rw [← eq_of_mem h, ← eq_of_mem h']
  | @left j y ih =>
    by_cases e : j = k
    · subst e; rw [← eq_of_mem h, ← eq_of_mem h']
    · exact ih ((parent_mem (.inl h)).resolve_left e) ((parent_mem (.inl h')).resolve_left e)
  | @right j y ih =>
    by_cases e : j = k
    · subst e; rw [← eq_of_mem h, ← eq_of_mem h']
    · exact ih ((parent_mem (.inr h)).resolve_left e) ((parent_mem (.inr h')).resolve_left e)

private theorem not_both {y : AnyPlace d} {P : Place d (k + 1)} (h : y ∈ P.left.subtree) : y ∉ P.right.subtree :=
  fun h' => nomatch ancestor_unique (y := y.place) h h'

private theorem parent_not_mem (P : Place d (k + 1)) (Q : Place d k) : ⟨P⟩ ∉ Q.subtree :=
  fun h => by have := level_le h; omega

/-- 4.1: the leaves of a subtree. -/
theorem mem_leaves {L : Leaf d} {P : Place d k} : L ∈ P.leaves ↔ ⟨L⟩ ∈ P.subtree := by
  induction k with
  | zero => simp [leaves, subtree]
  | succ k ih => simp [leaves, subtree, ih]

end Place

/-! ## Values of nodes -/

namespace Tree
open Place
variable (t : Tree d)

private theorem subtree_congr {t t' : Tree d} {y : Place d j} {P : Place d k} (h : ⟨y⟩ ∈ P.subtree)
    (e : t.subtree P = t'.subtree P) : t.subtree y = t'.subtree y := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.1 (level_le h); rwa [eq_of_mem h]
  | succ k ih =>
    rcases mem_subtree_succ.1 h with h | h | h
    · exact ih h (congrArg Tree.left e)
    · cases h; exact e
    · exact ih h (congrArg Tree.right e)

private theorem subtree_eq_leaf (L : Leaf d) : t.subtree L = leaf (t.leafNode L) := by
  unfold leafNode; split; assumption

private theorem subtree_eq_parent (P : Place d (k + 1)) :
    t.subtree P = parent (t.parentNode P) (t.subtree P.left) (t.subtree P.right) := by
  unfold parentNode; split; simp [subtree, *, Tree.left, Tree.right]

/-- 4.1.1: a subtree is determined by the values of its nodes. -/
theorem subtree_ext {t t' : Tree d} {x : Place d k} (leaves : ∀ L, ⟨L⟩ ∈ x.subtree → t.leafNode L = t'.leafNode L)
    (parents : ∀ j (P : Place d (j + 1)), ⟨P⟩ ∈ x.subtree → t.parentNode P = t'.parentNode P) :
    t.subtree x = t'.subtree x := by
  induction k with
  | zero => rw [subtree_eq_leaf, subtree_eq_leaf, leaves _ (self_mem_subtree _)]
  | succ k ih =>
    rw [subtree_eq_parent, subtree_eq_parent t', parents _ _ (self_mem_subtree _),
      ih (fun L h => leaves L (by simp [mem_subtree_succ, h])) fun j P h => parents j P (by simp [mem_subtree_succ, h]),
      ih (fun L h => leaves L (by simp [mem_subtree_succ, h])) fun j P h => parents j P (by simp [mem_subtree_succ, h])]

theorem ext {t t' : Tree d} (leaves : ∀ L, t.leafNode L = t'.leafNode L)
    (parents : ∀ j (P : Place d (j + 1)), t.parentNode P = t'.parentNode P) : t = t' :=
  subtree_ext (x := .root) (fun L _ => leaves L) fun j P _ => parents j P

/-- 4.1.1: replacing a subtree. -/
theorem subtree_replace (x : Place d k) (s : Tree k) : (t.replace x s).subtree x = s := by
  induction x with
  | root => rfl
  | left P ih => simp [replace, subtree, ih, Tree.left]
  | right P ih => simp [replace, subtree, ih, Tree.right]

private theorem replace_other (x : Place d k) (s : Tree k) :
    (∀ L, ⟨L⟩ ∉ x.subtree → (t.replace x s).leafNode L = t.leafNode L) ∧
    ∀ j (P : Place d (j + 1)), ⟨P⟩ ∉ x.subtree → (t.replace x s).parentNode P = t.parentNode P := by
  induction x with
  | root => simp [mem_subtree_root]
  | left Q ih =>
    have e : (t.replace Q.left s).subtree Q.right = t.subtree Q.right := by
      simp [replace, subtree, subtree_replace, Tree.right]
    refine ⟨fun y h => ?_, fun j y h => ?_⟩ <;> by_cases hy : ⟨y⟩ ∈ Q.subtree
    · rcases mem_subtree_succ.1 hy with hy | hy | hy
      · contradiction
      · cases hy
      · simp only [leafNode, subtree_congr hy e]
    · exact (ih _).1 y hy
    · rcases mem_subtree_succ.1 hy with hy | hy | hy
      · contradiction
      · cases hy; rw [replace, parentNode, subtree_replace]; rfl
      · simp only [parentNode, subtree_congr hy e]
    · exact (ih _).2 j y hy
  | right Q ih =>
    have e : (t.replace Q.right s).subtree Q.left = t.subtree Q.left := by
      simp [replace, subtree, subtree_replace, Tree.left]
    refine ⟨fun y h => ?_, fun j y h => ?_⟩ <;> by_cases hy : ⟨y⟩ ∈ Q.subtree
    · rcases mem_subtree_succ.1 hy with hy | hy | hy
      · simp only [leafNode, subtree_congr hy e]
      · cases hy
      · contradiction
    · exact (ih _).1 y hy
    · rcases mem_subtree_succ.1 hy with hy | hy | hy
      · simp only [parentNode, subtree_congr hy e]
      · cases hy; rw [replace, parentNode, subtree_replace]; rfl
      · contradiction
    · exact (ih _).2 j y hy

/-- 4.1.1: setting a node changes that node and no other. -/
theorem leafNode_setLeaf (L M : Leaf d) (node) :
    (t.setLeaf L node).leafNode M = if M = L then node else t.leafNode M := by
  split <;> rename_i h
  · rw [h, setLeaf, leafNode, subtree_replace]
  · exact (t.replace_other ..).1 M fun h' => h (eq_of_mem h')

theorem parentNode_setLeaf (L : Leaf d) (P : Place d (k + 1)) (node) :
    (t.setLeaf L node).parentNode P = t.parentNode P :=
  (t.replace_other ..).2 _ P fun h => by have := level_le h; omega

private theorem setParent_children (P : Place d (k + 1)) (node) :
    (t.setParent P node).subtree P.left = t.subtree P.left ∧
    (t.setParent P node).subtree P.right = t.subtree P.right := by
  simp [setParent, subtree, subtree_replace, Tree.left, Tree.right]

theorem leafNode_setParent (P : Place d (k + 1)) (M : Leaf d) (node) :
    (t.setParent P node).leafNode M = t.leafNode M := by
  by_cases h : ⟨M⟩ ∈ P.subtree
  · rcases mem_subtree_succ.1 h with h | h | h
    · simp only [leafNode, subtree_congr h (t.setParent_children P node).1]
    · cases h
    · simp only [leafNode, subtree_congr h (t.setParent_children P node).2]
  · exact (t.replace_other ..).1 M h

theorem parentNode_setParent (P : Place d (k + 1)) (Q : Place d (j + 1)) (node) :
    (t.setParent P node).parentNode Q = if AnyPlace.mk Q = ⟨P⟩ then node else t.parentNode Q := by
  split <;> rename_i e
  · cases e; rw [setParent, parentNode, subtree_replace]; rfl
  · by_cases h : ⟨Q⟩ ∈ P.subtree
    · rcases mem_subtree_succ.1 h with h | h | h
      · simp only [parentNode, subtree_congr h (t.setParent_children P node).1]
      · contradiction
      · simp only [parentNode, subtree_congr h (t.setParent_children P node).2]
    · exact (t.replace_other ..).2 _ Q h

theorem subtree_setLeaf {L : Leaf d} {x : Place d k} (h : ⟨L⟩ ∉ x.subtree) (node) :
    (t.setLeaf L node).subtree x = t.subtree x :=
  subtree_ext (fun M hM => by rw [leafNode_setLeaf]; split <;> simp_all)
    fun _ _ _ => parentNode_setLeaf ..

theorem subtree_setParent {P : Place d (j + 1)} {x : Place d k} (h : ⟨P⟩ ∉ x.subtree) (node) :
    (t.setParent P node).subtree x = t.subtree x :=
  subtree_ext (fun _ _ => leafNode_setParent ..)
    fun _ Q hQ => by rw [parentNode_setParent]; split <;> simp_all

end Tree

/-! ## Numbers of nodes, indices and positions -/

namespace Place

/-- 4.1.1: a tree of depth `k` has `2^k` leaves and `2^(k+1) - 1` nodes. -/
theorem length_leaves (x : Place d k) : x.leaves.length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [leaves, ih]; omega

theorem length_subtree (x : Place d k) : x.subtree.length = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => have := @Nat.two_pow_pos k; simp [subtree, ih]; omega

theorem index_lt (x : Place d k) : x.index < 2 ^ (d - k) := by
  induction x with
  | root => simp [index]
  | @left k P ih | @right k P ih =>
    have := P.le_depth
    rw [show d - k = d - (k + 1) + 1 by omega, index]; omega

/-- 4.1.1: the leaves are numbered from the left. -/
theorem index_leaves (x : Place d k) : x.leaves.map index = List.range' (2 ^ k * x.index) (2 ^ k) := by
  induction k with
  | zero => simp [leaves]
  | succ k ih =>
    rw [leaves, List.map_append, ih, ih, index, index,
      show 2 ^ k * (2 * x.index + 1) = 2 ^ k * (2 * x.index) + 2 ^ k by grind, List.range'_append_1]
    grind

theorem index_injective {x y : Place d k} (h : x.index = y.index) : x = y := by
  induction x with
  | root => exact (eq_of_mem y.mem_subtree_root).symm
  | left P ih | right P ih =>
    have := P.le_depth
    cases y with
    | root => omega
    | left Q | right Q => simp only [index] at h; first | omega | rw [ih (y := Q) (by omega)]

private theorem getElem?_leaves {n : Nat} {L : Leaf d} : (leaves root)[n]? = some L ↔ L.index = n := by
  have all := index_leaves (root : Place d d)
  have at' (n : Nat) (M : Leaf d) (h : (leaves root)[n]? = some M) : M.index = n := by
    have := congrArg (·[n]?) all
    simp [h, index] at this
    grind
  refine ⟨at' _ _, fun h => ?_⟩
  have lt : n < (leaves (root : Place d d)).length := by simpa [length_leaves, ← h] using L.index_lt
  rw [List.getElem?_eq_getElem lt, index_injective ((at' _ _ (List.getElem?_eq_getElem lt)).trans h.symm)]

theorem leaf_eq_some {n : uint32} {L : Leaf d} : leaf d n = some L ↔ L.index = n.toNat := getElem?_leaves

theorem leaf_isSome {n : uint32} : (leaf d n).isSome ↔ n.toNat < 2 ^ d := by simp [leaf, length_leaves]

/-- 12.4.3.3: the positions are those of the in-order traversal. -/
theorem position_subtree (x : Place d k) :
    x.subtree.map (·.place.position) = List.range' (2 ^ (k + 1) * x.index) (2 ^ (k + 1) - 1) := by
  induction k with
  | zero => simp [subtree, position]
  | succ k ih =>
    have := @Nat.two_pow_pos (k + 1)
    simp only [subtree, List.map_append, ih, index, List.map_cons, List.map_nil]
    rw [position]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k + 1) = m + 1 := ⟨2 ^ (k + 1) - 1, by omega⟩
    rw [Nat.pow_succ 2 (k + 1), hm, show (m + 1) * (2 * x.index + 1) = (m + 1) * 2 * x.index + (m + 1) by grind,
      show (m + 1) * (2 * x.index) = (m + 1) * 2 * x.index by grind, show (m + 1) * 2 - 1 = m + 1 + m by omega,
      ← List.range'_append_1, ← List.range'_append_1]
    simp

theorem position_subtree_root :
    (root : Place d d).subtree.map (·.place.position) = List.range (2 ^ (d + 1) - 1) := by
  simp [position_subtree, index, List.range_eq_range']

theorem position_leaf (L : Leaf d) : L.position = 2 * L.index := by simp [position]
theorem position_root : (root : Place d d).position = 2 ^ d - 1 := by simp [position, index]

/-- C: above the last `k` bits, which are ones, `parent=01x => left=00x, right=10x`. -/
theorem position_bits (P : Place d (k + 1)) : ∃ high,
    P.position = (4 * high + 0b01) * 2 ^ k + (2 ^ k - 1) ∧ P.left.position = (4 * high + 0b00) * 2 ^ k + (2 ^ k - 1) ∧
    P.right.position = (4 * high + 0b10) * 2 ^ k + (2 ^ k - 1) := by
  have := @Nat.two_pow_pos k
  refine ⟨P.index, ?_⟩
  simp only [position, index, Nat.pow_succ]
  grind

/-! ## Paths -/

/-- 4.1. -/
def parent : {k : Nat} → Place d k → Option (AnyPlace d)
  | _, root => none
  | _, left P | _, right P => some ⟨P⟩

def sibling : {k : Nat} → Place d k → Option (AnyPlace d)
  | _, root => none
  | _, left P => some ⟨P.right⟩
  | _, right P => some ⟨P.left⟩

/-- 4.1.2. -/
theorem directPath_eq (x : Place d k) :
    x.directPath = x.parent.elim [] fun P => P :: P.place.directPath := by cases x <;> rfl

theorem copath_eq (x : Place d k) : x.copath = (⟨x⟩ :: x.directPath).filterMap (·.place.sibling) := by
  induction x with
  | root => rfl
  | left P ih | right P ih => simp_all [copath, directPath, steps, sibling]

/-- 4.1.2: the direct path has the nodes above the node. -/
theorem mem_directPath {x : Place d k} {P : Place d j} : ⟨P⟩ ∈ x.directPath ↔ ⟨x⟩ ∈ P.subtree ∧ k < j := by
  induction x with
  | root => have := P.le_depth; simp [directPath, steps]; omega
  | @left k Q ih | @right k Q ih =>
    rw [directPath_eq]
    simp only [parent, Option.elim, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨h, lt⟩)
      · cases h; simp [mem_subtree_succ, self_mem_subtree]
      · have := children_mem h; exact ⟨by simp [this], by omega⟩
    · rintro ⟨h, lt⟩
      have := (parent_mem (y := Q) (by first | exact .inl h | exact .inr h)).resolve_left (by omega)
      by_cases e : j = k + 1
      · subst e; simp [eq_of_mem this]
      · exact .inr ⟨this, by omega⟩

/-- 4.1.2: each node of the copath is the child of a node of the direct path that is not above the node. -/
theorem mem_steps {x : Place d k} {s : Step d} : s ∈ x.steps ↔
    (s.copathChild = s.node.right ∧ ⟨x⟩ ∈ s.node.left.subtree) ∨
    (s.copathChild = s.node.left ∧ ⟨x⟩ ∈ s.node.right.subtree) := by
  obtain ⟨P, S⟩ := s
  rename_i j
  induction x with
  | root =>
    have := P.le_depth
    simp only [steps, List.not_mem_nil, false_iff]
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> (have := level_le h; omega)
  | @left k Q ih | @right k Q ih =>
    simp only [steps, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · cases h; simp [self_mem_subtree]
      all_goals simp [children_mem h]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> by_cases e : k = j
      all_goals first
        | (subst e; cases eq_of_mem h; simp)
        | (subst e; cases eq_of_mem h)
        | simp [(parent_mem (y := Q) (by first | exact .inl h | exact .inr h)).resolve_left e]

private theorem steps_pairwise (x : Place d k) :
    x.steps.Pairwise (fun a b => a.k < b.k) ∧ ∀ s ∈ x.steps, k ≤ s.k := by
  induction x with
  | root => simp [steps]
  | left P ih | right P ih => simp only [steps, List.pairwise_cons, List.mem_cons]; grind

end Place

/-! ## Operations along a direct path -/

namespace Tree
open Place
variable (t : Tree d)

/-- A change `f` to each node in a list of steps on different levels. -/
private theorem foldl_setParent (f : Option ParentNode → Option ParentNode) (l : List (Step d))
    (h : l.Pairwise fun a b => a.k < b.k) :
    let t' := l.foldl (fun t x => t.setParent x.node (f (t.parentNode x.node))) t
    (∀ M, t'.leafNode M = t.leafNode M) ∧ ∀ j (Q : Place d (j + 1)),
      t'.parentNode Q = if ⟨Q⟩ ∈ l.map (AnyPlace.mk ·.node) then f (t.parentNode Q) else t.parentNode Q := by
  induction l generalizing t with
  | nil => simp
  | cons x l ih =>
    obtain ⟨lt, h⟩ := List.pairwise_cons.1 h
    refine ⟨fun M => by simp [(ih _ h).1, leafNode_setParent], fun j Q => ?_⟩
    rw [List.foldl_cons, (ih _ h).2, parentNode_setParent]
    by_cases e : AnyPlace.mk Q = ⟨x.node⟩
    · have : AnyPlace.mk x.node ∉ l.map (AnyPlace.mk ·.node) := by
        simp only [List.mem_map, not_exists, not_and]
        intro y hy e; have := lt y hy; injection e; omega
      obtain ⟨P, _⟩ := x
      cases e
      simp [this]
    · simp only [e, List.map_cons, List.mem_cons, false_or, ↓reduceIte]

/-- 7.4: blanking the direct path. -/
theorem leafNode_blankDirectPath (L M : Leaf d) : (t.blankDirectPath L).leafNode M = t.leafNode M :=
  (t.foldl_setParent (fun _ => none) _ (steps_pairwise L).1).1 M

theorem parentNode_blankDirectPath (L : Leaf d) (Q : Place d (j + 1)) :
    (t.blankDirectPath L).parentNode Q = if ⟨L⟩ ∈ Q.subtree then none else t.parentNode Q := by
  have := (t.foldl_setParent (fun _ => none) _ (steps_pairwise L).1).2 j Q
  rw [show L.steps.map (AnyPlace.mk ·.node) = L.directPath from rfl] at this
  simpa [mem_directPath, blankDirectPath] using this

theorem mem_members {L : Leaf d} {x : LeafNode} : (L, x) ∈ t.members ↔ t.leafNode L = some x := by
  simp [members, mem_leaves, mem_subtree_root]

theorem member_eq_some {n : uint32} {L : Leaf d} {x : LeafNode} :
    t.member n = some (L, x) ↔ L.index = n.toNat ∧ t.leafNode L = some x := by
  simp only [member, Option.bind_eq_bind, Option.bind_eq_some_iff, leaf_eq_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq]
  grind

/-! ## Resolutions -/

private theorem nodes_congr {t t' : Tree d} {x : Place d k} (e : t.subtree x = t'.subtree x) :
    (∀ L, ⟨L⟩ ∈ x.subtree → t.leafNode L = t'.leafNode L) ∧
    ∀ j (P : Place d (j + 1)), ⟨P⟩ ∈ x.subtree → t.parentNode P = t'.parentNode P :=
  ⟨fun _ h => by simp only [leafNode, subtree_congr h e], fun _ _ h => by simp only [parentNode, subtree_congr h e]⟩

/-- 4.1.1: the resolution depends on the subtree only. -/
theorem resolution_congr {t t' : Tree d} {x : Place d k} (e : t.subtree x = t'.subtree x) :
    t.resolution x = t'.resolution x := by
  induction k with
  | zero => simp only [resolution, (nodes_congr e).1 _ (self_mem_subtree _)]
  | succ k ih =>
    simp only [resolution, (nodes_congr e).2 _ _ (self_mem_subtree _), ih (x := x.left) (congrArg Tree.left e),
      ih (x := x.right) (congrArg Tree.right e)]

/-- 4.1.1: the resolution covers all non-blank descendants. -/
theorem resolution_covers {x : Place d k} {y : AnyPlace d} (h : y ∈ x.subtree) (hy : (t.encryption_key y).isSome) :
    ∃ r ∈ t.resolution x, r ∈ x.subtree ∧ y ∈ r.place.subtree := by
  induction k with
  | zero =>
    obtain rfl : y = ⟨x⟩ := by simpa [Place.subtree] using h
    exact ⟨⟨x⟩, by simpa [resolution, encryption_key] using hy, h, h⟩
  | succ k ih =>
    rw [resolution]
    split <;> rename_i e
    · exact ⟨⟨x⟩, by simp, self_mem_subtree _, h⟩
    · rcases mem_subtree_succ.1 h with h | rfl | h
      · obtain ⟨r, a, b, c⟩ := ih h; exact ⟨r, by simp [a], by simp [mem_subtree_succ, b], c⟩
      · simp [encryption_key, e] at hy
      · obtain ⟨r, a, b, c⟩ := ih h; exact ⟨r, by simp [a], by simp [mem_subtree_succ, b], c⟩

/-- 12.4.3.1: each entry in `unmerged_leaves` is a non-blank leaf below its parent node. -/
def UnmergedBelow : Prop := ∀ j (P : Place d (j + 1)), ∀ node ∈ t.parentNode P, ∀ n ∈ node.unmerged_leaves,
  ∃ L x, t.member n = some (L, x) ∧ ⟨L⟩ ∈ P.subtree

/-- 4.1.1: the nodes in a resolution are non-blank and in the subtree. -/
theorem resolution_nonblank (u : t.UnmergedBelow) {x : Place d k} {r : AnyPlace d} (h : r ∈ t.resolution x) :
    (t.encryption_key r).isSome ∧ r ∈ x.subtree := by
  induction k with
  | zero => simp only [resolution] at h; split at h <;> simp_all [encryption_key, self_mem_subtree]
  | succ k ih =>
    rw [resolution] at h
    split at h <;> rename_i e
    · simp only [List.mem_cons, List.mem_map, List.mem_filterMap] at h
      rcases h with rfl | ⟨L, ⟨n, hn, hL⟩, rfl⟩
      · simp [encryption_key, e, self_mem_subtree]
      · obtain ⟨M, y, hM, below⟩ := u _ x _ e n hn
        obtain ⟨a, b⟩ := t.member_eq_some.1 hM
        obtain rfl := index_injective (a.trans (leaf_eq_some.1 hL).symm)
        simp [encryption_key, b, below]
    · rcases List.mem_append.1 h with h | h <;> simp [mem_subtree_succ, ih h]

end Tree

private theorem guard_eq_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases p <;> simp [guard, failure, *]

private theorem forIn_yield {α : Type} {l : List α} {f : α → PUnit → Option (ForInStep PUnit)}
    (hf : ∀ a r, f a ⟨⟩ = some r → r = .yield ⟨⟩) (h : (forIn l ⟨⟩ f).isSome) : ∀ a ∈ l, (f a ⟨⟩).isSome := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases e : f a ⟨⟩ with
    | none => simp [e] at h
    | some r => obtain rfl := hf a r e; simp only [List.forIn_cons, e] at h; simpa [e] using ih h

/-- 12.4.3.1. -/
theorem unmergedBelow_of_verify {t : Tree d} (h : (verifyParentNodes t .root).isSome) : t.UnmergedBelow := by
  have all {k} (x : Place d k) (h : (verifyParentNodes t x).isSome) j (P : Place d (j + 1)) (hP : ⟨P⟩ ∈ x.subtree) :
      ∀ node ∈ t.parentNode P, ∀ n ∈ node.unmerged_leaves, ∃ L x, t.member n = some (L, x) ∧ ⟨L⟩ ∈ P.subtree := by
    induction k with
    | zero => have := Place.level_le hP; omega
    | succ k ih =>
      have : (verifyParentNodes t x.left).isSome ∧ (verifyParentNodes t x.right).isSome := by
        rw [verifyParentNodes] at h
        split at h <;> simp [Option.isSome_iff_exists, Option.bind_eq_some_iff] at h ⊢ <;> grind
      rcases Place.mem_subtree_succ.1 hP with hP | hP | hP
      · exact ih _ this.1 hP
      · cases hP
        intro node e n hn
        rw [verifyParentNodes, Option.mem_def.1 e] at h
        simp only [Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
        obtain ⟨_, _, h, -⟩ := h
        have := forIn_yield (by simp [Option.bind_eq_some_iff]; grind) (Option.isSome_iff_exists.2 ⟨_, h⟩) n hn
        simp [Option.isSome_iff_exists, Option.bind_eq_some_iff, Place.mem_leaves, guard_eq_some] at this
        grind
      · exact ih _ this.2 hP
  exact fun j P => all _ h j P P.mem_subtree_root

/-! ## A subtree as a tree -/

namespace Place

/-- The node `x` of the subtree with the head `P`, as a node of the whole tree. -/
private def embed (P : Place d j) : {k : Nat} → Place j k → Place d k
  | _, root => P
  | _, left x => left (embed P x)
  | _, right x => right (embed P x)

private theorem embed_mem (P : Place d j) (x : Place j k) : ⟨P.embed x⟩ ∈ P.subtree := by
  induction x with
  | root => exact self_mem_subtree _
  | left x ih => exact (children_mem ih).1
  | right x ih => exact (children_mem ih).2

private theorem exists_embed {P : Place d j} {y : Place d k} (h : ⟨y⟩ ∈ P.subtree) : ∃ x, P.embed x = y := by
  induction y with
  | root =>
    obtain rfl : d = j := Nat.le_antisymm (level_le h) P.le_depth
    exact ⟨root, (eq_of_mem h).symm⟩
  | @left k y ih | @right k y ih =>
    by_cases e : k = j
    · subst e; exact ⟨root, (eq_of_mem h).symm⟩
    · obtain ⟨x, rfl⟩ := ih ((parent_mem (by first | exact .inl h | exact .inr h)).resolve_left e)
      first | exact ⟨left x, rfl⟩ | exact ⟨right x, rfl⟩

private theorem index_embed (P : Place d j) (x : Place j k) : (P.embed x).index = 2 ^ (j - k) * P.index + x.index := by
  induction x with
  | root => simp [embed, index]
  | @left k x ih | @right k x ih =>
    have := x.le_depth
    rw [embed, index, index, ih, show j - k = j - (k + 1) + 1 by omega]; grind

private theorem embed_injective {P : Place d j} {x y : Place j k} (h : P.embed x = P.embed y) : x = y :=
  index_injective (by have := congrArg index h; simpa [index_embed] using this)

private theorem embed_mem_embed {P : Place d j} {x : Place j k} {y : Place j i} :
    ⟨P.embed y⟩ ∈ (P.embed x).subtree ↔ ⟨y⟩ ∈ x.subtree := by
  induction k with
  | zero =>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain rfl : i = 0 := Nat.le_zero.1 (level_le h)
    · rw [embed_injective (eq_of_mem h)]; exact self_mem_subtree _
    · rw [eq_of_mem h]; exact self_mem_subtree _
  | succ k ih =>
    rw [mem_subtree_succ, mem_subtree_succ, ← ih, ← ih]
    refine or_congr .rfl (or_congr ⟨fun h => ?_, fun h => by cases h; rfl⟩ .rfl)
    obtain rfl : i = k + 1 := by injection h
    rw [embed_injective (x := y) (y := x) (by simpa using h)]

end Place

namespace Tree
open Place

private theorem subtree_embed (t : Tree d) (P : Place d j) (x : Place j k) :
    t.subtree (P.embed x) = (t.subtree P).subtree x := by
  induction x <;> simp [embed, subtree, *]

private theorem leafNode_embed (t : Tree d) (P : Place d j) (L : Leaf j) :
    t.leafNode (P.embed L) = (t.subtree P).leafNode L := by simp only [leafNode, subtree_embed]

private theorem parentNode_embed (t : Tree d) (P : Place d j) (Q : Place j (k + 1)) :
    t.parentNode (P.embed Q) = (t.subtree P).parentNode Q := by simp only [parentNode, subtree_embed]

private theorem members_subtree (t : Tree d) (P : Place d j) :
    (t.subtree P).members = [] ↔ ∀ L, ⟨L⟩ ∈ P.subtree → t.leafNode L = none := by
  simp only [List.eq_nil_iff_forall_not_mem, Prod.forall, mem_members, ← leafNode_embed]
  refine ⟨fun h L hL => ?_, fun h L x => by simp [h _ (embed_mem P L)]⟩
  obtain ⟨M, rfl⟩ := exists_embed hL
  exact Option.eq_none_iff_forall_ne_some.2 (h M)

private theorem index_left (L : Leaf d) : ((root : Place (d + 1) _).left.embed L).index = L.index := by
  simp [index_embed, index]

private theorem index_right {L : Leaf (d + 1)} (h : ⟨L⟩ ∈ (root : Place (d + 1) _).right.subtree) :
    2 ^ d ≤ L.index := by
  obtain ⟨M, rfl⟩ := exists_embed h
  simp [index_embed, index]

private theorem halves (L : Leaf (d + 1)) :
    ⟨L⟩ ∈ (root : Place (d + 1) _).left.subtree ∨ ⟨L⟩ ∈ (root : Place (d + 1) _).right.subtree := by
  simpa [mem_subtree_succ] using L.mem_subtree_root

/-! ## Adding and removing leaves -/

/-- 7.7. -/
theorem truncate_extend (t : Tree d) : t.extend.truncate = t := rfl

theorem length_nodes (t : Tree d) : t.nodes.length = 2 ^ (d + 1) - 1 := by
  induction t with
  | leaf => rfl
  | @parent k _ _ _ a b => have := @Nat.two_pow_pos k; simp [nodes, a, b]; omega

theorem nodes_blank (d : Nat) : (blank d).nodes = .replicate (2 ^ (d + 1) - 1) none := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have := @Nat.two_pow_pos d
    simp only [blank, nodes, ih, Option.map_none, ← List.replicate_one, List.replicate_append_replicate]
    congr; omega

/-- C: with `N` nodes in the array, extending appends `N + 1` blanks, and truncating keeps `(N - 1) / 2` entries. -/
theorem nodes_extend (t : Tree d) : t.extend.nodes = t.nodes ++ .replicate (t.nodes.length + 1) none := by
  simp [extend, nodes, nodes_blank, length_nodes, List.replicate_succ]

theorem nodes_truncate (t : Tree (d + 1)) : t.truncate.nodes = t.nodes.take ((t.nodes.length - 1) / 2) := by
  cases t with
  | parent node l r =>
    have : (l.nodes.length + r.nodes.length) / 2 = l.nodes.length := by simp [length_nodes]; omega
    simp [truncate, Tree.left, nodes, this]

private theorem subtree_blank (x : Place d k) : (blank d).subtree x = blank k := by
  induction x <;> simp [subtree, blank, Tree.left, Tree.right, *]

end Tree

/-- 4.1.1: the value of the leaf with an index. -/
def RatchetTree.leaf (t : RatchetTree) (n : Nat) : Option LeafNode := (Place.leaves .root)[n]? >>= t.tree.leafNode

private theorem leaf_eq {t : Tree d} {n x} :
    RatchetTree.leaf ⟨t⟩ n = some x ↔ ∃ L, L.index = n ∧ t.leafNode L = some x := by
  simp only [RatchetTree.leaf, Option.bind_eq_bind, Option.bind_eq_some_iff, Place.getElem?_leaves]

/-- 7.7: a right subtree without members can be removed. -/
theorem leaf_left {t : Tree (d + 1)} (h : t.right.members = []) (n) :
    RatchetTree.leaf ⟨t.left⟩ n = RatchetTree.leaf ⟨t⟩ n := by
  ext x
  simp only [leaf_eq]
  refine ⟨fun ⟨L, a, b⟩ => ⟨Place.root.left.embed L, by rwa [Tree.index_left], by rwa [Tree.leafNode_embed]⟩, ?_⟩
  rintro ⟨L, a, b⟩
  rcases Tree.halves L with hL | hL
  · obtain ⟨M, rfl⟩ := Place.exists_embed hL
    exact ⟨M, by rwa [Tree.index_left] at a, by rwa [Tree.leafNode_embed] at b⟩
  · simp [(t.members_subtree (.right .root)).1 h L hL] at b

/-- 12.1.3: truncation keeps the members. -/
theorem Tree.leaf_truncateAll (t : Tree d) (n : Nat) : t.truncateAll.leaf n = RatchetTree.leaf ⟨t⟩ n := by
  fun_induction truncateAll t with
  | case1 | case2 => rfl
  | case3 _ t h ih => exact ih.trans (leaf_left (by simpa using h) n)

/-- 12.1.3: if the rightmost non-blank leaf has the index `L`, then the depth is the smallest `d` with `2^d > L`. -/
theorem Tree.depth_truncateAll (t : Tree d) {L : Nat} (h : (RatchetTree.leaf ⟨t⟩ L).isSome)
    (last : ∀ n, (RatchetTree.leaf ⟨t⟩ n).isSome → n ≤ L) :
    2 ^ t.truncateAll.d > L ∧ ∀ d', 2 ^ d' > L → t.truncateAll.d ≤ d' := by
  have bound {d} {t : Tree d} (h : (RatchetTree.leaf ⟨t⟩ L).isSome) : 2 ^ d > L := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨M, rfl, -⟩ := leaf_eq.1 hx
    exact M.index_lt
  fun_induction truncateAll t with
  | case1 => exact ⟨bound h, by simp⟩
  | case2 k t ne =>
    refine ⟨bound h, fun d' hd => Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 ?_)⟩
    have := mt (t.members_subtree (.right .root)).2 ne
    simp only [Classical.not_forall] at this
    obtain ⟨M, hM, some⟩ := this
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 some
    have := last M.index (by simp [leaf_eq.2 ⟨M, rfl, hx⟩])
    have := Tree.index_right hM
    omega
  | case3 _ t e ih =>
    have e := leaf_left (t := t) (by simpa using e)
    exact ih (by rwa [truncate, e]) (by simpa only [truncate, e] using last)

private theorem leftmost_spec (x : Place d k) :
    ⟨RatchetTree.freeLeaf.leftmost x⟩ ∈ x.subtree ∧ (RatchetTree.freeLeaf.leftmost x).index = 2 ^ k * x.index := by
  induction k with
  | zero => simp [RatchetTree.freeLeaf.leftmost, Place.self_mem_subtree]
  | succ k ih => simp [RatchetTree.freeLeaf.leftmost, Place.mem_subtree_succ, ih, Place.index]; grind

/-- 12.1.1: the leaf is the leftmost blank one, and the tree is extended only if it has none. -/
theorem RatchetTree.freeLeaf_spec (t : RatchetTree) :
    t.freeLeaf.1.tree.leafNode t.freeLeaf.2 = none ∧ (∀ n < t.freeLeaf.2.index, (t.leaf n).isSome) ∧
    (t.freeLeaf.1 = t ∨ t.freeLeaf.1 = ⟨t.tree.extend⟩ ∧ t.freeLeaf.2.index = 2 ^ t.d) := by
  unfold freeLeaf
  split <;> rename_i h
  · obtain ⟨blank, i, hi, rfl, before⟩ := List.find?_eq_some_iff_getElem.1 h
    refine ⟨by simpa using blank, fun n hn => ?_, .inl rfl⟩
    rw [Place.getElem?_leaves.1 (List.getElem?_eq_getElem hi)] at hn
    simpa [leaf, List.getElem?_eq_getElem (Nat.lt_trans hn hi)] using before n hn
  · obtain ⟨mem, index⟩ := leftmost_spec (Place.root : Place (t.d + 1) _).right
    have index : (freeLeaf.leftmost (Place.root : Place (t.d + 1) _).right).index = 2 ^ t.d := by
      simpa [Place.index] using index
    refine ⟨?_, fun n hn => ?_, .inr ⟨rfl, index⟩⟩
    · obtain ⟨M, e⟩ := Place.exists_embed mem
      rw [← e, Tree.leafNode_embed, Tree.leafNode]
      simp [Tree.subtree, Tree.extend, Tree.right, Tree.subtree_blank, Tree.blank]
    · have lt : n < (Place.leaves (.root : Place t.d t.d)).length := by simpa [Place.length_leaves, index] using hn
      simpa [leaf, List.getElem?_eq_getElem lt, Option.isSome_iff_ne_none] using
        List.find?_eq_none.1 h _ (List.getElem_mem lt)

private theorem uint_eq_some {w n : Nat} {x : BitVec w} : uint w n = some x ↔ x.toNat = n := by
  have := x.isLt
  unfold uint; split
  · simp [← BitVec.toNat_inj, eq_comm]
  · simp; omega

/-- 12.1.1: what an Add changes. -/
theorem Add.apply_spec {x : Add} {t t' : RatchetTree} {n : uint32} (h : x.apply t = some (t', n)) :
    ∃ s : Tree t.freeLeaf.1.d, t' = ⟨s⟩ ∧ n.toNat = t.freeLeaf.2.index ∧
      (∀ M, s.leafNode M = if M = t.freeLeaf.2 then some x.key_package.leaf_node else t.freeLeaf.1.tree.leafNode M) ∧
      ∀ j (Q : Place _ (j + 1)), s.parentNode Q = if ⟨t.freeLeaf.2⟩ ∈ Q.subtree then
        (t.freeLeaf.1.tree.parentNode Q).map (·.addUnmerged n) else t.freeLeaf.1.tree.parentNode Q := by
  unfold apply at h
  generalize t.freeLeaf = free at *
  obtain ⟨⟨t⟩, L⟩ := free
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, uint_eq_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨n, e, rfl, rfl⟩ := h
  have := t.foldl_setParent (·.map (·.addUnmerged n)) _ (Place.steps_pairwise L).1
  rw [show L.steps.map (AnyPlace.mk ·.node) = L.directPath from rfl] at this
  refine ⟨_, rfl, e, fun M => by rw [Tree.leafNode_setLeaf, this.1], fun j Q => ?_⟩
  simp [Tree.parentNode_setLeaf, this.2, Place.mem_directPath]

/-- 7.1: the entries stay sorted in increasing order. -/
theorem ParentNode.addUnmerged_sorted {P : ParentNode} {L : uint32} (h : P.unmerged_leaves.Pairwise (· < ·))
    (new : L ∉ P.unmerged_leaves) : (P.addUnmerged L).unmerged_leaves.Pairwise (· < ·) := by
  simp only [addUnmerged]
  generalize P.unmerged_leaves = l at *
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨lt, h⟩ := List.pairwise_cons.1 h
    have mem {b} : b ∈ l.takeWhile (· < L) ++ L :: l.dropWhile (· < L) → b = L ∨ b ∈ l := by
      have := List.takeWhile_append_dropWhile (p := (· < L)) (l := l)
      intro hb; rw [← this]; grind
    by_cases e : a < L
    · simp only [List.takeWhile_cons, List.dropWhile_cons, e, decide_true, ↓reduceIte, List.cons_append,
        List.pairwise_cons]
      exact ⟨fun b hb => (mem hb).elim (· ▸ e) (lt b), ih h (by simp_all)⟩
    · have : L < a := by simp only [List.mem_cons, not_or] at new; have := new.1; bv_omega
      simp only [List.takeWhile_cons, List.dropWhile_cons, e, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.pairwise_cons, List.mem_cons]
      exact ⟨by rintro b (rfl | hb); exact this; exact BitVec.lt_trans this (lt b hb), lt, h⟩

theorem ParentNode.mem_addUnmerged {P : ParentNode} {L n : uint32} :
    n ∈ (P.addUnmerged L).unmerged_leaves ↔ n = L ∨ n ∈ P.unmerged_leaves := by
  have := List.takeWhile_append_dropWhile (p := (· < L)) (l := P.unmerged_leaves)
  rw [← this, addUnmerged]; grind

/-! ## The order of Updates and Removes -/

private theorem update_eq {x : Update} {n : uint32} {t : Tree d} : x.apply n ⟨t⟩ =
    (t.member n).map fun (L, _) => ⟨(t.setLeaf L x.leaf_node).blankDirectPath L⟩ := by
  cases h : t.member n <;> simp [Update.apply, h]

private theorem reset_comm (t : Tree d) {L M : Leaf d} (h : L ≠ M) (a b) :
    (((t.setLeaf L a).blankDirectPath L).setLeaf M b).blankDirectPath M =
      (((t.setLeaf M b).blankDirectPath M).setLeaf L a).blankDirectPath L := by
  refine Tree.ext (fun N => ?_) fun j P => ?_
  · simp only [Tree.leafNode_blankDirectPath, Tree.leafNode_setLeaf]; grind
  · simp only [Tree.parentNode_blankDirectPath, Tree.parentNode_setLeaf]; grind

private theorem member_reset (t : Tree d) {L : Leaf d} {n : uint32} (h : L.index ≠ n.toNat) (a) :
    ((t.setLeaf L a).blankDirectPath L).member n = t.member n := by
  ext ⟨M, x⟩
  simp only [Tree.member_eq_some, Tree.leafNode_blankDirectPath, Tree.leafNode_setLeaf]; grind

/-- 12.3: Updates of different leaves can be applied in any order. -/
theorem Update.apply_comm (x y : Update) {m n : uint32} (h : m ≠ n) (t : RatchetTree) :
    x.apply m t >>= y.apply n = y.apply n t >>= x.apply m := by
  obtain ⟨t⟩ := t
  have h' : m.toNat ≠ n.toNat := mt BitVec.toNat_inj.1 h
  rcases hm : t.member m with _ | ⟨L, a⟩ <;> rcases hn : t.member n with _ | ⟨M, b⟩ <;>
    simp only [update_eq, hm, hn, Option.map, Option.bind_eq_bind, Option.bind]
  · rw [member_reset t (by rw [(t.member_eq_some.1 hn).1]; omega), hm]
  · rw [member_reset t (by rw [(t.member_eq_some.1 hm).1]; omega), hn]
  · have hL := (t.member_eq_some.1 hm).1
    have hM := (t.member_eq_some.1 hn).1
    rw [member_reset t (by omega), member_reset t (by omega), hm, hn]
    simp only [reset_comm t (show L ≠ M by rintro rfl; omega)]

/-- Blanking a leaf and its direct path, without truncation. -/
private def cleared (t : Tree d) (n : uint32) : Option (Tree d) :=
  (t.member n).map fun (L, _) => (t.setLeaf L none).blankDirectPath L

private theorem remove_eq {x : Remove} {t : Tree d} : x.apply ⟨t⟩ = (cleared t x.removed).map (·.truncateAll) := by
  cases h : t.member x.removed <;> simp [Remove.apply, cleared, h]

private theorem remove_truncateAll (x : Remove) (t : Tree d) : x.apply t.truncateAll = x.apply ⟨t⟩ := by
  fun_induction Tree.truncateAll t with
  | case1 | case2 => rfl
  | case3 k t e ih =>
    have e : t.right.members = [] := by simpa using e
    have blank := (t.members_subtree (.right .root)).1 e
    rw [ih, remove_eq, remove_eq, cleared, cleared, Tree.truncate]
    rcases hm : t.left.member x.removed with _ | ⟨L, a⟩
    · rcases hn : t.member x.removed with _ | ⟨M, b⟩
      · rfl
      · obtain ⟨i, v⟩ := t.member_eq_some.1 hn
        have := (leaf_left e _).trans (leaf_eq.2 ⟨M, i, v⟩)
        obtain ⟨L, i, v⟩ := leaf_eq.1 this
        simp [t.left.member_eq_some.2 ⟨i, v⟩] at hm
    · obtain ⟨i, v⟩ := t.left.member_eq_some.1 hm
      rw [t.member_eq_some.2 ⟨(Tree.index_left L).trans i, (t.leafNode_embed _ L).trans v⟩]
      simp only [Option.map_some, Option.some.injEq]
      generalize hs : (t.setLeaf (Place.root.left.embed L) none).blankDirectPath _ = s
      have right : s.right.members = [] := (s.members_subtree (.right .root)).2 fun M hM => by
        simp only [← hs, Tree.leafNode_blankDirectPath, Tree.leafNode_setLeaf, blank M hM, ite_self]
      have left : s.left = (t.left.setLeaf L none).blankDirectPath L := by
        refine Tree.ext (fun M => ?_) fun j P => ?_
        · rw [← show s.subtree (.left .root) = s.left from rfl, ← Tree.leafNode_embed, ← hs]
          simp only [Tree.leafNode_blankDirectPath, Tree.leafNode_setLeaf]
          rw [Tree.leafNode_embed]
          exact ite_congr (propext ⟨Place.embed_injective, congrArg _⟩) (fun _ => rfl) fun _ => rfl
        · rw [← show s.subtree (.left .root) = s.left from rfl, ← Tree.parentNode_embed, ← hs]
          simp only [Tree.parentNode_blankDirectPath, Tree.parentNode_setLeaf, Place.embed_mem_embed]
          rw [Tree.parentNode_embed]
          rfl
      rw [Tree.truncateAll]
      simp [right, Tree.truncate, left]

/-- 12.3: Removes can be applied in any order. -/
theorem Remove.apply_comm (x y : Remove) (t : RatchetTree) : x.apply t >>= y.apply = y.apply t >>= x.apply := by
  obtain ⟨t⟩ := t
  by_cases h : x.removed = y.removed
  · cases x; cases y; cases h; rfl
  have h' : x.removed.toNat ≠ y.removed.toNat := mt BitVec.toNat_inj.1 h
  rcases hm : t.member x.removed with _ | ⟨L, a⟩ <;> rcases hn : t.member y.removed with _ | ⟨M, b⟩ <;>
    simp only [remove_eq (t := t), cleared, hm, hn, Option.map, Option.bind_eq_bind, Option.bind,
      remove_truncateAll] <;>
    simp only [remove_eq, cleared]
  · rw [member_reset t (by rw [(t.member_eq_some.1 hn).1]; omega), hm]; rfl
  · rw [member_reset t (by rw [(t.member_eq_some.1 hm).1]; omega), hn]; rfl
  · have hL := (t.member_eq_some.1 hm).1
    have hM := (t.member_eq_some.1 hn).1
    rw [member_reset t (by omega), member_reset t (by omega), hm, hn]
    simp only [Option.map, reset_comm t (show L ≠ M by rintro rfl; omega)]

/-- 12.1.1: an Add keeps the unmerged leaves non-blank and below their parent nodes. -/
theorem Add.unmergedBelow {x : Add} {t t' : RatchetTree} {n : uint32} (h : x.apply t = some (t', n))
    (u : t.freeLeaf.1.tree.UnmergedBelow) : t'.tree.UnmergedBelow := by
  obtain ⟨s, rfl, index, leaves, parents⟩ := Add.apply_spec h
  intro j Q P hP m hm
  have old (R) (hR : t.freeLeaf.1.tree.parentNode Q = some R) (hm : m ∈ R.unmerged_leaves) :
      ∃ L y, s.member m = some (L, y) ∧ ⟨L⟩ ∈ Q.subtree := by
    obtain ⟨L, y, a, b⟩ := u j Q R hR m hm
    simp only [Tree.member_eq_some, leaves] at a ⊢
    grind
  rw [Option.mem_def, parents] at hP
  split at hP
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hP
    rcases ParentNode.mem_addUnmerged.1 hm with rfl | hm
    · exact ⟨_, x.key_package.leaf_node, s.member_eq_some.2 ⟨index.symm, by simp [leaves]⟩, ‹_›⟩
    · exact old R hR hm
  · exact old P hP hm

/-- 7.1: and sorted. -/
theorem Add.sorted {x : Add} {t t' : RatchetTree} {n : uint32} (h : x.apply t = some (t', n))
    (u : t.freeLeaf.1.tree.UnmergedBelow)
    (sorted : ∀ j (Q : Place _ (j + 1)), ∀ P ∈ t.freeLeaf.1.tree.parentNode Q, P.unmerged_leaves.Pairwise (· < ·)) :
    ∀ j (Q : Place _ (j + 1)), ∀ P ∈ t'.tree.parentNode Q, P.unmerged_leaves.Pairwise (· < ·) := by
  obtain ⟨s, rfl, index, -, parents⟩ := Add.apply_spec h
  intro j Q P hP
  rw [Option.mem_def, parents] at hP
  split at hP
  · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hP
    refine ParentNode.addUnmerged_sorted (sorted j Q R hR) fun hn => ?_
    obtain ⟨M, _, a, -⟩ := u j Q R hR n hn
    obtain ⟨a, b⟩ := (Tree.member_eq_some _).1 a
    simp [Place.index_injective (a.trans index), t.freeLeaf_spec.1] at b
  · exact sorted j Q P hP

/-- 7.7. -/
theorem Tree.UnmergedBelow.extend {t : Tree d} (u : t.UnmergedBelow) : t.extend.UnmergedBelow := by
  intro j Q P hP m hm
  rcases Place.mem_subtree_succ.1 Q.mem_subtree_root with h | h | h
  · obtain ⟨R, rfl⟩ := Place.exists_embed h
    obtain ⟨L, y, a, b⟩ := u j R P (by rwa [Tree.parentNode_embed] at hP) m hm
    obtain ⟨a, c⟩ := t.member_eq_some.1 a
    exact ⟨_, y, t.extend.member_eq_some.2 ⟨(Tree.index_left L).trans a, (t.extend.leafNode_embed _ L).trans c⟩,
      Place.embed_mem_embed.2 b⟩
  · cases h; cases hP
  · obtain ⟨R, rfl⟩ := Place.exists_embed h
    rw [Tree.parentNode_embed, Tree.parentNode] at hP
    simp [Tree.subtree, Tree.extend, Tree.right, Tree.subtree_blank, Tree.blank] at hP

/-! ## Tree hashes and parent hashes -/

variable (C : Suite)

/-- 7.8: the tree hash of a node depends on its place and its subtree only. -/
theorem treeHash_congr {t t' : Tree d} {x : Place d k} (e : t.subtree x = t'.subtree x) :
    treeHash C t x = treeHash C t' x := by
  induction k with
  | zero => simp only [treeHash, (Tree.nodes_congr e).1 _ (Place.self_mem_subtree _)]
  | succ k ih =>
    simp only [treeHash, (Tree.nodes_congr e).2 _ _ (Place.self_mem_subtree _), ih (x := x.left) (congrArg Tree.left e),
      ih (x := x.right) (congrArg Tree.right e)]

private theorem subtree_removeUnmerged (l : List uint32) (t : Tree d) (x : Place d k) :
    (t.removeUnmerged l).subtree x = (t.subtree x).removeUnmerged l := by
  induction x with
  | root => rfl
  | left P ih | right P ih => rw [Tree.subtree, ih, t.subtree_eq_parent P]; rfl

private theorem foldl_setLeaf (l : List (Leaf d)) (t : Tree d) :
    (∀ M, (l.foldl (·.setLeaf · none) t).leafNode M = if M ∈ l then none else t.leafNode M) ∧
    ∀ j (Q : Place d (j + 1)), (l.foldl (·.setLeaf · none) t).parentNode Q = t.parentNode Q := by
  induction l generalizing t with
  | nil => simp
  | cons L l ih => simp only [List.foldl_cons, ih, Tree.leafNode_setLeaf, Tree.parentNode_setLeaf]; grind

/-- The modified tree of 7.9. -/
private theorem original (t : Tree d) (l : List uint32) :
    let s := ((l.filterMap (Place.leaf d)).foldl (·.setLeaf · none) t).removeUnmerged l
    (∀ M, s.leafNode M = if ∃ n ∈ l, M.index = n.toNat then none else t.leafNode M) ∧
    ∀ j (Q : Place d (j + 1)), s.parentNode Q =
      (t.parentNode Q).map fun P => { P with unmerged_leaves := P.unmerged_leaves.filter (· ∉ l) } := by
  refine ⟨fun M => ?_, fun j Q => ?_⟩
  · rw [Tree.leafNode, subtree_removeUnmerged, Tree.subtree_eq_leaf, (foldl_setLeaf ..).1]
    simp [Tree.removeUnmerged, Place.leaf_eq_some]
  · rw [Tree.parentNode, subtree_removeUnmerged, Tree.subtree_eq_parent, (foldl_setLeaf ..).2]
    rfl

private theorem osth_nil (t : Tree d) (key above) (S : Place d k) :
    original_sibling_tree_hash C t ⟨key, above, []⟩ S = treeHash C t S :=
  treeHash_congr C (congrArg (Tree.subtree · S) (Tree.ext (fun M => by rw [(original t []).1]; simp) fun j Q => by
    rw [(original t []).2]; cases t.parentNode Q <;> simp [List.filter_eq_self.2]))

/-- 7.9: if no entry in `P.unmerged_leaves` is in the subtree under `S`, this is the tree hash of `S`. -/
theorem original_sibling_tree_hash_eq {t : Tree d} (u : t.UnmergedBelow) {P : ParentNode} {S : Place d k}
    (h : ∀ n ∈ P.unmerged_leaves, ∀ L ∈ S.leaves, L.index ≠ n.toNat) :
    original_sibling_tree_hash C t P S = treeHash C t S := by
  simp only [Place.mem_leaves] at h
  refine treeHash_congr C (Tree.subtree_ext (fun M hM => ?_) fun j Q hQ => ?_)
  · rw [(original t _).1]; grind
  · rw [(original t _).2]
    rcases e : t.parentNode Q with _ | R
    · rfl
    · refine congrArg (fun l => some { R with unmerged_leaves := l }) (List.filter_eq_self.2 fun n hn => ?_)
      obtain ⟨L, _, a, b⟩ := u j Q R e n hn
      simpa using fun hP => h n hP L (Place.subtree_trans b hQ) (t.member_eq_some.1 a).1

/-- 7.9: adding a member does not change the hash. The tree `t.freeLeaf.1` is `t` or its extension. -/
theorem original_sibling_tree_hash_add {x : Add} {t : RatchetTree} {s : Tree t.freeLeaf.1.d} {n : uint32}
    (h : x.apply t = some (⟨s⟩, n)) (u : t.freeLeaf.1.tree.UnmergedBelow) {Q : Place _ (j + 1)} {S : Place _ k}
    (hS : ⟨S⟩ ∈ Q.subtree) {P P'} (hP : t.freeLeaf.1.tree.parentNode Q = some P) (hP' : s.parentNode Q = some P') :
    original_sibling_tree_hash C s P' S = original_sibling_tree_hash C t.freeLeaf.1.tree P S := by
  obtain ⟨_, e, index, leaves, parents⟩ := Add.apply_spec h
  cases e
  have blank := t.freeLeaf_spec.1
  generalize t.freeLeaf.1.tree = t₀ at *
  generalize t.freeLeaf.2 = L at *
  rw [parents, hP] at hP'
  refine treeHash_congr C (Tree.subtree_ext (fun M hM => ?_) fun i R hR => ?_)
  · have := @Place.index_injective _ _ M L
    have := Place.subtree_trans hM hS
    rw [(original ..).1, (original ..).1, leaves]
    split at hP' <;> cases hP'
    · by_cases e : M = L
      · simp [e, blank, ParentNode.mem_addUnmerged, index]
      · have : M.index ≠ n.toNat := by grind
        simp [e, ParentNode.mem_addUnmerged, or_and_right, exists_or, this]
    · have : M ≠ L := by grind
      simp [this]
  · rw [(original ..).2, (original ..).2, parents]
    rcases e : t₀.parentNode R with _ | T
    · simp
    have new : n ∉ T.unmerged_leaves := fun hn => by
      obtain ⟨M, _, a, -⟩ := u i R T e n hn
      obtain ⟨a, b⟩ := t₀.member_eq_some.1 a
      simp [Place.index_injective (a.trans index), blank] at b
    have same : T.unmerged_leaves.filter (· ∉ (P.addUnmerged n).unmerged_leaves) =
        T.unmerged_leaves.filter (· ∉ P.unmerged_leaves) :=
      List.filter_congr fun m hm => by simp only [ParentNode.mem_addUnmerged]; grind
    split at hP' <;> cases hP' <;> split <;> rename_i below
    · have : n ∈ (P.addUnmerged n).unmerged_leaves := ParentNode.mem_addUnmerged.2 (.inl rfl)
      simp only [Option.map_some, ← same]
      generalize (P.addUnmerged n).unmerged_leaves = l at *
      simp only [ParentNode.addUnmerged]
      rw [List.filter_append, List.filter_cons_of_neg (by simpa using this), ← List.filter_append,
        List.takeWhile_append_dropWhile]
    · simp only [Option.map_some, same]
    · exact absurd (Place.subtree_trans below (Place.subtree_trans hR hS)) ‹_›
    · rfl

private theorem permittedRoot_iff {t : Tree d} :
    t.PermittedRoot ↔ ∀ j (P : Place d (j + 1)), j + 1 = d → ∀ p ∈ t.parentNode P, p.parent_hash = [] := by
  cases t with
  | leaf => simp [Tree.PermittedRoot]
  | parent root =>
    simp only [Tree.PermittedRoot, decide_eq_true_eq]
    refine ⟨fun h j P e => ?_, fun h => h _ .root rfl⟩
    cases e
    cases Place.eq_of_mem P.mem_subtree_root
    exact h

/-- 7.9: where the root has a zero-length parent hash, each parent hash is computed from the value in the node. -/
theorem Tree.hashedNode_eq {t : Tree d} (r : t.PermittedRoot) (P : Place d (j + 1)) :
    t.hashedNode P = t.parentNode P := by
  rw [Tree.hashedNode]
  cases e : t.parentNode P with
  | none => rfl
  | some p =>
    have := permittedRoot_iff.1 r j P
    cases p
    simp_all [Rfc8032.ascii]

private theorem validLink_eq_some {t : Tree d} {D : AnyPlace d} {P : ParentNode} {C' S : Place d k} {u} :
    validLink C t D P C' S = some u ↔ D ∈ t.resolution C' ∧ D ∈ C'.subtree ∧
      (∀ y, y ∈ (P.unmerged_leaves.filterMap (Place.leaf d)).map AnyPlace.mk ∧ y ∈ C'.subtree ↔
        y ∈ t.resolution C' ∧ y ≠ D) ∧ ∃ h, parentHash C t P S = some h ∧ t.parent_hash D = some h.toList := by
  simp only [validLink, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, List.subset_def, List.mem_filter,
    decide_eq_true_eq, exists_const]
  grind

/-- 7.9.2: if the rest of the resolution has only leaves, then `D` is in it exactly if it is a descendant. -/
theorem validLink_place {t : Tree d} {D : AnyPlace d} {C' : Place d k} (nonblank : (t.encryption_key D).isSome)
    (rest : ∀ y ∈ t.resolution C', y ≠ D → y.k = 0) : D ∈ t.resolution C' ↔ D ∈ C'.subtree := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have below {k} (x : Place d k) : ∀ y ∈ t.resolution x, y ∈ x.subtree ∨ y.k = 0 ∧ ∃ z ∈ t.resolution x, z.k ≠ 0 := by
      induction k with
      | zero => simp [Tree.resolution, Place.subtree]
      | succ k ih =>
        have := ih x.left; have := ih x.right
        unfold Tree.resolution Place.subtree
        split <;> simp <;> grind
    grind
  · obtain ⟨⟨r⟩, a, -, b⟩ := t.resolution_covers h nonblank
    refine Decidable.by_contra fun c => ?_
    cases rest _ a (by grind)
    simp_all [Place.subtree]

/-- 7.9.2: below one child of a parent node, at most one node has a valid parent hash. -/
theorem validLink_unique {t : Tree d} {D D' : AnyPlace d} {P : ParentNode} {C' S : Place d k}
    (h : (validLink C t D P C' S).isSome) (h' : (validLink C t D' P C' S).isSome) : D = D' := by
  simp only [Option.isSome_iff_exists, validLink_eq_some] at h h'
  obtain ⟨_, -, -, a, -⟩ := h
  obtain ⟨_, b, -, c, -⟩ := h'
  have := a D'; have := c D'
  grind

/-- 7.9.2: the check "top down" authenticates that each non-blank parent node is parent-hash valid. -/
theorem parentHashValid_of_verify {t : Tree d} (h : (verifyParentHashes C t .root).isSome) (P : Place d (j + 1))
    (hP : (t.parentNode P).isSome) : ParentHashValid C t ⟨P⟩ := by
  have link {k} (x : Place d k) (h : (verifyParentHashes C t x).isSome) {j} (P : Place d (j + 1))
      (below : ⟨P⟩ ∈ x.subtree) (hP : (t.parentNode P).isSome) : ∃ D, (validWithRespectTo C t D P).isSome := by
    induction k with
    | zero => have := Place.level_le below; omega
    | succ k ih =>
      rw [verifyParentHashes] at h
      rcases Place.mem_subtree_succ.1 below with below | below | below
      · exact ih _ (by split at h <;> simp [Option.isSome_iff_exists, Option.bind_eq_some_iff] at h ⊢ <;> grind) below
      · cases below
        simp only [hP, ↓reduceIte, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff,
          guard_eq_some] at h
        obtain ⟨_, _, one, -⟩ := h
        obtain ⟨D, -, hD⟩ := List.countP_pos_iff.1 (one ▸ Nat.one_pos)
        exact ⟨D, hD⟩
      · exact ih _ (by split at h <;> simp [Option.isSome_iff_exists, Option.bind_eq_some_iff] at h ⊢ <;> grind) below
  induction j using Nat.strongRecOn with | _ j ih =>
  obtain ⟨⟨D⟩, hD⟩ := link _ h P P.mem_subtree_root hP
  refine .link ?_ hD
  rename_i i
  cases i with
  | zero => exact .leaf D
  | succ i =>
    have : i < j ∧ (t.parentNode D).isSome := by
      simp only [validWithRespectTo, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff,
        Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff, validLink_eq_some] at hD
      obtain ⟨_, _, -, ⟨-, a, -, _, -, b⟩ | ⟨-, -, a, -, _, -, b⟩⟩ := hD <;>
        exact ⟨Place.level_le a, by simp [Tree.parent_hash] at b; grind⟩
    exact ih i this.1 D this.2

/-! ## Merging an UpdatePath -/

/-- The nodes have these keys and no unmerged leaves, and each holds the parent hash of the next. -/
private def Linked (t : Tree d) : List (Step d × HPKEPublicKey) → Bytes → Prop
  | [], below => below = []
  | (x, key) :: l, below => ∃ above h, t.parentNode x.node = some ⟨key, above, []⟩ ∧
    parentHash C t ⟨key, above, []⟩ x.copathChild = some h ∧ below = h.toList ∧ Linked t l above

private theorem Linked.congr {t t' : Tree d} {l below} (h : Linked C t l below) (e : ∀ x ∈ l,
    t'.parentNode x.1.node = t.parentNode x.1.node ∧ t'.subtree x.1.copathChild = t.subtree x.1.copathChild) :
    Linked C t' l below := by
  induction l generalizing below with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨above, hash, a, b, c, rest⟩ := h
    have := e x (by simp)
    refine ⟨above, hash, this.1.trans a, ?_, c, ih rest fun y hy => e y (by simp [hy])⟩
    simpa only [parentHash, osth_nil, treeHash_congr C this.2] using b

private theorem off_copath {L : Leaf d} {x : Step d} (hx : x ∈ L.steps) : ⟨L⟩ ∉ x.copathChild.subtree := by
  rcases Place.mem_steps.1 hx with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  · exact Place.not_both h
  · exact fun h' => Place.not_both h' h

private theorem on_path {L : Leaf d} {x : Step d} (hx : x ∈ L.steps) : ⟨L⟩ ∈ x.node.subtree := by
  rcases Place.mem_steps.1 hx with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [Place.mem_subtree_succ, h]

private theorem step_eq {L : Leaf d} {x y : Step d} (hx : x ∈ L.steps) (hy : y ∈ L.steps)
    (e : AnyPlace.mk x.node = ⟨y.node⟩) : x = y := by
  obtain ⟨P, S⟩ := x
  obtain ⟨P', S'⟩ := y
  cases e
  obtain rfl : S = S' := by
    rcases Place.mem_steps.1 hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases Place.mem_steps.1 hy with ⟨c, e⟩ | ⟨c, e⟩
    · exact a.trans c.symm
    · exact absurd e (Place.not_both b)
    · exact absurd b (Place.not_both e)
    · exact a.trans c.symm
  rfl

private theorem chain {L : Leaf d} {t₀ t : Tree d} {l : List (Step d × HPKEPublicKey)} {below}
    (path : ∀ x ∈ l, x.1 ∈ L.steps) (order : l.Pairwise fun a b => a.1.k < b.1.k)
    (h : l.foldrM (fun x (s : Tree d × Bytes) => do
      let P : ParentNode := ⟨x.2, s.2, []⟩
      return (s.1.setParent x.1.node P, (← parentHash C (s.1.setParent x.1.node P) P x.1.copathChild).toList))
      (t₀, []) = some (t, below)) :
    Linked C t l below ∧ (∀ M, t.leafNode M = t₀.leafNode M) ∧ ∀ j (Q : Place d (j + 1)),
      ⟨Q⟩ ∉ l.map (AnyPlace.mk ·.1.node) → t.parentNode Q = t₀.parentNode Q := by
  induction l generalizing t below with
  | nil => cases h; exact ⟨rfl, by simp⟩
  | cons x l ih =>
    simp only [List.foldrM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨s, above⟩, h, hash, e, rfl, rfl⟩ := h
    obtain ⟨lt, order⟩ := List.pairwise_cons.1 order
    obtain ⟨linked, leaves, parents⟩ := ih (fun y hy => path y (by simp [hy])) order h
    refine ⟨⟨above, hash, by simp [Tree.parentNode_setParent], e, rfl, linked.congr C fun y hy => ⟨?_, ?_⟩⟩,
      by simp [Tree.leafNode_setParent, leaves], fun j Q hQ => ?_⟩
    · have : AnyPlace.mk y.1.node ≠ ⟨x.1.node⟩ := fun e => by have := lt y hy; injection e; omega
      simp only [Tree.parentNode_setParent, this, ↓reduceIte]
    · exact s.subtree_setParent (fun h => off_copath (path y (by simp [hy]))
        (Place.subtree_trans (on_path (path x (by simp))) h)) _
    · simp only [List.map_cons, List.mem_cons, not_or] at hQ
      simp only [Tree.parentNode_setParent, hQ.1, ↓reduceIte, parents j Q hQ.2]

private theorem forIn_eq_foldlM {α β : Type} {f : α → β → Option (ForInStep β)} {g : β → α → Option β}
    (h : ∀ a s, f a s = (g s a).map .yield) (l : List α) (s : β) : forIn l s f = l.foldlM g s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => cases e : g s a <;> simp [h, e, ih]

private theorem setDirectPath_spec {t t' : Tree d} {L : Leaf d} {keys below}
    (h : setDirectPath C t L keys = some (t', below)) :
    keys.length = (t.filteredDirectPath L).length ∧ Linked C t' ((t.filteredDirectPath L).zip keys) below ∧
    (∀ M, t'.leafNode M = t.leafNode M) ∧ ∀ j (Q : Place d (j + 1)),
      ⟨Q⟩ ∉ (t.filteredDirectPath L).map (AnyPlace.mk ·.node) →
        t'.parentNode Q = if ⟨L⟩ ∈ Q.subtree then none else t.parentNode Q := by
  simp only [setDirectPath, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some] at h
  obtain ⟨_, length, h⟩ := h
  have fst : ((t.filteredDirectPath L).zip keys).map (·.1) = t.filteredDirectPath L := List.map_fst_zip (by omega)
  have := chain C (L := L) (t₀ := t.blankDirectPath L) (t := t') (below := below)
    (l := (t.filteredDirectPath L).zip keys) (fun x hx => (List.mem_filter.1 (List.of_mem_zip hx).1).1)
    ((List.pairwise_map (R := fun a b : Step d => a.k < b.k)).1
      (by rw [fst]; exact (Place.steps_pairwise L).1.filter _))
    (by
      obtain ⟨_, h, ⟨⟩⟩ := h
      rw [← List.foldlM_reverse, ← h]
      refine (forIn_eq_foldlM (fun x s => ?_) ..).symm
      simp only [Option.bind_eq_bind]
      cases parentHash .. <;> rfl)
  refine ⟨length, this.1, fun M => by rw [this.2.1, Tree.leafNode_blankDirectPath], fun j Q hQ => ?_⟩
  rw [this.2.2 j Q (by rwa [← fst, List.map_map] at hQ), Tree.parentNode_blankDirectPath]

private theorem Linked.keys {t : Tree d} {l below} (h : Linked C t l below) :
    l.map (t.encryption_key ⟨·.1.node⟩) = l.map (some ·.2) := by
  induction l generalizing below with
  | nil => rfl
  | cons x l ih => obtain ⟨_, _, a, -, -, rest⟩ := h; simp only [List.map_cons, ih rest]; simp [Tree.encryption_key, a]

private theorem Linked.top {t : Tree d} {l below} (h : Linked C t l below) (order : l.Pairwise fun a b => a.1.k < b.1.k) :
    ∀ x ∈ l, x.1.k + 1 = d → ∀ q ∈ t.parentNode x.1.node, q.parent_hash = [] := by
  induction l generalizing below with
  | nil => simp
  | cons x l ih =>
    obtain ⟨_, _, a, -, -, rest⟩ := h
    obtain ⟨lt, order⟩ := List.pairwise_cons.1 order
    refine List.forall_mem_cons.2 ⟨fun e => ?_, ih rest order⟩
    obtain _ | ⟨y, l⟩ := l
    · simpa [a, Linked] using rest
    · have := lt y (by simp); have := Place.level_le y.1.node.mem_subtree_root; omega

private theorem Linked.valid {t : Tree d} {y : Place d k} {D : AnyPlace d} {l below} (h : Linked C t l below)
    (r : t.PermittedRoot) (path : l.map (·.1) = y.steps.filter (t.resolution ·.copathChild ≠ []))
    (blank : ∀ x ∈ y.steps, t.resolution x.copathChild = [] → t.parentNode x.node = none)
    (only : t.resolution y = [D]) (mem : D ∈ y.subtree) (valid : ParentHashValid C t D)
    (hash : t.parent_hash D = some below) : ∀ x ∈ l, ParentHashValid C t ⟨x.1.node⟩ := by
  induction y generalizing D l below with
  | root => simp_all [Place.steps]
  | left P ih | right P ih =>
    simp only [Place.steps, List.filter_cons, List.mem_cons, forall_eq_or_imp] at path blank
    split at path <;> rename_i empty
    · obtain _ | ⟨⟨x, key⟩, l⟩ := l
      · simp
      obtain ⟨e, tail⟩ := List.cons.inj path
      cases e
      obtain ⟨above, _, a, b, rfl, rest⟩ := h
      have this : ParentHashValid C t ⟨P⟩ := .link valid (by
        have := (validLink_eq_some C (u := ())).2 ⟨by simp [only], mem, by simp [only], _, b, hash⟩
        simp [validWithRespectTo, t.hashedNode_eq r, a, this])
      simpa [this] using ih rest tail blank.2 (by simp [Tree.resolution, a]) (Place.self_mem_subtree _) this
        (by simp [Tree.parent_hash, a])
    · have empty := by simpa using empty
      exact ih h path blank.2 (by simp [Tree.resolution, blank.1 empty, only, empty])
        (by simp [Place.mem_subtree_succ, mem]) valid hash

section
variable {C} {t t' : Tree d} {sender : Leaf d} {path : UpdatePath} (h : mergeUpdatePath C t sender path = some t')
include h

private theorem merge_spec : ∃ s below, setDirectPath C t sender (path.nodes.map (·.encryption_key)) = some (s, below) ∧
    path.leaf_node.parent_hash = some below ∧ t' = s.setLeaf sender path.leaf_node := by
  simp only [mergeUpdatePath, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨s, below⟩, a, _, b, c⟩ := h
  exact ⟨s, below, a, b, c.symm⟩

/-- 7.5: the merge replaces the leaf of the sender and no other. -/
theorem leafNode_merge (M : Leaf d) : t'.leafNode M = if M = sender then some path.leaf_node else t.leafNode M := by
  obtain ⟨s, _, a, -, rfl⟩ := merge_spec h
  rw [Tree.leafNode_setLeaf, (setDirectPath_spec C a).2.2.1]

/-- 7.5: it does not change the subtrees on the copath. -/
theorem subtree_merge {x : Step d} (hx : x ∈ sender.steps) : t'.subtree x.copathChild = t.subtree x.copathChild := by
  refine Tree.subtree_ext (fun M hM => ?_) fun j Q hQ => ?_
  · have : M ≠ sender := by rintro rfl; exact off_copath hx hM
    simp [leafNode_merge h, this]
  · obtain ⟨s, _, a, -, rfl⟩ := merge_spec h
    have off : ⟨sender⟩ ∉ Q.subtree := fun h => off_copath hx (Place.subtree_trans h hQ)
    rw [Tree.parentNode_setLeaf, (setDirectPath_spec C a).2.2.2]
    · simp [off]
    · simp only [List.mem_map, not_exists, not_and]
      rintro ⟨P, _⟩ hy ⟨⟩
      exact off (on_path (List.mem_filter.1 hy).1)

theorem filteredDirectPath_merge : t'.filteredDirectPath sender = t.filteredDirectPath sender :=
  List.filter_congr fun _ hx => by rw [Tree.resolution_congr (subtree_merge h hx)]

private theorem linked_merge : ∃ below, path.leaf_node.parent_hash = some below ∧
    path.nodes.length = (t.filteredDirectPath sender).length ∧
    Linked C t' ((t.filteredDirectPath sender).zip (path.nodes.map (·.encryption_key))) below := by
  obtain ⟨s, below, a, b, rfl⟩ := merge_spec h
  have := setDirectPath_spec C a
  exact ⟨below, b, by simpa using this.1, this.2.1.congr C fun x hx => ⟨Tree.parentNode_setLeaf ..,
    s.subtree_setLeaf (off_copath (List.mem_filter.1 (List.of_mem_zip hx).1).1) _⟩⟩

/-- 7.5: the nodes on the filtered direct path have the keys in the UpdatePath, and the others above the sender are
blank. -/
theorem encryption_key_merge : (t.filteredDirectPath sender).map (t'.encryption_key ⟨·.node⟩) =
    path.nodes.map (some ·.encryption_key) := by
  obtain ⟨_, -, length, linked⟩ := linked_merge h
  have := linked.keys
  rw [← List.map_fst_zip (l₁ := t.filteredDirectPath sender) (l₂ := path.nodes.map (·.encryption_key))
    (by simp [length]), List.map_map]
  refine this.trans ?_
  rw [show (fun x : Step d × HPKEPublicKey => some x.2) = some ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip (by simp [length]), List.map_map]
  rfl

theorem blank_merge {x : Step d} (hx : x ∈ sender.steps) (out : x ∉ t.filteredDirectPath sender) :
    t'.parentNode x.node = none := by
  obtain ⟨s, _, a, -, rfl⟩ := merge_spec h
  rw [Tree.parentNode_setLeaf, (setDirectPath_spec C a).2.2.2]
  · simp [on_path hx]
  · simp only [List.mem_map, not_exists, not_and]
    exact fun y hy e => out (step_eq (List.mem_filter.1 hy).1 hx e ▸ hy)

/-- 7.5: the root always has a zero-length parent hash. -/
theorem permittedRoot_merge : t'.PermittedRoot := permittedRoot_iff.2 fun j Q e q hq => by
  obtain ⟨_, -, length, linked⟩ := linked_merge h
  have fst := List.map_fst_zip (l₁ := t.filteredDirectPath sender) (l₂ := path.nodes.map (·.encryption_key))
    (by simp [length])
  have top := linked.top C ((List.pairwise_map (R := fun a b : Step _ => a.k < b.k)).1
    (by rw [fst]; exact (Place.steps_pairwise sender).1.filter _))
  have on : ⟨sender⟩ ∈ Q.subtree := by
    subst e; exact Place.eq_of_mem Q.mem_subtree_root ▸ sender.mem_subtree_root
  obtain ⟨⟨P, S⟩, hx, ⟨⟩⟩ := List.mem_map.1 (Place.mem_directPath.2 ⟨on, by omega⟩)
  have hx : ⟨P, S⟩ ∈ t.filteredDirectPath sender :=
    Classical.byContradiction fun out => by simp [blank_merge h hx out] at hq
  rw [← fst] at hx
  obtain ⟨⟨_, key⟩, hx, ⟨⟩⟩ := List.mem_map.1 hx
  exact top _ hx e q hq

/-- 7.9.2: the nodes in the UpdatePath form a parent-hash chain from the leaf of the committer. -/
theorem parentHashValid_merge : ∀ x ∈ t.filteredDirectPath sender, ParentHashValid C t' ⟨x.node⟩ := by
  obtain ⟨below, hash, length, linked⟩ := linked_merge h
  have fst := List.map_fst_zip (l₁ := t.filteredDirectPath sender) (l₂ := path.nodes.map (·.encryption_key))
    (by simp [length])
  have leaf : t'.leafNode sender = some path.leaf_node := by simp [leafNode_merge h]
  have := linked.valid C (y := sender) (D := ⟨sender⟩) (permittedRoot_merge h) (fst.trans (filteredDirectPath_merge h).symm)
    (fun x hx e => blank_merge h hx (by rw [← filteredDirectPath_merge h]; simp [Tree.filteredDirectPath, e]))
    (by simp [Tree.resolution, leaf]) (Place.self_mem_subtree _) (.leaf _) (by simp [Tree.parent_hash, leaf, hash])
  rw [← fst]
  simpa using fun x key hx => this (x, key) hx

end

/-! ## Common ancestors -/

private theorem comparable {y : AnyPlace d} {P : Place d j} {Q : Place d k} (a : y ∈ P.subtree) (b : y ∈ Q.subtree)
    (le : j ≤ k) : ⟨P⟩ ∈ Q.subtree := by
  have := Place.level_le (y := y.place) a
  induction k with
  | zero => obtain rfl := Nat.le_zero.1 le; exact Place.ancestor_unique (y := y.place) a b ▸ P.self_mem_subtree
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; exact Place.ancestor_unique (y := y.place) a b ▸ P.self_mem_subtree
    · rcases Place.mem_subtree_succ.1 b with b | rfl | b
      · simp [Place.mem_subtree_succ, ih b (by omega)]
      · simp at this; omega
      · simp [Place.mem_subtree_succ, ih b (by omega)]

/-- 7.5, 12.4.3.1: another leaf is below exactly one node of the copath, whose parent is the lowest node that is in
both direct paths. -/
theorem common_ancestor {L M : Leaf d} (ne : M ≠ L) : ∃ x ∈ L.steps, M ∈ x.copathChild.leaves ∧
    (∀ y ∈ L.steps, M ∈ y.copathChild.leaves → y = x) ∧ ⟨x.node⟩ ∈ L.directPath ∧ ⟨x.node⟩ ∈ M.directPath ∧
    ∀ P ∈ L.directPath, P ∈ M.directPath → ⟨x.node⟩ ∈ P.place.subtree := by
  have up {k} (y : Place d k) (h : ⟨M⟩ ∉ y.subtree) : ∃ x ∈ y.steps, ⟨M⟩ ∈ x.copathChild.subtree := by
    induction y with
    | root => exact absurd M.mem_subtree_root h
    | left P ih | right P ih =>
      by_cases hP : ⟨M⟩ ∈ P.subtree
      · exact ⟨_, List.mem_cons_self, by simpa [Place.mem_subtree_succ, h] using hP⟩
      · exact (ih hP).imp fun x hx => ⟨List.mem_cons_of_mem _ hx.1, hx.2⟩
  have both {x : Step d} (hx : x ∈ L.steps) (hM : ⟨M⟩ ∈ x.copathChild.subtree) : ⟨M⟩ ∈ x.node.subtree := by
    rcases Place.mem_steps.1 hx with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [Place.mem_subtree_succ, ← e, hM]
  have lowest {x : Step d} (hx : x ∈ L.steps) (hM : ⟨M⟩ ∈ x.copathChild.subtree) {j} {P : Place d j}
      (a : ⟨L⟩ ∈ P.subtree) (b : ⟨M⟩ ∈ P.subtree) : ⟨x.node⟩ ∈ P.subtree := by
    by_cases le : j ≤ x.k
    · exact absurd (Place.subtree_trans a (comparable b hM le)) (off_copath hx)
    · exact comparable (on_path hx) a (by omega)
  obtain ⟨x, hx, hM⟩ := up L fun h => ne (Place.eq_of_mem h)
  simp only [Place.mem_leaves, Place.mem_directPath]
  refine ⟨x, hx, hM, fun y hy hM' => step_eq hy hx ?_, ⟨on_path hx, by omega⟩, ⟨both hx hM, by omega⟩,
    fun ⟨P⟩ a b => lowest hx hM (Place.mem_directPath.1 a).1 (Place.mem_directPath.1 b).1⟩
  have a := lowest hx hM (on_path hy) (both hy hM')
  have b := lowest hy hM' (on_path hx) (both hx hM)
  obtain ⟨P, _⟩ := x
  obtain ⟨Q, _⟩ := y
  cases Nat.le_antisymm (Place.level_le a) (Place.level_le b)
  rw [Place.eq_of_mem b]

/-- 7.5: for a member, that node is on the filtered direct path. -/
theorem mem_filteredDirectPath {t : Tree d} {L M : Leaf d} {x : Step d} (hx : x ∈ L.steps)
    (hM : M ∈ x.copathChild.leaves) (member : (t.leafNode M).isSome) : x ∈ t.filteredDirectPath L := by
  obtain ⟨r, hr, -⟩ := t.resolution_covers (Place.mem_leaves.1 hM) (by simpa [Tree.encryption_key] using member)
  exact List.mem_filter.2 ⟨hx, by simpa using List.ne_nil_of_mem hr⟩

/-! ## The examples in the text

A node is named by its key, the code of its letter. -/

namespace Example

def leafNode (c : Char) : LeafNode := ⟨[.ofNat 8 c.toNat], [], ⟨.basic, []⟩, ⟨[], [], [], [], []⟩, .update, (), [], []⟩

/-- The tree of depth `d` with these nodes from left to right, where `_` is blank, and these unmerged leaves. -/
def tree (unmerged : Char → List uint32) : (d : Nat) → List Char → Tree d
  | 0, s => .leaf (s.head?.bind fun c => if c = '_' then none else leafNode c)
  | d + 1, s =>
    .parent (s[2 ^ (d + 1) - 1]?.bind fun c => if c = '_' then none else some ⟨[.ofNat 8 c.toNat], [], unmerged c⟩)
      (tree unmerged d (s.take (2 ^ (d + 1) - 1))) (tree unmerged d (s.drop (2 ^ (d + 1))))

/-- The labels of places, from the labels of all nodes from left to right. -/
def labels (s : String) (l : List (AnyPlace d)) : String := .ofList (l.filterMap (s.toList[·.place.position]?))

def show' (t : Tree d) : List (Option (List Byte × List uint32)) := t.nodes.map (·.map fun
  | ⟨.leaf, x⟩ => (x.encryption_key, [])
  | ⟨.parent, x⟩ => (x.encryption_key, x.unmerged_leaves))

def none' (_ : Char) : List uint32 := []

/-- Figure 10. -/
theorem figure10 :
    let names := "A_BX__D_EYF___H"
    let t := tree (fun c => if c = 'X' then [1] else []) 3 names.toList
    labels names (t.resolution (.left .root)) = "XB" ∧ t.resolution (.left (.right (.left .root))) = [] ∧
    t.resolution (.left (.right (.right .root))) = [] ∧ labels names (t.resolution .root) = "XBYH" := by
  decide +kernel

/-- Table 2. -/
theorem table2 :
    let names := "ATBU_V_WEXFYGZH"
    let t := tree none' 3 "ATB____WEXFYG__".toList
    t.members.map (fun (L, _) => (labels names [⟨L⟩], labels names L.directPath, labels names L.copath,
      labels names ((t.filteredDirectPath L).map (⟨·.node⟩)))) =
    [("A", "TUW", "BVY", "TW"), ("B", "TUW", "AVY", "TW"), ("E", "XYW", "FZU", "XYW"), ("F", "XYW", "EZU", "XYW"),
     ("G", "ZYW", "HXU", "YW")] := by
  decide +kernel

/-- Figure 16. -/
theorem figure16 : (Add.apply ⟨⟨1, 1, [], leafNode 'C', [], []⟩⟩ ⟨tree none' 1 "AXB".toList⟩).map
    (fun (t, n) => (show' t.tree, n)) = some (show' (tree none' 2 "AXB_C__".toList), 2) := by
  decide +kernel

/-- Figure 17. -/
theorem figure17 : (Remove.apply ⟨2⟩ ⟨tree none' 2 "AXBYC__".toList⟩).map (show' ·.tree) =
    some (show' (tree none' 1 "AXB".toList)) := by
  decide +kernel

/-- Figure 21. -/
theorem figure21 (C : Suite) :
    let t := tree (fun c => if c = 'W' ∨ c = 'Y' then [5] else []) 3 "ATBUC_DWE_FYG__".toList
    ∀ key, original_sibling_tree_hash C t ⟨key, [], [5]⟩ (.right .root) =
      treeHash C (tree none' 3 "________E__YG__".toList) (.right .root) := by
  simp only [String.reduceToList]
  exact fun _ => treeHash_congr C rfl

/-- Figure 28: the array has eleven elements, and the roots of the subtrees are at these positions. -/
theorem figure28 :
    let t := tree none' 3 "AWBXC_DYEZF____".toList
    (t.nodes.reverse.dropWhile (·.isNone)).length = 11 ∧
    [3, 2, 1].map (fun k => ((Place.subtree (.root : Place 3 3)).filter (·.k = k)).map (·.place.position)) =
      [[7], [3, 11], [1, 5, 9, 13]] := by
  decide +kernel

end Example

end Standards.Rfc9420
