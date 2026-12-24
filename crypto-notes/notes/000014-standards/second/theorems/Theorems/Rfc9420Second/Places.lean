import Theorems.Rfc9420Second.Maps
import Theorems.Rfc9420Second.Nodes

/-! The two texts of RFC 9420 agree on nodes, and the first changes only the nodes that it names. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Mathematics
open Rfc9846 (uint32)
variable {d k j : Nat}

/-- 4.1. -/
theorem index_lt (x : Place d k) : x.index < 2 ^ (d - k) ∧ k ≤ d := by
  induction x with
  | root => simp [Place.index]
  | @left k P ih | @right k P ih =>
    rw [Place.index, show d - k = d - (k + 1) + 1 by omega, pow_succ]; omega

theorem index_inj {x y : Place d k} : x.index = y.index ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  induction x with
  | root => cases y with
    | root => rfl
    | left P | right P => have := (index_lt P).2; omega
  | left P ih | right P ih => cases y with
    | root => have := (index_lt P).2; omega
    | left Q | right Q => simp only [Place.index] at h; first | omega | rw [@ih Q (by omega)]

theorem second_inj {x y : AnyPlace d} : x.second = y.second ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  obtain ⟨x⟩ := x; obtain ⟨y⟩ := y
  simp only [AnyPlace.second, Place.second, Node.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [index_inj.1 h]

@[simp] theorem second_mk (x : Place d k) : (AnyPlace.mk x).second = x.second := rfl
theorem second_left (P : Place d (k + 1)) : P.left.second = ⟨k, 2 * P.index⟩ := rfl
theorem second_right (P : Place d (k + 1)) : P.right.second = ⟨k, 2 * P.index + 1⟩ := rfl
theorem second_leaf (L : Rfc9420.Leaf d) : L.second = .leaf L.index := rfl
theorem within_second (x : Place d k) : x.second.within d := within_iff.2 (index_lt x).symm

theorem exists_index (h : k ≤ d) {i : Nat} (hi : i < 2 ^ (d - k)) : ∃ x : Place d k, x.index = i := by
  induction h using Nat.decreasingInduction generalizing i with
  | self => exact ⟨.root, by simpa [Place.index, eq_comm] using hi⟩
  | of_succ k h ih =>
    obtain ⟨P, hP⟩ := @ih (i / 2) (by rw [show d - k = d - (k + 1) + 1 by omega, pow_succ] at hi; omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · exact ⟨P.left, by rw [Place.index]; omega⟩
    · exact ⟨P.right, by rw [Place.index]; omega⟩

theorem exists_place {n : Node} (h : n.within d) : ∃ x : AnyPlace d, x.second = n :=
  have ⟨x, e⟩ := exists_index (within_iff.1 h).1 (within_iff.1 h).2
  ⟨⟨x⟩, by simp [Place.second, e]⟩

theorem exists_leaf {L : Nat} (h : L < 2 ^ d) : ∃ x : Rfc9420.Leaf d, x.index = L := exists_index (Nat.zero_le d) h

theorem inorder (x : Place d k) : x.second.inorder = x.subtree.map (·.second) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Place.subtree, ← ih, Place.second, inorder_parent, Place.index]

theorem mem_subtree {x : Place d k} {y : AnyPlace d} : y ∈ x.subtree ↔ Under y.second x.second := by
  rw [← mem_inorder, inorder, List.mem_map_of_injective fun _ _ => second_inj.1]

theorem map_index (x : Place d k) : x.leaves.map (·.index) = List.range' (x.index * 2 ^ k) (2 ^ k) := by
  induction k with
  | zero => simp [Place.leaves]
  | succ k ih =>
    rw [Place.leaves, List.map_append, ih, ih, pow_succ, mul_two, ← List.range'_append_1, Place.index, Place.index]
    congr 2 <;> ring

theorem covers (x : Place d k) (L : Rfc9420.Leaf d) : x.second.covers L.index ↔ L ∈ x.leaves := by
  rw [← List.mem_map_of_injective (f := (·.index)) fun _ _ => index_inj.1, map_index, covers_interval]
  simp [Place.second, add_mul]

theorem position (x : Place d k) : x.second.position = x.position := by
  have := Nat.two_pow_pos k
  simp only [Node.position, Place.position, Place.second]; ring_nf; omega

theorem range_leaves (d : Nat) : List.range (2 ^ d) = (Place.leaves (d := d) .root).map (·.index) := by
  simp [map_index, Place.index, List.range_eq_range']

/-- 4.1.1. -/
theorem leaf_eq_some {i : uint32} {L : Rfc9420.Leaf d} : Place.leaf d i = some L ↔ L.index = i.toNat := by
  have e := congrArg (·[i.toNat]?) (range_leaves d)
  simp only [List.getElem?_map] at e
  rw [Place.leaf]
  constructor
  · intro h; rw [h, Option.map_some, List.getElem?_eq_some_iff] at e; obtain ⟨_, e⟩ := e; simpa using e.symm
  · intro h
    rw [List.getElem?_range (h ▸ (index_lt L).1), eq_comm, Option.map_eq_some_iff] at e
    obtain ⟨M, hM, e⟩ := e
    rw [hM, index_inj.1 (e.trans h.symm)]

theorem leaf_isSome (i : uint32) : (Place.leaf d i).isSome ↔ i.toNat < 2 ^ d := by
  simp only [Option.isSome_iff_exists, leaf_eq_some]
  exact ⟨fun ⟨L, h⟩ => h ▸ (index_lt L).1, exists_leaf⟩

/-- 4.1.1: the indices within the tree are those that name leaves. -/
theorem filter_numbers (x : List uint32) :
    (numbers x).filter (· < 2 ^ d) = (x.filterMap (Place.leaf d)).map (·.index) := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    have := leaf_isSome (d := d) i
    cases h : Place.leaf d i with
    | none => simp_all
    | some L => simp_all [List.filterMap_cons_some h, leaf_eq_some]

theorem mem_filterMap_leaf {x : List uint32} {L : Rfc9420.Leaf d} :
    L ∈ x.filterMap (Place.leaf d) ↔ L.index ∈ numbers x := by
  simp only [List.mem_filterMap, leaf_eq_some, List.mem_map, @eq_comm _ L.index]

/-- 4.1.2. -/
theorem map_steps (x : Place d k) : x.steps.map (fun s => (s.node.second, s.copathChild.second)) =
    (x.second.directPath d).zip (x.second.copath d) := by
  induction x with
  | root => simp [Place.steps, directPath_root, Place.second]
  | @left k P ih | @right k P ih =>
    have : k < d := (index_lt P).2
    rw [directPath_succ this, copath_succ this, Place.steps, List.map_cons, ih]
    simp [second_left, second_right, Node.parent, up_left, up_right, sibling_left, sibling_right]
    exact ⟨rfl, rfl⟩

private theorem length_paths (n : Node) : (n.directPath d).length = (n.copath d).length := by
  simp [Node.directPath, Node.copath]

theorem directPath (x : Place d k) : x.second.directPath d = x.directPath.map (·.second) := by
  rw [← List.map_fst_zip (length_paths _).le, ← map_steps]; simp [Place.directPath]

theorem copath (x : Place d k) : x.second.copath d = x.copath.map (·.second) := by
  rw [← List.map_snd_zip (length_paths _).ge, ← map_steps]; simp [Place.copath]

theorem parent_copathChild {x : Place d k} {s} (h : s ∈ x.steps) : s.copathChild.second.parent = s.node.second := by
  induction x with
  | root => cases h
  | left P ih | right P ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [second_left, second_right, Node.parent, up_left, up_right]; rfl
    · exact ih h

theorem mem_path {L : Rfc9420.Leaf d} {P : Place d (k + 1)} : ⟨P⟩ ∈ L.directPath ↔ P.second.covers L.index := by
  rw [← List.mem_map_of_injective (f := (·.second)) fun _ _ => second_inj.1, ← directPath, mem_directPath, second_leaf,
    under_leaf]
  simp [Place.second, Node.leaf, (index_lt P).2]

theorem nodup_path (x : Place d k) : x.directPath.Nodup := by
  refine .of_map (·.second) (directPath x ▸ List.nodup_range.map fun a b h => ?_)
  simpa [Node.up] using congrArg Node.level h

/-! The first text changes a tree by replacing a subtree. -/

/-- 4.1.1: the value at the head of a tree. -/
def head : {k : Nat} → Rfc9420.Tree k → Option Rfc9420.LeafNode × Option Rfc9420.ParentNode
  | _, .leaf node => (node, none)
  | _, .parent node .. => (none, node)

variable (t : Rfc9420.Tree d)

private theorem leafNode_eq (L) : t.leafNode L = (head (t.subtree L)).1 := by
  unfold Rfc9420.Tree.leafNode; split; simp [*, head]

private theorem parentNode_eq (P : Place d (k + 1)) : t.parentNode P = (head (t.subtree P)).2 := by
  unfold Rfc9420.Tree.parentNode; split; simp [*, head]

private theorem subtree_replace (x : Place d k) (s) : (t.replace x s).subtree x = s := by
  induction x with
  | root => rfl
  | left P ih | right P ih =>
    simp [Rfc9420.Tree.replace, Rfc9420.Tree.subtree, ih, Rfc9420.Tree.left, Rfc9420.Tree.right]

private theorem subtree_congr {t t' : Rfc9420.Tree d} {x : Place d k} (h : t'.subtree x = t.subtree x) {y : Place d j}
    (hy : Under y.second x.second) : t'.subtree y = t.subtree y := by
  have same {j} {y : Place d j} (e : y.second = x.second) : t'.subtree y = t.subtree y := by
    cases (second_inj (x := ⟨y⟩) (y := ⟨x⟩)).1 e; exact h
  obtain ⟨_ | i, e⟩ := under_iff.1 hy
  · exact same (by simpa using e)
  induction y generalizing i with
  | root => have := (index_lt x).2; have := congrArg Node.level e; simp [Node.up, Place.second] at this; omega
  | left Q ih | right Q ih =>
    simp only [second_left, second_right, up_left, up_right] at e
    rw [Rfc9420.Tree.subtree, Rfc9420.Tree.subtree]
    rcases i with _ | i
    · rw [same ((up_zero _).symm.trans e)]
    · rw [ih (under_iff.2 ⟨_, e⟩) i e]

private theorem subtree_children (P : Place d (k + 1)) (s) {y : Place d j} :
    (Under y.second ⟨k, 2 * P.index⟩ → s.left = (t.subtree P).left → (t.replace P s).subtree y = t.subtree y) ∧
    (Under y.second ⟨k, 2 * P.index + 1⟩ → s.right = (t.subtree P).right → (t.replace P s).subtree y = t.subtree y) :=
  ⟨fun h e => subtree_congr (x := P.left) (by rwa [Rfc9420.Tree.subtree, subtree_replace]) h,
    fun h e => subtree_congr (x := P.right) (by rwa [Rfc9420.Tree.subtree, subtree_replace]) h⟩

private theorem head_replace (x : Place d k) (s) {y : Place d j} (hy : ¬Under y.second x.second) :
    head ((t.replace x s).subtree y) = head (t.subtree y) := by
  induction x with
  | root => exact absurd (under_root.2 (within_second y)) hy
  | left P ih | right P ih =>
    rw [Rfc9420.Tree.replace]
    by_cases h : Under y.second P.second
    · rcases under_parent.1 h with h | h | h
      all_goals first
        | exact absurd h hy
        | exact congrArg head ((subtree_children ..).1 h rfl)
        | exact congrArg head ((subtree_children ..).2 h rfl)
        | cases (second_inj (x := ⟨y⟩) (y := ⟨P⟩)).1 h
          rw [subtree_replace, parentNode_eq]; cases t.subtree _; rfl
    · exact ih _ h

private theorem head_setParent (P : Place d (k + 1)) (v) {y : Place d j} (hy : y.second ≠ P.second) :
    head ((t.setParent P v).subtree y) = head (t.subtree y) := by
  by_cases h : Under y.second P.second
  · rcases under_parent.1 h with h | h | h
    exacts [congrArg head ((subtree_children ..).1 h rfl), absurd h hy, congrArg head ((subtree_children ..).2 h rfl)]
  · exact head_replace t P _ h

theorem leafNode_setLeaf (L M : Rfc9420.Leaf d) (v) :
    (t.setLeaf L v).leafNode M = if M.index = L.index then v else t.leafNode M := by
  split
  · rw [index_inj.1 ‹M.index = _›, leafNode_eq, Rfc9420.Tree.setLeaf, subtree_replace]; rfl
  · rw [leafNode_eq, leafNode_eq, Rfc9420.Tree.setLeaf, head_replace]
    simpa [Under, Place.second]

theorem parentNode_setLeaf (L : Rfc9420.Leaf d) (v) (P : Place d (k + 1)) :
    (t.setLeaf L v).parentNode P = t.parentNode P := by
  rw [parentNode_eq, parentNode_eq, Rfc9420.Tree.setLeaf, head_replace]; simp [Under, Place.second]

theorem leafNode_setParent (P : Place d (k + 1)) (v) (L : Rfc9420.Leaf d) :
    (t.setParent P v).leafNode L = t.leafNode L := by
  rw [leafNode_eq, leafNode_eq, head_setParent]; simp [Place.second]

theorem parentNode_setParent (P : Place d (k + 1)) (v) (Q : Place d (j + 1)) :
    (t.setParent P v).parentNode Q = if Q.second = P.second then v else t.parentNode Q := by
  split
  · cases (second_inj (x := ⟨Q⟩) (y := ⟨P⟩)).1 ‹_›
    rw [parentNode_eq, Rfc9420.Tree.setParent, subtree_replace]; rfl
  · rw [parentNode_eq, parentNode_eq, head_setParent _ _ _ ‹_›]

/-- 7.4: a change to each node on the direct path. -/
theorem foldl_steps (f : Option Rfc9420.ParentNode → Option Rfc9420.ParentNode) (L : Rfc9420.Leaf d) :
    let t' := L.steps.foldl (fun t x => t.setParent x.node (f (t.parentNode x.node))) t
    (∀ M, t'.leafNode M = t.leafNode M) ∧ ∀ {k} (P : Place d (k + 1)),
      t'.parentNode P = if P.second.covers L.index then f (t.parentNode P) else t.parentNode P := by
  have := nodup_path L
  simp only [← mem_path, Place.directPath] at *
  generalize L.steps = l at *
  induction l generalizing t with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at this
    refine ⟨fun M => by rw [List.foldl_cons, (ih _ this.2).1, leafNode_setParent], fun P => ?_⟩
    rw [List.foldl_cons, (ih _ this.2).2, parentNode_setParent]
    by_cases e : AnyPlace.mk P = ⟨x.node⟩
    · obtain ⟨node, _⟩ := x; cases e; simp [this.1]
    · have : P.second ≠ x.node.second := mt (second_inj (x := ⟨P⟩) (y := ⟨x.node⟩)).1 e
      simp only [this, e, List.map_cons, List.mem_cons, false_or, ↓reduceIte]

end Standards.Rfc9420Second.Agree
