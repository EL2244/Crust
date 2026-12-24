import Standards.Basic.Lemmas
import Standards.Rfc9420Second
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Ring

/-! What RFC 9420 says of nodes and trees, for the second text. -/
namespace Standards.Rfc9420Second.Mathematics
open Node

variable {n m : Node} {k i j d L M : ℕ}

/-- 4.1: ancestors. -/
@[simp] theorem up_zero (n : Node) : n.up 0 = n := by simp [up]

theorem up_up (n : Node) (a b : ℕ) : (n.up a).up b = n.up (a + b) := by
  simp [up, Nat.div_div_eq_div_mul, pow_add, add_assoc]

theorem up_left (k i j : ℕ) : up ⟨k, 2 * i⟩ (j + 1) = up ⟨k + 1, i⟩ j := by
  rw [add_comm j, ← up_up]; simp [up]

theorem up_right (k i j : ℕ) : up ⟨k, 2 * i + 1⟩ (j + 1) = up ⟨k + 1, i⟩ j := by
  rw [add_comm j, ← up_up]; simp [up, show (2 * i + 1) / 2 = i by omega]

/-- 4.1: siblings are two nodes with the same parent. -/
theorem sibling_left (k i : ℕ) : sibling ⟨k, 2 * i⟩ = ⟨k, 2 * i + 1⟩ := by simp [sibling]; omega

theorem sibling_right (k i : ℕ) : sibling ⟨k, 2 * i + 1⟩ = ⟨k, 2 * i⟩ := by simp [sibling]; omega

theorem sibling_spec (n m : Node) : m = n.sibling ↔ m.parent = n.parent ∧ m ≠ n := by
  cases n; cases m; simp [sibling, up]; omega

theorem sibling_sibling (n : Node) : n.sibling.sibling = n := by cases n; simp [sibling]; omega

/-- 4.1: the leaves of a subtree are an interval. -/
theorem covers_iff : n.covers L ↔ L / 2 ^ n.level = n.offset := by cases n; simp [covers, up, leaf]

theorem covers_interval : n.covers L ↔ n.offset * 2 ^ n.level ≤ L ∧ L < (n.offset + 1) * 2 ^ n.level := by
  rw [covers_iff, Nat.div_eq_iff (Nat.two_pow_pos _), add_mul]; have := Nat.two_pow_pos n.level; omega

theorem covers_parent : covers ⟨k + 1, i⟩ L ↔ covers ⟨k, 2 * i⟩ L ∨ covers ⟨k, 2 * i + 1⟩ L := by
  simp only [covers_iff, pow_succ, ← Nat.div_div_eq_div_mul]; omega

theorem within_iff : n.within d ↔ n.level ≤ d ∧ n.offset < 2 ^ (d - n.level) := by
  have pos := Nat.two_pow_pos n.level
  rw [within, decide_eq_true_iff]
  by_cases h : n.level ≤ d
  · rw [show 2 ^ d = 2 ^ (d - n.level) * 2 ^ n.level by rw [← pow_add]; congr 1; omega]
    simp [h, Nat.succ_le_iff]
  · have := Nat.pow_lt_pow_right one_lt_two (not_le.1 h)
    simp only [h, false_and, iff_false, add_mul]; omega

/-- 4.1: `m` is `n` or one of its descendants. -/
def Under (m n : Node) : Prop := m.level ≤ n.level ∧ m.up (n.level - m.level) = n

theorem under_iff : Under m n ↔ ∃ j, m.up j = n :=
  ⟨fun h => ⟨_, h.2⟩, by rintro ⟨j, rfl⟩; simp [Under, up]⟩

theorem under_leaf : Under (leaf L) n ↔ n.covers L := by rw [covers, decide_eq_true_iff]; simp [Under, leaf]

theorem under_parent : Under m ⟨k + 1, i⟩ ↔ Under m ⟨k, 2 * i⟩ ∨ m = ⟨k + 1, i⟩ ∨ Under m ⟨k, 2 * i + 1⟩ := by
  simp only [under_iff]
  constructor
  · rintro ⟨_ | j, h⟩
    · simp_all
    · rw [← up_up] at h
      have : m.up j = ⟨k, 2 * i⟩ ∨ m.up j = ⟨k, 2 * i + 1⟩ := by
        generalize m.up j = x at h; cases x; simp [up] at h ⊢; omega
      grind
  · rintro (⟨j, h⟩ | rfl | ⟨j, h⟩)
    · exact ⟨j + 1, by rw [← up_up, h, up_left, up_zero]⟩
    · exact ⟨0, up_zero _⟩
    · exact ⟨j + 1, by rw [← up_up, h, up_right, up_zero]⟩

theorem Under.trans {n' : Node} (h : Under m n) (h' : Under n n') : Under m n' := by
  obtain ⟨_, rfl⟩ := under_iff.1 h
  obtain ⟨_, rfl⟩ := under_iff.1 h'
  exact under_iff.2 ⟨_, (up_up ..).symm⟩

theorem under_unique {n' : Node} (h : Under m n) (h' : Under m n') (e : n.level = n'.level) : n = n' := by
  rw [← h.2, ← h'.2, e]

theorem under_apart (h : Under m ⟨k, 2 * i⟩) : ¬Under m ⟨k, 2 * i + 1⟩ := fun h' => by
  simpa using under_unique h h' rfl

theorem under_root : Under m ⟨d, 0⟩ ↔ m.within d := by
  cases m; simp +contextual [Under, within_iff, up, Nat.div_eq_zero_iff]

/-- 4.1.2: the direct path of a root is empty, and that of another node is its parent and the parent's path. -/
theorem directPath_root (h : n.level = d) : n.directPath d = [] := by simp [directPath, h]

theorem directPath_succ (h : n.level < d) : n.directPath d = n.parent :: n.parent.directPath d := by
  rw [directPath, show d - n.level = d - (n.level + 1) + 1 by omega, List.range_succ_eq_map]
  simp [directPath, up_up, add_comm, add_left_comm, show (n.up 1).level = 1 + n.level by simp [up, add_comm]]

theorem copath_succ (h : n.level < d) : n.copath d = n.sibling :: n.parent.copath d := by
  rw [copath, show d - n.level = d - (n.level + 1) + 1 by omega, List.range_succ_eq_map]
  simp [copath, up_up, add_comm, show (n.up 1).level = 1 + n.level by simp [up, add_comm]]

theorem copath_eq (n : Node) (d : ℕ) : n.copath d = (n :: n.directPath d).dropLast.map sibling := by
  have : n :: n.directPath d = (List.range (d - n.level + 1)).map n.up := by
    simp [directPath, List.range_succ_eq_map]
  simp [this, List.range_succ, copath]

theorem mem_directPath : m ∈ n.directPath d ↔ Under n m ∧ n.level < m.level ∧ m.level ≤ d := by
  simp only [directPath, List.mem_map, List.mem_range, under_iff]
  constructor
  · rintro ⟨j, h, rfl⟩; exact ⟨⟨_, rfl⟩, by simp [up], by simp [up]; omega⟩
  · rintro ⟨⟨_ | j, rfl⟩, h, h'⟩ <;> simp [up] at h h'
    exact ⟨j, by omega, rfl⟩

/-- 12.4.3.3: each node is listed between its subtrees. -/
theorem inorder_parent : inorder ⟨k + 1, i⟩ = inorder ⟨k, 2 * i⟩ ++ ⟨k + 1, i⟩ :: inorder ⟨k, 2 * i + 1⟩ := rfl

theorem mem_inorder : m ∈ n.inorder ↔ Under m n := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero => cases m; simp +contextual [inorder, fold, Under, up, leaf]
  | succ k ih => simp [inorder_parent, ih, under_parent]

/-- 4.1.1: a tree with `2^d` leaves has `2^(d + 1) - 1` nodes. -/
theorem length_inorder (n : Node) : n.inorder.length = 2 ^ (n.level + 1) - 1 := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have := Nat.two_pow_pos k
    simp only [inorder_parent, List.length_append, List.length_cons, ih, pow_succ]; omega

/-- C: the positions of the nodes in order are consecutive. -/
theorem map_position (n : Node) :
    n.inorder.map position = List.range' (n.offset * 2 ^ (n.level + 1)) (2 ^ (n.level + 1) - 1) := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero => simp [inorder, fold, position, leaf, mul_comm]
  | succ k ih =>
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ (k + 1) = c + 1 := ⟨_, (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm⟩
    rw [inorder_parent, List.map_append, List.map_cons, ih, ih, position, pow_succ 2 (k + 1), hc,
      show (c + 1) * 2 - 1 = c + (c + 1) by omega, ← List.range'_append_1, List.range'_succ]
    simp only [add_tsub_cancel_right]
    congr 2 <;> [ring; (ring_nf; omega); (congr 1; ring)]

theorem position_inorder (x : ℕ) (h) : ((inorder ⟨d, 0⟩)[x]'h).position = x := by
  have := map_position ⟨d, 0⟩
  rw [← List.getElem_map position (h := by simpa)]; simp [this]

theorem nodup_inorder (n : Node) : n.inorder.Nodup := .of_map position (map_position n ▸ List.nodup_range' ..)

/-- C: leaves have even positions, and `parent=01x => left=00x, right=10x` with `x` a string of ones. -/
theorem position_even : n.position % 2 = 0 ↔ n.level = 0 := by
  obtain ⟨_ | k, i⟩ := n
  · simp [position]
  · have : 0 < (2 * i + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos k)
    simp only [position, pow_succ, ← mul_assoc]; omega

theorem position_bits (k i : ℕ) : ∃ high x, x = 2 ^ k - 1 ∧
    position ⟨k + 1, i⟩ = high + 0b01 * 2 ^ k + x ∧ position ⟨k, 2 * i⟩ = high + 0b00 * 2 ^ k + x ∧
    position ⟨k, 2 * i + 1⟩ = high + 0b10 * 2 ^ k + x ∧ 2 ^ (k + 2) ∣ high := by
  have := Nat.two_pow_pos k
  refine ⟨2 ^ (k + 2) * i, _, rfl, ?_, ?_, ?_, dvd_mul_right ..⟩ <;> simp only [position] <;> ring_nf <;> omega

/-- 12.1.3: the least `d` with `2^d > L`. -/
theorem depthFor_le : depthFor L ≤ d ↔ L < 2 ^ d := by
  unfold depthFor; split
  · simp [*]
  · rw [Nat.succ_le_iff, Nat.log2_lt ‹_›]

theorem depthFor_isLeast (L : ℕ) : IsLeast {d | L < 2 ^ d} (depthFor L) :=
  ⟨depthFor_le.1 le_rfl, fun _ => depthFor_le.2⟩

/-! ## Trees -/

variable {S : Suite} {t u : Tree} {D C : Node}

/-- 4.1.1: only nodes of the tree have values. -/
theorem leaf_lt {l} (h : t.leaf L = some l) : L < 2 ^ t.depth := by unfold Tree.leaf at h; grind

theorem parent_within {p} (h : t.parent n = some p) : 0 < n.level ∧ n.within t.depth := by
  unfold Tree.parent at h; grind

theorem mem_members {l} : (L, l) ∈ t.members ↔ t.leaf L = some l := by
  simpa [Tree.members] using leaf_lt

theorem resolution_leaf : t.resolution ⟨0, L⟩ = if (t.leaf L).isSome then [leaf L] else [] := rfl

theorem resolution_parent : t.resolution ⟨k + 1, i⟩ = match t.parent ⟨k + 1, i⟩ with
    | some p => ⟨k + 1, i⟩ :: (p.unmerged_leaves.filter (· < 2 ^ t.depth)).map leaf
    | none => t.resolution ⟨k, 2 * i⟩ ++ t.resolution ⟨k, 2 * i + 1⟩ := rfl

/-- 4.1.1: the two trees have the same values in the subtree with the head `n`. -/
def Alike (t u : Tree) (n : Node) : Prop :=
  (∀ L, n.covers L → t.leaf L = u.leaf L) ∧ ∀ m, Under m n → t.parent m = u.parent m

theorem Alike.children (h : Alike t u ⟨k + 1, i⟩) :
    Alike t u ⟨k, 2 * i⟩ ∧ t.parent ⟨k + 1, i⟩ = u.parent ⟨k + 1, i⟩ ∧ Alike t u ⟨k, 2 * i + 1⟩ := by
  simp only [Alike, covers_parent, under_parent] at *; grind

theorem Alike.resolution (h : Alike t u n) (e : t.depth = u.depth) : t.resolution n = u.resolution n := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero => rw [resolution_leaf, h.1 i (by simp [covers_iff]), resolution_leaf]
  | succ k ih => rw [resolution_parent, h.children.2.1, ih _ h.children.1, ih _ h.children.2.2, e, resolution_parent]

/-- 7.7: what a change of depth keeps. -/
theorem leaf_resize : (t.resize d).leaf L = if L < 2 ^ d then t.leaf L else none := rfl

theorem parent_resize : (t.resize d).parent n = if n.within d then t.parent n else none := by
  simp only [Tree.parent, Tree.resize]; grind

/-- 7.8: the hash of a node depends on its subtree only. -/
theorem hash_leaf : t.hash S ⟨0, L⟩ = hashOf S TreeHashInput.format (.leaf L (t.leaf L)) := rfl

theorem hash_parent : t.hash S ⟨k + 1, i⟩ = (do
    hashOf S TreeHashInput.format
      (.parent (t.parent ⟨k + 1, i⟩) (← t.hash S ⟨k, 2 * i⟩) (← t.hash S ⟨k, 2 * i + 1⟩))) := rfl

theorem Alike.hash (h : Alike t u n) : t.hash S n = u.hash S n := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero => rw [hash_leaf, h.1 i (by simp [covers_iff]), hash_leaf]
  | succ k ih => rw [hash_parent, h.children.2.1, ih _ h.children.1, ih _ h.children.2.2, hash_parent]

/-- 7.9. -/
theorem leaf_without {gone} : (t.without gone).leaf L = if L ∈ gone then none else t.leaf L := by
  simp only [Tree.leaf, Tree.without]; grind

theorem parent_without {gone} : (t.without gone).parent n =
    (t.parent n).map fun p => { p with unmerged_leaves := p.unmerged_leaves.filter (· ∉ gone) } := by
  simp only [Tree.parent, Tree.without]; grind

theorem Alike.parentHash (h : Alike t u n) (P) : t.parentHash S P n = u.parentHash S P n := by
  rw [Tree.parentHash, Alike.hash (u := u.without _), Tree.parentHash]
  exact ⟨fun L c => by rw [leaf_without, h.1 L c, leaf_without], fun m c => by
    rw [parent_without, h.2 m c, parent_without]⟩

/-- 7.4: a change along the direct path of `L`. -/
theorem leaf_reset {v} (h : L < 2 ^ t.depth) : (t.reset L v).leaf M = if M = L then v else t.leaf M := by
  simp only [Tree.leaf, Tree.reset]; grind

theorem parent_reset {v} : (t.reset L v).parent n = if n.covers L then none else t.parent n := by
  simp only [Tree.parent, Tree.reset]; grind

/-- 7.5. -/
theorem leaf_withPath {l path} (h : L < 2 ^ t.depth) :
    (t.withPath L l path).leaf M = if M = L then some l else t.leaf M := leaf_reset h

theorem parent_withPath {l path} : (t.withPath L l path).parent n =
    if n.covers L ∧ 0 < n.level ∧ n.within t.depth then path.lookup n else if n.covers L then none else t.parent n := by
  simp only [Tree.parent, Tree.withPath, Tree.reset]; grind

theorem mem_copath : m ∈ (leaf L).copath d ↔ m.sibling.covers L ∧ m.level < d := by
  simp only [copath, List.mem_map, List.mem_range, ← under_leaf, under_iff]
  constructor
  · rintro ⟨j, h, rfl⟩; exact ⟨⟨j, (sibling_sibling _).symm⟩, by simpa [sibling, up, leaf] using h⟩
  · rintro ⟨⟨j, e⟩, h⟩
    refine ⟨j, ?_, by rw [e, sibling_sibling]⟩
    simpa [← show j = m.level by simpa [up, leaf, sibling] using congrArg level e, leaf] using h

/-- 4.1.2: nothing under a node of the copath is above the leaf, but its parent is. -/
theorem not_covers (h : n.sibling.covers L) (h' : Under m n) : ¬m.covers L := fun c => by
  obtain ⟨j, rfl⟩ := under_iff.1 h'
  obtain ⟨i, rfl⟩ := under_iff.1 (under_leaf.2 c)
  exact ((sibling_spec _ _).1 rfl).2 (under_unique (under_leaf.2 h) (under_iff.2 ⟨_, (up_up ..).symm⟩) rfl)

theorem covers_parent_of (h : n.sibling.covers L) : n.parent.covers L := by
  obtain ⟨j, e⟩ := under_iff.1 (under_leaf.2 h)
  exact under_leaf.1 (under_iff.2 ⟨j + 1, by rw [← up_up, e]; exact ((sibling_spec _ _).1 rfl).1⟩)

theorem alike_of_path (h : n.sibling.covers L) (leaves : ∀ M ≠ L, t.leaf M = u.leaf M)
    (parents : ∀ m : Node, ¬m.covers L → t.parent m = u.parent m) : Alike t u n :=
  ⟨fun M c => leaves M (by rintro rfl; exact not_covers h (under_leaf.2 c) (by simp [covers_iff, leaf])),
    fun m c => parents m (not_covers h c)⟩

/-- 7.9.2: a link leads from a node to the parent of an ancestor. -/
theorem link_iff : t.link S D C ↔ ∃ P field, t.hashed C.parent = some P ∧ t.parentHashField D = some field ∧
    Under D C ∧ D ∈ t.resolution C ∧
    {n ∈ leaf '' {L | L ∈ P.unmerged_leaves} | Under n C} = {n | n ∈ t.resolution C} \ {D} ∧
    t.parentHash S P C.sibling = .ok field := by
  simp only [Tree.link, decide_eq_true_iff, Option.mem_def, Under, and_assoc, exists_and_left]
  refine exists_congr fun P => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => ?_
  iterate 3 refine and_congr_right fun _ => ?_
  rw [← and_assoc]
  refine and_congr_left fun _ => ?_
  rw [Set.Subset.antisymm_iff]
  refine and_congr ⟨?_, fun h L a b => h ⟨⟨L, a, rfl⟩, under_leaf.2 b⟩⟩ ⟨fun h n ⟨a, b⟩ => ?_, fun h n a b => ?_⟩
  · rintro h _ ⟨⟨L, a, rfl⟩, b⟩; exact h L a (under_leaf.1 b)
  · obtain ⟨_, i⟩ := n; obtain ⟨⟨⟩, c, e⟩ := h _ a b; exact ⟨⟨i, c, rfl⟩, under_leaf.2 e⟩
  · obtain ⟨⟨L, c, rfl⟩, e⟩ := h ⟨a, b⟩; exact ⟨rfl, c, under_leaf.1 e⟩

theorem link_under (h : t.link S D C) : Under D C := by obtain ⟨_, _, _, _, h, _⟩ := link_iff.1 h; exact h

/-- 7.9.2: under each child, at most one node is linked. -/
theorem link_unique {D' : Node} (h : t.link S D C) (h' : t.link S D' C) : D = D' := by
  obtain ⟨P, _, hP, _, _, _, e, _⟩ := link_iff.1 h
  obtain ⟨P', _, hP', _, _, m, e', _⟩ := link_iff.1 h'
  cases hP.symm.trans hP'
  by_contra ne
  exact ((e.symm.trans e').subset ⟨m, Ne.symm ne⟩).2 rfl

/-- 7.9.2: the node can be chained back to a leaf. -/
inductive Chain (S : Suite) (t : Tree) : Node → Prop
  | leaf (L : ℕ) : Chain S t (leaf L)
  | link {D C : Node} : Chain S t D → t.link S D C → Chain S t C.parent

theorem chain_parent :
    Chain S t ⟨k + 1, i⟩ ↔ ∃ D, Chain S t D ∧ (t.link S D ⟨k, 2 * i⟩ ∨ t.link S D ⟨k, 2 * i + 1⟩) := by
  constructor
  · generalize e : Node.mk (k + 1) i = n
    rintro (_ | @⟨D, ⟨k', i'⟩, h, h'⟩) <;> simp [leaf, up] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨D, h, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i' with e | e
    · exact .inl (by rwa [show 2 * (i' / 2) = i' by omega])
    · exact .inr (by rwa [show 2 * (i' / 2) + 1 = i' by omega])
  · rintro ⟨D, h, h' | h'⟩ <;> simpa [Node.parent, up_left, up_right] using h.link h'

private theorem chained_parent : t.chained S ⟨k + 1, i⟩ =
    if ∃ D ∈ t.chained S ⟨k, 2 * i⟩ ++ t.chained S ⟨k, 2 * i + 1⟩, t.link S D (D.up (k + 1 - 1 - D.level)) then
      ⟨k + 1, i⟩ :: t.chained S ⟨k, 2 * i⟩ ++ t.chained S ⟨k, 2 * i + 1⟩
    else t.chained S ⟨k, 2 * i⟩ ++ t.chained S ⟨k, 2 * i + 1⟩ := rfl

theorem mem_chained : m ∈ t.chained S n ↔ Under m n ∧ Chain S t m := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i m with
  | zero => simpa [Tree.chained, fold, ← mem_inorder, inorder] using by rintro rfl; exact .leaf _
  | succ k ih =>
    have : (∃ D ∈ t.chained S ⟨k, 2 * i⟩ ++ t.chained S ⟨k, 2 * i + 1⟩, t.link S D (D.up (k + 1 - 1 - D.level))) ↔
        Chain S t ⟨k + 1, i⟩ := by
      simp only [chain_parent, List.mem_append, ih, add_tsub_cancel_right]
      refine exists_congr fun D => ⟨?_, ?_⟩
      · rintro ⟨⟨h, c⟩ | ⟨h, c⟩, l⟩ <;> rw [h.2] at l <;> simp [*]
      · rintro ⟨c, l | l⟩ <;> simp [link_under l, (link_under l).2, *]
    simp only [chained_parent, this, under_parent]
    split <;> simp only [List.cons_append, List.mem_cons, List.mem_append, ih] <;> grind

theorem parentHashValid_iff : t.parentHashValid S ↔ ∀ n, (t.parent n).isSome → Chain S t n := by
  simp only [Tree.parentHashValid, decide_eq_true_iff, mem_inorder, mem_chained, Option.isSome_iff_exists]
  exact ⟨fun h n ⟨p, e⟩ => (h n (under_root.2 (parent_within e).2) ⟨p, e⟩).2, fun h n c e => ⟨c, h n e⟩⟩

private theorem nodup_eraseDups : ∀ l : List Node, l.eraseDups.Nodup
  | [] => .nil
  | a :: l => by
    have := List.length_filter_le (fun b => !b == a) l
    rw [List.eraseDups_cons]
    exact .cons (by simp) (nodup_eraseDups _)
termination_by l => l.length

theorem length_links : (t.links S k i).length =
    (inorder ⟨k + 1, i⟩).countP fun D => t.link S D ⟨k, 2 * i⟩ || t.link S D ⟨k, 2 * i + 1⟩ := by
  have side (C) : ((t.resolution C).eraseDups.filter (t.link S · C)).length = C.inorder.countP (t.link S · C) := by
    rw [List.countP_eq_length_filter]
    refine ((List.perm_ext_iff_of_nodup (.filter _ (nodup_eraseDups _)) (.filter _ (nodup_inorder _))).2
      fun D => ?_).length_eq
    simp only [List.mem_filter, List.mem_eraseDups, mem_inorder, and_congr_left_iff]
    intro h; obtain ⟨_, _, _, _, a, b, _⟩ := link_iff.1 h; simp [*]
  have apart {D} := @under_apart D k i
  have top (j) : t.link S ⟨k + 1, i⟩ ⟨k, j⟩ = false := Bool.eq_false_iff.2 fun h => by simpa using (link_under h).1
  simp only [Tree.links, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, side,
    inorder_parent, List.countP_append, List.countP_cons, top, Bool.or_self, Bool.false_eq_true, ↓reduceIte, add_zero]
  congr 1 <;> refine List.countP_congr fun D h => ?_ <;> simp only [Bool.or_eq_true, mem_inorder] at * <;>
    grind [link_under]

theorem topDown_iff : t.topDown S ↔ ∀ k i, (t.parent ⟨k + 1, i⟩).isSome → (t.links S k i).length = 1 := by
  simp only [Tree.topDown, decide_eq_true_iff, mem_inorder, Option.isSome_iff_exists]
  refine ⟨fun h k i ⟨p, e⟩ => h _ (under_root.2 (parent_within e).2) ⟨p, e⟩, fun h ⟨k, i⟩ _ ⟨p, e⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (parent_within e).1
  exact h k i ⟨p, e⟩

theorem mem_links : D ∈ t.links S k i ↔ t.link S D ⟨k, 2 * i⟩ ∨ t.link S D ⟨k, 2 * i + 1⟩ := by
  have {C} (h : t.link S D C) : D ∈ t.resolution C := by obtain ⟨_, _, _, _, _, b, _⟩ := link_iff.1 h; exact b
  simp only [Tree.links, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_filter,
    List.mem_eraseDups]
  grind

/-- 7.9.2: the check top down implies that all parent nodes are valid. -/
theorem parentHashValid_of_topDown (h : t.topDown S) : t.parentHashValid S := by
  refine parentHashValid_iff.2 fun ⟨k, i⟩ hn => ?_
  induction k using Nat.strong_induction_on generalizing i with | _ k ih
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (parent_within e).1
  obtain ⟨⟨j, o⟩, hD⟩ := List.exists_mem_of_length_pos (topDown_iff.1 h k i hn).ge
  rw [mem_links] at hD
  refine chain_parent.2 ⟨_, ?_, hD⟩
  rcases j with _ | j
  · exact .leaf o
  · rcases hD with l | l <;> obtain ⟨_, _, _, f, c, _⟩ := link_iff.1 l <;>
      refine ih _ (Nat.lt_succ_of_le c.1) _ ?_ <;> revert f <;>
      cases e : t.parent ⟨j + 1, o⟩ <;> simp [Tree.parentHashField, Tree.entry, e]

/-- 7.9.2: the converse, unless a node is linked under both children. -/
theorem topDown_of_parentHashValid (h : t.parentHashValid S)
    (one : ∀ k i D D', t.link S D ⟨k, 2 * i⟩ → ¬t.link S D' ⟨k, 2 * i + 1⟩) : t.topDown S := by
  refine topDown_iff.2 fun k i hn => ?_
  obtain ⟨D, -, hD⟩ := chain_parent.1 (parentHashValid_iff.1 h _ hn)
  have : D ∈ inorder ⟨k + 1, i⟩ := by rw [mem_inorder, under_parent]; grind [link_under]
  refine length_links.trans (.trans (List.countP_congr fun D' _ => ?_)
    (List.count_eq_one_of_mem (nodup_inorder _) this))
  simp only [Bool.or_eq_true, beq_iff_eq]
  grind [link_unique]

/-- 7.5: the new values stand at the nodes of the filtered direct path, hold the keys and have no unmerged leaves. -/
theorem newPath_spec {keys path parent_hash} (h : t.newPath S L keys = .ok (path, parent_hash)) :
    path.map (·.1) = t.filteredDirectPath L ∧ path.map (·.2.encryption_key) = keys ∧
      ∀ x ∈ path, x.2.unmerged_leaves = [] := by
  simp only [Tree.newPath, require] at h
  split at h <;> [skip; cases h]
  rename_i e
  rw [Tree.filteredDirectPath]
  generalize t.filteredCopath L = l at *
  induction l generalizing keys path parent_hash with
  | nil => obtain rfl := List.length_eq_zero_iff.1 e; cases h; simp
  | cons s l ih =>
    obtain _ | ⟨key, keys⟩ := keys <;> simp at e
    simp only [List.zip_cons_cons, List.foldrM_cons, bind, Except.bind] at h ih
    repeat' split at h
    all_goals cases h
    simpa using ih e ‹_›

theorem mem_filteredCopath : m ∈ t.filteredCopath L ↔ m.sibling.covers L ∧ m.level < t.depth ∧ t.resolution m ≠ [] := by
  simp [Tree.filteredCopath, mem_copath, and_assoc]

theorem pairwise_filteredCopath : (t.filteredCopath L).Pairwise (·.level < ·.level) :=
  .filter _ (List.pairwise_map.2 (List.pairwise_lt_range.imp (by simp [sibling, up])))

theorem alike_withPath {l path} (hL : L < 2 ^ t.depth) (h : n.sibling.covers L) : Alike (t.withPath L l path) t n :=
  alike_of_path h (fun M e => by simp [leaf_withPath hL, e]) fun m c => by simp [parent_withPath, c]

theorem filteredCopath_withPath {l path} (hL : L < 2 ^ t.depth) :
    (t.withPath L l path).filteredCopath L = t.filteredCopath L :=
  List.filter_congr fun _ h => by rw [(alike_withPath hL (mem_copath.1 h).1).resolution rfl]

theorem parent_withPath_of_mem {keys path parent_hash l P} (hL : L < 2 ^ t.depth)
    (h : t.newPath S L keys = .ok (path, parent_hash)) (hP : (n, P) ∈ path) :
    (t.withPath L l path).parent n = some P := by
  have e := (newPath_spec h).1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hP : n ∈ t.filteredDirectPath L)
  obtain ⟨c, lt, -⟩ := mem_filteredCopath.1 hs
  have up := under_leaf.2 (covers_parent_of c)
  have : s.parent.within t.depth := by
    rw [← under_root, under_iff]
    obtain ⟨j, e⟩ := under_iff.1 (under_root.2 (within_iff.2 ⟨Nat.zero_le _, hL⟩ : (leaf L).within t.depth))
    refine ⟨t.depth - s.parent.level, ?_⟩
    rw [← up.2, up_up, ← e]; congr 1
    have := congrArg level e; simp [Node.up, leaf] at this ⊢; omega
  have nodup : (path.map (·.1)).Nodup := by
    rw [e, Tree.filteredDirectPath]
    exact List.pairwise_map.2 (pairwise_filteredCopath.imp fun h e => by simp [Node.up] at e; omega)
  rw [parent_withPath, if_yes ⟨covers_parent_of c, Nat.succ_pos _, this⟩]
  clear * - nodup hP
  induction path with
  | nil => cases hP
  | cons x l ih => obtain ⟨a, b⟩ := x; rw [List.lookup_cons]; grind

/-- 12.1.1: the leftmost empty leaf, in the tree or to the right of it. -/
theorem vacancy_isLeast (t : Tree) : IsLeast {L | t.leaf L = none} t.vacancy := by
  have le : t.vacancy ≤ 2 ^ t.depth := List.findIdx_le_length.trans (List.length_range ..).le
  refine ⟨?_, fun L h => not_lt.1 fun lt => ?_⟩
  · rcases le.lt_or_eq with h | h
    · have := List.findIdx_getElem (xs := List.range (2 ^ t.depth)) (w := h.trans_eq (List.length_range ..).symm)
      exact (congrArg t.leaf (List.getElem_range _)).symm.trans (Option.isNone_iff_eq_none.1 this)
    · simp [Tree.leaf, h]
  · have := List.not_of_lt_findIdx lt
    simp_all

theorem vacancy_le (t : Tree) : t.vacancy ≤ 2 ^ t.depth := (vacancy_isLeast t).2 (by simp [Tree.leaf])

theorem roomy_spec (t : Tree) : t.vacancy < 2 ^ t.roomy.depth ∧ t.depth ≤ t.roomy.depth ∧
    (∀ L, t.roomy.leaf L = t.leaf L) ∧ ∀ n, t.roomy.parent n = t.parent n := by
  unfold Tree.roomy; split
  · simp [*]
  · have := vacancy_le t
    have : 2 ^ t.depth < 2 ^ (t.depth + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
    refine ⟨by change _ < 2 ^ (t.depth + 1); omega, Nat.le_succ _, fun L => ?_, fun n => ?_⟩
    · rw [Tree.extend, leaf_resize]; cases e : t.leaf L <;> grind [→ leaf_lt]
    · rw [Tree.extend, parent_resize]; cases e : t.parent n <;> grind [parent_within, within]

theorem leaf_add {l} : (t.add l).leaf M = if M = t.vacancy then some l else t.leaf M := by
  have := roomy_spec t
  have := this.2.2.1 M
  simp only [Tree.add, Tree.leaf] at *; grind

theorem insert_eq (a : ℕ) (x : List ℕ) :
    x.takeWhile (· < a) ++ a :: x.dropWhile (· < a) = x.orderedInsert (· ≤ ·) a := by
  induction x <;> grind [List.takeWhile, List.dropWhile]

theorem parent_add {l} : (t.add l).parent n = (t.parent n).map fun p =>
    if n.covers t.vacancy then { p with unmerged_leaves := p.unmerged_leaves.orderedInsert (· ≤ ·) t.vacancy }
    else p := by
  have e := (roomy_spec t).2.2.2 n
  simp only [Tree.add, List.span_eq_takeWhile_dropWhile, insert_eq]
  simp only [Tree.parent] at *; grind

theorem sorted_iff : t.sorted ↔ ∀ n p, t.parent n = some p → p.unmerged_leaves.Pairwise (· < ·) := by
  simp only [Tree.sorted, decide_eq_true_iff, mem_inorder, Option.mem_def]
  exact ⟨fun h n p e => h n (under_root.2 (parent_within e).2) p e, fun h n _ => h n⟩

/-- 7.1: adding a leaf that no list has keeps the lists increasing. -/
theorem sorted_add {l} (h : t.sorted) (fresh : ∀ n p, t.parent n = some p → t.vacancy ∉ p.unmerged_leaves) :
    (t.add l).sorted := by
  have (a : ℕ) (x : List ℕ) (h : x.Pairwise (· < ·)) (h' : a ∉ x) : (x.orderedInsert (· ≤ ·) a).Pairwise (· < ·) := by
    induction x <;> grind [List.pairwise_cons, List.mem_orderedInsert]
  simp only [sorted_iff, parent_add, Option.map_eq_some_iff] at *
  grind

/-- 12.1.3: the depth is the least that holds all members. -/
theorem depth_remove : IsLeast {d | ∀ M, ((t.reset L none).leaf M).isSome → M < 2 ^ d} (t.remove L).depth := by
  have (x : List ℕ) (a d : ℕ) : x.foldl max a < 2 ^ d ↔ a < 2 ^ d ∧ ∀ M ∈ x, M < 2 ^ d := by
    induction x generalizing a <;> simp [*, and_assoc]
  have (d : ℕ) : (t.remove L).depth ≤ d ↔ ∀ M, ((t.reset L none).leaf M).isSome → M < 2 ^ d := by
    refine depthFor_le.trans ?_
    simp [this, mem_members, Option.isSome_iff_exists]
  exact ⟨(this _).1 le_rfl, fun d => (this d).2⟩

/-- 12.1.3: the depth at which truncation from the depth `d` stops. -/
def truncated (t : Tree) : (d : ℕ) → ℕ
  | 0 => 0
  | d + 1 => if ∃ m ∈ t.members, covers ⟨d, 1⟩ m.1 then d + 1 else truncated t d

theorem remove_eq : t.remove L = (t.reset L none).resize (truncated (t.reset L none) t.depth) := by
  suffices ∀ (u : Tree) d, (∀ M, (u.leaf M).isSome → M < 2 ^ d) →
      IsLeast {d | ∀ M, (u.leaf M).isSome → M < 2 ^ d} (truncated u d) from
    congrArg (t.reset L none).resize (depth_remove.unique (this _ (t.reset L none).depth fun _ h =>
      leaf_lt (Option.eq_some_of_isSome h)))
  intro u d h
  induction d with
  | zero => exact ⟨h, fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    rw [truncated]
    split <;> rename_i c <;> simp only [Prod.exists, mem_members, covers_interval, one_mul] at c
    · obtain ⟨M, l, e, c, -⟩ := c
      exact ⟨h, fun j hj => (Nat.pow_lt_pow_iff_right one_lt_two).1 (c.trans_lt (hj M (by simp [e])))⟩
    · exact ih fun M hM => not_le.1 fun c' => c ⟨M, _, Option.eq_some_of_isSome hM, c', by
        have := h M hM; rw [pow_succ] at this; omega⟩

/-- 4.1.1: the resolution has the nearest nodes that are not blank, and their unmerged leaves. -/
theorem mem_resolution : m ∈ t.resolution n ↔ ∃ top, Under top n ∧ (t.entry top).isSome ∧
    (∀ x, Under top x → Under x n → x ≠ top → t.entry x = none) ∧
    (m = top ∨ ∃ p ∈ t.parent top, ∃ L ∈ p.unmerged_leaves, L < 2 ^ t.depth ∧ m = leaf L) := by
  have anti {a b : Node} (h : Under a b) (h' : Under b a) : a = b :=
    under_unique (under_iff.2 ⟨0, up_zero a⟩) h (h.1.antisymm h'.1)
  have refl (a : Node) : Under a a := under_iff.2 ⟨0, up_zero a⟩
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero =>
    have (x : Node) : Under x ⟨0, i⟩ ↔ x = ⟨0, i⟩ := by simp [← mem_inorder, inorder, fold, leaf]
    simp only [this, resolution_leaf, exists_eq_left]
    cases e : t.leaf i <;> simp +contextual [Tree.entry, Tree.parent, leaf, e]
  | succ k ih =>
    have entry : t.entry ⟨k + 1, i⟩ = .parent <$> t.parent ⟨k + 1, i⟩ := rfl
    rw [resolution_parent]
    cases e : t.parent ⟨k + 1, i⟩ with
    | some p =>
      refine ⟨fun h => ⟨_, refl _, by simp [entry, e], fun x a b c => absurd (anti b a) c,
        by simpa [e, eq_comm, and_assoc] using h⟩, fun ⟨top, a, _, c, h⟩ => ?_⟩
      obtain rfl : ⟨k + 1, i⟩ = top := by by_contra ne; simpa [entry, e] using c _ a (refl _) ne
      simpa [e, eq_comm, and_assoc] using h
    | none =>
      have apart {x} := @under_apart x k i
      have top {j} : ¬Under ⟨k + 1, i⟩ ⟨k, j⟩ := fun h => by simpa using h.1
      simp only [List.mem_append, ih, under_parent, ← exists_or]
      refine exists_congr fun _ => ?_
      grind [Under.trans]

/-- 4.1.1: it covers all leaves below the node that are not blank. -/
theorem resolution_covers (c : n.covers L) (h : (t.leaf L).isSome) : ∃ m ∈ t.resolution n, m.covers L := by
  obtain ⟨k, i⟩ := n
  induction k generalizing i with
  | zero => obtain rfl : L = i := by simpa [covers_iff] using c
            exact ⟨leaf L, by simp [resolution_leaf, h], c⟩
  | succ k ih =>
    rw [resolution_parent]
    split
    · exact ⟨_, List.mem_cons_self, c⟩
    · rcases covers_parent.1 c with c | c <;> obtain ⟨m, a, b⟩ := ih _ c <;> exact ⟨m, by simp [a], b⟩

/-- 12.4.1: the lowest node on the direct paths of both leaves. -/
theorem meeting_spec (h : t.meeting L M = .ok i) : ∃ p, (t.filteredDirectPath L)[i]? = some p ∧
    p ∈ (leaf L).directPath t.depth ∧ p ∈ (leaf M).directPath t.depth ∧
    ∀ q : Node, q.covers L → q.covers M → p.level ≤ q.level := by
  obtain ⟨lt, c, -⟩ := List.findIdx?_eq_some_iff_getElem.1
    (show (t.filteredCopath L).findIdx? (·.covers M) = some i by
      revert h; unfold Tree.meeting; cases List.findIdx? .. <;> simp [orElse])
  obtain ⟨a, b, -⟩ := mem_filteredCopath.1 (List.getElem_mem lt)
  refine ⟨(t.filteredCopath L)[i].parent, by simp [Tree.filteredDirectPath, lt], ?_⟩
  generalize (t.filteredCopath L)[i] = s at *
  have c' := covers_parent_of (n := s.sibling) (by rwa [sibling_sibling])
  rw [((sibling_spec _ _).1 rfl).1] at c'
  refine ⟨mem_directPath.2 ⟨under_leaf.2 (covers_parent_of a), Nat.succ_pos _, b⟩,
    mem_directPath.2 ⟨under_leaf.2 c', Nat.succ_pos _, b⟩, fun q qL qM => not_lt.1 fun lt => not_covers a ?_ qL⟩
  have := (under_leaf.2 qM).2
  exact ⟨Nat.le_of_lt_succ lt, by
    rw [← this, up_up, ← (under_leaf.2 c).2]; congr 1; simp [up, leaf] at lt ⊢; omega⟩

theorem meeting_isOk (hL : L < 2 ^ t.depth) (h : (t.leaf M).isSome) (ne : L ≠ M) : ∃ i, t.meeting L M = .ok i := by
  have hM := leaf_lt (Option.eq_some_of_isSome h)
  have same : ∃ j, L / 2 ^ (j + 1) = M / 2 ^ (j + 1) :=
    ⟨t.depth, by rw [Nat.div_eq_of_lt, Nat.div_eq_of_lt] <;> (rw [pow_succ]; omega)⟩
  obtain ⟨j, this, last⟩ : ∃ j, L / 2 ^ (j + 1) = M / 2 ^ (j + 1) ∧ L / 2 ^ j ≠ M / 2 ^ j := by
    refine ⟨_, Nat.find_spec same, ?_⟩
    rcases e : Nat.find same with _ | j
    · simpa
    · exact Nat.find_min same (by omega)
  have lt : j < t.depth := not_le.1 fun c => last (by
    have := Nat.pow_le_pow_right two_pos c
    rw [Nat.div_eq_of_lt, Nat.div_eq_of_lt] <;> omega)
  have c : covers ⟨j, M / 2 ^ j⟩ M := by simp [covers_iff]
  have : (t.filteredCopath L).findIdx? (·.covers M) ≠ none := by
    simp only [ne_eq, List.findIdx?_eq_none_iff, not_forall]
    refine ⟨_, mem_filteredCopath.2 ⟨?_, lt, List.ne_nil_of_mem (resolution_covers c h).choose_spec.1⟩, by simp [c]⟩
    simp only [covers_iff, sibling, pow_succ, ← Nat.div_div_eq_div_mul] at this ⊢; omega
  revert this; unfold Tree.meeting; cases List.findIdx? .. <;> simp [orElse]

/-- 12.4.3.3: a tree is read back from its vector if the root or a node to the right of it is not blank. -/
theorem ofEntries_entries (h : ∃ n, (t.entry n).isSome ∧ t.root.position ≤ n.position) :
    ∃ u, Tree.ofEntries t.entries = .ok u ∧ u.depth = t.depth ∧ u.leaf = t.leaf ∧ u.parent = t.parent := by
  obtain ⟨n, hn, far⟩ := h
  have split := List.rdropWhile_append_rtakeWhile (p := Option.isNone) (l := t.root.inorder.map t.entry)
  change t.entries ++ _ = _ at split
  have short : t.entries.length ≤ t.root.inorder.length := by
    have := congrArg List.length split; simp at this; omega
  have get (i) (h : i < t.root.inorder.length) : t.entries[i]?.join = t.entry t.root.inorder[i] := by
    have e := congrArg (·[i]?) split
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, List.getElem?_append] at e
    split at e
    · rw [e]; rfl
    · rw [List.getElem?_eq_none (not_lt.1 ‹_›)]
      exact (Option.isNone_iff_eq_none.1 (List.mem_rtakeWhile_imp (List.mem_of_getElem? e))).symm
  have at' {m : Node} (h : m.within t.depth) : t.entries[m.position]?.join = t.entry m := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_inorder.2 (under_root.2 h))
    rw [position_inorder]; exact get i hi
  have long : n.position < t.entries.length := by
    have : n.within t.depth := by
      revert hn; unfold Tree.entry; split
      · cases e : t.leaf n.offset <;> simp [within, *]; exact leaf_lt e
      · cases e : t.parent n <;> simp; exact (parent_within e).2
    by_contra c
    simp [← at' this, List.getElem?_eq_none (not_lt.1 c)] at hn
  have depth : depthFor (t.entries.length / 2) = t.depth := by
    rw [length_inorder] at short
    change _ ≤ 2 ^ t.depth * 2 - 1 at short
    change (2 * 0 + 1) * 2 ^ t.depth - 1 ≤ _ at far
    refine le_antisymm (depthFor_le.2 (by omega)) (le_of_forall_lt fun d hd => not_le.1 fun c => ?_)
    have := depthFor_le.1 c
    have := Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hd)
    rw [pow_succ] at this; omega
  have last : t.entries.getLast?.join.isSome := by
    have ne := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt long)
    rw [List.getLast?_eq_some_getLast ne]
    exact Option.isSome_iff_ne_none.2 fun e => List.rdropWhile_last_not _ _ ne (Option.isNone_iff_eq_none.2 e)
  refine ⟨_, by
    rw [Tree.ofEntries, require, require, if_yes last, if_yes]; rfl
    simp only [List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?]
    intro e i he
    have lt := (List.getElem?_eq_some_iff.1 he).1.trans_le short
    have := get i lt
    have even := position_even (n := t.root.inorder[i])
    erw [position_inorder] at even
    rw [he, Tree.entry] at this
    rcases e with _ | _ | _ <;> split at this <;> simp_all, depth, funext fun L => ?_, funext fun m => ?_⟩
  · simp only [Tree.leaf, depth]; split <;> [skip; rfl]
    have := at' (m := leaf L) (by simpa [within, leaf])
    revert this; rcases t.entries[(leaf L).position]? with _ | _ | _ | _ <;> simp_all [Tree.entry, Tree.leaf, leaf]
  · simp only [Tree.parent, depth]; split <;> [skip; rfl]
    have := at' ‹_ ∧ _›.2
    revert this; rcases t.entries[m.position]? with _ | _ | _ | _ <;> simp_all [Tree.entry, Tree.parent, Nat.ne_of_gt]

/-- 7.9: each new value holds the parent hash of the one above it. -/
private inductive Hashes (S : Suite) (t : Tree) : List Node → List (Node × ParentNode) → Bytes → Prop
  | nil : Hashes S t [] [] []
  | cons {s l path P h} : Hashes S t l path P.parent_hash → P.unmerged_leaves = [] → t.parentHash S P s = .ok h →
    Hashes S t (s :: l) ((s.parent, P) :: path) h

private theorem hashes {keys path h} (e : t.newPath S L keys = .ok (path, h)) :
    Hashes S t (t.filteredCopath L) path h := by
  simp only [Tree.newPath, require] at e
  split at e <;> [skip; cases e]
  rename_i len
  generalize t.filteredCopath L = l at *
  induction l generalizing keys path h with
  | nil => cases e; exact .nil
  | cons s l ih =>
    obtain _ | ⟨key, keys⟩ := keys <;> simp at len
    simp only [List.zip_cons_cons, List.foldrM_cons, bind, Except.bind] at e ih
    repeat' split at e
    all_goals cases e
    exact .cons (ih len ‹_›) rfl ‹_›

/-- 7.9.2: after a merge, the nodes of the path form a chain from the leaf of the sender. -/
theorem chain_merge {path} (hL : L < 2 ^ t.depth) (h : t.merge S L path = .ok u) :
    ∀ n ∈ t.filteredDirectPath L, Chain S u n := by
  simp only [Tree.merge, require, bind, Except.bind] at h
  repeat' split at h
  all_goals cases h
  rename_i r e _ _ source
  obtain ⟨nodes, hash⟩ := r
  split at source <;> cases source
  rename_i source
  set u := t.withPath L path.leaf_node nodes
  -- Between two nodes of the filtered path, the resolution does not change.
  have between {D : Node} (c : D.covers L) (j) (lt : D.level + j ≤ t.depth)
      (gap : ∀ s ∈ t.filteredCopath L, ¬(D.level ≤ s.level ∧ s.level < D.level + j)) :
      u.resolution (D.up j) = u.resolution D := by
    induction j with
    | zero => rw [up_zero]
    | succ j ih =>
      have c' : (D.up j).sibling.sibling.covers L := by
        rw [sibling_sibling]; exact under_leaf.1 ((under_leaf.2 c).trans (under_iff.2 ⟨j, rfl⟩))
      have out : (D.up j).sibling ∉ t.filteredCopath L := fun hs => gap _ hs (by simp [sibling, up])
      have empty : u.resolution (D.up j).sibling = [] := by
        rw [(alike_withPath hL c').resolution rfl]
        by_contra ne; exact out (mem_filteredCopath.2 ⟨c', by simp [sibling, up]; omega, ne⟩)
      have blank : u.parent (D.up j).parent = none := by
        have : nodes.lookup (D.up j).parent = none := List.lookup_eq_none_iff.2 fun x hx => by
          obtain ⟨s, hs, e'⟩ := List.mem_map.1 ((newPath_spec e).1 ▸ List.mem_map_of_mem hx : x.1 ∈ _)
          refine bne_iff_ne.2 fun e => gap s hs ?_
          have := congrArg level (e'.trans e.symm); simp [up] at this; omega
        have := covers_parent_of c'
        rw [((sibling_spec _ _).1 rfl).1] at this
        simp [u, parent_withPath, *]
      rw [← ih (by omega) fun s hs => by have := gap s hs; omega, ← up_up]
      generalize D.up j = x at *
      obtain ⟨k, o⟩ := x
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' o <;>
        simp only [Node.parent, up_left, up_right, up_zero, sibling_left, sibling_right] at * <;>
        simp [resolution_parent, blank, empty]
  suffices ∀ {l nodes' h}, Hashes S t l nodes' h → l <:+ t.filteredCopath L → nodes' ⊆ nodes → ∀ D, D.covers L →
      Chain S u D → u.parentHashField D = some h → u.resolution D = [D] →
      (∀ s ∈ t.filteredCopath L, s ∈ l ↔ D.level ≤ s.level) → ∀ s ∈ l, Chain S u s.parent by
    have e' : u.leaf L = some path.leaf_node := by simp [u, leaf_withPath hL]
    refine List.forall_mem_map.2 (this (hashes e) List.suffix_rfl (List.Subset.refl _) (leaf L)
      (by simp [covers_iff, leaf]) (.leaf L) ?_ (by simp [leaf, resolution_leaf, e']) (by simp [leaf]))
    rcases path with ⟨⟨⟨⟩⟩⟩
    simp_all [Tree.parentHashField, Tree.entry, leaf]
  intro l nodes' h H
  induction H with
  | nil => simp
  | @cons s l _ P h above none hash ih =>
    intro suffix sub D c chain field res levels
    have hs := suffix.subset List.mem_cons_self
    obtain ⟨cs, lt, -⟩ := mem_filteredCopath.1 hs
    have sorted := List.pairwise_cons.1 (pairwise_filteredCopath.sublist suffix.sublist)
    have le := (levels s hs).1 List.mem_cons_self
    have hP : u.parent s.parent = some P := parent_withPath_of_mem hL e (sub List.mem_cons_self)
    have up : D.up (s.level - D.level) = s.sibling :=
      under_unique ((under_leaf.2 c).trans (under_iff.2 ⟨_, rfl⟩)) (under_leaf.2 cs) (by simp [Node.up, sibling, le])
    have res' : u.resolution s.sibling = [D] := by
      rw [← up, between c _ (by omega) fun x hx h => by have := (levels x hx).2 h.1; grind, res]
    have top : s.sibling.parent = s.parent := ((sibling_spec _ _).1 rfl).1
    have hashed : u.hashed s.parent = some P := by
      rw [Tree.hashed, hP, Option.map_some]
      split <;> [skip; rfl]
      have e : s.level + 1 = t.depth := congrArg level ‹_›
      obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        have := sorted.1 x hx; have := (mem_filteredCopath.1 (suffix.subset (.tail _ hx))).2.1; omega
      obtain ⟨_, _, _⟩ := P
      cases above; rfl
    have : Chain S u s.parent := top ▸ chain.link (link_iff.2 ⟨P, h, top ▸ hashed, field, under_iff.2 ⟨_, up⟩,
      by simp [res'], by simp [res', none], by rw [sibling_sibling, (alike_withPath hL cs).parentHash, hash]⟩)
    refine List.forall_mem_cons.2 ⟨this, ih ((List.suffix_cons ..).trans suffix) (List.subset_of_cons_subset sub) _
      (covers_parent_of cs) this ?_ ?_ fun x hx => ?_⟩
    · simp [Tree.parentHashField, Tree.entry, hP, (parent_within hP).1.ne']
    · exact resolution_parent.trans (by erw [hP]; simp [none]; rfl)
    · have := levels x hx
      have : s.parent.level = s.level + 1 := rfl
      grind

end Standards.Rfc9420Second.Mathematics
