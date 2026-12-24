import Theorems.Rfc9420Second.Keys
import Theorems.Rfc9420Second.Places

/-! The two texts of RFC 9420 agree on ratchet trees. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Mathematics
open Rfc9846 (uint32)
variable (C : Rfc9420.Suite) {d k j : Nat} {t₁ : Rfc9420.Tree d} {t u : Tree}

/-- 4.1.1. -/
theorem member (h : t₁.Same t) (i : uint32) : t.leaf i.toNat = (t₁.member i).map (·.2.second) := by
  unfold Rfc9420.Tree.member
  cases e : Place.leaf d i with
  | none => simp [Tree.leaf, h.depth, ← leaf_isSome, e]
  | some L => rw [← leaf_eq_some.1 e, h.leaf]; cases e : t₁.leafNode L <;> simp [e]

theorem index_member {i m} (h : t₁.member i = some m) : m.1.index = i.toNat := by
  simp only [Rfc9420.Tree.member, bind, Option.bind_eq_some_iff, leaf_eq_some] at h
  obtain ⟨_, e, _, -, ⟨⟩⟩ := h; exact e

theorem members (h : t₁.Same t) : t.members = t₁.members.map fun m => (m.1.index, m.2.second) := by
  simp [Tree.members, h.depth, range_leaves, Rfc9420.Tree.members, List.filterMap_map, List.map_filterMap, h.leaf,
    Function.comp_def]

theorem key (h : t₁.Same t) (x : AnyPlace d) : t.key x.second = t₁.encryption_key x := by
  obtain ⟨x⟩ := x
  rename_i k
  rcases k with _ | k
  · simp [Tree.key, Tree.entry, Place.second, h.leaf, Rfc9420.Tree.encryption_key]; rfl
  · have : x.second.level ≠ 0 := Nat.succ_ne_zero k
    simp [Tree.key, Tree.entry, this, h.parent, Rfc9420.Tree.encryption_key]; rfl

theorem resolution (h : t₁.Same t) (x : Place d k) :
    t.resolution x.second = (t₁.resolution x).map (·.second) := by
  induction k with
  | zero => rw [Place.second, resolution_leaf, h.leaf, Rfc9420.Tree.resolution]; cases t₁.leafNode x <;> rfl
  | succ k ih =>
    rw [Rfc9420.Tree.resolution, Place.second, resolution_parent, ← second_left, ← second_right, ih, ih]
    erw [h.parent x]
    cases t₁.parentNode x with
    | none => simp
    | some p => simp [ParentNode.second, h.depth, filter_numbers, second_leaf]; rfl

/-- 4.1.2. -/
theorem filteredCopath (h : t₁.Same t) (L : Rfc9420.Leaf d) :
    t.filteredCopath L.index = (t₁.filteredDirectPath L).map (·.copathChild.second) := by
  simp [Tree.filteredCopath, ← second_leaf, h.depth, copath, Place.copath, List.filter_map, Function.comp_def,
    resolution h, Rfc9420.Tree.filteredDirectPath]

theorem filteredDirectPath (h : t₁.Same t) (L : Rfc9420.Leaf d) :
    t.filteredDirectPath L.index = (t₁.filteredDirectPath L).map (·.node.second) := by
  rw [Tree.filteredDirectPath, filteredCopath h, List.map_map]
  exact List.map_congr_left fun s hs => parent_copathChild (List.mem_filter.1 hs).1

/-- 4.1: the subtree of `t` at the offset `i` has the values of a tree of the first text. -/
def Holds (t : Tree) : {k : Nat} → Nat → Rfc9420.Tree k → Prop
  | _, i, .leaf node => t.leaf i = node.map (·.second)
  | k + 1, i, .parent node left right =>
    t.parent ⟨k + 1, i⟩ = node.map (·.second) ∧ Holds t (2 * i) left ∧ Holds t (2 * i + 1) right

theorem Holds.subtree {i} (h : Holds t i t₁) (x : Place d k) : Holds t (i * 2 ^ (d - k) + x.index) (t₁.subtree x) := by
  induction x with
  | root => simpa [Place.index, Rfc9420.Tree.subtree]
  | @left k P ih | @right k P ih =>
    have := (index_lt P).2
    rw [Rfc9420.Tree.subtree, Place.index, show d - k = d - (k + 1) + 1 by omega, pow_succ]
    generalize t₁.subtree P = s at *
    cases s
    simp only [← mul_assoc, ← add_assoc, show ∀ a b, a * 2 + 2 * b = 2 * (a + b) by omega]
    first | exact ih.2.1 | exact ih.2.2

theorem Holds.leaf {i} (h : Holds t i t₁) (L : Rfc9420.Leaf d) :
    t.leaf (i * 2 ^ d + L.index) = (t₁.leafNode L).map (·.second) := by
  have := h.subtree L; unfold Rfc9420.Tree.leafNode; split; simp_all [Holds]

theorem same_iff : t₁.Same t ↔ t.depth = d ∧ Holds t 0 t₁ := by
  refine ⟨fun h => ⟨h.depth, ?_⟩, fun ⟨e, h⟩ => ⟨e, fun L => ?_, fun P => ?_⟩⟩
  · suffices ∀ k (x : Place d k), Holds t x.index (t₁.subtree x) from this d .root
    intro k x
    induction k with
    | zero => have := h.leaf x; unfold Rfc9420.Tree.leafNode at this; split at this; simp_all [Holds]
    | succ k ih =>
      have := And.intro (h.parent x) (And.intro (ih x.left) (ih x.right))
      simp only [Rfc9420.Tree.parentNode, Rfc9420.Tree.subtree] at this
      generalize t₁.subtree x = s at *
      cases s; exact this
  · simpa using h.leaf L
  · have := h.subtree P; unfold Rfc9420.Tree.parentNode; split; simp_all [Holds, Place.second]

private theorem Holds.alike {i} (h : Holds t i t₁) (a : Alike u t ⟨d, i⟩) : Holds u i t₁ := by
  induction t₁ generalizing i with
  | leaf => exact (a.1 i (by simp [covers_iff])).trans h
  | parent _ _ _ l r => exact ⟨a.children.2.1.trans h.1, l h.2.1 a.children.1, r h.2.2 a.children.2.2⟩

private theorem holds_blank {i} (a : Alike t ⟨0, fun _ => none, fun _ => none⟩ ⟨d, i⟩) : Holds t i (.blank d) := by
  refine Holds.alike ?_ a
  clear a
  induction d generalizing i <;> simp [Rfc9420.Tree.blank, Holds, Tree.leaf, Tree.parent, *]

private theorem alike_resize (n : Node) (h : n.within d) : Alike (t.resize d) t n := by
  have {m} (c : Under m n) : m.within d := under_root.1 (c.trans (under_root.2 h))
  exact ⟨fun L c => if_yes (within_iff.1 (this (under_leaf.2 c))).2 .., fun m c => by simp [parent_resize, this c]⟩

/-- 7.7. -/
theorem extend (h : t₁.Same t) : t₁.extend.Same t.extend := by
  obtain ⟨rfl, h⟩ := same_iff.1 h
  have none {n : Node} (h : ¬n.within t.depth) : t.extend.parent n = none := by
    rw [Tree.extend, parent_resize]; simp [Tree.parent, h]
  refine same_iff.2 ⟨rfl, none (by simp [within_iff]), h.alike (alike_resize _ (by simp [within_iff])),
    holds_blank ⟨fun L c => ?_, fun m c => ?_⟩⟩
  · simp [covers_interval] at c; rw [Tree.extend, leaf_resize]; simp [Tree.leaf, c.1]
  · rw [none fun w => by simpa using under_unique c (under_root.2 w) rfl]; simp [Tree.parent]

theorem truncate {t₁ : Rfc9420.Tree (d + 1)} (h : t₁.Same t) (h') : t₁.truncate.Same (t.truncate h') := by
  obtain ⟨e, h⟩ := same_iff.1 h
  cases t₁
  rw [Tree.truncate, e]
  exact same_iff.2 ⟨rfl, h.2.1.alike (alike_resize _ (by simp [within_iff]))⟩

/-- 7.8. -/
theorem hash (h : t₁.Same t) (x : Place d k) :
    (t.hash C.second x.second).toOption = (treeHash C t₁ x).map (·.toList) := by
  induction k with
  | zero => rw [Place.second, hash_leaf, hashOf, h.leaf, leafInput]; rfl
  | succ k ih =>
    rw [Place.second, hash_parent, ← second_left, ← second_right, treeHash]
    erw [h.parent x]
    simp only [toOption_bind, ih, hashOf, parentInput]
    cases treeHash C t₁ x.left <;> cases treeHash C t₁ x.right <;> rfl

/-- 7.8: a tree that has a hash has no more than `2^32` leaves. -/
theorem depth_le {S : Suite} {x : Bytes} (h : t.hash S t.root = .ok x) : t.depth ≤ 32 := by
  suffices ∀ k i x, t.hash S ⟨k, i⟩ = .ok x → (i + 1) * 2 ^ k ≤ 2 ^ 32 by
    simpa only [zero_add, one_mul, Nat.pow_le_pow_iff_right one_lt_two] using this _ _ _ h
  intro k
  induction k with
  | zero =>
    intro i x h
    by_contra c
    have : ¬i < 4294967296 := by omega
    simp [hash_leaf, Rfc9420Second.hashOf, TreeHashInput.format, Format.select, Format.made, Format.encode, orElse,
      digits, this, bind, Except.bind, pure, Except.pure] at h
  | succ k ih =>
    intro i x h
    simp only [hash_parent, eq_ok, toOption_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, y, h, -⟩ := h
    convert ih _ _ (eq_ok.2 h) using 1; ring

private theorem Holds.removeUnmerged {i} (x : List uint32) (h : Holds t i t₁) :
    Holds { t with parents := (t.without (numbers x)).parents } i (t₁.removeUnmerged x) := by
  induction t₁ generalizing i with
  | leaf => exact h
  | parent node _ _ l r =>
    refine ⟨parent_without.trans ?_, l h.2.1, r h.2.2⟩
    rw [h.1]
    cases node <;> simp [ParentNode.second, List.filter_map, Function.comp_def, BitVec.toNat_inj]
    exact congrArg _ (List.filter_congr fun _ _ => by grind)

/-- 7.9. -/
theorem without (h : t₁.Same t) (x : List uint32) :
    (((x.filterMap (Place.leaf d)).foldl (·.setLeaf · none) t₁).removeUnmerged x).Same (t.without (numbers x)) := by
  have (l : List (Rfc9420.Leaf d)) (t₁ : Rfc9420.Tree d) : (∀ L, (l.foldl (·.setLeaf · none) t₁).leafNode L =
      if L ∈ l then none else t₁.leafNode L) ∧ ∀ k (P : Place d (k + 1)),
      (l.foldl (·.setLeaf · none) t₁).parentNode P = t₁.parentNode P := by
    induction l generalizing t₁ <;> simp [*, leafNode_setLeaf, parentNode_setLeaf, index_inj]; grind
  have : ((x.filterMap (Place.leaf d)).foldl (·.setLeaf · none) t₁).Same
      { t with leaves := (t.without (numbers x)).leaves } :=
    ⟨h.depth, fun L => leaf_without.trans (by simp only [this, mem_filterMap_leaf, h.leaf]; split <;> rfl),
      fun P => (h.parent P).trans (by rw [(this ..).2])⟩
  exact same_iff.2 ⟨h.depth, (same_iff.1 this).2.removeUnmerged x⟩

theorem parentHash (h : t₁.Same t) (P : Rfc9420.ParentNode) (x : Place d k) :
    (t.parentHash C.second P.second x.second).toOption = (Rfc9420.parentHash C t₁ P x).map (·.toList) := by
  simp only [Tree.parentHash, toOption_bind, hashOf, parentHashInput, Rfc9420.parentHash, original_sibling_tree_hash]
  erw [hash C (without h _)]
  cases treeHash C _ x <;> rfl

theorem hashed (h : t₁.Same t) (P : Place d (k + 1)) : t.hashed P.second = (t₁.hashedNode P).map (·.second) := by
  have : P.second = t.root ↔ k + 1 = d := by
    rw [Tree.root, h.depth]
    refine ⟨congrArg Node.level, fun e => ?_⟩
    subst e
    have := index_lt P
    simp_all [Place.second]
  simp only [Tree.hashed, Rfc9420.Tree.hashedNode, h.parent, this]
  cases t₁.parentNode P <;> by_cases k + 1 = d <;> simp [*, ParentNode.second, Rfc8032.ascii]

/-- 7.9.1. -/
theorem parentHashField (h : t₁.Same t) (x : AnyPlace d) : t.parentHashField x.second = t₁.parent_hash x := by
  obtain ⟨x⟩ := x
  rename_i k
  rcases k with _ | k
  · simp only [Tree.parentHashField, Tree.entry, second_mk, Place.second, h.leaf, Rfc9420.Tree.parent_hash]
    rcases t₁.leafNode x with _ | ⟨_, _, _, _, _ | _ | _, _⟩ <;> rfl
  · have : x.second.level ≠ 0 := Nat.succ_ne_zero k
    simp only [Tree.parentHashField, Tree.entry, second_mk, this, h.parent, Rfc9420.Tree.parent_hash]
    cases t₁.parentNode x <;> rfl

private theorem guard_eq_some {p : Prop} [Decidable p] {a} : (guard p : Option Unit) = some a ↔ p := by
  unfold guard; split <;> simp [*, failure]

private theorem validLink_iff (h : t₁.Same t) (D : AnyPlace d) (P : Rfc9420.ParentNode) (x y : Place d k)
    (hP : t.hashed x.second.parent = some P.second) (hy : x.second.sibling = y.second) :
    (validLink C t₁ D P x y).isSome ↔ t.link C.second D.second x.second := by
  have inj : Function.Injective (AnyPlace.second (d := d)) := fun _ _ => second_inj.1
  have mem (z : AnyPlace d) : z ∈ ((P.unmerged_leaves.filterMap (Place.leaf d)).map AnyPlace.mk).filter
      (· ∈ x.subtree) ↔ z.second.level = 0 ∧ z.second.offset ∈ P.second.unmerged_leaves ∧
        x.second.covers z.second.offset := by
    obtain ⟨z⟩ := z
    rename_i j
    rcases j with _ | j <;> simp [mem_subtree, ← under_leaf, ← second_leaf, Place.second, leaf_eq_some,
      ParentNode.second]
    grind [index_inj, Node.leaf]
  have (r : List (AnyPlace d)) : (∀ L ∈ P.second.unmerged_leaves, x.second.covers L →
      .leaf L ∈ r.map (·.second) ∧ ¬.leaf L = D.second) ↔ ∀ z : AnyPlace d, z.second.level = 0 ∧
      z.second.offset ∈ P.second.unmerged_leaves ∧ x.second.covers z.second.offset → z ∈ r ∧ ¬z = D := by
    refine ⟨fun h z ⟨a, b, c⟩ => ?_, fun h L a c => ?_⟩
    · have e : Node.leaf z.second.offset = z.second := by rw [Node.leaf, ← a]
      simpa only [e, List.mem_map_of_injective inj, second_inj] using h _ b c
    · obtain ⟨z, -, e⟩ := List.mem_map.1 (inorder x ▸ mem_inorder.2 (under_leaf.2 c) : _ ∈ x.subtree.map (·.second))
      simpa only [← e, List.mem_map_of_injective inj, second_inj] using h z (by simp [e, a, c, Node.leaf])
  simp only [validLink, Option.isSome_iff_exists, bind, Option.bind_eq_some_iff, guard_eq_some, List.subset_def, mem]
  simp only [Tree.link, decide_eq_true_iff, hP, hy, Option.mem_def, Option.some.injEq, exists_eq_left', eq_ok,
    parentHash C h, parentHashField h, resolution h, List.mem_map_of_injective inj, List.forall_mem_map, ne_eq,
    second_inj, mem_subtree, Under, Option.map_eq_some_iff, exists_const, this, List.mem_filter]
  grind

/-- 7.9.2. -/
theorem link (h : t₁.Same t) (D : AnyPlace d) (P : Place d (k + 1)) : (validWithRespectTo C t₁ D P).isSome ↔
    t.link C.second D.second P.left.second ∨ t.link C.second D.second P.right.second := by
  have l : P.left.second.parent = P.second := (up_left ..).trans (up_zero _)
  have r : P.right.second.parent = P.second := (up_right ..).trans (up_zero _)
  have := hashed h P
  rw [validWithRespectTo]
  cases e : t₁.hashedNode P with
  | none => simp [link_iff, l, r, this, e]
  | some p =>
    rw [e] at this
    rw [← validLink_iff C h D p _ P.right (l ▸ this) (sibling_left ..),
      ← validLink_iff C h D p _ P.left (r ▸ this) (sibling_right ..)]
    simp

theorem chained (h : t₁.Same t) (x : AnyPlace d) :
    x.second ∈ t.chained C.second t.root ↔ ParentHashValid C t₁ x := by
  rw [mem_chained, Tree.root, h.depth, and_iff_right (a := Under x.second _) (under_root.2 (within_second _))]
  constructor
  · obtain ⟨x⟩ := x
    rename_i k
    induction k using Nat.strong_induction_on with | _ k ih
    rcases k with _ | k
    · exact fun _ => .leaf x
    intro c
    obtain ⟨D, c, l⟩ := chain_parent.1 c
    have : D.level ≤ k ∧ Under D x.second := by
      rcases l with l | l <;> exact ⟨(link_under l).1, under_parent.2 (by simp [link_under l])⟩
    obtain ⟨⟨D⟩, -, rfl⟩ := List.mem_map.1 (inorder x ▸ mem_inorder.2 this.2 : D ∈ x.subtree.map (·.second))
    exact .link (ih _ (Nat.lt_succ_of_le this.1) D c) ((link C h _ x).2 l)
  · intro c
    induction c with
    | leaf L => exact .leaf _
    | link _ l ih => exact chain_parent.2 ⟨_, ih, (link C h ..).1 l⟩

/-- 4.1: a check that is made at each parent node of a subtree. -/
private theorem forall_parents {p : ∀ {k}, Place d (k + 1) → Prop} {q : Node → Prop} (x : Place d k)
    (h : ∀ k (P : Place d (k + 1)), p P ↔ q P.second) (f : ∀ {k}, Place d k → Option Unit)
    (zero : ∀ L : Rfc9420.Leaf d, (f L).isSome ∧ q L.second)
    (succ : ∀ k (P : Place d (k + 1)), (f P).isSome ↔ p P ∧ (f P.left).isSome ∧ (f P.right).isSome) :
    (f x).isSome ↔ ∀ n ∈ x.second.inorder, q n := by
  induction k with
  | zero => simpa [second_leaf, Node.inorder, Node.fold, Node.leaf, (zero x).1] using (zero x).2
  | succ k ih =>
    rw [succ, ih, ih, h, Place.second, inorder_parent]
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    exact and_left_comm

theorem topDown (h : t₁.Same t) : t.topDown C.second = (verifyParentHashes C t₁ .root).isSome := by
  rw [Bool.eq_iff_iff, Tree.topDown, decide_eq_true_iff, Tree.root, h.depth]
  refine (forall_parents (p := fun P => (t₁.parentNode P).isSome →
    P.subtree.countP (validWithRespectTo C t₁ · P |>.isSome) = 1) .root (fun k P => ?_) _
    (fun L => ⟨rfl, by simp [Tree.parent, Place.second]⟩) fun k P => ?_).symm
  · rw [h.parent, Option.isSome_map]
    refine imp_congr_right fun _ => ?_
    change _ ↔ (t.links C.second k P.index).length = 1
    rw [length_links]
    erw [inorder P]
    rw [List.countP_map, List.countP_congr fun D _ => (link C h D P).trans (Bool.or_eq_true ..).symm.to_iff]; rfl
  · rw [verifyParentHashes]
    by_cases e : (t₁.parentNode P).isSome <;> simp [e, Option.isSome_iff_exists, Option.bind_eq_some_iff]

/-- 7.4. -/
theorem reset (h : t₁.Same t) (L : Rfc9420.Leaf d) (v : Option Rfc9420.LeafNode) :
    ((t₁.setLeaf L v).blankDirectPath L).Same (t.reset L.index (v.map (·.second))) := by
  have := foldl_steps (t₁.setLeaf L v) (fun _ => none) L
  refine ⟨h.depth, fun M => ?_, fun P => ?_⟩
  · rw [leaf_reset (h.depth ▸ (index_lt L).1), Rfc9420.Tree.blankDirectPath, this.1, leafNode_setLeaf, h.leaf]
    split <;> rfl
  · rw [parent_reset, Rfc9420.Tree.blankDirectPath, this.2, parentNode_setLeaf, h.parent]; split <;> rfl

private theorem rel_forIn {α β γ : Type} {R : β → γ → Prop} (l : List α) {f : α → β → Option (ForInStep β)}
    {g : γ → α → Option γ} {b c} (h : R b c)
    (step : ∀ a ∈ l, ∀ b c, R b c → Option.Rel (fun s c => ∃ b, s = .yield b ∧ R b c) (f a b) (g c a)) :
    Option.Rel R (forIn l b f) (l.foldlM g c) := by
  induction l generalizing b c with
  | nil => exact .some h
  | cons a l ih =>
    have := step a (by simp) b c h
    rw [List.forIn_cons, List.foldlM_cons]
    generalize f a b = x, g c a = y at this
    rcases this with ⟨_, rfl, h⟩ | _
    exacts [ih h fun a ha => step a (by simp [ha]), .none]

private theorem rel_map {α β γ : Type} {R Q : α × β → γ → Prop} {x y} (h : Option.Rel R x y)
    (h' : ∀ a b, R a b → Q a b) : Option.Rel Q (x >>= fun a => pure (a.1, a.2)) y := by
  cases h <;> [exact .some (h' _ _ ‹_›); exact .none]

/-- 7.5. -/
theorem newPath (h : t₁.Same t) (L : Rfc9420.Leaf d) (keys : List Bytes) :
    Option.Rel (fun r₁ r => r.2 = r₁.2 ∧
        ∀ l : Rfc9420.LeafNode, (r₁.1.setLeaf L l).Same (t.withPath L.index l.second r.1))
      (setDirectPath C t₁ L keys) (t.newPath C.second L.index keys).toOption := by
  have hL : L.index < 2 ^ t.depth := h.depth ▸ (index_lt L).1
  simp only [setDirectPath, Tree.newPath, filteredCopath h, toOption_bind, toOption_require, List.length_map,
    toOption_foldrM, List.zip_map_left, List.foldrM_map]
  cases (guard (keys.length = _) : Option Unit) <;> [exact .none; skip]
  have steps : ∀ x ∈ ((t₁.filteredDirectPath L).zip keys).reverse, x.1 ∈ L.steps := fun x hx =>
    (List.mem_filter.1 (List.of_mem_zip (List.mem_reverse.1 hx)).1).1
  let over (path : List (Node × ParentNode)) : Tree :=
    { t with parents n := if n.covers L.index then path.lookup n else t.parents n }
  have parent path {k} (P : Place d (k + 1)) :
      (over path).parent P.second = if P.second.covers L.index then path.lookup P.second else t.parent P.second := by
    have : 0 < P.second.level := Nat.succ_pos k
    simp [over, Tree.parent, h.depth, within_second, this]
  have blank := foldl_steps t₁ (fun _ => none) L
  rw [Option.bind_some, List.foldrM]
  refine rel_map (R := fun r₁ r => r.2 = r₁.2 ∧ r₁.1.Same (over r.1)) (rel_forIn _ ⟨rfl, h.depth, fun M => ?_,
    fun P => ?_⟩ fun ⟨x, key⟩ hx ⟨t', _⟩ ⟨path, hash⟩ ⟨e, s⟩ => ?_) fun _ _ ⟨e, s⟩ =>
    ⟨e, fun l => ⟨h.depth, fun M => ?_, fun P => by rw [parentNode_setLeaf]; exact s.parent P⟩⟩
  · subst e
    have c : x.copathChild.second.sibling.covers L.index := (mem_copath (d := d).1 (by
      rw [← second_leaf, copath]; exact List.mem_map_of_mem (List.mem_map_of_mem (steps _ hx)))).1
    have e := parent_copathChild (steps _ hx)
    have : (t'.setParent x.node (some ⟨key, hash, []⟩)).Same
        (over ((x.copathChild.second.parent, ⟨key, hash, []⟩) :: path)) :=
      ⟨h.depth, fun M => (s.leaf M).trans (by rw [leafNode_setParent]), fun P => by
        have := covers_parent_of c
        have := s.parent P
        rw [parent] at this ⊢
        rw [parentNode_setParent, List.lookup_cons]
        grind [ParentNode.second]⟩
    have eq := parentHash C this ⟨key, hash, []⟩ x.copathChild
    rw [(alike_of_path (t := over _) (u := t) c (fun _ _ => rfl) fun m c => by
      simp [over, Tree.parent, c]).parentHash] at eq
    simp only [Prod.map, id]
    erw [eq]
    cases Rfc9420.parentHash C _ _ _ <;> [exact .none; exact .some ⟨_, rfl, rfl, this⟩]
  · exact (h.leaf M).trans (congrArg _ (blank.1 M).symm)
  · rw [parent, Rfc9420.Tree.blankDirectPath, blank.2, h.parent]; split <;> rfl
  · rw [leaf_withPath hL, leafNode_setLeaf]; split <;> [rfl; exact s.leaf M]

theorem merge (h : t₁.Same t) (L : Rfc9420.Leaf d) (path : Rfc9420.UpdatePath) :
    Option.Rel Rfc9420.Tree.Same (mergeUpdatePath C t₁ L path) (t.merge C.second L.index path.second).toOption := by
  have := newPath C h L (path.nodes.map (·.encryption_key))
  have e (x) : path.leaf_node.second.fields.source = .commit x ↔ path.leaf_node.parent_hash = some x := by
    rcases path.leaf_node with ⟨_, _, _, _, _ | _ | _, _⟩ <;>
      simp [LeafNode.second, LeafNode.source, LeafNode.parent_hash]
  simp only [mergeUpdatePath, Tree.merge, UpdatePath.second, List.map_map, toOption_bind, toOption_require, e,
    Function.comp_def, UpdatePathNode.second]
  generalize setDirectPath C t₁ L _ = x, Except.toOption (t.newPath _ _ _) = y at this
  rcases this with @⟨_, ⟨_, _⟩, rfl, s⟩ | _ <;> [skip; exact .none]
  simp only [bind, Option.bind_some]
  unfold guard
  split <;> [exact .some (s _); exact .none]

/-- 7.5: after the change, the filtered direct path is the same and holds the new keys. -/
theorem withPath_keys {S : Suite} {L : Nat} {keys path parent_hash} (hL : L < 2 ^ t.depth)
    (h : t.newPath S L keys = .ok (path, parent_hash)) (l : LeafNode) :
    (t.withPath L l path).filteredCopath L = t.filteredCopath L ∧
    ((t.withPath L l path).filteredDirectPath L).map (t.withPath L l path).key = keys.map some := by
  obtain ⟨a, b, -⟩ := newPath_spec h
  refine ⟨filteredCopath_withPath hL, ?_⟩
  rw [Tree.filteredDirectPath, filteredCopath_withPath hL, ← Tree.filteredDirectPath, ← a, ← b, List.map_map,
    List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have := parent_withPath_of_mem (l := l) hL h hx
  simp [Tree.key, Tree.entry, this, (parent_within this).1.ne']

theorem recipients (h : t₁.Same t) (L : Rfc9420.Leaf d) (added : List uint32) :
    (t.recipients L.index (numbers added)).toOption =
      (t₁.filteredDirectPath L).mapM (Rfc9420.recipients t₁ (added.filterMap (Place.leaf d))) := by
  have (z : AnyPlace d) : z.second ∈ (numbers added).map .leaf ↔ z ∈ (added.filterMap (Place.leaf d)).map .mk := by
    obtain ⟨z⟩ := z
    rename_i j
    rcases j with _ | j <;> simp [Place.second, Node.leaf, leaf_eq_some]
    grind [index_inj]
  simp only [Tree.recipients, filteredCopath h, toOption_mapM, toOption_orElse, List.mapM_map, Function.comp_def,
    resolution h, List.filter_map, key h, this]
  rfl

theorem meeting (h : t₁.Same t) (L M : Rfc9420.Leaf d) : (t.meeting L.index M.index).toOption =
    (t₁.filteredDirectPath L).findIdx? (M ∈ ·.copathChild.leaves) := by
  simp [Tree.meeting, filteredCopath h, Function.comp_def, ← covers]

/-- 12.1.1. -/
theorem freeLeaf {t₁ : RatchetTree} (h : t₁.Same t) :
    t₁.freeLeaf.1.Same t.roomy ∧ t₁.freeLeaf.2.index = t.vacancy := by
  have least := vacancy_isLeast t
  have find : (List.range (2 ^ t₁.d)).find? (t.leaf · |>.isNone) =
      ((Place.leaves .root).find? (t₁.tree.leafNode · |>.isNone)).map (·.index) := by
    simp [range_leaves, List.find?_map, Function.comp_def, h.leaf]
  unfold RatchetTree.freeLeaf Tree.roomy
  split <;> rename_i e <;> rw [e] at find
  · rename_i L
    simp only [Option.map_some, List.find?_range_eq_some, Option.isNone_iff_eq_none, List.mem_range] at find
    have : L.index = t.vacancy :=
      le_antisymm (not_lt.1 fun c => by simpa [least.1.out] using find.2.2 _ c) (least.2 find.1)
    rw [if_yes (by rw [← this, h.depth]; exact find.2.1)]
    exact ⟨h, this⟩
  · have : ¬t.vacancy < 2 ^ t.depth := fun c => by
      have := List.find?_range_eq_none.1 find _ (h.depth ▸ c)
      rw [show t.leaf _ = none from least.1] at this; cases this
    have left {d k} (x : Place d k) : (RatchetTree.freeLeaf.leftmost x).index = x.index * 2 ^ k := by
      induction k <;> simp [RatchetTree.freeLeaf.leftmost, Place.index, *]; ring
    rw [if_no this]
    exact ⟨extend h, by have := vacancy_le t; simp [left, Place.index, ← h.depth]; omega⟩

theorem add {t₁ : RatchetTree} (h : t₁.Same t) (x : Rfc9420.Add) :
    Option.Rel (fun r₁ (_ : Unit) => r₁.1.Same (t.add x.key_package.leaf_node.second) ∧ r₁.2.toNat = t.vacancy)
      (x.apply t₁) (guard (t.vacancy < 2 ^ 32)) := by
  have := freeLeaf h
  unfold Add.apply
  generalize t₁.freeLeaf = y at this
  obtain ⟨⟨s⟩, L⟩ := y
  obtain ⟨h, e⟩ := this
  dsimp only at h e
  simp only [uint, e, guard]
  split <;> [skip; exact .none]
  rename_i lt
  have := foldl_steps s (Option.map (·.addUnmerged (.ofNatLT _ lt))) L
  refine .some ⟨⟨h.depth, fun M => ?_, fun P => ?_⟩, rfl⟩
  · rw [leaf_add, leafNode_setLeaf, this.1, ← (roomy_spec t).2.2.1, h.leaf]; simp only [e]; split <;> rfl
  · rw [parent_add, parentNode_setLeaf, this.2, ← (roomy_spec t).2.2.2, h.parent]
    simp only [e]
    cases s.parentNode P <;> split <;>
      simp [ParentNode.second, ParentNode.addUnmerged, ← insert_eq, List.takeWhile_map, List.dropWhile_map,
        Function.comp_def, BitVec.lt_def]

/-- 12.1.2. -/
theorem update {t₁ : RatchetTree} (h : t₁.Same t) (x : Update) (i : uint32) :
    Option.Rel (fun r₁ _ => r₁.Same (t.reset i.toNat x.leaf_node.second)) (x.apply i t₁) (t.leaf i.toNat) := by
  rw [member h, Update.apply]
  cases e : t₁.tree.member i with
  | none => exact .none
  | some m => exact .some (index_member e ▸ reset h m.1 _)

private theorem stay (h : t₁.Same t) (least : IsLeast {d | ∀ M, (t.leaf M).isSome → M < 2 ^ d} k) (e : d ≤ k) :
    t₁.Same (t.resize k) := by
  cases e.antisymm (least.2 fun M c => by obtain ⟨_, c⟩ := Option.isSome_iff_exists.1 c; exact h.depth ▸ leaf_lt c)
  exact same_iff.2 ⟨rfl, (same_iff.1 h).2.alike (alike_resize _ (by simp [within_iff]))⟩

private theorem truncateAll (h : t₁.Same t) (least : IsLeast {d | ∀ M, (t.leaf M).isSome → M < 2 ^ d} k) :
    t₁.truncateAll.Same (t.resize k) := by
  induction d generalizing t with
  | zero => exact stay h least (Nat.zero_le _)
  | succ d ih =>
    have right : t₁.right.members = [] ↔ ∀ M, (t.leaf M).isSome → M < 2 ^ d := by
      obtain ⟨e, h⟩ := same_iff.1 h
      cases t₁
      have (L : Rfc9420.Leaf d) := h.2.2.leaf L
      simp only [Rfc9420.Tree.members, Rfc9420.Tree.right, List.filterMap_eq_nil_iff, ← covers] at *
      refine ⟨fun H M c => not_le.1 fun c' => ?_, fun H L _ => ?_⟩
      · obtain ⟨_, c⟩ := Option.isSome_iff_exists.1 c
        obtain ⟨L, hL⟩ := exists_leaf (d := d) (L := M - 2 ^ d) (by have := leaf_lt c; rw [e, pow_succ] at this; omega)
        have H := H L (by simpa [covers_iff, Place.second, Place.index, Nat.div_eq_zero_iff] using (index_lt L).1)
        have := this L
        simp_all
      · have := mt (H _) (show ¬(2 * 0 + 1) * 2 ^ d + L.index < 2 ^ d by omega)
        simp_all
    rw [Rfc9420.Tree.truncateAll]
    split
    · exact stay h least (not_lt.1 fun (c : k < d + 1) => ‹_ ≠ _› <| right.2 fun M hM =>
        (least.1 M hM).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    · have small := right.1 (not_not.1 ‹_›)
      have pos : 0 < t.depth := h.depth ▸ Nat.succ_pos d
      have leaf M : (t.truncate pos).leaf M = t.leaf M := by
        rw [Tree.truncate, leaf_resize, h.depth]; cases e : t.leaf M <;> simp [small M, e]
      have le := least.2 small
      have := ih (truncate h pos) (by simpa only [leaf])
      refine ⟨this.depth, fun L => .trans (by simp only [leaf_resize, leaf]) (this.leaf L),
        fun P => .trans ?_ (this.parent P)⟩
      have := Nat.pow_le_pow_right two_pos le
      simp only [Tree.truncate, parent_resize, h.depth]; grind [Node.within]

/-- 12.1.3. -/
theorem remove {t₁ : RatchetTree} (h : t₁.Same t) (x : Remove) :
    Option.Rel (fun r₁ _ => r₁.Same (t.remove x.removed.toNat)) (x.apply t₁) (t.leaf x.removed.toNat) := by
  rw [member h, Remove.apply]
  cases e : t₁.tree.member x.removed with
  | none => exact .none
  | some m => exact .some (index_member e ▸ truncateAll (reset h m.1 none) depth_remove)

private theorem map_level (x : Place d k) : x.steps.map (·.k) = List.range' k (d - k) := by
  induction x with
  | root => simp [Place.steps]
  | @left k P ih | @right k P ih =>
    have := (index_lt P).2
    rw [Place.steps, List.map_cons, ih, show d - k = d - (k + 1) + 1 by omega, List.range'_succ]

private theorem mem_takeWhile {α : Type} {f : α → Nat} {l : List α} {c : Nat} (h : l.Pairwise (f · < f ·))
    (hc : ∃ a ∈ l, f a = c) {p : α → Bool} (hp : ∀ a ∈ l, p a ↔ f a ≠ c) {x} :
    x ∈ l.takeWhile p ↔ x ∈ l ∧ f x < c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.takeWhile_cons]
    split
    · rw [List.mem_cons, ih h.2 (by grind) (by grind)]; grind
    · grind

/-- 12.4.3.1. -/
theorem parentsValid (h : t₁.Same t) : t.parentsValid = (verifyParentNodes t₁ .root).isSome := by
  rw [Bool.eq_iff_iff, Tree.parentsValid, decide_eq_true_iff, Tree.root, h.depth]
  refine (forall_parents (p := fun P => ∀ node ∈ t₁.parentNode P, (∀ i ∈ node.unmerged_leaves, ∃ m ∈ t₁.member i,
    m.1 ∈ P.leaves ∧ ∀ x ∈ m.1.steps.takeWhile fun x => AnyPlace.mk x.node ≠ ⟨P⟩, ∀ Q ∈ t₁.parentNode x.node,
      i ∈ Q.unmerged_leaves) ∧ ∀ x ∈ Place.subtree .root, x ≠ ⟨P⟩ → t₁.encryption_key x ≠ some node.encryption_key)
    .root (fun k P => ?_) _ (fun L => ⟨rfl, by simp [Tree.parent, Place.second]⟩) fun k P => ?_).symm
  · have : (⟨d, 0⟩ : Node) = (Place.root : Place d d).second := rfl
    simp only [h.parent, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      ParentNode.second, List.forall_mem_map, this, inorder, key h, ne_eq, member h, Option.isSome_iff_exists]
    refine forall₂_congr fun node hn => and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun x _ => by
      rw [← second_mk P, second_inj])
    cases e : t₁.member i with
    | none => simp
    | some m =>
      simp only [Option.some.injEq, exists_eq_left', ← index_member e, covers, true_and, exists_eq']
      refine and_congr_right fun c => ?_
      have under := under_leaf.2 ((covers ..).2 c)
      have up {x} (hx : x ∈ m.1.steps) : Under _ x.node.second :=
        under_leaf.2 (mem_path.1 (List.mem_map_of_mem (f := fun s : Step d => AnyPlace.mk s.node) hx))
      have mem {x} : x ∈ (m.1.steps.takeWhile fun x => ¬AnyPlace.mk x.node = ⟨P⟩) ↔ x ∈ m.1.steps ∧ x.k < k := by
        obtain ⟨⟨y, _⟩, hy, e⟩ := List.mem_map.1 (mem_path.2 ((covers ..).2 c))
        refine mem_takeWhile (f := Step.k) (List.pairwise_map.1 (map_level m.1 ▸ List.pairwise_lt_range' ..))
          ⟨_, hy, by cases e; rfl⟩ fun x hx => ?_
        rw [decide_eq_true_iff, ← second_inj]
        exact not_congr ⟨fun e => by simpa [Place.second] using congrArg Node.level e,
          fun e => under_unique (up hx) under (congrArg (· + 1) e)⟩
      simp only [mem, mem_directPath]
      refine ⟨fun H n ⟨a, b, c⟩ q hq => ?_, fun H x ⟨a, b⟩ Q hQ => ?_⟩
      · rw [index_member e]
        rcases c.eq_or_lt with c | c
        · rw [under_unique a under c, h.parent, hn] at hq
          cases hq; exact List.mem_map_of_mem hi
        · have := mem_directPath.2 ⟨a, b, c.le.trans (index_lt P).2⟩
          rw [← second_leaf, directPath, Place.directPath, List.map_map] at this
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
          obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.1 ((h.parent _).symm.trans hq)
          exact List.mem_map_of_mem (H x ⟨hx, Nat.lt_of_succ_lt_succ c⟩ Q hQ)
      · have := H _ ⟨up a, Nat.succ_pos _, Nat.succ_le_succ b.le⟩ _ (by rw [h.parent, hQ]; rfl)
        simpa [ParentNode.second, index_member e, BitVec.toNat_inj] using this
  · have loop {α} (l : List α) (f : α → PUnit → Option (ForInStep PUnit)) (p : α → Prop)
        (h : ∀ a s, f a ⟨⟩ = some s ↔ p a ∧ s = .yield ⟨⟩) : (∃ x, forIn l ⟨⟩ f = some x) ↔ ∀ a ∈ l, p a := by
      induction l <;> simp [*, Option.bind_eq_some_iff]
    rw [verifyParentNodes]
    cases t₁.parentNode P <;> simp [Option.isSome_iff_exists, Option.bind_eq_some_iff, and_assoc]
    exact fun _ _ _ _ _ => loop _ _ _ fun _ _ => by simp [Option.bind_eq_some_iff]; grind

private theorem Holds.nodes {i} (h : Holds t i t₁) :
    (Node.inorder ⟨d, i⟩).map t.entry = t₁.nodes.map (Option.map (·.second)) := by
  induction t₁ generalizing i with
  | leaf node =>
    cases node <;> simp_all [Holds, Node.inorder, Node.fold, Tree.entry, Node.leaf, Rfc9420.Tree.nodes]; rfl
  | parent node _ _ l r =>
    cases node <;> simp [inorder_parent, l h.2.1, r h.2.2, Tree.entry, h.1, Rfc9420.Tree.nodes]; rfl

/-- 12.4.3.3. -/
theorem entries {t₁ : RatchetTree} (h : t₁.Same t) :
    (Rfc9420Second.ratchet_tree.encode t.entries).toOption = write t₁ := by
  obtain ⟨e, h⟩ := same_iff.1 h
  rw [Tree.entries, Tree.root, e, h.nodes, ← List.map_reverse, List.dropWhile_map, ← List.map_reverse,
    ratchet_tree.write]
  simp only [Function.comp_def, Option.isNone_map]; rfl

private theorem ofNodes_isSome (x : List (Option Rfc9420.Node)) (P : Place d k) : (Rfc9420.Tree.ofNodes x P).isSome ↔
    ∀ n ∈ P.second.inorder, ∀ e ∈ x[n.position]?.join, e.node_type = .leaf ↔ n.level = 0 := by
  induction k with
  | zero =>
    rw [Rfc9420.Tree.ofNodes, ← position]
    split <;> simp_all [Node.inorder, Node.fold, Node.leaf, Place.second]
  | succ k ih =>
    rw [Rfc9420.Tree.ofNodes, ← position, Place.second, inorder_parent]
    simp only [List.forall_mem_append, List.forall_mem_cons, ← second_left, ← second_right, ← ih]
    cases Rfc9420.Tree.ofNodes x P.left <;> cases Rfc9420.Tree.ofNodes x P.right <;> simp
    split <;> simp_all

private theorem holds_ofNodes {x : List (Option Rfc9420.Node)}
    (h : Tree.ofEntries (x.map (Option.map (·.second))) = .ok t) (depth : t.depth = d) (P : Place d k) {s}
    (hs : Rfc9420.Tree.ofNodes x P = some s) : Holds t P.index s := by
  simp only [Tree.ofEntries, eq_ok, toOption_bind, toOption_pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  induction k with
  | zero =>
    have := (index_lt P).1
    rw [Rfc9420.Tree.ofNodes, ← position, second_leaf] at hs
    rcases e : x[(Node.leaf P.index).position]? with _ | _ | ⟨_ | _, _⟩ <;> rw [e] at hs <;> cases hs <;>
      simp_all [Holds, Tree.leaf, Node.second]
  | succ k ih =>
    have := within_second P
    simp only [Rfc9420.Tree.ofNodes, ← position, bind, Option.bind_eq_some_iff, Place.second] at hs this
    obtain ⟨_, l, _, r, hs⟩ := hs
    rcases e : x[(Node.mk (k + 1) P.index).position]? with _ | _ | ⟨_ | _, _⟩ <;> rw [e] at hs <;> cases hs <;>
      exact ⟨by simp_all [Tree.parent, Node.second], ih _ l, ih _ r⟩

theorem ofEntries (X : Bytes) : Option.Rel RatchetTree.Same (Rfc9420.decode RatchetTree X)
    (Rfc9420Second.ratchet_tree.decode X >>= Tree.ofEntries).toOption := by
  have : Rfc9420.decode RatchetTree X = (Rfc9420.decode (List (Option Rfc9420.Node)) X).bind fun x =>
      (guard x.getLast?.join.isSome : Option Unit).bind fun _ =>
        (Rfc9420.Tree.ofNodes (d := x.length.log2) x .root).map (⟨·⟩) := by
    change (read (T := List (Option Rfc9420.Node)) X >>= _) >>= _ = (read X >>= _).bind _
    rcases read (T := List (Option Rfc9420.Node)) X with _ | ⟨x, r⟩ <;> [rfl; skip]
    by_cases x.getLast?.join.isSome <;> by_cases r = [] <;>
      cases e : Rfc9420.Tree.ofNodes (d := x.length.log2) x .root <;>
      simp [*, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, StateT.pure, guard, failure,
        StateT.failure]
  rw [toOption_bind, decode ratchet_tree, this]
  cases Rfc9420.decode (List (Option Rfc9420.Node)) X with
  | none => exact .none
  | some x =>
    have depth {t} (h : Tree.ofEntries (x.map (Option.map (·.second))) = .ok t) : t.depth = x.length.log2 := by
      simp only [Tree.ofEntries, eq_ok, toOption_bind, toOption_pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, -, _, -, rfl⟩ := h
      simp only [Nat.log2_def x.length, List.length_map, depthFor]; split <;> split <;> omega
    have some : (Tree.ofEntries (x.map (Option.map (·.second)))).toOption.isSome ↔
        x.getLast?.join.isSome ∧ (Rfc9420.Tree.ofNodes (d := x.length.log2) x .root).isSome := by
      simp only [Tree.ofEntries, toOption_bind, toOption_require, toOption_pure, ofNodes_isSome,
        Option.isSome_iff_exists (x := Option.bind ..), Option.bind_eq_some_iff, guard_eq_some, exists_const,
        exists_and_left, Option.some.injEq, exists_eq', and_true, List.all_eq_true, Prod.forall,
        List.mem_zipIdx_iff_getElem?, List.getElem?_map, List.getLast?_map]
      refine and_congr (by rcases x.getLast? with _ | _ | _ <;> rfl) ⟨fun H n _ e he => ?_, fun H e i h => ?_⟩
      · have := H (some e.second) n.position (by rcases h : x[n.position]? with _ | _ | _ <;> simp_all)
        rw [← position_even]
        rcases e with ⟨_ | _, _⟩ <;> simp_all [Node.second]
      · obtain ⟨_ | e, he, rfl⟩ := Option.map_eq_some_iff.1 h <;> [rfl; skip]
        have lt : i < (Node.inorder ⟨x.length.log2, 0⟩).length := by
          have := (List.getElem?_eq_some_iff.1 he).1
          have := Nat.lt_log2_self (n := x.length)
          rw [length_inorder]; change i < 2 ^ (x.length.log2 + 1) - 1; omega
        have := H _ (List.getElem_mem lt) e (by simp [position_inorder, he])
        rw [← position_even, position_inorder] at this
        rcases e with ⟨_ | _, _⟩ <;> simp_all [Node.second]
    simp only [Option.map_some, Option.bind_some, guard]
    cases e : (Tree.ofEntries _).toOption <;> cases e' : Rfc9420.Tree.ofNodes x .root <;> split <;> simp_all
    exact same_iff.2 ⟨depth (eq_ok.2 e), holds_ofNodes (eq_ok.2 e) (depth (eq_ok.2 e)) .root e'⟩

end Standards.Rfc9420Second.Agree
