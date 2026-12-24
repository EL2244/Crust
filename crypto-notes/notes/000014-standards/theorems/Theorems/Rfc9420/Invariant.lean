import Batteries.Tactic.OpenPrivate
import Theorems.Rfc9420.Protocol

/-! What a new member checks in a ratchet tree is kept by every operation on the tree. -/
namespace Standards.Rfc9420
open Rfc9846 (uint32)
open private Place.mem_subtree_succ Place.level_le Place.eq_of_mem Place.not_both Place.parent_mem
  Place.steps_pairwise Place.embed Place.embed_mem Place.exists_embed Place.embed_mem_embed Place.embed_injective
  Tree.nodes_congr Tree.leafNode_embed Tree.parentNode_embed Tree.index_left Tree.subtree_blank original
  permittedRoot_iff validLink_eq_some setDirectPath_spec merge_spec Linked linked_merge on_path comparable guard_eq_some
  from Theorems.Rfc9420.Tree
open private nextEpoch_spec returns_bind returns_pure returns_lift from Theorems.Rfc9420.Protocol

variable (C : Suite) {d i j k : Nat}

/-- 12.4.3.1: each non-blank node between an unmerged leaf and the node that lists it also lists it. -/
def Tree.UnmergedBetween (t : Tree d) : Prop :=
  ∀ i j (P : Place d (j + 1)) (Q : Place d (i + 1)) (L : Leaf d), ⟨L⟩ ∈ Q.subtree → ⟨Q⟩ ∈ P.subtree →
    ∀ p ∈ t.parentNode P, ∀ q ∈ t.parentNode Q, ∀ n ∈ p.unmerged_leaves, L.index = n.toNat → n ∈ q.unmerged_leaves

/-- 7.1, 7.9.2, 12.4.3.1: the conditions on `unmerged_leaves` and on parent hashes, which are computed from the values
in the nodes. -/
structure Tree.Sound (t : Tree d) : Prop where
  below : t.UnmergedBelow
  between : t.UnmergedBetween
  link : ∀ j (P : Place d (j + 1)), ∀ p ∈ t.parentNode P,
    (∃ D, validLink C t D p P.left P.right = some ()) ∨ ∃ D, validLink C t D p P.right P.left = some ()

/-- 7.1. -/
def Tree.Sorted (t : Tree d) : Prop :=
  ∀ j (P : Place d (j + 1)), ∀ p ∈ t.parentNode P, p.unmerged_leaves.Pairwise (· < ·)

/-! ## The conditions at one node -/

private def Link (t : Tree d) (p : ParentNode) (C' S : Place d k) : Prop := ∃ D, validLink C t D p C' S = some ()

private structure Good (t : Tree d) (P : Place d (j + 1)) (p : ParentNode) : Prop where
  below : ∀ n ∈ p.unmerged_leaves, ∃ L : Leaf d, L.index = n.toNat ∧ (t.leafNode L).isSome ∧ ⟨L⟩ ∈ P.subtree
  between : ∀ i (Q : Place d (i + 1)) (L : Leaf d), ⟨L⟩ ∈ Q.subtree → ⟨Q⟩ ∈ P.subtree →
    ∀ q ∈ t.parentNode Q, ∀ n ∈ p.unmerged_leaves, L.index = n.toNat → n ∈ q.unmerged_leaves
  link : Link C t p P.left P.right ∨ Link C t p P.right P.left

variable {C}

private theorem exists_unit {p : Unit → Prop} : (∃ u, p u) ↔ p () := ⟨fun ⟨_, h⟩ => h, (⟨_, ·⟩)⟩

private theorem full {t : Tree d} (P : Place d (j + 1)) : (t.hashedNode P).isSome = (t.parentNode P).isSome :=
  Option.isSome_map ..

private theorem valid_iff {t : Tree d} {D} {P : Place d (j + 1)} : (validWithRespectTo C t D P).isSome ↔
    ∃ p ∈ t.hashedNode P, validLink C t D p P.left P.right = some () ∨ validLink C t D p P.right P.left = some () := by
  unfold validWithRespectTo
  cases t.hashedNode P with
  | none => simp
  | some p => cases h : validLink C t D p P.left P.right <;> simp [h, Option.isSome_iff_exists, exists_unit]

private theorem link_below {t : Tree d} {D p} {C' S : Place d k} (h : validLink C t D p C' S = some ()) :
    D ∈ C'.subtree ∧ (t.encryption_key D).isSome := by
  obtain ⟨-, a, -, _, -, b⟩ := (validLink_eq_some C).1 h
  obtain ⟨D⟩ := D
  rename_i i
  cases i <;> simp [Tree.parent_hash, Tree.encryption_key, Option.bind_eq_some_iff] at b ⊢ <;> grind

private theorem link_of_valid {t : Tree d} {P : Place d (j + 1)} {p} (h : ParentHashValid C t ⟨P⟩)
    (hp : t.hashedNode P = some p) : Link C t p P.left P.right ∨ Link C t p P.right P.left := by
  generalize e : AnyPlace.mk P = x at h
  cases h with
  | leaf => cases e
  | link _ v =>
    cases e
    obtain ⟨_, hq, v⟩ := valid_iff.1 v
    cases hp.symm.trans hq
    exact v.imp (⟨_, ·⟩) (⟨_, ·⟩)

private theorem sound_iff {t : Tree d} :
    t.Sound C ↔ ∀ j (P : Place d (j + 1)), ∀ p ∈ t.parentNode P, Good C t P p := by
  refine ⟨fun s j P p hp => ⟨fun n hn => ?_, fun i Q L a b => s.between i j P Q L a b p hp, s.link j P p hp⟩, fun h =>
    ⟨fun j P p hp n hn => ?_, fun i j P Q L a b p hp => (h j P p hp).between i Q L a b,
      fun j P p hp => (h j P p hp).link⟩⟩
  · obtain ⟨L, x, a, b⟩ := s.below j P p hp n hn
    exact ⟨L, (t.member_eq_some.1 a).1, by simp [(t.member_eq_some.1 a).2], b⟩
  · obtain ⟨L, a, b, c⟩ := (h j P p hp).below n hn
    obtain ⟨x, b⟩ := Option.isSome_iff_exists.1 b
    exact ⟨L, x, t.member_eq_some.2 ⟨a, b⟩, c⟩

/-- 7.9.2: where the root has a zero-length parent hash, the last condition is that each non-blank parent node is
parent-hash valid. -/
theorem Tree.sound_iff_valid {t : Tree d} (r : t.PermittedRoot) : t.Sound C ↔ t.UnmergedBelow ∧ t.UnmergedBetween ∧
    ∀ j (P : Place d (j + 1)), (t.parentNode P).isSome → ParentHashValid C t ⟨P⟩ := by
  refine ⟨fun s => ⟨s.below, s.between, fun j => ?_⟩, fun ⟨a, b, valid⟩ => ⟨a, b, fun j P p hp =>
    link_of_valid (valid j P (by simp [Option.mem_def.1 hp])) ((t.hashedNode_eq r P).trans hp)⟩⟩
  induction j using Nat.strongRecOn with | _ j ih =>
  intro P hP
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hP
  have ⟨⟨D⟩, v, lt, full⟩ : ∃ D : AnyPlace d, (validWithRespectTo C t D P).isSome ∧ D.k ≤ j ∧
      (t.encryption_key D).isSome := by
    rcases s.link j P p hp with ⟨D, v⟩ | ⟨D, v⟩ <;> exact ⟨D, valid_iff.2 ⟨p, (t.hashedNode_eq r P).trans hp,
      by simp [v]⟩, Place.level_le (link_below v).1, (link_below v).2⟩
  refine .link ?_ v
  rename_i i
  cases i with
  | zero => exact .leaf D
  | succ i => exact ih i lt D (by simpa [Tree.encryption_key] using full)

private theorem parent_hash_congr {t t' : Tree d} {x : Place d k} (e : t.subtree x = t'.subtree x) {D}
    (h : D ∈ x.subtree) : t.parent_hash D = t'.parent_hash D := by
  obtain ⟨D⟩ := D
  rename_i i
  cases i
  · simp only [Tree.parent_hash, (Tree.nodes_congr e).1 _ h]
  · simp only [Tree.parent_hash, (Tree.nodes_congr e).2 _ _ h]

private theorem Link.congr {t t' : Tree d} {p} {C' S : Place d k} (a : t.subtree C' = t'.subtree C')
    (b : t.subtree S = t'.subtree S) (h : Link C t p C' S) : Link C t' p C' S := by
  obtain ⟨D, h⟩ := h
  have osth : original_sibling_tree_hash C t p S = original_sibling_tree_hash C t' p S :=
    treeHash_congr C (Tree.subtree_ext
      (fun M hM => by rw [(original ..).1, (original ..).1, (Tree.nodes_congr b).1 M hM])
      fun j Q hQ => by rw [(original ..).2, (original ..).2, (Tree.nodes_congr b).2 j Q hQ])
  refine ⟨D, ?_⟩
  have below := (link_below h).1
  rw [validLink_eq_some] at h ⊢
  rwa [← Tree.resolution_congr a, ← parent_hash_congr a below, parentHash, ← osth]

private theorem Good.congr {t t' : Tree d} {P : Place d (j + 1)} {p} (e : t.subtree P = t'.subtree P)
    (h : Good C t P p) : Good C t' P p := by
  have l : t.subtree P.left = t'.subtree P.left := congrArg Tree.left e
  have r : t.subtree P.right = t'.subtree P.right := congrArg Tree.right e
  refine ⟨fun n hn => ?_, fun i Q L a b => ?_, h.link.imp (.congr l r) (.congr r l)⟩
  · exact (h.below n hn).imp fun L ⟨a, b, c⟩ => ⟨a, (Tree.nodes_congr e).1 L c ▸ b, c⟩
  · exact (Tree.nodes_congr e).2 i Q b ▸ h.between i Q L a b

/-- A change to a leaf and the nodes above it. -/
private theorem off_path {t t' : Tree d} {L : Leaf d} (leaves : ∀ M ≠ L, t'.leafNode M = t.leafNode M)
    (parents : ∀ j (Q : Place d (j + 1)), ⟨L⟩ ∉ Q.subtree → t'.parentNode Q = t.parentNode Q) {x : Place d k}
    (h : ⟨L⟩ ∉ x.subtree) : t.subtree x = t'.subtree x :=
  Tree.subtree_ext (fun M hM => (leaves M (by rintro rfl; exact h hM)).symm) fun j Q hQ =>
    (parents j Q fun a => h (Place.subtree_trans a hQ)).symm

private theorem sound_of_path {t t' : Tree d} {L : Leaf d} (s : t.Sound C)
    (leaves : ∀ M ≠ L, t'.leafNode M = t.leafNode M)
    (parents : ∀ j (Q : Place d (j + 1)), ⟨L⟩ ∉ Q.subtree → t'.parentNode Q = t.parentNode Q)
    (path : ∀ j (Q : Place d (j + 1)), ⟨L⟩ ∈ Q.subtree → ∀ q ∈ t'.parentNode Q, Good C t' Q q) : t'.Sound C :=
  sound_iff.2 fun j P p hp => (Classical.em _).elim (path j P · p hp) fun h =>
    (sound_iff.1 s j P p (parents j P h ▸ hp)).congr (off_path leaves parents h)

private theorem reset {t : Tree d} (L : Leaf d) (x) :
    (t.Sound C → ((t.setLeaf L x).blankDirectPath L).Sound C) ∧
    (t.Sorted → ((t.setLeaf L x).blankDirectPath L).Sorted) := by
  refine ⟨fun s => sound_of_path (L := L) s ?_ ?_ ?_, fun s j P p => ?_⟩ <;>
    simp +contextual [Tree.leafNode_blankDirectPath, Tree.leafNode_setLeaf, Tree.parentNode_blankDirectPath,
      Tree.parentNode_setLeaf]
  exact fun _ => s j P p

/-! ## The left subtree as a tree -/

private def up (x : Place d k) : Place (d + 1) k := Place.embed (.left .root) x

private theorem exists_up {y : AnyPlace (d + 1)} {x : Place d k} (h : y ∈ (up x).subtree) :
    ∃ z : AnyPlace d, y = ⟨up z.place⟩ := by
  obtain ⟨y⟩ := y
  obtain ⟨z, rfl⟩ := Place.exists_embed (Place.subtree_trans h (Place.embed_mem ..))
  exact ⟨⟨z⟩, rfl⟩

private theorem up_inj {x : Place d k} {y : Place d j} : AnyPlace.mk (up x) = ⟨up y⟩ ↔ AnyPlace.mk x = ⟨y⟩ := by
  refine ⟨fun h => ?_, fun h => by cases h; rfl⟩
  obtain rfl : k = j := by injection h
  rw [Place.embed_injective (x := x) (y := y) (eq_of_heq (AnyPlace.mk.inj h).2)]

private theorem treeHash_up (t : Tree (d + 1)) (x : Place d k) : treeHash C t (up x) = treeHash C t.left x := by
  induction k with
  | zero => simp only [treeHash, up, Tree.index_left, Tree.leafNode_embed]; rfl
  | succ k ih => simp only [treeHash, ← ih, up, Tree.parentNode_embed]; rfl

private theorem mem_unmerged {l : List uint32} {y : AnyPlace d} :
    y ∈ (l.filterMap (Place.leaf d)).map AnyPlace.mk ↔ ∃ L : Leaf d, y = ⟨L⟩ ∧ ∃ n ∈ l, L.index = n.toNat := by
  simp only [List.mem_map, List.mem_filterMap, Place.leaf_eq_some]; grind

private theorem unmerged_up {l : List uint32} {y : AnyPlace d} :
    ⟨up y.place⟩ ∈ (l.filterMap (Place.leaf (d + 1))).map AnyPlace.mk ↔
      y ∈ (l.filterMap (Place.leaf d)).map AnyPlace.mk := by
  obtain ⟨y⟩ := y
  simp only [mem_unmerged]
  constructor <;> rintro ⟨L, e, h⟩
  · obtain rfl : _ = 0 := (AnyPlace.mk.inj e).1
    cases e
    exact ⟨y, rfl, Tree.index_left y ▸ h⟩
  · cases e
    exact ⟨_, rfl, (Tree.index_left _).symm ▸ h⟩

private theorem resolution_up {t : Tree (d + 1)} {x : Place d k} {y : AnyPlace d} :
    ⟨up y.place⟩ ∈ t.resolution (up x) ↔ y ∈ t.left.resolution x := by
  induction k with
  | zero =>
    simp only [Tree.resolution, show t.leafNode (up x) = t.left.leafNode x from Tree.leafNode_embed ..]
    split <;> simp only [List.mem_singleton, up_inj, List.not_mem_nil]
  | succ k ih =>
    simp only [Tree.resolution, show t.parentNode (up x) = t.left.parentNode x from Tree.parentNode_embed ..]
    split
    · rw [List.mem_cons, List.mem_cons, unmerged_up, up_inj]
    · rw [List.mem_append, List.mem_append, ← ih, ← ih]; rfl

private theorem link_up {t : Tree (d + 1)} {p} {C' S : Place d k}
    (u : ∀ y ∈ t.resolution (up C'), y ∈ (up C').subtree) : Link C t p (up C') (up S) ↔ Link C t.left p C' S := by
  have osth : original_sibling_tree_hash C t p (up S) = original_sibling_tree_hash C t.left p S :=
    (treeHash_up ..).trans (congrArg (treeHash C · S) (Tree.ext
      (fun M => (Tree.leafNode_embed _ (.left .root) M).symm.trans (by
        rw [(original ..).1, (original ..).1, Tree.index_left, Tree.leafNode_embed]; rfl))
      fun j Q => (Tree.parentNode_embed _ (.left .root) Q).symm.trans (by
        rw [(original ..).2, (original ..).2, Tree.parentNode_embed]; rfl)))
  have one (D : AnyPlace d) : validLink C t ⟨up D.place⟩ p (up C') (up S) = some () ↔
      validLink C t.left D p C' S = some () := by
    have hash : t.parent_hash ⟨up D.place⟩ = t.left.parent_hash D := by
      obtain ⟨D⟩ := D
      rename_i i
      cases i <;> simp only [Tree.parent_hash, up, Tree.leafNode_embed, Tree.parentNode_embed] <;> rfl
    have mem (y : AnyPlace d) : ⟨up y.place⟩ ∈ (up C').subtree ↔ y ∈ C'.subtree := Place.embed_mem_embed
    simp only [validLink_eq_some, resolution_up, mem, hash, parentHash, osth]
    refine and_congr .rfl (and_congr .rfl (and_congr ⟨fun h y => ?_, fun h y => ?_⟩ .rfl))
    · simpa only [unmerged_up, mem, resolution_up, ne_eq, up_inj] using h ⟨up y.place⟩
    · by_cases hy : y ∈ (up C').subtree
      · obtain ⟨z, rfl⟩ := exists_up hy
        simpa only [unmerged_up, mem, resolution_up, ne_eq, up_inj] using h z
      · exact ⟨fun a => absurd a.2 hy, fun a => absurd (u y a.1) hy⟩
  refine ⟨fun ⟨D, h⟩ => ?_, fun ⟨D, h⟩ => ⟨_, (one D).2 h⟩⟩
  obtain ⟨D, rfl⟩ := exists_up (link_below h).1
  exact ⟨D, (one D).1 h⟩

private theorem good_up {t : Tree (d + 1)} (u : t.UnmergedBelow) {P : Place d (j + 1)} {p} :
    Good C t (up P) p ↔ Good C t.left P p := by
  have link : Link C t p (up P).left (up P).right ∨ Link C t p (up P).right (up P).left ↔ _ :=
    or_congr (link_up (C' := P.left) (S := P.right) fun _ h => (t.resolution_nonblank u h).2)
      (link_up (C' := P.right) (S := P.left) fun _ h => (t.resolution_nonblank u h).2)
  refine ⟨fun h => ⟨fun n hn => ?_, fun i Q L a b q hq n hn e => ?_, link.1 h.link⟩,
    fun h => ⟨fun n hn => ?_, fun i Q L a b q hq n hn e => ?_, link.2 h.link⟩⟩
  · obtain ⟨L, a, b, c⟩ := h.below n hn
    obtain ⟨M, rfl⟩ := Place.exists_embed (Place.subtree_trans c (Place.embed_mem ..))
    exact ⟨M, Tree.index_left M ▸ a, by rwa [Tree.leafNode_embed] at b, Place.embed_mem_embed.1 c⟩
  · exact h.between i (up Q) (up L) (Place.embed_mem_embed.2 a) (Place.embed_mem_embed.2 b) q
      ((Tree.parentNode_embed ..).trans hq) n hn ((Tree.index_left L).trans e)
  · obtain ⟨L, a, b, c⟩ := h.below n hn
    exact ⟨up L, (Tree.index_left L).trans a, by rwa [up, Tree.leafNode_embed], Place.embed_mem_embed.2 c⟩
  · obtain ⟨Q, rfl⟩ := Place.exists_embed (Place.subtree_trans b (Place.embed_mem ..))
    obtain ⟨L, rfl⟩ := Place.exists_embed (Place.subtree_trans a (Place.embed_mem ..))
    exact h.between i Q L (Place.embed_mem_embed.1 a) (Place.embed_mem_embed.1 b) q
      ((Tree.parentNode_embed ..).symm.trans hq) n hn ((Tree.index_left L).symm.trans e)

private theorem parentNode_extend {t : Tree d} {P : Place (d + 1) (j + 1)} {p} (h : t.extend.parentNode P = some p) :
    ∃ Q, P = up Q ∧ t.parentNode Q = some p := by
  rcases Place.mem_subtree_succ.1 P.mem_subtree_root with a | a | a
  · obtain ⟨Q, rfl⟩ := Place.exists_embed a
    exact ⟨Q, rfl, (Tree.parentNode_embed ..).symm.trans h⟩
  · cases a; cases h
  · obtain ⟨R, rfl⟩ := Place.exists_embed a
    rw [Tree.parentNode_embed, Tree.parentNode] at h
    simp [Tree.subtree, Tree.extend, Tree.right, Tree.subtree_blank, Tree.blank] at h

/-- 7.7. -/
theorem Tree.Sound.extend {t : Tree d} (s : t.Sound C) : t.extend.Sound C := sound_iff.2 fun j P p hp => by
  obtain ⟨Q, rfl, hq⟩ := parentNode_extend hp
  exact (good_up s.below.extend).2 (sound_iff.1 s j Q p hq)

theorem Tree.Sound.truncate {t : Tree (d + 1)} (s : t.Sound C) : t.truncate.Sound C := sound_iff.2 fun j P p hp =>
  (good_up s.below).1 (sound_iff.1 s j (up P) p ((Tree.parentNode_embed ..).trans hp))

private theorem truncateAll {t : Tree d} :
    (t.Sound C → t.truncateAll.tree.Sound C) ∧ (t.Sorted → t.truncateAll.tree.Sorted) := by
  fun_induction Tree.truncateAll t with
  | case1 | case2 => exact ⟨id, id⟩
  | case3 _ t _ ih =>
    exact ⟨fun s => ih.1 s.truncate, fun s => ih.2 fun j P p hp => s j (up P) p ((Tree.parentNode_embed ..).trans hp)⟩

private theorem freeLeaf {t : RatchetTree} :
    (t.tree.Sound C → t.freeLeaf.1.tree.Sound C) ∧ (t.tree.Sorted → t.freeLeaf.1.tree.Sorted) := by
  rcases t.freeLeaf_spec.2.2 with e | ⟨e, -⟩ <;> rw [e]
  · exact ⟨id, id⟩
  · refine ⟨(·.extend), fun s j P p hp => ?_⟩
    obtain ⟨Q, -, hq⟩ := parentNode_extend hp
    exact s j Q p hq

/-! ## Proposals -/

private theorem good_add {x : Add} {t : RatchetTree} {s : Tree t.freeLeaf.1.d} {n : uint32}
    (h : x.apply t = some (⟨s⟩, n)) (old : t.freeLeaf.1.tree.Sound C) {P : Place _ (j + 1)}
    (above : ⟨t.freeLeaf.2⟩ ∈ P.subtree) {q} (hq : s.parentNode P = some q) : Good C s P q := by
  have osth {S : Place _ j} (hS : ⟨S⟩ ∈ P.subtree) {p} (hp) :=
    original_sibling_tree_hash_add C h old.below (Q := P) (S := S) hS (P := p) hp hq
  obtain ⟨_, e, index, leaves, parents⟩ := Add.apply_spec h
  cases e
  have blank := t.freeLeaf_spec.1
  generalize t.freeLeaf.1.tree = t₀ at *
  generalize t.freeLeaf.2 = L at *
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (((parents j P).trans (if_yes above ..)).symm.trans hq)
  have good := sound_iff.1 old j P p hp
  have new {M : Leaf _} : M.index = n.toNat ↔ M = L :=
    ⟨fun e => Place.index_injective (e.trans index), (· ▸ index.symm)⟩
  have unmerged (r : ParentNode) (y) : y ∈ ((r.addUnmerged n).unmerged_leaves.filterMap (Place.leaf _)).map
      AnyPlace.mk ↔ y ∈ (r.unmerged_leaves.filterMap (Place.leaf _)).map AnyPlace.mk ∨ y = ⟨L⟩ := by
    simp only [mem_unmerged, ParentNode.mem_addUnmerged, or_and_right, exists_or, exists_eq_left, new, and_or_left]
    rw [or_comm]; simp
  have resolution {k} (z : Place _ k) (y) : y ∈ s.resolution z ↔ y ∈ t₀.resolution z ∨ y = ⟨L⟩ ∧ ⟨L⟩ ∈ z.subtree := by
    induction k with
    | zero =>
      by_cases e : z = L
      · simp [Tree.resolution, leaves, e, blank, Place.self_mem_subtree]
      · simp [Tree.resolution, leaves, e, Place.subtree, Ne.symm e]
    | succ k ih =>
      rw [Tree.resolution, Tree.resolution, parents]
      by_cases a : ⟨L⟩ ∈ z.subtree <;> cases t₀.parentNode z <;>
        simp only [a, ↓reduceIte, Option.map_none, Option.map_some, List.mem_append, List.mem_cons, ih, unmerged]
      · have := Place.mem_subtree_succ.1 a; grind
      · grind
      · have := mt Place.mem_subtree_succ.2 a; grind
      · grind
  have link {C' S : Place _ j} (hS : ⟨S⟩ ∈ P.subtree) : Link C t₀ p C' S → Link C s (p.addUnmerged n) C' S := by
    rintro ⟨D, v⟩
    have ne : D ≠ ⟨L⟩ := by rintro rfl; simpa [Tree.encryption_key, blank] using (link_below v).2
    have hash : s.parent_hash D = t₀.parent_hash D := by
      obtain ⟨D⟩ := D
      rename_i i
      cases i
      · simp only [Tree.parent_hash, leaves, if_no (show D ≠ L by rintro rfl; exact ne rfl)]
      · simp only [Tree.parent_hash, parents]
        split
        · cases t₀.parentNode D <;> rfl
        · rfl
    refine ⟨D, ?_⟩
    rw [validLink_eq_some] at v ⊢
    simp only [resolution, unmerged, hash, parentHash, osth hS hp]
    exact ⟨.inl v.1, v.2.1, fun y => by have := v.2.2.1 y; grind, v.2.2.2⟩
  refine ⟨fun m hm => ?_, fun i Q M a b r hr m hm e => ?_, good.link.imp (link ?_) (link ?_)⟩
  · rcases ParentNode.mem_addUnmerged.1 hm with rfl | hm
    · exact ⟨L, index.symm, by simp [leaves], above⟩
    · exact (good.below m hm).imp fun M ⟨a, b, c⟩ => ⟨a, by rw [leaves]; split <;> simp [b], c⟩
  · rw [Option.mem_def, parents] at hr
    rcases ParentNode.mem_addUnmerged.1 hm with rfl | hm
    · cases new.1 e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ((if_yes a ..).symm.trans hr)
      exact ParentNode.mem_addUnmerged.2 (.inl rfl)
    · split at hr
      · obtain ⟨r, old, rfl⟩ := Option.map_eq_some_iff.1 hr
        exact ParentNode.mem_addUnmerged.2 (.inr (good.between i Q M a b r old m hm e))
      · exact good.between i Q M a b r hr m hm e
  all_goals simp [Place.mem_subtree_succ, Place.self_mem_subtree]

/-- 12.1.1. -/
theorem Add.sound {x : Add} {t t' : RatchetTree} {n : uint32} (h : x.apply t = some (t', n)) (s : t.tree.Sound C) :
    t'.tree.Sound C ∧ (t.tree.Sorted → t'.tree.Sorted) := by
  have free := freeLeaf.1 s
  refine ⟨?_, fun o => Add.sorted h free.below ((freeLeaf (C := C)).2 o)⟩
  obtain ⟨_, rfl, -, leaves, parents⟩ := Add.apply_spec h
  exact sound_of_path (L := t.freeLeaf.2) free (by simp +contextual [leaves]) (by simp +contextual [parents])
    fun j Q a q hq => good_add h free a hq

/-- 12.1.2. -/
theorem Update.sound {x : Update} {n} {t t' : RatchetTree} (h : x.apply n t = some t') (s : t.tree.Sound C) :
    t'.tree.Sound C ∧ (t.tree.Sorted → t'.tree.Sorted) := by
  simp only [Update.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h
  exact ⟨(reset ..).1 s, (reset (C := C) ..).2⟩

/-- 12.1.3. -/
theorem Remove.sound {x : Remove} {t t' : RatchetTree} (h : x.apply t = some t') (s : t.tree.Sound C) :
    t'.tree.Sound C ∧ (t.tree.Sorted → t'.tree.Sorted) := by
  simp only [Remove.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h
  exact ⟨truncateAll.1 ((reset ..).1 s), fun o => (truncateAll (C := C)).2 ((reset (C := C) ..).2 o)⟩

private theorem forIn_keeps {α β : Type} {I : β → Prop} {f : α → β → Option (ForInStep β)}
    {l : List α} (step : ∀ a ∈ l, ∀ b r, f a b = some r → I b → I r.value) {b r} (h : forIn l b f = some r) (i : I b) :
    I r := by
  induction l generalizing b with
  | nil => cases h; exact i
  | cons a l ih =>
    simp only [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_ | _, e, h⟩ := h
    · cases h; exact step _ (.head _) _ _ e i
    · exact ih (fun a ha => step a (.tail _ ha)) h (step _ (.head _) _ _ e i)

private theorem apply_keeps {I : RatchetTree → Prop} {list : Proposals} {g : Group} {t extensions added}
    (add : ∀ (x : Add) t t' n, x.apply t = some (t', n) → I t → I t')
    (update : ∀ (x : Update) n t t', x.apply n t = some t' → I t → I t')
    (remove : ∀ x ∈ list.ofType .remove, ∀ t t', x.2.apply t = some t' → I t → I t')
    (h : list.apply g = some (t, extensions, added)) (i : I g.ratchet_tree) : I t := by
  simp only [Proposals.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, -, t₁, h₁, t₂, h₂, r, h₃, rfl, -⟩ := h
  refine forIn_keeps (I := (I ·.1)) ?_ h₃ (forIn_keeps (I := I) ?_ h₂ (forIn_keeps (I := I) ?_ h₁ i)) <;>
    simp only [Option.bind_eq_some_iff, Option.some.injEq]
  · rintro _ - _ _ ⟨_, h, rfl⟩; exact add _ _ _ _ h
  · rintro _ a _ _ ⟨_, h, rfl⟩; exact remove _ a _ _ h
  · rintro _ - _ _ ⟨_, -, _, h, rfl⟩; exact update _ _ _ _ h

/-- 12.3. -/
theorem Proposals.sound {list : Proposals} {g : Group} {t extensions added}
    (h : list.apply g = some (t, extensions, added)) (s : g.ratchet_tree.tree.Sound C) :
    t.tree.Sound C ∧ (g.ratchet_tree.tree.Sorted → t.tree.Sorted) :=
  apply_keeps (I := fun t => t.tree.Sound C ∧ (g.ratchet_tree.tree.Sorted → t.tree.Sorted))
    (fun _ _ _ _ h ⟨a, b⟩ => ⟨(Add.sound h a).1, (Add.sound h a).2 ∘ b⟩)
    (fun _ _ _ _ h ⟨a, b⟩ => ⟨(Update.sound h a).1, (Update.sound h a).2 ∘ b⟩)
    (fun _ _ _ _ h ⟨a, b⟩ => ⟨(Remove.sound h a).1, (Remove.sound h a).2 ∘ b⟩) h ⟨s, id⟩

private theorem root_freeLeaf {t : RatchetTree} (r : t.tree.PermittedRoot) : t.freeLeaf.1.tree.PermittedRoot := by
  rcases t.freeLeaf_spec.2.2 with e | ⟨e, -⟩ <;> rw [e]
  · exact r
  · simp [Tree.extend, Tree.PermittedRoot]

/-- Only a Remove can make another node the root, and it requires a path. -/
private theorem root_apply {list : Proposals} {g : Group} {t extensions added sender x}
    (h : list.apply g = some (t, extensions, added)) (h' : committerLeaf t sender = some x) (free : ¬list.pathRequired)
    (r : g.ratchet_tree.tree.PermittedRoot) : x.1.tree.PermittedRoot := by
  have : t.tree.PermittedRoot := by
    refine apply_keeps (I := (·.tree.PermittedRoot)) (fun x t t' n h i => ?_) (fun _ _ _ _ h i => ?_)
      (fun x a => ?_) h r
    · obtain ⟨_, rfl, -, -, parents⟩ := Add.apply_spec h
      refine permittedRoot_iff.2 fun j P e p hp => ?_
      have := permittedRoot_iff.1 (root_freeLeaf i) j P e
      rw [Option.mem_def, parents] at hp
      split at hp
      · obtain ⟨q, old, rfl⟩ := Option.map_eq_some_iff.1 hp
        exact this q old
      · exact this p hp
    · simp only [Update.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      refine permittedRoot_iff.2 fun j P e p hp => permittedRoot_iff.1 i j P e p ?_
      simp only [Option.mem_def, Tree.parentNode_blankDirectPath, Tree.parentNode_setLeaf] at hp ⊢
      grind
    · obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 a
      exact absurd ((pathRequired_iff list).2 (.inr ⟨y, hy, by split at e; split at e <;> simp_all⟩)) free
  rcases sender with ⟨_ | _ | _ | _, _⟩ <;> simp [committerLeaf, Option.bind_eq_some_iff] at h'
  · obtain ⟨_, _, -, rfl⟩ := h'; exact this
  · exact h' ▸ root_freeLeaf this

/-! ## Commits -/

/-- 12.4.1, 12.4.2. -/
theorem sound_committerLeaf {t : RatchetTree} {sender x} (h : committerLeaf t sender = some x) (s : t.tree.Sound C) :
    x.1.tree.Sound C ∧ (t.tree.Sorted → x.1.tree.Sorted) := by
  rcases sender with ⟨_ | _ | _ | _, _⟩ <;> simp [committerLeaf, Option.bind_eq_some_iff] at h
  · obtain ⟨_, _, -, rfl⟩ := h; exact ⟨s, id⟩
  · exact h ▸ ⟨freeLeaf.1 s, (freeLeaf (C := C)).2⟩

private theorem Linked.merged {t : Tree d} {l below} (h : Linked C t l below) :
    ∀ x ∈ l, ∀ q ∈ t.parentNode x.1.node, q.unmerged_leaves = [] := by
  induction l generalizing below with
  | nil => simp
  | cons x l ih => obtain ⟨_, _, a, -, -, rest⟩ := h; simpa [a] using ih rest

private theorem parentNode_merge {t t' : Tree d} {sender path} (h : mergeUpdatePath C t sender path = some t') (j)
    (Q : Place d (j + 1)) (a : ⟨sender⟩ ∉ Q.subtree) : t'.parentNode Q = t.parentNode Q := by
  obtain ⟨_, _, e, -, rfl⟩ := merge_spec h
  rw [Tree.parentNode_setLeaf, (setDirectPath_spec C e).2.2.2, if_no a]
  simp only [List.mem_map, not_exists, not_and]
  rintro ⟨P, _⟩ hy ⟨⟩
  exact a (on_path (List.mem_filter.1 hy).1)

/-- 7.5, 7.9.2. -/
theorem sound_merge {t t' : Tree d} {sender path} (h : mergeUpdatePath C t sender path = some t') (s : t.Sound C) :
    t'.Sound C ∧ (t.Sorted → t'.Sorted) := by
  have on j (Q : Place d (j + 1)) (a : ⟨sender⟩ ∈ Q.subtree) q (hq : t'.parentNode Q = some q) :
      q.unmerged_leaves = [] ∧ ParentHashValid C t' ⟨Q⟩ := by
    obtain ⟨⟨P, S⟩, hx, e⟩ := List.mem_map.1 (Place.mem_directPath.2 ⟨a, by omega⟩)
    cases e
    have hx : ⟨P, S⟩ ∈ t.filteredDirectPath sender := by
      by_contra out; simp [blank_merge h hx out] at hq
    refine ⟨?_, parentHashValid_merge h _ hx⟩
    obtain ⟨_, -, length, linked⟩ := linked_merge h
    rw [← List.map_fst_zip (l₁ := t.filteredDirectPath sender) (l₂ := path.nodes.map (·.encryption_key))
      (by simp [length])] at hx
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hx
    exact Linked.merged linked x hx q (e.symm ▸ hq)
  have off := parentNode_merge h
  refine ⟨sound_of_path s (by simp +contextual [leafNode_merge h]) off fun j Q a q hq => ?_, fun o j Q q hq => ?_⟩
  · have := on j Q a q hq
    exact ⟨by simp [this.1], by simp [this.1], 
      link_of_valid this.2 ((t'.hashedNode_eq (permittedRoot_merge h) Q).trans hq)⟩
  · by_cases a : ⟨sender⟩ ∈ Q.subtree
    · simp [(on j Q a q hq).1]
    · exact o j Q q (off j Q a ▸ hq)

/-- 11. -/
theorem sound_createGroup {leaf_node key group_id extensions secret} {m : Member C}
    (h : createGroup C leaf_node key group_id extensions secret = some m) :
    m.ratchet_tree.tree.Sound C ∧ m.ratchet_tree.tree.Sorted := by
  simp only [createGroup, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  have none j (P : Place 0 (j + 1)) : False := by simpa using Place.level_le P.mem_subtree_root
  exact ⟨sound_iff.2 fun j P => (none j P).elim, fun j P => (none j P).elim⟩

/-- 12.4.2. -/
theorem sound_processCommit {old new : Member C} {x received operation psks}
    (h : processCommit C old x received operation psks = some new) (s : old.ratchet_tree.tree.Sound C) :
    new.ratchet_tree.tree.Sound C ∧ (old.ratchet_tree.tree.Sorted → new.ratchet_tree.tree.Sorted) := by
  unfold processCommit at h
  split at h; swap; · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, a, _, b, _, -, _, c, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  have a := Proposals.sound a s
  have b := sound_committerLeaf b a.1
  unfold processPath at c
  split at c <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at c
  · obtain ⟨_, -, _, -, _, c, _, -, _, -, _, -, rfl⟩ := c
    exact ⟨(sound_merge c b.1).1, (sound_merge c b.1).2 ∘ b.2 ∘ a.2⟩
  · obtain ⟨_, -, rfl⟩ := c
    exact ⟨b.1, b.2 ∘ a.2⟩

/-- 7.5, 12.4.2: the root keeps a zero-length parent hash. -/
theorem permittedRoot_processCommit {old new : Member C} {x received operation psks}
    (h : processCommit C old x received operation psks = some new) (r : old.ratchet_tree.tree.PermittedRoot) :
    new.ratchet_tree.tree.PermittedRoot := by
  unfold processCommit at h
  split at h; swap; · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, a, _, b, _, -, _, c, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  unfold processPath at c
  split at c <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    guard_eq_some] at c
  · obtain ⟨_, -, _, -, _, c, _, -, _, -, _, -, rfl⟩ := c
    exact permittedRoot_merge c
  · obtain ⟨_, c, rfl⟩ := c
    exact root_apply a b c r

private theorem createCommit_spec {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added}
    (h : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node wire_format data now
      random).Returns (x, sent, added)) :
    (old.ratchet_tree.tree.Sound C →
      sent.ratchet_tree.tree.Sound C ∧ (old.ratchet_tree.tree.Sorted → sent.ratchet_tree.tree.Sorted)) ∧
    (old.ratchet_tree.tree.PermittedRoot → sent.ratchet_tree.tree.PermittedRoot) ∧
    (treeHash C sent.ratchet_tree.tree .root).map (·.toList) = some sent.context.tree_hash ∧
    sent.ratchet_tree.tree.validateLeaves C sent.context = some () := by
  simp only [createCommit, returns_bind, returns_lift, returns_pure, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, a, _, b, _, c, _, -, _, -, _, -, _, -, _, next, _, -, _, -, _, -, -, rfl, -⟩ := h
  have a' := @Proposals.sound C _ _ _ _ _ a
  have b' := @sound_committerLeaf C _ _ _ b
  rw [← and_assoc]
  refine ⟨?_, (nextEpoch_spec next).1.2.2.2⟩
  rcases leaf_node with _ | ⟨_, _⟩ <;>
    simp only [createPath, returns_bind, returns_lift, returns_pure, guard_eq_some] at c
  · obtain ⟨_, c, rfl⟩ := c
    exact ⟨fun s => ⟨(b' (a' s).1).1, (b' (a' s).1).2 ∘ (a' s).2⟩, root_apply a b c⟩
  · obtain ⟨_, -, _, update, _, -, _, encrypt, rfl⟩ := c
    have c := mergeUpdatePath_updateDirectPath update encrypt
    exact ⟨fun s => have := sound_merge c (b' (a' s).1).1; ⟨this.1, this.2 ∘ (b' (a' s).1).2 ∘ (a' s).2⟩,
      fun _ => permittedRoot_merge c⟩

/-- 12.4.1. -/
theorem sound_createCommit {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added}
    (h : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node wire_format data now
      random).Returns (x, sent, added)) (s : old.ratchet_tree.tree.Sound C) :
    sent.ratchet_tree.tree.Sound C ∧ (old.ratchet_tree.tree.Sorted → sent.ratchet_tree.tree.Sorted) :=
  (createCommit_spec h).1 s

/-- 7.5, 12.4.1. -/
theorem permittedRoot_createCommit {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added}
    (h : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node wire_format data now
      random).Returns (x, sent, added)) (r : old.ratchet_tree.tree.PermittedRoot) :
    sent.ratchet_tree.tree.PermittedRoot :=
  (createCommit_spec h).2.1 r

/-! ## The checks of a new member -/

/-- 12.4.3.1: the encryption key in a parent node does not appear in any other node. -/
def Tree.KeysApart (t : Tree d) : Prop :=
  ∀ j (P : Place d (j + 1)), ∀ p ∈ t.parentNode P, ∀ x, x ≠ ⟨P⟩ → t.encryption_key x ≠ some p.encryption_key

variable (C) in
/-- 7.9.2: no node has valid links below both children, which would need a cycle of hashes. -/
def Tree.OneSided (t : Tree d) : Prop := ∀ j (P : Place d (j + 1)), ∀ p ∈ t.hashedNode P, ∀ D D',
  validLink C t D p P.left P.right = none ∨ validLink C t D' p P.right P.left = none

private theorem all_parents {I : {j : Nat} → Place d (j + 1) → Prop} {f : {k : Nat} → Place d k → Option Unit}
    (leaf : ∀ L : Leaf d, f L = some ())
    (parent : ∀ k (P : Place d (k + 1)), f P = some () ↔ I P ∧ f P.left = some () ∧ f P.right = some ()) :
    f .root = some () ↔ ∀ j (P : Place d (j + 1)), I P := by
  have all {k} (x : Place d k) : f x = some () ↔ ∀ j (P : Place d (j + 1)), ⟨P⟩ ∈ x.subtree → I P := by
    induction k with
    | zero => simpa [leaf] using fun j P h => nomatch Place.level_le h
    | succ k ih =>
      simp only [parent, ih, Place.mem_subtree_succ, or_imp, forall_and]
      exact ⟨fun ⟨a, b, c⟩ => ⟨b, fun _ _ e => by cases e; exact a, c⟩, fun ⟨a, b, c⟩ => ⟨b _ _ rfl, a, c⟩⟩
  simp [all, Place.mem_subtree_root]

private theorem mem_between {y : Place d k} {P : Place d (j + 1)} (h : ⟨y⟩ ∈ P.subtree) (le : k ≤ j) {x : Step d} :
    x ∈ y.steps.takeWhile (fun x => AnyPlace.mk x.node ≠ ⟨P⟩) ↔ x ∈ y.steps ∧ x.k < j := by
  induction y with
  | root => have := Place.level_le P.mem_subtree_root; omega
  | @left k Q ih | @right k Q ih =>
    have hQ := (Place.parent_mem (y := Q) (by first | exact .inl h | exact .inr h)).resolve_left (by omega)
    by_cases e : k = j
    · subst e
      have := (Place.steps_pairwise Q).2 x
      simp [Place.steps, Place.eq_of_mem hQ] at this ⊢
      grind
    · have ne : AnyPlace.mk Q ≠ ⟨P⟩ := fun h => e (by injection h; omega)
      simp only [Place.steps, List.takeWhile_cons, ne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.mem_cons] at ih ⊢
      rw [ih hQ (by omega)]
      grind

private theorem forIn_unit {α : Type} {l : List α} {f : α → PUnit → Option (ForInStep PUnit)} {p : α → Prop}
    (h : ∀ a r, f a ⟨⟩ = some r ↔ p a ∧ r = .yield ⟨⟩) {u} : forIn l ⟨⟩ f = some u ↔ ∀ a ∈ l, p a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Option.bind_eq_some_iff, h, ih]

/-- 12.4.3.1. -/
theorem verifyParentNodes_iff {t : Tree d} :
    verifyParentNodes t .root = some () ↔ t.UnmergedBelow ∧ t.UnmergedBetween ∧ t.KeysApart := by
  rw [all_parents (f := verifyParentNodes t) (I := fun P => ∀ p ∈ t.parentNode P, (∀ n ∈ p.unmerged_leaves,
    ∃ L x, t.member n = some (L, x) ∧ L ∈ P.leaves ∧ ∀ x ∈ L.steps.takeWhile fun x => AnyPlace.mk x.node ≠ ⟨P⟩,
      ∀ q ∈ t.parentNode x.node, n ∈ q.unmerged_leaves) ∧
    ∀ x ∈ Place.subtree .root, x ≠ ⟨P⟩ → t.encryption_key x ≠ some p.encryption_key) (fun _ => rfl) fun k P => ?_]
  · simp only [Place.mem_leaves]
    refine ⟨fun h => ⟨fun j P p hp n hn => ?_, fun i j P Q L a b p hp q hq n hn e => ?_,
      fun j P p hp x => (h j P p hp).2 x x.place.mem_subtree_root⟩, fun ⟨u, v, w⟩ j P p hp =>
        ⟨fun n hn => ?_, fun x _ => w j P p hp x⟩⟩
    · obtain ⟨L, x, a, b, -⟩ := (h j P p hp).1 n hn
      exact ⟨L, x, a, b⟩
    · obtain ⟨M, _, c, below, f⟩ := (h j P p hp).1 n hn
      cases Place.index_injective ((t.member_eq_some.1 c).1.trans e.symm)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ (Place.level_le b)) with lt | rfl
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 (Place.mem_directPath.2 ⟨a, by omega⟩)
        obtain ⟨R, _⟩ := x
        cases e
        exact f _ ((mem_between below (by omega)).2 ⟨hx, lt⟩) q hq
      · cases Place.eq_of_mem b
        cases hp.symm.trans hq
        exact hn
    · obtain ⟨L, x, a, b⟩ := u j P p hp n hn
      refine ⟨L, x, a, b, fun y hy q hq => ?_⟩
      obtain ⟨hy, lt⟩ := (mem_between b (by omega)).1 hy
      exact v _ j P y.node L (on_path hy) (comparable (on_path hy) b (by omega)) p hp q hq n hn (t.member_eq_some.1 a).1
  · rw [verifyParentNodes]
    cases t.parentNode P with
    | none => simp [Option.bind_eq_some_iff, exists_unit]
    | some p =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_unit, Option.mem_def,
        Option.some.injEq, forall_eq', and_assoc]
      refine and_congr (forIn_unit fun n r => ?_) .rfl
      simp only [Option.bind_eq_some_iff, guard_eq_some, exists_unit, Option.pure_def, Option.some.injEq, Prod.exists]
      grind

/-- 7.9.2: the check "top down" accepts exactly if every non-blank parent node can be chained back to a leaf and has
valid links on one side only. -/
theorem verifyParentHashes_iff {t : Tree d} : verifyParentHashes C t .root = some () ↔
    (∀ j (P : Place d (j + 1)), (t.parentNode P).isSome → ParentHashValid C t ⟨P⟩) ∧ t.OneSided C := by
  have parts := all_parents (f := verifyParentHashes C t) (I := fun P => (t.parentNode P).isSome →
    P.subtree.countP (validWithRespectTo C t · P |>.isSome) = 1) (fun _ => rfl) fun k P => by
      rw [verifyParentHashes]
      split <;> simp [Option.bind_eq_some_iff, exists_unit, *]
  have count {j} (P : Place d (j + 1)) : P.subtree.countP (validWithRespectTo C t · P |>.isSome) = 1 ↔
      ∃ D, ∀ y, (validWithRespectTo C t y P).isSome ↔ y = D := by
    have nodup : P.subtree.Nodup := .of_map _ (P.position_subtree ▸ List.nodup_range')
    have mem {y} (h : (validWithRespectTo C t y P).isSome) : y ∈ P.subtree := by
      obtain ⟨_, -, h | h⟩ := valid_iff.1 h <;> simp [Place.mem_subtree_succ, (link_below h).1]
    rw [List.countP_eq_length_filter, List.length_eq_one_iff]
    refine exists_congr fun D => ⟨fun e y => ?_, fun e => ?_⟩
    · rw [← List.mem_singleton (b := D), ← e, List.mem_filter]; exact ⟨fun h => ⟨mem h, h⟩, (·.2)⟩
    · exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup.filter _) (by simp)).2 fun y => by
        rw [List.mem_singleton, ← e, List.mem_filter]; exact ⟨(·.2), fun h => ⟨mem h, h⟩⟩)
  refine ⟨fun h => ⟨fun j => parentHashValid_of_verify C (by simp [h]), fun j P p hp D D' => ?_⟩,
    fun ⟨valid, one⟩ => parts.2 fun j P hP => (count P).2 ?_⟩
  · obtain ⟨E, e⟩ := (count P).1 (parts.1 h j P (by simp [← full, Option.mem_def.1 hp]))
    by_contra! both
    obtain ⟨⟨_, a⟩, _, b⟩ := both.imp Option.ne_none_iff_exists'.1 Option.ne_none_iff_exists'.1
    cases ((e D).1 (valid_iff.2 ⟨p, hp, .inl a⟩)).trans ((e D').1 (valid_iff.2 ⟨p, hp, .inr b⟩)).symm
    exact Place.not_both (link_below a).1 (link_below b).1
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((full P).trans hP)
    have := one j P p hp
    rcases link_of_valid (valid j P hP) hp with ⟨D, v⟩ | ⟨D, v⟩ <;>
      refine ⟨D, fun y => ⟨fun h => ?_, (· ▸ valid_iff.2 ⟨p, hp, by simp [v]⟩)⟩⟩ <;>
      obtain ⟨_, hq, w | w⟩ := valid_iff.1 h <;> cases hp.symm.trans hq
    · exact validLink_unique C (Option.isSome_iff_exists.2 ⟨_, w⟩) (Option.isSome_iff_exists.2 ⟨_, v⟩)
    · simpa [v, w] using this D y
    · simpa [v, w] using this y D
    · exact validLink_unique C (Option.isSome_iff_exists.2 ⟨_, w⟩) (Option.isSome_iff_exists.2 ⟨_, v⟩)

/-- What a valid parent hash says about the places of the two nodes. -/
private theorem valid_below {t : Tree d} {D : Place d i} {P : Place d (j + 1)}
    (h : (validWithRespectTo C t ⟨D⟩ P).isSome) :
    i ≤ j ∧ ⟨D⟩ ∈ P.subtree ∧ (t.encryption_key ⟨D⟩).isSome ∧ (t.encryption_key ⟨P⟩).isSome := by
  obtain ⟨p, hp, v | v⟩ := valid_iff.1 h <;>
    exact ⟨Place.level_le (link_below v).1, by simp [Place.mem_subtree_succ, (link_below v).1], (link_below v).2,
      by simp [Tree.encryption_key, ← full, Option.mem_def.1 hp]⟩

/-- The parent hash in a node is valid with respect to at most one node. -/
private theorem valid_once {t : Tree d} {D : AnyPlace d} {P : Place d (j + 1)} {Q : Place d (k + 1)}
    (a : (validWithRespectTo C t D P).isSome) (b : (validWithRespectTo C t D Q).isSome) : AnyPlace.mk P = ⟨Q⟩ := by
  wlog le : j ≤ k generalizing j k
  · exact (this b a (by omega)).symm
  obtain ⟨low, a, -, nonblank⟩ := valid_below (D := D.place) a
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · obtain ⟨q, -, v | v⟩ := valid_iff.1 b <;>
    · obtain ⟨-, below, rest, -⟩ := (validLink_eq_some C).1 v
      obtain ⟨r, hr, -, up⟩ := t.resolution_covers (comparable a below lt) nonblank
      have := Place.level_le (P := r.place) up
      by_cases e : r = D
      · subst e; omega
      · obtain ⟨L, -, rfl⟩ := List.mem_map.1 ((rest r).2 ⟨hr, e⟩).1
        cases this
  · rw [Place.ancestor_unique (y := D.place) a (valid_below (D := D.place) b).2.1]

/-- A chain has the nodes with respect to which its start or one of its nodes is valid. -/
private theorem mem_chain {t : Tree d} {x : Place d k} {D y : AnyPlace d} (below : D ∈ x.subtree)
    (start : ∀ j (P : Place d (j + 1)), (validWithRespectTo C t D P).isSome → k ≤ j) :
    y ∈ BottomUp.chain C t D x.steps ↔ ∃ E ∈ D :: BottomUp.chain C t D x.steps, ∃ j, ∃ P : Place d (j + 1),
      y = ⟨P⟩ ∧ (validWithRespectTo C t E P).isSome := by
  induction x generalizing D with
  | root =>
    simp only [Place.steps, BottomUp.chain, List.not_mem_nil, List.mem_singleton, exists_eq_left, false_iff]
    rintro ⟨j, P, -, v⟩
    have := start j P v
    have := Place.level_le P.mem_subtree_root
    omega
  | @left k Q ih | @right k Q ih =>
    simp only [Place.steps, BottomUp.chain]
    split
    next v =>
      rw [List.mem_cons, ih Q.self_mem_subtree fun j P w => (valid_below w).1]
      simp only [List.exists_mem_cons_iff (a := D)]
      exact or_congr_left ⟨fun e => ⟨_, Q, e, v⟩, fun ⟨_, _, e, w⟩ => e.trans (valid_once w v)⟩
    next v =>
      have below : D ∈ Q.subtree := by simp [Place.mem_subtree_succ, below]
      refine ih below fun j P w => Nat.lt_of_le_of_ne (start j P w) ?_
      rintro rfl
      exact v (Place.ancestor_unique (y := D.place) (valid_below (D := D.place) w).2.1 below ▸ w)

/-- 7.9.2: the checks "bottom up" and "top down" agree. -/
theorem BottomUp.verifyParentHashes_eq {t : Tree d} :
    BottomUp.verifyParentHashes C t = Rfc9420.verifyParentHashes C t .root := by
  let Covers (L : Leaf d) (y : AnyPlace d) := y ∈ ⟨L⟩ :: chain C t ⟨L⟩ L.steps
  have step (L) {j} (P : Place d (j + 1)) : Covers L ⟨P⟩ ↔ ∃ E, Covers L E ∧ (validWithRespectTo C t E P).isSome := by
    refine List.mem_cons.trans ((or_iff_right (by simp)).trans ((mem_chain L.self_mem_subtree (by simp)).trans ?_))
    exact exists_congr fun E => and_congr_right fun _ => ⟨fun ⟨_, _, e, v⟩ => by cases e; exact v, (⟨_, _, rfl, ·⟩)⟩
  have base (L M : Leaf d) : Covers L ⟨M⟩ ↔ L = M := by
    refine List.mem_cons.trans ((or_iff_left fun h => ?_).trans (by simp [eq_comm]))
    obtain ⟨_, -, _, _, ⟨⟩, -⟩ := (mem_chain L.self_mem_subtree (by simp)).1 h
  have sound (L) {k} (y : Place d k) (h : Covers L ⟨y⟩) : ParentHashValid C t ⟨y⟩ ∧ ⟨L⟩ ∈ y.subtree := by
    induction k using Nat.strongRecOn with | _ k ih =>
    cases k with
    | zero => cases (base L y).1 h; exact ⟨.leaf _, L.self_mem_subtree⟩
    | succ j =>
      obtain ⟨⟨E⟩, c, v⟩ := (step L y).1 h
      have := ih _ (Nat.lt_succ_of_le (valid_below v).1) E c
      exact ⟨.link this.1 v, Place.subtree_trans this.2 (valid_below v).2.1⟩
  have count (y : AnyPlace d) (h : y.k ≠ 0) :
      (Place.leaves .root).countP (fun L => y ∈ chain C t ⟨L⟩ L.steps) = 1 ↔ ∃! L, Covers L y := by
    have nodup : (Place.leaves (.root : Place d d)).Nodup :=
      .of_map _ (Place.index_leaves _ ▸ List.nodup_range')
    have covers (L) : Covers L y ↔ y ∈ chain C t ⟨L⟩ L.steps :=
      List.mem_cons.trans (or_iff_right (by rintro rfl; exact h rfl))
    rw [List.countP_eq_length_filter, List.length_eq_one_iff]
    refine exists_congr fun L => ⟨fun e => ?_, fun e => ?_⟩
    · have (M : Leaf d) : Covers M y ↔ M = L := by
        simp [← List.mem_singleton (b := L), ← e, covers, Place.mem_leaves, Place.mem_subtree_root]
      simp [this]
    · exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup.filter _) (by simp)).2 fun M => by
        simpa [← covers, Place.mem_leaves, Place.mem_subtree_root] using ⟨e.2 M, (· ▸ e.1)⟩)
  refine Option.ext fun ⟨⟩ => guard_eq_some.trans (Iff.trans ⟨fun h => ?_, fun ⟨valid, one⟩ y _ => ?_⟩
    verifyParentHashes_iff.symm)
  · have covered {k} (y : Place d k) (hy : (t.encryption_key ⟨y⟩).isSome) : ∃! L, Covers L ⟨y⟩ := by
      cases k with
      | zero => simp [base]
      | succ j => exact (count _ (by simp)).1 (h _ y.mem_subtree_root (by simp) hy)
    refine ⟨fun j P hP => ?_, fun j P p hp ⟨D⟩ ⟨D'⟩ => ?_⟩
    · obtain ⟨L, c, -⟩ := covered P (by simpa [Tree.encryption_key] using hP)
      exact (sound L P c).1
    · by_contra! both
      obtain ⟨⟨_, a⟩, _, b⟩ := both.imp Option.ne_none_iff_exists'.1 Option.ne_none_iff_exists'.1
      obtain ⟨L, c, -⟩ := covered D (link_below a).2
      obtain ⟨M, e, -⟩ := covered D' (link_below b).2
      cases (covered P (by simp [Tree.encryption_key, ← full, Option.mem_def.1 hp])).unique
        ((step L P).2 ⟨_, c, valid_iff.2 ⟨p, hp, .inl a⟩⟩) ((step M P).2 ⟨_, e, valid_iff.2 ⟨p, hp, .inr b⟩⟩)
      exact Place.not_both (Place.subtree_trans (sound L D c).2 (link_below a).1)
        (Place.subtree_trans (sound L D' e).2 (link_below b).1)
  · have covered {k} (y : Place d k) (hy : (t.encryption_key ⟨y⟩).isSome) : ∃! L, Covers L ⟨y⟩ := by
      induction k using Nat.strongRecOn with | _ k ih =>
      cases k with
      | zero => simp [base]
      | succ j =>
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((full y).trans (by simpa [Tree.encryption_key] using hy))
        have only {E E'} (a : (validWithRespectTo C t E y).isSome) (b : (validWithRespectTo C t E' y).isSome) :
            E = E' := by
          obtain ⟨_, ha, v | v⟩ := valid_iff.1 a <;> obtain ⟨_, hb, w | w⟩ := valid_iff.1 b <;>
            cases hp.symm.trans ha <;> cases hp.symm.trans hb
          · exact validLink_unique C (Option.isSome_iff_exists.2 ⟨_, v⟩) (Option.isSome_iff_exists.2 ⟨_, w⟩)
          · simpa [v, w] using one j y p hp E E'
          · simpa [v, w] using one j y p hp E' E
          · exact validLink_unique C (Option.isSome_iff_exists.2 ⟨_, v⟩) (Option.isSome_iff_exists.2 ⟨_, w⟩)
        obtain ⟨⟨D⟩, v⟩ : ∃ D, (validWithRespectTo C t D y).isSome :=
          (link_of_valid (valid j y (by simp [← full, hp])) hp).elim (·.imp fun _ v => valid_iff.2 ⟨p, hp, .inl v⟩)
            (·.imp fun _ v => valid_iff.2 ⟨p, hp, .inr v⟩)
        obtain ⟨L, c, u⟩ := ih _ (Nat.lt_succ_of_le (valid_below v).1) D (valid_below v).2.2.1
        exact ⟨L, (step L y).2 ⟨_, c, v⟩, fun M h => by obtain ⟨E, e, w⟩ := (step M y).1 h; exact u M (only w v ▸ e)⟩
    exact fun h hy => (count y h).2 (covered y.place hy)

/-- 12.4.3.1: what the integrity of the ratchet tree consists of. -/
theorem verifyTree_iff {t : Tree d} {context} : verifyTree C context t = some () ↔
    (treeHash C t .root).map (·.toList) = some context.tree_hash ∧ t.validateLeaves C context = some () ∧
    (t.UnmergedBelow ∧ t.UnmergedBetween ∧
      ∀ j (P : Place d (j + 1)), (t.parentNode P).isSome → ParentHashValid C t ⟨P⟩) ∧ t.KeysApart ∧ t.OneSided C := by
  simp only [verifyTree, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_unit,
    verifyParentHashes_iff, verifyParentNodes_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, a, b, ⟨c, e⟩, f, g, h, i⟩ => ⟨⟨_, a, b⟩, f, ⟨g, h, c⟩, i, e⟩,
    fun ⟨⟨_, a, b⟩, f, ⟨g, h, c⟩, i, e⟩ => ⟨_, a, b, ⟨c, e⟩, f, g, h, i⟩⟩

/-- 12.4.3. -/
theorem GroupInfo.sound {x : GroupInfo} {fetched g} (h : x.verify C fetched = some g)
    (r : g.ratchet_tree.tree.PermittedRoot) : g.ratchet_tree.tree.Sound C := by
  simp only [GroupInfo.verify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, v, _, -, rfl⟩ := h
  exact (Tree.sound_iff_valid r).2 (verifyTree_iff.1 v).2.2.1

/-- 12.4.3.1. -/
theorem sound_processWelcome {x key_package init_priv leaf_priv psks fetched groups} {m : Member C}
    (h : processWelcome C x key_package init_priv leaf_priv psks fetched groups = some m)
    (r : m.ratchet_tree.tree.PermittedRoot) : m.ratchet_tree.tree.Sound C := by
  simp only [processWelcome, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, v, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  exact GroupInfo.sound v r

/-- 12.4.2, 12.4.3.1: the tree after a Commit passes the checks of a new member. -/
theorem verifyTree_processCommit {old new : Member C} {x received operation psks}
    (h : processCommit C old x received operation psks = some new) (s : old.ratchet_tree.tree.Sound C)
    (r : old.ratchet_tree.tree.PermittedRoot) : verifyTree C new.context new.ratchet_tree.tree = some () ↔
      new.ratchet_tree.tree.KeysApart ∧ new.ratchet_tree.tree.OneSided C := by
  simp only [verifyTree_iff, (processCommit_context h).2.2.2, true_and,
    ← Tree.sound_iff_valid (permittedRoot_processCommit h r), (sound_processCommit h s).1]

/-- 12.4.1, 12.4.3.1. -/
theorem verifyTree_createCommit {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added}
    (h : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node wire_format data now
      random).Returns (x, sent, added)) (s : old.ratchet_tree.tree.Sound C) (r : old.ratchet_tree.tree.PermittedRoot) :
    verifyTree C sent.context sent.ratchet_tree.tree = some () ↔
      sent.ratchet_tree.tree.KeysApart ∧ sent.ratchet_tree.tree.OneSided C := by
  simp only [verifyTree_iff, (createCommit_spec h).2.2, true_and,
    ← Tree.sound_iff_valid (permittedRoot_createCommit h r), (sound_createCommit h s).1]

/-! ## The keys of parent nodes -/

/-- The keys of parent nodes are distinct and have the property `K`. -/
private def Parents (K : Bytes → Prop) (t : Tree d) : Prop :=
  ∀ j (P : Place d (j + 1)), ∀ p ∈ t.parentNode P, K p.encryption_key ∧ ∀ i (Q : Place d (i + 1)),
    ∀ q ∈ t.parentNode Q, q.encryption_key = p.encryption_key → AnyPlace.mk Q = ⟨P⟩

private theorem Parents.mono {K} {t t' : Tree d} (h : Parents K t) (e : ∀ j (P : Place d (j + 1)),
    ∀ p ∈ t'.parentNode P, ∃ p' ∈ t.parentNode P, p'.encryption_key = p.encryption_key) : Parents K t' :=
  fun j P p hp => by
    obtain ⟨p', hp', a⟩ := e j P p hp
    refine ⟨a ▸ (h j P p' hp').1, fun i Q q hq b => ?_⟩
    obtain ⟨q', hq', c⟩ := e i Q q hq
    exact (h j P p' hp').2 i Q q' hq' (by rw [a, c, b])

private theorem Parents.reset {K} {t : Tree d} (h : Parents K t) (L : Leaf d) (x) :
    Parents K ((t.setLeaf L x).blankDirectPath L) := h.mono fun j P p hp => by
  simp only [Option.mem_def, Tree.parentNode_blankDirectPath, Tree.parentNode_setLeaf] at hp
  exact ⟨p, by grind, rfl⟩

private theorem Parents.freeLeaf {K} {t : RatchetTree} (h : Parents K t.tree) : Parents K t.freeLeaf.1.tree := by
  rcases t.freeLeaf_spec.2.2 with e | ⟨e, -⟩ <;> rw [e]
  · exact h
  · intro j P p hp
    obtain ⟨P, rfl, a⟩ := parentNode_extend hp
    refine ⟨(h j P p a).1, fun i Q q hq e => ?_⟩
    obtain ⟨Q, rfl, b⟩ := parentNode_extend hq
    exact up_inj.2 ((h j P p a).2 i Q q b e)

private theorem Parents.truncateAll {K} {t : Tree d} (h : Parents K t) : Parents K t.truncateAll.tree := by
  fun_induction Tree.truncateAll t with
  | case1 | case2 => exact h
  | case3 _ t _ ih =>
    refine ih fun j P p hp => ?_
    have := h j (up P) p ((Tree.parentNode_embed ..).trans hp)
    exact ⟨this.1, fun i Q q hq e => up_inj.1 (this.2 i (up Q) q ((Tree.parentNode_embed ..).trans hq) e)⟩

private theorem Parents.apply {K} {list : Proposals} {g : Group} {t extensions added}
    (h : list.apply g = some (t, extensions, added)) : Parents K g.ratchet_tree.tree → Parents K t.tree := by
  refine apply_keeps (I := (Parents K ·.tree)) (fun x t t' n h i => ?_) (fun _ _ _ _ h i => ?_) (fun _ _ _ _ h i => ?_) h
  · obtain ⟨_, rfl, -, -, parents⟩ := Add.apply_spec h
    refine i.freeLeaf.mono fun j P p hp => ?_
    rw [Option.mem_def, parents] at hp
    split at hp
    · obtain ⟨r, old, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact ⟨r, old, rfl⟩
    · exact ⟨p, hp, rfl⟩
  all_goals simp only [Update.apply, Remove.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  · obtain ⟨_, -, rfl⟩ := h; exact i.reset _ _
  · obtain ⟨_, -, rfl⟩ := h; exact (i.reset _ _).truncateAll

private theorem Parents.apart {K} {t : Tree d} (h : Parents K t) {j} {P : Place d (j + 1)} {p}
    (hp : t.parentNode P = some p) {x} (ne : x ≠ ⟨P⟩) (e : t.encryption_key x = some p.encryption_key) :
    ∃ L y, x = ⟨L⟩ ∧ t.leafNode L = some y ∧ K y.encryption_key := by
  obtain ⟨x⟩ := x
  rename_i i
  cases i <;> obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e
  · exact ⟨x, y, rfl, hy, e ▸ (h j P p hp).1⟩
  · exact absurd ((h j P p hp).2 _ x y hy e) ne

private theorem apart_merge {K} {t t' : Tree d} {sender path} (h : mergeUpdatePath C t sender path = some t')
    (old : Parents K t) (leaves : ∀ L, ∀ y ∈ t'.leafNode L, ¬K y.encryption_key)
    (fresh : ∀ x, ∀ key ∈ t.encryption_key x, key ∉ path.leaf_node.encryption_key :: path.nodes.map (·.encryption_key))
    (distinct : (path.leaf_node.encryption_key :: path.nodes.map (·.encryption_key)).Nodup) : t'.KeysApart := by
  have keys := encryption_key_merge h
  have cases (x) (key) (e : t'.encryption_key x = some key) :
      (t.encryption_key x = some key ∧ ⟨sender⟩ ∉ x.place.subtree) ∨
      (x = ⟨sender⟩ ∧ key = path.leaf_node.encryption_key) ∨
      ∃ s ∈ t.filteredDirectPath sender, x = ⟨s.node⟩ ∧ key ∈ path.nodes.map (·.encryption_key) := by
    obtain ⟨x⟩ := x
    rename_i i
    by_cases a : ⟨sender⟩ ∈ x.subtree <;> cases i
    · cases Place.eq_of_mem a
      exact .inr (.inl ⟨rfl, by simpa [Tree.encryption_key, leafNode_merge h, eq_comm] using e⟩)
    · obtain ⟨⟨P, S⟩, hx, ⟨⟩⟩ := List.mem_map.1 (Place.mem_directPath.2 ⟨a, by omega⟩)
      have hx : ⟨P, S⟩ ∈ t.filteredDirectPath sender := by
        by_contra out; simp [Tree.encryption_key, blank_merge h hx out] at e
      have : some key ∈ _ := keys ▸ List.mem_map.2 ⟨_, hx, e⟩
      exact .inr (.inr ⟨_, hx, rfl, by simpa using this⟩)
    · have : x ≠ sender := by rintro rfl; exact a x.self_mem_subtree
      exact .inl ⟨by simpa [Tree.encryption_key, leafNode_merge h, this] using e, a⟩
    · exact .inl ⟨by simpa [Tree.encryption_key, parentNode_merge h _ x a] using e, a⟩
  obtain ⟨leaf, nodes⟩ := List.nodup_cons.1 distinct
  intro j P p hp x ne e
  have e' : t'.encryption_key ⟨P⟩ = some p.encryption_key := by simp [Tree.encryption_key, Option.mem_def.1 hp]
  rcases cases _ _ e' with ⟨a, off⟩ | ⟨⟨⟩, -⟩ | ⟨s, hs, a, b⟩ <;>
    rcases cases _ _ e with ⟨c, out⟩ | ⟨c, f⟩ | ⟨r, hr, c, f⟩
  · obtain ⟨L, y, rfl, hy, k⟩ := old.apart (parentNode_merge h j P off ▸ hp) ne c
    have : L ≠ sender := by rintro rfl; exact out L.self_mem_subtree
    exact leaves L y (by simpa [leafNode_merge h, this] using hy) k
  · exact fresh _ _ a (by simp [f])
  · exact fresh _ _ a (.tail _ f)
  · exact fresh _ _ c (.tail _ b)
  · exact leaf (f ▸ b)
  · have : ((t.filteredDirectPath sender).map (t'.encryption_key ⟨·.node⟩)).Nodup := by
      simpa [keys, Function.comp_def] using nodes.map (Option.some_injective _)
    exact ne (by rw [c, a, List.inj_on_of_nodup_map this hr hs (by rw [← c, ← a, e, e'])])

/-- 16.7: the keys stay apart if also no leaf gets the key of a parent node and the keys in the path are distinct. -/
theorem keysApart_processCommit {old new : Member C} {wire_format group_id epoch sender data commit auth}
    {received operation psks} (h : processCommit C old ⟨wire_format, ⟨group_id, epoch, sender, data, .commit, commit⟩,
      auth⟩ received operation psks = some new) (apart : old.ratchet_tree.tree.KeysApart)
    (leaves : ∀ L, ∀ y ∈ new.ratchet_tree.tree.leafNode L, ∀ j (P : Place _ (j + 1)),
      ∀ p ∈ old.ratchet_tree.tree.parentNode P, p.encryption_key ≠ y.encryption_key)
    (distinct : ∀ path ∈ commit.path, (path.leaf_node.encryption_key :: path.nodes.map (·.encryption_key)).Nodup) :
    new.ratchet_tree.tree.KeysApart := by
  let K (key : Bytes) := ∃ j, ∃ P : Place _ (j + 1), ∃ p ∈ old.ratchet_tree.tree.parentNode P, p.encryption_key = key
  have start : Parents K old.ratchet_tree.tree := fun j P p hp => ⟨⟨j, P, p, hp, rfl⟩, fun i Q q hq e =>
    by_contra fun ne => apart j P p hp _ ne (by simp [Tree.encryption_key, Option.mem_def.1 hq, e])⟩
  have leaves L (y : LeafNode) hy : ¬K y.encryption_key := fun ⟨j, P, p, hp, e⟩ => leaves L y hy j P p hp e
  simp only [processCommit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, a, ⟨t, L⟩, b, _, -, _, c, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  have a := Parents.apply a start
  have b : Parents K t.tree := by
    rcases sender with ⟨_ | _ | _ | _, _⟩ <;> simp [committerLeaf, Option.bind_eq_some_iff] at b
    · obtain ⟨_, -, e, -⟩ := b; exact e ▸ a
    · exact (congrArg (·.1) b : _ = t) ▸ a.freeLeaf
  unfold processPath at c
  split at c <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    guard_eq_some] at c
  · obtain ⟨_, -, _, fresh, _, c, _, -, _, -, _, -, rfl⟩ := c
    exact apart_merge c b leaves (fun x => fresh x x.place.mem_subtree_root) (distinct _ ‹_›)
  · obtain ⟨_, -, rfl⟩ := c
    intro j P p hp x ne e
    obtain ⟨L, y, -, hy, k⟩ := b.apart hp ne e
    exact leaves L y hy k

end Standards.Rfc9420
