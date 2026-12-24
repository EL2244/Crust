import Batteries.Tactic.OpenPrivate
import Theorems.Rfc9420.Protocol

/-! A member has the private keys that the protocol needs, and accepts what an honest sender makes. -/
namespace Standards.Rfc9420
open Rfc8032 (ascii)
open Rfc9846 (uint32)
open private Place.mem_subtree_succ Place.level_le Place.embed Place.embed_mem Place.exists_embed Place.embed_mem_embed
  Place.steps_pairwise Tree.leafNode_embed Tree.parentNode_embed Tree.members_subtree Tree.index_left Tree.halves
  Tree.subtree_blank Tree.nodes_congr comparable on_path off_copath uint_eq_some from Theorems.Rfc9420.Tree
open private returns_pure returns_lift returns_bind guard_eq_some mapM_eq_some mapM_zipIdx path_spec dropWhile_eq_drop
  nextEpoch_spec pairs_derive from Theorems.Rfc9420.Protocol

variable {C : Suite} {d k : Nat}

/-- 4.2: the member at the leaf with the index `n` has the private keys for its leaf and for each non-blank node above
at which it is not unmerged, if it has those for these public keys. -/
def RatchetTree.Knows (t : RatchetTree) (n : uint32) (keys : List HPKEPublicKey) : Prop :=
  ∃ L x, t.tree.member n = some (L, x) ∧ x.encryption_key ∈ keys ∧ ∀ j (P : Place _ (j + 1)),
    ∀ node ∈ t.tree.parentNode P, ⟨L⟩ ∈ P.subtree → n ∉ node.unmerged_leaves → node.encryption_key ∈ keys

def Member.Knows (m : Member C) : Prop := m.ratchet_tree.Knows m.leaf_index (m.keys.map (·.1))

/-- The same with any condition on the leaf node. -/
private def Holds (t : RatchetTree) (n : uint32) (p : LeafNode → Prop) (keys : List HPKEPublicKey) : Prop :=
  ∃ L x, t.tree.member n = some (L, x) ∧ p x ∧ ∀ j (P : Place _ (j + 1)),
    ∀ node ∈ t.tree.parentNode P, ⟨L⟩ ∈ P.subtree → n ∉ node.unmerged_leaves → node.encryption_key ∈ keys

/-! ## Proposals -/

section
variable {t t' : RatchetTree} {n : uint32} {p : LeafNode → Prop} {keys : List HPKEPublicKey}

private theorem Holds.extend {t : Tree d} (h : Holds ⟨t⟩ n p keys) : Holds ⟨t.extend⟩ n p keys := by
  obtain ⟨L, x, hm, hp, h⟩ := h
  obtain ⟨a, b⟩ := t.member_eq_some.1 hm
  refine ⟨_, x, t.extend.member_eq_some.2 ⟨(Tree.index_left L).trans a, (Tree.leafNode_embed t.extend _ L).trans b⟩,
    hp, fun j Q node hn hL => ?_⟩
  by_cases e : j + 1 ≤ d
  · obtain ⟨R, rfl⟩ := Place.exists_embed (comparable hL (Place.embed_mem _ L) e)
    exact h j R node (by rwa [Tree.parentNode_embed] at hn) (Place.embed_mem_embed.1 hL)
  · obtain rfl : j = d := by have : j + 1 ≤ d + 1 := Place.level_le Q.mem_subtree_root; omega
    cases Place.ancestor_unique Q.self_mem_subtree Q.mem_subtree_root
    cases hn

private theorem Holds.truncateAll {t : Tree d} (h : Holds ⟨t⟩ n p keys) : Holds t.truncateAll n p keys := by
  fun_induction Tree.truncateAll t with
  | case1 | case2 => exact h
  | case3 k t e ih =>
    obtain ⟨L, x, hm, hp, h⟩ := h
    obtain ⟨a, b⟩ := t.member_eq_some.1 hm
    obtain ⟨M, rfl⟩ := Place.exists_embed ((Tree.halves L).resolve_right fun hL => by
      simp [(Tree.members_subtree t (.right .root)).1 (not_not.1 e) L hL] at b)
    exact ih ⟨M, x, t.left.member_eq_some.2 ⟨(Tree.index_left M).symm.trans a,
      (Tree.leafNode_embed t _ M).symm.trans b⟩, hp, fun j Q node hn hM =>
        h j _ node ((Tree.parentNode_embed t (.left .root) Q).trans hn) (Place.embed_mem_embed.2 hM)⟩

private theorem Holds.freeLeaf (h : Holds t n p keys) :
    Holds t.freeLeaf.1 n p keys ∧ t.freeLeaf.2.index ≠ n.toNat := by
  obtain ⟨blank, -, e⟩ := t.freeLeaf_spec
  have : Holds t.freeLeaf.1 n p keys := by rcases e with e | ⟨e, -⟩ <;> rw [e]; exacts [h, h.extend]
  refine ⟨this, fun e => ?_⟩
  obtain ⟨L, x, hm, -⟩ := this
  obtain ⟨a, b⟩ := (Tree.member_eq_some _).1 hm
  simp [← Place.index_injective (a.trans e.symm), b] at blank

private theorem Holds.reset {t : Tree d} (h : Holds ⟨t⟩ n p keys) (M : Leaf d) (y : Option LeafNode)
    (own : M.index = n.toNat → ∃ x ∈ y, p x) : Holds ⟨(t.setLeaf M y).blankDirectPath M⟩ n p keys := by
  obtain ⟨L, x, hm, hp, h⟩ := h
  obtain ⟨a, b⟩ := t.member_eq_some.1 hm
  have ⟨z, hz, pz⟩ : ∃ z, (if L = M then y else t.leafNode L) = some z ∧ p z := by
    split
    · exact own (‹L = M› ▸ a)
    · exact ⟨x, b, hp⟩
  refine ⟨L, z, (Tree.member_eq_some _).2 ⟨a, ?_⟩, pz, fun j P node hn => h j P node ?_⟩
  · rw [Tree.leafNode_blankDirectPath, Tree.leafNode_setLeaf, hz]
  · rw [Option.mem_def, Tree.parentNode_blankDirectPath, Tree.parentNode_setLeaf] at hn
    split at hn; cases hn; exact hn

private theorem Holds.update (h : Holds t n p keys) {x : Update} {s} (e : x.apply s t = some t')
    (own : s = n → p x.leaf_node) : Holds t' n p keys := by
  simp only [Update.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨⟨M, _⟩, hM, rfl⟩ := e
  exact h.reset M _ fun i => ⟨_, rfl, own (BitVec.toNat_inj.1 ((((Tree.member_eq_some _).1 hM).1).symm.trans i))⟩

private theorem Holds.remove (h : Holds t n p keys) {x : Remove} (e : x.apply t = some t') (ne : x.removed ≠ n) :
    Holds t' n p keys := by
  simp only [Remove.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨⟨M, _⟩, hM, rfl⟩ := e
  exact (h.reset M _ fun i => absurd
    (BitVec.toNat_inj.1 ((((Tree.member_eq_some _).1 hM).1).symm.trans i)) ne).truncateAll

private theorem Holds.add (h : Holds t n p keys) {x : Add} {m} (e : x.apply t = some (t', m)) :
    Holds t' n p keys ∧ m ≠ n := by
  obtain ⟨s, rfl, index, leaves, parents⟩ := Add.apply_spec e
  obtain ⟨⟨L, y, hm, hp, h⟩, ne⟩ := h.freeLeaf
  obtain ⟨a, b⟩ := (Tree.member_eq_some _).1 hm
  refine ⟨⟨L, y, s.member_eq_some.2 ⟨a, ?_⟩, hp, fun j P node hn hL out => ?_⟩, fun e => ne (e ▸ index.symm)⟩
  · rw [leaves, if_no (by rintro rfl; exact ne a), b]
  · rw [Option.mem_def, parents] at hn
    split at hn
    · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.1 hn
      exact h j P R hR hL fun hR => out (ParentNode.mem_addUnmerged.2 (.inr hR))
    · exact h j P node hn hL out

/-- A new member is unmerged at each non-blank node above its leaf. -/
private theorem holds_added {x : Add} {m} (e : x.apply t = some (t', m)) :
    Holds t' m (· = x.key_package.leaf_node) [] := by
  obtain ⟨s, rfl, index, leaves, parents⟩ := Add.apply_spec e
  refine ⟨_, _, s.member_eq_some.2 ⟨index.symm, by simp [leaves]⟩, rfl, fun j P node hn hL out => ?_⟩
  rw [Option.mem_def, parents, if_yes hL] at hn
  obtain ⟨R, -, rfl⟩ := Option.map_eq_some_iff.1 hn
  exact absurd (ParentNode.mem_addUnmerged.2 (.inl rfl)) out

private theorem forIn_keeps {α β : Type} {l : List α} {f : α → β → Option (ForInStep β)} {I : β → Prop} {s r}
    (step : ∀ a ∈ l, ∀ s r, I s → f a s = some r → I r.value) (h : forIn l s f = some r) (hs : I s) : I r := by
  induction l generalizing s with
  | nil => cases h; exact hs
  | cons a l ih =>
    simp only [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r', e, h⟩ := h
    have := step a (by simp) s r' hs e
    cases r' with
    | done => cases h; exact this
    | yield => exact ih (fun a ha => step a (by simp [ha])) h this

private theorem apply_spec {list : Proposals} {g : Group} {e added} (h : list.apply g = some (t', e, added)) :
    (∀ a ∈ added, Holds t' a.1 (· = a.2.leaf_node) []) ∧ (Holds g.ratchet_tree n p keys →
      (∀ u ∈ list.ofType .update, u.1.leaf_index = some n → p u.2.leaf_node) →
      (∀ r ∈ list.ofType .remove, r.2.removed ≠ n) → Holds t' n p keys ∧ ∀ a ∈ added, a.1 ≠ n) := by
  simp only [Proposals.apply, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, t₁, updates, t₂, removes, ⟨t₃, _⟩, adds, ⟨⟩⟩ := h
  refine ⟨forIn_keeps (I := fun s => ∀ a ∈ s.2, Holds s.1 a.1 (· = a.2.leaf_node) []) (fun x _ s r hs e => ?_) adds
    (by simp), fun old own kept => forIn_keeps (I := fun s => Holds s.1 n p keys ∧ ∀ a ∈ s.2, a.1 ≠ n)
      (fun x _ s r hs e => ?_) adds ⟨forIn_keeps (I := (Holds · n p keys)) (fun x hx s r hs e => ?_) removes
        (forIn_keeps (I := (Holds · n p keys)) (fun x hx s r hs e => ?_) updates old), by simp⟩⟩ <;>
    simp only [Option.bind_eq_some_iff] at e
  · obtain ⟨_, e, ⟨⟩⟩ := e
    exact List.forall_mem_append.2 ⟨fun a ha => ((hs a ha).add e).1, List.forall_mem_singleton.2 (holds_added e)⟩
  · obtain ⟨_, e, ⟨⟩⟩ := e
    exact ⟨(hs.1.add e).1, List.forall_mem_append.2 ⟨hs.2, List.forall_mem_singleton.2 (hs.1.add e).2⟩⟩
  · obtain ⟨_, e, ⟨⟩⟩ := e
    exact hs.remove e (kept x hx)
  · obtain ⟨_, i, _, e, ⟨⟩⟩ := e
    exact hs.update e fun s => own x hx (s ▸ i)

private theorem Holds.committerLeaf (h : Holds t n p keys) {s L} (e : committerLeaf t s = some ⟨t', L⟩) :
    Holds t' n p keys ∧ (s.leaf_index ≠ some n ↔ L.index ≠ n.toNat) := by
  rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp only [Rfc9420.committerLeaf, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, reduceCtorEq] at e
  · obtain ⟨_, hM, ⟨⟩⟩ := e
    exact ⟨h, by simp [Sender.leaf_index, ((Tree.member_eq_some _).1 hM).1, BitVec.toNat_inj]⟩
  · have := h.freeLeaf
    rw [e] at this
    exact ⟨this.1, by simpa [Sender.leaf_index] using this.2⟩

end

/-! ## Update paths -/

section
variable {t t' : Tree d} {n : uint32} {p : LeafNode → Prop} {keys : List HPKEPublicKey} {L me : Leaf d}

private theorem Holds.mono {t : RatchetTree} {q keys'} (h : Holds t n p keys) (a : ∀ x, p x → q x) (b : keys ⊆ keys') :
    Holds t n q keys' :=
  let ⟨L, x, hm, hp, h⟩ := h; ⟨L, x, hm, a x hp, fun j P node c e f => b (h j P node c e f)⟩

private theorem RatchetTree.Knows.resolution (h : Knows ⟨t⟩ n keys) (i : me.index = n.toNat) {y : Place d k}
    (hy : ⟨me⟩ ∈ y.subtree) : ∃ r ∈ t.resolution y, r ∈ y.subtree ∧ (r = ⟨me⟩ ∨ r.k ≠ 0) ∧
      ∃ key ∈ keys, t.encryption_key r = some key := by
  obtain ⟨L, x, hm, hp, h⟩ := h
  obtain ⟨a, b⟩ := t.member_eq_some.1 hm
  obtain rfl : L = me := Place.index_injective (a.trans i.symm)
  induction k with
  | zero =>
    obtain rfl : L = y := by simpa [Place.subtree] using hy
    exact ⟨⟨L⟩, by simp [Tree.resolution, b], hy, .inl rfl, _, hp, by simp [Tree.encryption_key, b]⟩
  | succ k ih =>
    rw [Tree.resolution]
    split <;> rename_i e
    · rename_i node
      by_cases u : n ∈ node.unmerged_leaves
      · exact ⟨⟨L⟩, by simpa using ⟨n, u, Place.leaf_eq_some.2 a⟩, hy, .inl rfl, _, hp,
          by simp [Tree.encryption_key, b]⟩
      · exact ⟨⟨y⟩, by simp, y.self_mem_subtree, .inr (by simp), _, h _ y node e hy u, by simp [Tree.encryption_key, e]⟩
    · rcases Place.mem_subtree_succ.1 hy with hy | hy | hy
      · obtain ⟨r, a, b, c⟩ := ih hy; exact ⟨r, by simp [a], by simp [Place.mem_subtree_succ, b], c⟩
      · cases hy
      · obtain ⟨r, a, b, c⟩ := ih hy; exact ⟨r, by simp [a], by simp [Place.mem_subtree_succ, b], c⟩

private theorem mem_dropWhile {l : List (Step d)} {q : Step d → Bool} (order : l.Pairwise fun a b => a.k < b.k) {x y}
    (hx : x ∈ l) (hq : ¬q x) (hy : y ∈ l) (le : x.k ≤ y.k) : y ∈ l.dropWhile q := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨lt, order⟩ := List.pairwise_cons.1 order
    rw [List.dropWhile_cons]
    split
    · replace hx := (List.mem_cons.1 hx).resolve_left (by rintro rfl; contradiction)
      exact ih order hx ((List.mem_cons.1 hy).resolve_left (by rintro rfl; have := lt x hx; omega))
    · exact hy

private theorem exists_step {path} (merge : mergeUpdatePath C t L path = some t') {j} {P : Place d (j + 1)} {node}
    (hn : t'.parentNode P = some node) (hL : ⟨L⟩ ∈ P.subtree) :
    ∃ y ∈ t'.filteredDirectPath L, y.k = j ∧ t'.encryption_key ⟨y.node⟩ = some node.encryption_key := by
  obtain ⟨⟨Q, S⟩, hy, ⟨⟩⟩ := List.mem_map.1 (Place.mem_directPath.2 ⟨hL, Nat.succ_pos _⟩)
  refine ⟨⟨Q, S⟩, ?_, rfl, by simp [Tree.encryption_key, hn]⟩
  rw [filteredDirectPath_merge merge]
  by_contra out
  simp [blank_merge merge hy out] at hn

private theorem Holds.merge (h : Holds ⟨t⟩ n p keys) {path} (merge : mergeUpdatePath C t L path = some t')
    (i : me.index = n.toNat) (ne : me ≠ L) {fresh} (above : ∀ y ∈ (t'.filteredDirectPath L).dropWhile
      (me ∉ ·.copathChild.leaves), ∀ key ∈ t'.encryption_key ⟨y.node⟩, key ∈ fresh) :
    Holds ⟨t'⟩ n p (fresh ++ keys) := by
  obtain ⟨M, z, hm, hp, h⟩ := h
  obtain ⟨a, b⟩ := t.member_eq_some.1 hm
  obtain rfl : M = me := Place.index_injective (a.trans i.symm)
  have leaf : t'.leafNode M = some z := by simp [leafNode_merge merge, ne, b]
  refine ⟨M, z, t'.member_eq_some.2 ⟨a, leaf⟩, hp, fun j P node hn hP out => List.mem_append.2 ?_⟩
  obtain ⟨x, hx, under, -, -, up, -⟩ := common_ancestor ne
  by_cases le : j + 1 ≤ x.k
  · refine .inr (h j P node ?_ hP out)
    rwa [← (Tree.nodes_congr (subtree_merge merge hx)).2 j P (comparable hP (Place.mem_leaves.1 under) le)]
  · obtain ⟨y, hy, level, key⟩ := exists_step merge hn
      (Place.subtree_trans (on_path hx) (comparable (Place.mem_directPath.1 up).1 hP (by omega)))
    exact .inl (above y (mem_dropWhile ((Place.steps_pairwise L).1.filter _)
      (mem_filteredDirectPath hx under (by simp [leaf])) (by simpa using under) hy (by omega)) _ key)

private theorem derive_spec {path s ks next} (h : derivePrivateKeys C t path s = some (ks, next)) :
    ∀ y ∈ path, ∀ key ∈ t.encryption_key ⟨y.node⟩, key ∈ ks.map (·.1) := fun y hy key e => by
  simp only [derivePrivateKeys, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, h, _, -, ⟨⟩⟩ := h
  obtain ⟨l, h⟩ := mapM_zipIdx.1 h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have := h i path[i] ks[i] (by simp) (by simp)
  simp only [Option.bind_eq_some_iff, guard_eq_some, Option.pure_def, Option.some.injEq] at this
  obtain ⟨_, -, _, -, _, a, b⟩ := this
  exact List.mem_map.2 ⟨ks[i], by simp, by rw [← b]; exact Option.some.inj (a.symm.trans e)⟩

private theorem RatchetTree.Knows.delete {ks : PrivateKeys C} (h : Knows ⟨t⟩ n (ks.map (·.1))) :
    Knows ⟨t⟩ n ((deleteOutdated C t ks).map (·.1)) := by
  have keep {k} (y : Place d k) {key} (e : t.encryption_key ⟨y⟩ = some key) (h : key ∈ ks.map (·.1)) :
      key ∈ (deleteOutdated C t ks).map (·.1) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨ha, decide_eq_true ⟨⟨y⟩, y.mem_subtree_root, e⟩⟩)
  obtain ⟨L, x, hm, hp, h⟩ := h
  exact ⟨L, x, hm, keep L (by simp [Tree.encryption_key, (t.member_eq_some.1 hm).2]) hp, fun j P node a b c =>
    keep P (by simp [Tree.encryption_key, Option.mem_def.1 a]) (h j P node a b c)⟩

private theorem knows_processPath {old : Member C} {list extensions added path fresh secret}
    (h : processPath C old list t extensions L added path = some (t', fresh, secret))
    (knows : RatchetTree.Knows ⟨t⟩ old.leaf_index keys) :
    RatchetTree.Knows ⟨t'⟩ old.leaf_index (fresh.map (·.1) ++ keys) := by
  cases path <;> simp only [processPath, decryptPathSecrets, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  · obtain ⟨_, -, ⟨⟩⟩ := h; exact knows
  obtain ⟨_, -, _, -, _, merge, _, -, ⟨me, _⟩, hm, _, ⟨_, -, x, head, _, -, _, -, _, -, _, -, derive⟩, ⟨⟩⟩ := h
  have length := congrArg List.length (encryption_key_merge merge)
  have ne : me ≠ L := by
    rintro rfl
    have under := head ▸ List.head?_dropWhile_not ..
    have := List.of_mem_zip ((List.dropWhile_sublist _).subset (List.mem_of_mem_head? head))
    exact off_copath (List.mem_filter.1 this.1).1 (Place.mem_leaves.1 (by simpa using under))
  refine (Holds.merge knows merge ((Tree.member_eq_some _).1 hm).1 ne fun y hy => derive_spec derive y ?_).mono
    (fun _ => List.mem_append_right _) (List.Subset.refl _)
  rw [← filteredDirectPath_merge merge] at length
  rwa [← List.map_fst_zip (l₁ := t'.filteredDirectPath L) (Nat.le_of_eq (by simpa using length)),
    List.dropWhile_map] at hy

end

/-! ## Commits -/

/-- 12.1.2: the member has the private keys for the leaf nodes in the Updates that it has proposed. -/
def Member.KnowsUpdates (m : Member C) (received : List AuthenticatedContent) : Prop :=
  ∀ w group_id epoch data x auth, ⟨w, ⟨group_id, epoch, ⟨.member, m.leaf_index⟩, data, .proposal, ⟨.update, x⟩⟩, auth⟩ ∈
    received → x.leaf_node.encryption_key ∈ m.keys.map (·.1)

private theorem not_committer {list : Proposals} {g operation s} (h : list.validate C g operation s = some ()) :
    (∀ u ∈ list.ofType .update, ∀ i ∈ u.1.leaf_index, s.leaf_index ≠ some i) ∧
    (∀ r ∈ list.ofType .remove, s.leaf_index ≠ some r.2.removed) ∧ (s.leaf_index = none → list.pathRequired) := by
  simp only [Proposals.validate, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h <;> rename_i e <;> simp only [Option.bind_eq_some_iff, guard_eq_some] at h
  · obtain ⟨_, a, _, b, -⟩ := h
    simp at a b
    simp [e]; grind
  · obtain ⟨_, one, -⟩ := h
    have e : s.leaf_index = none := Option.eq_none_iff_forall_ne_some.2 e
    refine ⟨by simp [e], by simp [e], fun _ => (pathRequired_iff list).2 (.inr ?_)⟩
    obtain ⟨_, h⟩ := List.exists_mem_of_length_pos (one ▸ Nat.one_pos :)
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
    exact ⟨x, hx, by simp only [Option.dite_none_right_eq_some] at h; simp [h.1]⟩

private theorem own_updates {m : Member C} {received epoch s proposals list g operation} (h : m.KnowsUpdates received)
    (e : resolve C epoch s received proposals = some list) (valid : list.validate C g operation s = some ()) :
    ∀ u ∈ list.ofType .update, u.1.leaf_index = some m.leaf_index →
      u.2.leaf_node.encryption_key ∈ m.keys.map (·.1) := fun u hu i => by
  have ne := (not_committer valid).1 u hu _ i
  obtain ⟨⟨s', _, x⟩, hx, hu⟩ := List.mem_filterMap.1 hu
  simp only [Option.dite_none_right_eq_some] at hu
  obtain ⟨rfl, ⟨⟩⟩ := hu
  obtain ⟨⟨_ | _, y⟩, -, e⟩ := List.mem_map.1 (mapM_eq_some.1 e ▸ List.mem_map_of_mem hx : some _ ∈ _)
  · cases e; exact absurd i ne
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, ⟨w, ⟨_, _, _, _, _ | _ | _, _⟩, auth⟩, found, _, -, e⟩ := e <;> cases e
  rcases s' with ⟨_ | _ | _ | _, _⟩ <;> cases i
  exact h _ _ _ _ _ _ (List.mem_of_find?_eq_some found)

/-- 4.2: a member who processes a Commit has the keys for the new tree. -/
theorem knows_processCommit {old new : Member C} {x received operation psks} (knows : old.Knows)
    (updates : old.KnowsUpdates received) (h : processCommit C old x received operation psks = some new) :
    new.Knows := by
  unfold processCommit at h
  split at h; swap; · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some] at h
  obtain ⟨_, -, _, hl, _, valid, _, kept, _, apply, ⟨⟨_⟩, _⟩, leaf, _, -, _, path, _, -, _, -, _, -, _, -, _, -,
    ⟨⟩⟩ := h
  have := (apply_spec apply).2 knows (own_updates updates hl valid) kept
  have := knows_processPath path (this.1.committerLeaf leaf).1
  exact .delete (by rwa [List.map_append])

/-- 12.4.2: none of the public keys in the UpdatePath appears in a node of the tree. -/
def UpdatePath.Fresh (path : UpdatePath) (t : RatchetTree) : Prop :=
  ∀ y, ∀ key ∈ t.tree.encryption_key y, key ∉ path.leaf_node.encryption_key :: path.nodes.map (·.encryption_key)

private theorem UpdatePath.Fresh.committerLeaf {path : UpdatePath} {t t' s L} (h : path.Fresh t)
    (e : committerLeaf t s = some ⟨t', L⟩) : path.Fresh t' := by
  rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp only [Rfc9420.committerLeaf, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, reduceCtorEq] at e
  · obtain ⟨_, -, ⟨⟩⟩ := e; exact h
  rw [← show t.freeLeaf.1 = t' from congrArg (·.1) e]
  clear e
  rcases t.freeLeaf_spec.2.2 with e | ⟨e, -⟩ <;> rw [e]
  · exact h
  rintro ⟨y⟩ key hy
  rename_i k
  rcases Place.mem_subtree_succ.1 y.mem_subtree_root with m | m | m
  · obtain ⟨z, rfl⟩ := Place.exists_embed m
    refine h ⟨z⟩ key ?_
    cases k <;> simp only [Tree.encryption_key, Tree.leafNode_embed, Tree.parentNode_embed] at hy <;> exact hy
  · cases m; cases hy
  · obtain ⟨z, rfl⟩ := Place.exists_embed m
    cases k <;> simp only [Tree.encryption_key, Tree.leafNode_embed, Tree.parentNode_embed] at hy <;>
      simp [Tree.leafNode, Tree.parentNode, Tree.subtree, Tree.extend, Tree.right, Tree.subtree_blank, Tree.blank] at hy

private theorem lowest {t : Tree d} {L M : Leaf d} (ne : M ≠ L) (member : (t.leafNode M).isSome) :
    ∃ n x, (t.filteredDirectPath L).findIdx? (M ∈ ·.copathChild.leaves) = some n ∧
      (t.filteredDirectPath L)[n]? = some x ∧ x ∈ L.steps ∧ ⟨M⟩ ∈ x.copathChild.subtree := by
  obtain ⟨x, hx, under, -⟩ := common_ancestor ne
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (List.findIdx?_isSome.trans (List.any_eq_true
    (p := (M ∈ ·.copathChild.leaves)).2 ⟨x, mem_filteredDirectPath hx under member, decide_eq_true under⟩))
  obtain ⟨lt, a, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hn
  exact ⟨n, _, hn, List.getElem?_eq_getElem lt, (List.mem_filter.1 (List.getElem_mem lt)).1,
    Place.mem_leaves.1 (of_decide_eq_true a)⟩

private theorem createPath_spec {old list} {t t₁ : Tree d} {extensions L added random leaf_node path fresh s₀}
    (h : (createPath C old list t extensions L added random leaf_node).Returns (t₁, path, fresh, s₀)) :
    (¬list.pathRequired ∧ t₁ = t ∧ path = none ∧ fresh = [] ∧ s₀ = none) ∨ ∃ template sk s leaf context nodes,
      (updateDirectPath C t L template old.group_id sk s random.leaf random.leafSignature).Returns (t₁, leaf, fresh) ∧
      provisionalContext C old t₁ extensions = some context ∧
      encryptPathSecrets C t₁ L added context s random.encap = some nodes ∧ path = some ⟨leaf, nodes⟩ ∧
      s₀ = some s := by
  rcases leaf_node with _ | ⟨_, _⟩ <;>
    simp only [createPath, returns_bind, returns_lift, returns_pure, guard_eq_some] at h
  · obtain ⟨_, h, ⟨⟩⟩ := h
    exact .inl ⟨h, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, -, _, update, _, context, _, encrypt, ⟨⟩⟩ := h
    exact .inr ⟨_, _, _, _, _, _, update, context, encrypt, rfl, rfl⟩

private theorem path_accepted [C.Correct] {old : Member C} {list} {t t₁ : Tree d} {extensions L added random}
    {leaf_node path fresh s₀ secret} (pairs : ∀ p ∈ old.keys, C.Pair p.1 p.2)
    (knows : RatchetTree.Knows ⟨t⟩ old.leaf_index (old.keys.map (·.1))) (ne : L.index ≠ old.leaf_index.toNat)
    (stays : ∀ M ∈ added, M.index ≠ old.leaf_index.toNat) (new : ∀ p ∈ path, p.Fresh ⟨t⟩)
    (create : (createPath C old.context list t extensions L added random leaf_node).Returns (t₁, path, fresh, s₀))
    (secret' : commit_secret C t₁ L s₀ = some secret) :
    ∃ keys, processPath C old list t extensions L added path = some (t₁, keys, secret) := by
  obtain ⟨h, rfl, rfl, -, rfl⟩ | ⟨_, _, s, leaf, P, nodes, update, hP, encrypt, rfl, rfl⟩ := createPath_spec create
  · cases secret'
    exact ⟨[], by simp [processPath, h]⟩
  have merge := mergeUpdatePath_updateDirectPath update encrypt
  have source : leaf.leaf_node_source = .commit := by
    rcases leaf with ⟨_, _, _, _, _ | _ | _, _⟩ <;>
      simp [mergeUpdatePath, LeafNode.parent_hash, Option.bind_eq_some_iff] at merge ⊢
  obtain ⟨me, z, hm, -⟩ := id knows
  obtain ⟨i, b⟩ := t.member_eq_some.1 hm
  replace ne : me ≠ L := by rintro rfl; exact ne i
  have mine : t₁.leafNode me = some z := by simp [leafNode_merge merge, ne, b]
  obtain ⟨n, x, hn, hx, step, under⟩ := lowest (t := t₁) ne (by simp [mine])
  obtain ⟨r, hr, below, kind, key, known, e⟩ := knows.resolution i under
  have same := subtree_merge merge step
  replace e : t₁.encryption_key r = some key := by
    obtain ⟨r⟩ := r
    rename_i k
    cases k <;> simp only [Tree.encryption_key] at e ⊢
    · rwa [(Tree.nodes_congr same).1 _ below]
    · rwa [(Tree.nodes_congr same).2 _ _ below]
  obtain ⟨R, hR⟩ : ∃ R, recipients t₁ added x = some R := by
    obtain ⟨l, h⟩ := mapM_zipIdx.1 encrypt
    have := h n x _ hx (List.getElem?_eq_getElem (l ▸ (List.getElem?_eq_some_iff.1 hx).1))
    exact (Option.bind_eq_some_iff.1 this).imp fun _ h => h.1
  have listed : key ∈ R := by
    have : r ∈ (t₁.resolution x.copathChild).filter (· ∉ added.map AnyPlace.mk) := by
      refine List.mem_filter.2 ⟨Tree.resolution_congr same ▸ hr, decide_eq_true fun h => ?_⟩
      obtain ⟨M, hM, rfl⟩ := List.mem_map.1 h
      rcases kind with h | h
      · cases h; exact stays _ hM i
      · exact h rfl
    have : t₁.encryption_key r ∈ R.map some := mapM_eq_some.1 hR ▸ List.mem_map_of_mem this
    simpa [e] using this
  have decrypt := decryptPathSecrets_eq update encrypt pairs hx hn secret'
  rw [if_yes ⟨key, by simpa [hR], by simpa [List.lookup_isSome_iff] using known⟩] at decrypt
  simp only [processPath, merge, hP, t₁.member_eq_some.2 ⟨i, mine⟩, decrypt, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, guard_eq_some]
  exact ⟨_, (), source, (), fun y _ => new _ rfl y, rfl⟩

/-- 12.4: a Commit is accepted by each other member that it does not remove, who arrives at the state of the sender
and has the keys for the new tree. -/
theorem processCommit_accepts [C.Correct] {old sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node w data now random added group_id epoch path auth}
    (create : (createCommit C old.toGroup keys init_secret sender sk proposals received operation psks leaf_node w data
      now random).Returns (⟨w, ⟨group_id, epoch, sender, data, .commit, ⟨proposals, path⟩⟩, auth⟩, sent, added))
    (pairs : ∀ p ∈ old.keys, C.Pair p.1 p.2) (knows : old.Knows) (updates : old.KnowsUpdates received)
    (other : sender.leaf_index ≠ some old.leaf_index)
    (h : ∀ list ∈ resolve C old.context.epoch sender received proposals, SenderInit old.secrets list init_secret ∧
      (∀ r ∈ list.ofType .remove, r.2.removed ≠ old.leaf_index) ∧
      ∀ new ∈ list.apply old.toGroup, ∀ p ∈ path, p.Fresh new.1) :
    ∃ new ∈ processCommit C old ⟨w, ⟨group_id, epoch, sender, data, .commit, ⟨proposals, path⟩⟩, auth⟩ received
      operation psks, new.toGroup = sent.toGroup ∧ new.secrets = sent.secrets ∧ new.Knows := by
  suffices ∃ new, processCommit C old _ received operation psks = some new from this.imp fun new e =>
    have := processCommit_createCommit pairs (fun list hl => (h list hl).1) create e
    ⟨e, this.1, this.2, knows_processCommit knows updates e⟩
  simp only [createCommit, returns_bind, returns_lift, returns_pure, guard_eq_some] at create
  obtain ⟨-, -, list, hl, _, valid, ⟨t, e, a⟩, apply, ⟨⟨t'⟩, L⟩, leaf, ⟨t₁, _, fresh, s₀⟩, cp, -, replaces, secret, cs,
    psk, hp, signature, -, ⟨context, joiner, secrets, tag⟩, next, interim, hi, _, -, _, -, ⟨⟩⟩ := create
  obtain ⟨init, kept, new⟩ := h list hl
  obtain ⟨holds, stays⟩ := (apply_spec apply).2 knows (own_updates updates hl valid) kept
  obtain ⟨holds, ne⟩ := holds.committerLeaf leaf
  obtain ⟨_, pp⟩ := path_accepted pairs holds (ne.1 other) (fun M hM i => by
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hM
    exact stays y hy (BitVec.toNat_inj.1 ((Place.leaf_eq_some.1 e).symm.trans i)))
    (fun p hp => (new _ apply p hp).committerLeaf leaf) cp cs
  replace init : initSecret C old.secrets list = some init_secret := by
    unfold SenderInit at init; unfold initSecret
    split at init <;> rename_i h <;> rw [h]
    · rw [init]
    · obtain ⟨_, _, _, a, b⟩ := init
      simp [a, externalInitR_externalInitS a b]
  simp only [processCommit, hl, valid, apply, leaf, pp, hp, init, next, hi, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, guard_eq_some]
  exact ⟨_, (), trivial, (), kept, (), fun s p hp => (replaces p hp).2 s, (), trivial, rfl⟩


/-- 6.1, 12.4.1: the signature on a Commit is valid. -/
theorem verifySignature_createCommit {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node w data now random x added key}
    (create : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node w data
      now random).Returns (x, sent, added))
    (k : x.content.signatureKey old.context old.ratchet_tree.tree = some key) (p : C.SignaturePair key sk) :
    x.verifySignature C old.context old.ratchet_tree.tree = some () := by
  simp only [createCommit, returns_bind, returns_lift, returns_pure] at create
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, sign, _, -, _, -, _, -, _, -, ⟨⟩⟩ := create
  exact verifySignature_sign k p sign

section
variable {t t' : Tree d} {L : Leaf d} {template leaf group_id sk s₀ r₁ r₂ fresh added context random nodes}
  (update : (updateDirectPath C t L template group_id sk s₀ r₁ r₂).Returns (t', leaf, fresh))
  (encrypt : encryptPathSecrets C t' L added context s₀ random = some nodes)
include update encrypt

private theorem knows_update {n : uint32} (i : L.index = n.toNat) : RatchetTree.Knows ⟨t'⟩ n (fresh.map (·.1)) := by
  obtain ⟨merge, pairs, tail, length, spec⟩ := path_spec update encrypt
  refine ⟨L, leaf, t'.member_eq_some.2 ⟨i, by simp [leafNode_merge merge]⟩, ?_, fun j P node hn hL _ => ?_⟩
  · simp only [updateDirectPath, LeafNode.sign, returns_bind, returns_pure] at update
    obtain ⟨_, -, _, -, _, -, _, ⟨_, -, _, -, rfl⟩, ⟨⟩⟩ := update
    exact List.mem_cons_self
  · obtain ⟨y, hy, -, key⟩ := exists_step merge hn hL
    obtain ⟨m, lt, rfl⟩ := List.getElem_of_mem hy
    have := (spec m _ pairs[m] (List.getElem?_eq_getElem lt) (by simp)).2
    exact List.mem_map.2 ⟨pairs[m].swap, List.mem_of_mem_tail (by simp [tail]), Option.some.inj (this.symm.trans key)⟩

private theorem derive_isSome {n s last} (lt : n < (t'.filteredDirectPath L).length) (hs : path_secret C s₀ n = some s)
    (hl : path_secret C s₀ (t'.filteredDirectPath L).length = some last) :
    derivePrivateKeys C t' ((t'.filteredDirectPath L).drop n) s = some (fresh.tail.drop n, last) := by
  obtain ⟨-, pairs, tail, length, spec⟩ := path_spec update encrypt
  unfold derivePrivateKeys
  rw [mapM_zipIdx (r := fresh.tail.drop n).2 ⟨by simp [tail, length], fun i x y hx hy => ?_⟩, path_secret_add hs,
    List.length_drop, Nat.add_sub_cancel' lt.le, hl]
  · rfl
  simp only [tail, List.getElem?_drop, List.getElem?_map, Option.map_eq_some_iff] at hx hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨a, b⟩ := spec _ _ _ hx hp
  obtain ⟨_, a, c⟩ := Option.bind_eq_some_iff.1 a
  simp [path_secret_add hs, a, b, c, Prod.swap]

end

private theorem sender_stays {list : Proposals} {g : Group} {operation s t e added i keys}
    (valid : list.validate C g operation s = some ()) (apply : list.apply g = some (t, e, added))
    (hi : s.leaf_index = some i) (knows : g.ratchet_tree.Knows i keys) : t.Knows i keys ∧ ∀ a ∈ added, a.1 ≠ i :=
  (apply_spec apply).2 knows (fun u hu h => absurd hi ((not_committer valid).1 u hu i h))
    fun r hr h => (not_committer valid).2.1 r hr (h ▸ hi)

/-- 4.2: the sender of a Commit has the keys for the new tree. -/
theorem knows_createCommit {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node w data now random x added}
    (create : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node w data
      now random).Returns (x, sent, added))
    (knows : ∀ i ∈ sender.leaf_index, old.ratchet_tree.Knows i (keys.map (·.1))) : sent.Knows := by
  simp only [createCommit, returns_bind, returns_lift, returns_pure] at create
  obtain ⟨_, -, _, -, _, valid, _, apply, ⟨⟨t⟩, L⟩, leaf, ⟨t₁, _, fresh, _⟩, cp, _, -, _, -, _, -, _, -, _, -, _, -,
    _, -, n, index, ⟨⟩⟩ := create
  refine .delete (ks := fresh ++ keys) ?_
  obtain ⟨h, ⟨⟩, -, rfl, -⟩ | ⟨_, _, _, _, _, _, update, -, encrypt, -⟩ := createPath_spec cp
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mt (not_committer valid).2.2 h)
    obtain ⟨holds, e⟩ := Holds.committerLeaf (sender_stays valid apply hi (knows _ hi)).1 leaf
    exact BitVec.toNat_inj.1 ((uint_eq_some.1 index).trans (not_not.1 (mt e.2 (· hi)))) ▸ holds
  · rw [List.map_append]
    exact Holds.mono (knows_update update encrypt (uint_eq_some.1 index).symm)
      (fun _ => List.mem_append_left _) (List.subset_append_left ..)

/-- 7.4: the KEM generates key pairs. -/
def Suite.Generates (C : Suite) : Prop := ∀ r sk pk, C.KEM.GenerateKeyPair r = some (sk, pk) → C.KEM.pk sk = some pk

theorem suites_generate (e) : ∀ C ∈ suites e, C.Generates := by
  have of {v id G K D sizes K' A s H S key}
      (c : (suite v ⟨(Rfc9180.variant id G K D sizes).toKEM, K', A, s⟩ H S key).Correct) :
      (suite v ⟨(Rfc9180.variant id G K @D sizes).toKEM, K', A, s⟩ H S key).Generates := by
    rintro (_ | r) sk pk h
    · cases h
    · exact c.pk_DeriveKeyPair (ikm := r)
        (h := Nat.le_sub_of_add_le' (by rw [Vector.length_toList]; exact sizes.1)) h
  have c := suites_correct e
  simp only [suites, List.forall_mem_cons] at c ⊢
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, -⟩ := c
  exact ⟨of c₁, of c₂, of c₃, of c₄, of c₅, of c₆, of c₇, by simp⟩

/-- 4.2: the keys that the sender of a Commit keeps are key pairs. -/
theorem pairs_createCommit [C.Correct] (generates : C.Generates) {old : Group} {sent : Member C}
    {keys init_secret sender sk proposals received operation psks leaf_node w data now random x added}
    (create : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node w data
      now random).Returns (x, sent, added)) (pairs : ∀ p ∈ keys, C.Pair p.1 p.2) : ∀ p ∈ sent.keys, C.Pair p.1 p.2 := by
  simp only [createCommit, returns_bind, returns_lift, returns_pure] at create
  obtain ⟨_, -, _, -, _, -, _, -, _, -, ⟨_, _, fresh, _⟩, cp, _, -, _, cs, _, -, _, -, _, -, _, -, _, -, _, -,
    ⟨⟩⟩ := create
  refine fun p hp => List.forall_mem_append.2 ⟨?_, pairs⟩ p (List.mem_filter.1 hp).1
  obtain ⟨-, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, update, -, encrypt, -, rfl⟩ := createPath_spec cp
  · simp
  have tail : ∀ p ∈ fresh.tail, C.Pair p.1 p.2 := by
    obtain ⟨-, _, tail, length, -⟩ := path_spec update encrypt
    intro p hp
    refine pairs_derive (derive_isSome update encrypt (n := 0) ?_ rfl cs) p hp
    rw [← length, ← List.length_map Prod.swap, ← tail]
    exact List.length_pos_of_mem hp
  simp only [updateDirectPath, returns_bind, returns_lift, returns_pure] at update
  obtain ⟨_, -, _, -, _, key, _, -, ⟨⟩⟩ := update
  exact List.forall_mem_cons.2 ⟨⟨_, generates _ _ _ key, rfl⟩, tail⟩

/-- 11: the creator of a group has the key for its tree. -/
theorem knows_createGroup {leaf_node leaf_priv group_id extensions random m}
    (h : createGroup C leaf_node leaf_priv group_id extensions random = some m) : m.Knows := by
  simp only [createGroup, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, ⟨⟩⟩ := h
  exact ⟨.root, leaf_node, rfl, List.mem_cons_self, fun _ P => absurd (Place.level_le P.mem_subtree_root) (by simp)⟩

/-! ## Welcome messages -/

/-- 12.4.3.1: a new member accepts the Welcome if the tree is valid, and has the keys for the tree. -/
theorem processWelcome_accepts {old : Group} {sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added extensions sk' r info} {w : Welcome}
    {key_package group_secrets init_priv leaf_priv fetched groups}
    (create : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node
      wire_format data now random).Returns (x, sent, added))
    (knows : ∀ i ∈ sender.leaf_index, old.ratchet_tree.Knows i (keys.map (·.1)))
    (signed : (createGroupInfo C sent extensions sk' r).Returns info)
    (pair : ∀ y ∈ sent.ratchet_tree.tree.member sent.leaf_index, C.SignaturePair y.2.signature_key sk')
    (member : (key_package, group_secrets) ∈ added)
    (decrypt : w.decrypt C key_package init_priv psks = some (group_secrets, info))
    (suite : old.context.cipher_suite = C.value)
    (tree : (extension extensions .ratchet_tree).elim fetched (decode RatchetTree) = some sent.ratchet_tree)
    (valid : verifyTree C sent.context sent.ratchet_tree.tree = some ())
    (one : (continued group_secrets.psks).length ≤ 1)
    (continues : (continued group_secrets.psks).forM (verifyContinuation groups sent.context) = some ()) :
    ∃ new ∈ processWelcome C w key_package init_priv leaf_priv psks fetched groups, new.Knows := by
  obtain ⟨S, signer, hS, -⟩ := knows_createCommit create knows
  obtain ⟨-, -, signature⟩ := verify_createGroupInfo (pair _ hS) signed
  obtain ⟨tbs, htbs, signature⟩ := Option.bind_eq_some_iff.1 signature
  obtain ⟨mine, hmine⟩ : ∃ mine, write key_package.leaf_node = some mine := by
    simp only [Welcome.decrypt, KeyPackage.ref, Option.bind_eq_bind, Option.bind_eq_some_iff] at decrypt
    obtain ⟨_, ⟨_, e, -⟩, -⟩ := decrypt
    by_contra! n
    change struct _ = _ at e
    simp [struct, Option.eq_none_iff_forall_ne_some.2 n] at e
  simp only [createCommit, returns_bind, returns_lift, returns_pure] at create
  obtain ⟨_, -, list, -, _, vl, ⟨_, e, a⟩, apply, ⟨⟨t⟩, L⟩, leaf, ⟨t₁, _, fresh, s₀⟩, cp, _, -, secret, cs, psk, hp,
    _, -, ⟨context, joiner, secrets, tag⟩, next, interim, hi, _, hg, n, index, ⟨⟩⟩ := create
  obtain ⟨⟨-, same, -, -, leaves⟩, derived, htag⟩ := nextEpoch_spec next
  obtain ⟨epoch_secret, he, derived⟩ := Option.bind_eq_some_iff.1 derived
  obtain ⟨⟨i, _⟩, ha, this⟩ := List.mem_map.1 (mapM_eq_some.1 hg ▸ List.mem_map_of_mem member : some _ ∈ _)
  simp only [createGroupInfo, returns_bind, returns_lift, returns_pure, Option.bind_eq_bind, Option.bind_eq_some_iff]
    at signed this
  obtain ⟨M, hM, path_secret, hps, ⟨⟩⟩ := this
  obtain ⟨_, htag', _, -, _, -, rfl⟩ := signed
  cases htag'.symm.trans htag
  obtain ⟨holds, ne⟩ := ((apply_spec (n := 0) (p := fun _ => True) (keys := []) apply).1 _ ha).committerLeaf leaf
  replace hM := Place.leaf_eq_some.1 hM
  replace ne : M ≠ L := by
    rintro rfl
    exact ne.1 (fun h => (sender_stays vl apply h (knows _ h)).2 _ ha rfl) hM
  rw [show S = L from Place.index_injective ((t₁.member_eq_some.1 hS).1.trans (uint_eq_some.1 index))] at hS
  obtain ⟨derivedKeys, hk, holds⟩ : ∃ ks, pathKeys C t₁ n M path_secret = some ks ∧
      Holds ⟨t₁⟩ i (· = key_package.leaf_node) (ks.map (·.1) ++ []) := by
    obtain ⟨-, ⟨⟩, -, -, rfl⟩ | ⟨_, _, s, _, _, _, update, -, encrypt, -, rfl⟩ := createPath_spec cp
    · cases hps; exact ⟨[], rfl, holds⟩
    simp only [Option.mapM_some, commonPathSecret, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at hps
    obtain ⟨_, ⟨m, hm, s', hs, ⟨⟩⟩, rfl⟩ := hps
    have lt := (List.findIdx?_eq_some_iff_getElem.1 hm).1
    have derive := derive_isSome update encrypt lt hs cs
    rw [← dropWhile_eq_drop hm] at derive
    refine ⟨_, ?_, holds.merge (mergeUpdatePath_updateDirectPath update encrypt) hM ne (derive_spec derive)⟩
    simp only [pathKeys, hS, derive, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, guard_eq_some]
    exact ⟨(), by rw [dropWhile_eq_drop hm]; simpa using lt, rfl⟩
  obtain ⟨M', _, hM', rfl, above⟩ := holds
  obtain ⟨b, c⟩ := t₁.member_eq_some.1 hM'
  obtain rfl : M' = M := Place.index_injective (b.trans hM.symm)
  have found : t₁.members.find? (write ·.2 = some mine) = some (M', key_package.leaf_node) := by
    obtain ⟨⟨N, y⟩, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (write ·.2 = some mine)).2
      ⟨_, t₁.mem_members.2 c, decide_eq_true hmine⟩)
    obtain rfl : y = _ := write_injective (by simpa using List.find?_some h) hmine
    by_contra ne
    exact (keys_distinct leaves c (t₁.mem_members.1 (List.mem_of_find?_eq_some h)) (by rintro rfl; exact ne h)).1 rfl
  simp only [processWelcome, GroupInfo.verify, Option.mem_def, decrypt, tree, hS, htbs, signature, valid, hi, hmine,
    found, hk, hp, he, derived, htag, continues, uint_eq_some.2 b.symm, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, guard_eq_some (u := ()).2 one, guard_eq_some (u := ()).2 (same.trans suite),
    guard_eq_some (u := ()).2 trivial]
  exact ⟨_, rfl, M', _, hM', List.mem_cons_self, fun j P node a b c =>
    .tail _ (List.append_nil _ ▸ above j P node a b c :)⟩


/-- 4.2: the keys of a new member are key pairs. -/
theorem pairs_processWelcome [C.Correct] {w key_package init_priv leaf_priv psks fetched groups new}
    (pair : C.Pair key_package.leaf_node.encryption_key leaf_priv)
    (h : processWelcome C w key_package init_priv leaf_priv psks fetched groups = some new) :
    ∀ p ∈ new.keys, C.Pair p.1 p.2 := by
  simp only [processWelcome, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, keys, _, -, _, -, _, -, _, -, _, -, _, -, _, -, ⟨⟩⟩ := h
  refine List.forall_mem_cons.2 ⟨pair, ?_⟩
  unfold pathKeys at keys
  split at keys
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at keys
    obtain ⟨_, -, _, -, _, h, ⟨⟩⟩ := keys
    exact pairs_derive h
  · cases keys; simp

end Standards.Rfc9420
