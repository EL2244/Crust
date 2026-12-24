import Theorems.Rfc9420Second.Stage

/-! The two texts of RFC 9420 agree on creating and processing Commits. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032 Proposed Mathematics
open Rfc9846 (uint16 uint32 uint64)
variable (C : Rfc9420.Suite) {A : Application} {psks : PSKs} {operation : ResumptionPSKUsage}
  {g₁ : Rfc9420.Group} {g : Group} {received : List Rfc9420.AuthenticatedContent} {cache : Cache}
  {r : Front C} {st : Staged C.second} {d : Nat} {t₁ : Rfc9420.Tree d} {t : Tree}

/-- 12.4.1: the provisional context. -/
theorem provisional (h : g₁.Same g) (hr : r.Same C g st) (ht : t₁.Same t) (c : GroupContext) :
    (provisionalContext C g₁.context t₁ r.extensions).map (·.second) = some c ↔
      st.provisional C.second t = .ok c ∧ c.epoch < 2 ^ 64 := by
  simp [provisionalContext, Staged.provisional, eq_ok, root ht, hash C ht, hr.context, h.context, uint,
    Option.bind_eq_some_iff, GroupContext.second]
  grind [BitVec.toNat_ofNatLT]

structure Epoch.Same (x : Rfc9420.GroupContext × C.Secret × EpochSecrets C × Rfc9420.MAC) (e : Epoch C.second) :
    Prop where
  context : e.context = x.1.second
  joiner : e.joiner_secret = x.2.1
  secrets : deriveSecrets C e.epoch_secret = some x.2.2.1
  tag : e.confirmation_tag = x.2.2.2
  interim : (interim_transcript_hash C x.1.confirmed_transcript_hash x.2.2.2).map (·.toList) =
    some e.interim_transcript_hash

private theorem fits {S : Suite} {c init commit psk w x signature e}
    (h : g.advance S c init commit psk w x signature = .ok e) : c.epoch < 2 ^ 64 := by
  simp only [bind_ok, Group.advance, Rfc9420Second.joinerSecret] at h
  obtain ⟨_, -, -, ⟨-, -, _, encoded, -⟩, -⟩ := h
  obtain ⟨c₁, e⟩ := of_encode groupContext encoded
  exact (congrArg GroupContext.epoch e).ge.trans_lt c₁.epoch.isLt

theorem advance (hC : C.Hmac) (hA : Plain A psks operation) (h : g₁.Same g) (hr : r.Same C g st) (ht : t₁.Same t)
    (w : WireFormat) (x : Rfc9420.FramedContent) (hx : x.content_type = .commit) (signature : Bytes)
    (init commit psk : C.Secret) :
    Option.Rel (fun a e => Epoch.Same C a e ∧ e.psk_secret = psk)
      ((nextEpoch C g₁ t₁ r.extensions w x signature init commit psk).bind fun a =>
        (interim_transcript_hash C a.1.confirmed_transcript_hash a.2.2.2).map fun _ => a)
      (do require .invalid (t.leavesValid C.second A st.context)
          g.advance C.second (← st.provisional C.second t) init commit psk w.second x.second signature :
              Result _).toOption := by
  cases hp : provisionalContext C g₁.context t₁ r.extensions with
  | none =>
    refine rel_iff.2 ⟨by simp [nextEpoch, hp], fun e he => ?_⟩
    simp only [← eq_ok, bind_ok] at he
    obtain ⟨-, -, c, hc, he⟩ := he
    have := (provisional C h hr ht c).2 ⟨hc, fits he⟩
    simp [hp] at this
  | some c =>
    have ⟨e, _⟩ := (provisional C h hr ht c.second).1 (by simp [hp])
    have valid : t.leavesValid C.second A st.context = t.leavesValid C.second A c.second := by
      simp only [Staged.provisional, bind_ok, pure_ok] at e
      obtain ⟨_, -, e⟩ := e
      rw [← e]; rfl
    have unit (x : Option Unit) : guard (x = some ()) = x := by cases x <;> simp [guard]
    simp [nextEpoch, hp, e, Group.advance, valid, leavesValid C hA ht, confirmedHash C _ _ _ _ hx, h.interim,
      Option.bind_map, Option.bind_assoc, unit]
    refine rel_bind_same fun _ _ => rel_bind_same fun a _ => ?_
    erw [joinerSecret C init commit { c with confirmed_transcript_hash := a.toList }]
    refine rel_bind_same fun joiner _ => ?_
    erw [epochSecret C _ psk { c with confirmed_transcript_hash := a.toList }]
    refine rel_bind_same fun epoch _ => ?_
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (deriveSecrets_isSome C epoch)
    erw [hs, Option.bind_some, confirmationTag C hC hs { c with confirmed_transcript_hash := a.toList }]
    refine rel_bind_same fun tag _ => ?_
    rw [interimHash]
    cases hi : interim_transcript_hash C a.toList tag <;> simp
    exact ⟨rfl, rfl, hs, rfl, by simp [hi]⟩

/-- 12.2: the conditions on the new leaf of the committer. -/
def Replaces (g : Group) (sender : Sender) (st : Staged C.second) (l : LeafNode) : Prop :=
  ∀ L ∈ if sender = .new_member_commit then removes st.proposals else [st.leaf],
    ∃ old ∈ g.tree.leaf L, l.fields.encryption_key ≠ old.fields.encryption_key

theorem admits (hA : Plain A psks operation) (sender commit l) : g.admits C.second A sender commit st l t ↔
    (Rfc9420Second.pathRequired st.proposals → l.isSome) ∧ Listed A g sender commit st.leaf st.proposals ∧
      (∀ x ∈ l, Replaces C g sender st x) ∧ t.leavesValid C.second A st.context := by
  have replaces (l m : LeafNode) : l.replaces A m ↔ l.fields.encryption_key ≠ m.fields.encryption_key := by
    simp [LeafNode.replaces, hA.succeeds]
  have required : (inits st.proposals).length = 1 → Rfc9420Second.pathRequired st.proposals := fun h => by
    obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos (h ▸ Nat.one_pos :)
    obtain ⟨⟨s, p⟩, hp, e⟩ := List.mem_filterMap.1 hk
    refine decide_eq_true (.inr ⟨_, List.mem_map_of_mem hp, ?_⟩)
    cases p <;> simp [Proposal.type] at e ⊢
  simp only [Group.admits, Listed, Replaces, Rfc9420Second.external, byValue, replaces, decide_eq_true_eq]
  split <;> cases l <;> simp <;> grind

theorem replacesKey (h : g₁.Same g) (hr : r.Same C g st) (l : Rfc9420.LeafNode) :
    Replaces C g .new_member_commit st l.second ↔ replacesKey g₁.ratchet_tree r.list l = some () := by
  simp only [Replaces, Rfc9420.replacesKey, forM_eq_some, hr.list, removes_eq, ↓reduceIte, List.forall_mem_map,
    member h.tree]
  simp [Option.bind_eq_some_iff]; grind

/-- 12.3. -/
theorem initSecret {m₁ : Rfc9420.Member C} {m} (h : m₁.Same m) (list : Proposals) :
    (m.initSecret C.second list.second).toOption = initSecret C m₁.secrets list := by
  unfold Member.initSecret Rfc9420.initSecret
  rw [inits_eq]
  cases list.ofType .external_init <;>
    simp [derive C h.secrets, field, externalPair C h.secrets, receiveInit, Option.bind_map]

/-- 12.4.2. -/
theorem fresh (ht : t₁.Same t) (p : Rfc9420.UpdatePath) : p.second.fresh t ↔ ∀ x ∈ Place.subtree .root,
    ∀ key ∈ t₁.encryption_key x, key ∉ p.leaf_node.encryption_key :: p.nodes.map (·.encryption_key) := by
  simp only [UpdatePath.fresh, decide_eq_true_eq, root ht, inorder, List.forall_mem_map, key ht]
  simp [UpdatePath.second, UpdatePathNode.second]; grind

/-- 7.5. -/
theorem retain (ht : t₁.Same t) (keys : PrivateKeys C) : t.retain C.second keys = deleteOutdated C t₁ keys := by
  simp [Tree.retain, deleteOutdated, root ht, inorder, ← key ht, AnyPlace.second]

theorem merge_depth {S : Suite} {L tree} {path : Option UpdatePath}
    (h : path.elim (.ok t) (t.merge S L) = .ok tree) : tree.depth = t.depth := by
  cases path <;> simp only [Option.elim, Tree.merge, bind_ok, pure_ok, Except.ok.injEq] at h
  · rw [h]
  · obtain ⟨_, -, -, -, rfl⟩ := h; rfl

theorem merge_keeps {S : Suite} {L p tree} (hL : L < 2 ^ t.depth) (h : t.merge S L p = .ok tree) :
    (∀ M, tree.leaf M = if M = L then some p.leaf_node else t.leaf M) ∧
      (tree.filteredDirectPath L).map tree.key = (p.nodes.map (·.encryption_key)).map some := by
  simp only [Tree.merge, bind_ok, pure_ok, Prod.exists] at h
  obtain ⟨_, _, h, -, -, rfl⟩ := h
  exact ⟨fun _ => leaf_withPath hL, (withPath_keys hL h _).2⟩

/-- The steps of `Member.process` that concern the path. -/
def pathSteps (m : Member C.second) (st : Staged C.second) :
    Option UpdatePath → Option (Tree × Keyring C.second × C.Secret)
  | none => if Rfc9420Second.pathRequired st.proposals then none else some (st.tree, [], zero C.second)
  | some p => do
    guard (p.fresh st.tree)
    let tree ← (st.tree.merge C.second st.leaf p).toOption
    let c ← (st.provisional C.second tree).toOption
    guard (c.epoch < 2 ^ 64)
    (tree, ·) <$> (Rfc9420Second.decryptPath C.second tree st.leaf (st.joiners.map (·.1)) c p m.leaf m.keys).toOption

theorem processPath {m₁ : Rfc9420.Member C} {m} (h : m₁.Same m) (hr : r.Same C m.toGroup st)
    (me : (st.tree.leaf m.leaf).isSome) (path : Option Rfc9420.UpdatePath) :
    Option.Rel (fun x y => x.1.Same y.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.toList = x.2.2)
      (processPath C m₁ r.list r.tree.tree r.extensions r.leaf (r.added.filterMap (Place.leaf _ ·.1)) path)
      (pathSteps C m st (path.map (·.second))) := by
  rcases path with _ | p
  · simp only [Rfc9420.processPath, pathSteps, Option.map, hr.list, pathRequired]
    cases r.list.pathRequired <;> simp [guard, hr.tree]; rfl
  have lt : r.leaf.index < 2 ^ st.tree.depth := by rw [hr.tree.depth]; exact (index_lt r.leaf).1
  have source : (mergeUpdatePath C r.tree.tree r.leaf p).isSome → p.leaf_node.leaf_node_source = .commit := by
    rcases p with ⟨⟨_, _, _, _, _ | _ | _, _⟩, _⟩ <;>
      simp [mergeUpdatePath, LeafNode.parent_hash, Option.isSome_iff_exists, Option.bind_eq_some_iff]
  have joiners : st.joiners.map (·.1) = numbers (r.added.map (·.1)) := by simp [hr.added]
  have merged := merge C hr.tree r.leaf p
  simp only [Rfc9420.processPath, pathSteps, Option.map, fresh hr.tree, hr.leaf, Option.bind_eq_bind, joiners, h.leaf,
      h.keys]
  generalize e₁ : mergeUpdatePath .. = x, e : Except.toOption (Tree.merge ..) = y at *
  cases merged with
  | none => simp
  | @some t₁ t same =>
    have ⟨leaf, keys⟩ := merge_keeps lt (eq_ok.2 e)
    obtain ⟨⟨M, l⟩, hM⟩ : ∃ x, t₁.member m₁.leaf_index = some x := by
      rw [← Option.isSome_iff_exists, ← Option.isSome_map (f := (·.2.second)), ← member same, leaf, ← h.leaf]
      split <;> simp [me]
    simp only [source rfl, guard_eq_some (u := ()).2, Option.bind_some, hM, ← index_member hM]
    refine rel_bind_same fun _ _ => ?_
    have prov := provisional C h.group hr same
    cases hp : provisionalContext C m₁.context t₁ r.extensions with
    | none => refine rel_iff.2 ⟨by simp, ?_⟩; simp_all [Option.bind_eq_some_iff, ← eq_ok]
    | some c =>
      have ⟨e, fits⟩ := (prov c.second).1 (by simp [hp])
      have := decryptPath C same r.leaf M (r.added.map (·.1)) c p m₁.keys (by
        simpa [filteredDirectPath same, Function.comp_def, ← key same, AnyPlace.second, UpdatePath.second,
            UpdatePathNode.second] using keys)
      simp only [e, toOption_ok, Option.bind_some, guard_eq_some (u := ()).2 fits, List.filterMap_map] at this ⊢
      erw [← this]
      cases Except.toOption (Rfc9420Second.decryptPath ..) <;> simp [same]

private theorem pathSteps_iff {m : Member C.second} {path tree pairs commit c}
    (hc : st.provisional C.second tree = .ok c) (fits : c.epoch < 2 ^ 64) :
    pathSteps C m st path = some (tree, pairs, commit) ↔ (∀ p ∈ path, p.fresh st.tree) ∧
      path.elim (.ok st.tree) (st.tree.merge C.second st.leaf) = .ok tree ∧
      (Rfc9420Second.pathRequired st.proposals → path.isSome) ∧
      path.elim (.ok ([], zero C.second)) (fun p =>
          Rfc9420Second.decryptPath C.second tree st.leaf (st.joiners.map (·.1))
        c p m.leaf m.keys) = .ok (pairs, commit) := by
  cases path <;> simp [pathSteps, Option.bind_eq_some_iff, ← eq_ok] <;> grind

private theorem process_iff {S : Suite} {m m' : Member S} {a commit path}
    (h : a.content.content = .commit ⟨commit, path⟩) : m.process S A cache a = .ok (some m') ↔
      a.content.epoch = m.context.epoch ∧ a.verify S m.tree m.context = .ok () ∧ ∃ st tree c pairs secret init e,
        m.stage S A cache a.content.sender commit = .ok st ∧ (∀ p ∈ path, p.fresh st.tree) ∧
        path.elim (.ok st.tree) (st.tree.merge S st.leaf) = .ok tree ∧
        m.admits S A a.content.sender commit st (path.map (·.leaf_node)) tree ∧ m.leaf ∉ removes st.proposals ∧
        st.provisional S tree = .ok c ∧ path.elim (.ok ([], zero S)) (fun p => Rfc9420Second.decryptPath S tree st.leaf
          (st.joiners.map (·.1)) c p m.leaf m.keys) = .ok (pairs, secret) ∧ m.initSecret S st.proposals = .ok init ∧
        m.advance S c init secret st.psk_secret a.wire_format a.content a.auth.signature = .ok e ∧
        a.auth.confirmation_tag = some e.confirmation_tag ∧ m' = ⟨⟨e.context, tree, e.interim_transcript_hash⟩, m.leaf,
          tree.retain S (pairs ++ m.keys), e.epoch_secret⟩ := by
  have ite (p : Prop) [Decidable p] (x : Result (Option (Member S))) :
      (if p then pure none else x) = .ok (some m') ↔ ¬p ∧ x = .ok (some m') := by split <;> simp [*, pure_ok]
  simp only [Member.process, h, bind_ok, ite, pure_ok, exists_unit, Prod.exists]
  simp only [require, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  grind

private theorem path_keeps (hr : r.Same C g st) {path : Option UpdatePath} {tree : Tree}
    (h : path.elim (.ok st.tree) (st.tree.merge C.second st.leaf) = .ok tree) :
    ∀ M ≠ st.leaf, tree.leaf M = st.tree.leaf M := by
  cases path with
  | none => cases h; simp
  | some p => have := merge_keeps (by rw [hr.tree.depth, hr.leaf]; exact (index_lt r.leaf).1) h; grind

/-- 12.4.2: the first text takes a message whose signature has been checked. -/
theorem process (hC : C.Hmac) (hA : Plain A psks operation) {m₁ : Rfc9420.Member C} {m} (h : m₁.Same m)
    (me : (m.tree.leaf m.leaf).isSome) (hc : Received C m.toGroup received cache) (a : Rfc9420.AuthenticatedContent) :
    Option.Rel Member.Same ((a.verifySignature C m₁.context m₁.ratchet_tree.tree).bind fun _ =>
      processCommit C m₁ a received operation psks) (m.process C.second A cache a.second).toOption.join := by
  have signed := verify C h.group.tree m₁.context a
  rw [← h.group.context] at signed
  rw [← signed]
  rcases a with ⟨w, ⟨group_id, epoch, s, data, _ | _ | _, commit⟩, signature, tag⟩
  iterate 2 simp [processCommit, Member.process, AuthenticatedContent.second, FramedContent.second,
    Rfc9420.FramedContent.content]
  obtain ⟨commit, path⟩ := commit
  let x : Rfc9420.FramedContent := ⟨group_id, epoch, s, data, .commit, ⟨commit, path⟩⟩
  have second (m') := process_iff (A := A) (cache := cache) (m := m) (m' := m')
    (a := AuthenticatedContent.second ⟨w, x, signature, tag⟩) rfl
  have hm (hv : (AuthenticatedContent.second ⟨w, x, signature, tag⟩).verify C.second m.tree m.context = .ok ()) (L)
      (hL : s.second = .member L) : (m.tree.leaf L).isSome := by
    simp only [AuthenticatedContent.verify, bind_ok, AuthenticatedContent.second, FramedContent.second,
      Rfc9420Second.senderKey, hL, x, orElse_ok, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨_, hv, -⟩, -⟩ := hv
    simp [hv]
  have ep : epoch.toNat = m.context.epoch ↔ epoch = m₁.context.epoch := h.group.context ▸ BitVec.toNat_inj
  have removed (r : Front C) :
      m.leaf ∉ removes r.list.second ↔ ∀ y ∈ r.list.ofType .remove, y.2.removed ≠ m₁.leaf_index := by
    simp [removes_eq, h.leaf, BitVec.toNat_inj]
  have external : s.second = .new_member_commit ↔ s.sender_type = .new_member_commit := by
    rcases s with ⟨_ | _ | _ | _, _⟩ <;> simp [Sender.second]
  refine rel_iff.2 ⟨fun m₁' e => ?_, fun m' e => ?_⟩
  · simp only [processCommit, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, exists_unit, ← eq_ok,
      Option.pure_def, Option.some.injEq] at e
    obtain ⟨hv, hep, list, res, val, rem, ⟨t, extensions, added⟩, ap, ⟨t', L⟩, leaf, rep, ⟨t₁, pairs, secret₁⟩, hp, psk,
      hpsk, init, hi, n, hn, rfl, i, hint, rfl⟩ := e
    let r : Front C := ⟨list, extensions, added, t', L, psk⟩
    obtain ⟨same, listed, kept, -, stays, -, stage⟩ :=
      stage_of_front C hA h.group hc (r := r) ⟨res, val, ⟨t, ap, leaf⟩, hpsk⟩ (hm hv)
    generalize staged _ _ _ _ = st at *
    have rem := same.list ▸ (removed r).2 rem
    obtain ⟨⟨tree, _, secret⟩, steps, ht, rfl, rfl⟩ := some_rel (hp ▸ processPath C h same (stays _ rem me) path)
    have adv := advance C hC hA h.group same ht w x rfl signature init secret psk
    erw [hn, Option.bind_some, hint] at adv
    obtain ⟨e, he, se, -⟩ := some_rel adv
    simp only [← eq_ok, bind_ok, require_ok, exists_const] at he
    obtain ⟨lv, c, hcx, he⟩ := he
    obtain ⟨fr, mg, req, dec⟩ := (pathSteps_iff C hcx (fits he)).1 steps
    refine ⟨⟨⟨_, _, _⟩, _, _, _⟩, Option.join_eq_some_iff.2 (eq_ok.1 ((second _).2 ⟨ep.2 hep, hv, st, tree, c, _,
        secret, init, e,
      stage _ (path_keeps C same mg) lv, fr, mg, (admits C hA ..).2 ⟨by simpa using req, listed, ?_, lv⟩, rem, hcx, dec,
      by rw [eq_ok, same.list, initSecret C h]; exact hi, same.psk_secret ▸ he, (congrArg some se.tag).symm, rfl⟩)),
      ⟨se.context, ht, by simpa [hint, eq_comm] using se.interim⟩, h.leaf, h.keys ▸ retain C ht _, se.secrets⟩
    rcases path with _ | p <;> rintro _ ⟨⟩
    change Replaces C _ s.second st p.leaf_node.second
    by_cases hs : s.second = .new_member_commit
    · exact hs ▸ (replacesKey C h.group same _).2 (isSome_unit.1 (rep (external.1 hs) p rfl))
    · obtain ⟨old, ho⟩ := Option.isSome_iff_exists.1 (kept hs).2
      have := of_decide_eq_true (fr _ rfl) _ (.head _) (.leaf st.leaf) (mem_inorder.2 (under_root.2
        (within_iff.2 ⟨Nat.zero_le _, leaf_lt ((kept hs).1.trans ho)⟩)))
      simp only [Replaces, hs, ↓reduceIte, List.forall_mem_singleton]
      exact ⟨old, ho, fun e => this (by simp [Tree.key, Tree.entry, Node.leaf, (kept hs).1, ho, ← e]; rfl)⟩
  · obtain ⟨hep, hv, st, tree, c, pairs, secret, init, e, stage, fr, mg, adm, rem, hcx, dec, hi, he, tg, rfl⟩ :=
      (second _).1 (eq_ok.2 (Option.join_eq_some_iff.1 e))
    obtain ⟨req, listed, rep, lv⟩ := (admits C hA ..).1 adm
    obtain ⟨_, hash, -⟩ := bind_ok.1 hcx
    obtain ⟨r, holds, rfl⟩ := front_of_stage C hA h.group hc stage listed (merge_depth mg ▸ depth_le hash)
    obtain ⟨same, -, -, -, stays, -⟩ := stage_of_front C hA h.group hc holds (hm hv)
    obtain ⟨res, val, ⟨t, ap, leaf⟩, hpsk⟩ := holds
    obtain ⟨⟨t₁, _, _⟩, hp, ht, rfl, rfl⟩ := rel_some (((pathSteps_iff C hcx (fits he)).2
      ⟨fr, mg, by simpa using req, dec⟩ :) ▸ processPath C h same (stays _ rem me) path)
    have adv := advance C hC hA h.group same ht w x rfl signature init secret r.psk_secret
    rw [eq_ok.1 (bind_ok.2 ⟨(), require_ok.2 lv, bind_ok.2 ⟨c, hcx, same.psk_secret ▸ he⟩⟩)] at adv
    obtain ⟨n, hn, se, -⟩ := rel_some adv
    obtain ⟨_, hn', hint⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨i, hint', rfl⟩ := Option.map_eq_some_iff.1 hint
    obtain rfl : tag = _ := (Option.some.inj tg).trans se.tag
    rw [eq_ok, same.list, initSecret C h] at hi
    simp only [processCommit, Option.isSome_iff_exists, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      exists_unit, ← eq_ok]
    refine ⟨_, hv, ep.1 hep, _, res, val, (removed r).1 (same.list ▸ rem), _, ap, _, leaf, fun hs p hp => ?_, _, hp, _,
      hpsk, _, hi, _, hn', rfl, _, hint', rfl⟩
    have := rep p.leaf_node.second (by cases hp; rfl)
    exact (replacesKey C h.group same _).1 (by rwa [← external.2 hs])

/-- 12.4.1: what the second text takes for a path. -/
def input (random : CommitRandom C) (l : Rfc9420.LeafNode × C.Signature.PrivateKey) : PathInput C.second :=
  ⟨random.path_secret_0, random.leaf, l.1.second.fields, (l.2, random.leafSignature), random.encap⟩

private theorem createPath (hr : r.Same C g st) (random leaf_node) (old : Rfc9420.GroupContext) :
    let first := (createPath C old r.list r.tree.tree r.extensions r.leaf (r.added.filterMap (Place.leaf _ ·.1))
      random leaf_node).run.join
    let update := ((leaf_node.map (input C random)).mapM
      (Rfc9420Second.updatePath C.second st.tree old.group_id st.leaf)).value
    let path (u : Option (Updated C.second)) (c : GroupContext) := (u.bind fun u => (u, ·) <$> leaf_node.map
      (input C random)).mapM (m := Result) fun (u, input) =>
        Rfc9420Second.encryptPath C.second u st.leaf (st.joiners.map (·.1)) c input.encap
    (∀ x ∈ first, ∃ u ∈ update, x.1.Same (u.elim st.tree (·.tree)) ∧ (r.list.pathRequired → u.isSome) ∧
      (∀ M ≠ st.leaf, (u.elim st.tree (·.tree)).leaf M = st.tree.leaf M) ∧
      u.map (·.leaf_node) = x.2.1.map (·.leaf_node.second) ∧ u.elim [] (fun u => u.leaf_pair :: u.node_pairs) =
          x.2.2.1 ∧
      commit_secret C x.1 r.leaf x.2.2.2 = some (u.elim (zero C.second) (·.commit_secret)).toList ∧
      (∀ M : Rfc9420.Leaf _, (u.mapM (m := Result) fun v : Updated C.second => do
          orElse .unknown v.path_secrets[← (u.elim st.tree (·.tree)).meeting st.leaf M.index]?).toOption.map
          (Option.map Vector.toList) = (x.2.2.2.mapM (commonPathSecret C x.1 r.leaf M)).map (Option.map
              (·.path_secret))) ∧
      ∀ c ∈ provisionalContext C old x.1 r.extensions, (write c).isSome →
        path u c.second = .ok (x.2.1.map (·.second))) ∧
    ∀ u ∈ update, (r.list.pathRequired → u.isSome) → (∀ t₁ : Rfc9420.Tree r.tree.d, t₁.Same (u.elim st.tree (·.tree)) →
      ∃ c ∈ provisionalContext C old t₁ r.extensions, ∃ p, path u c.second = .ok p) → first.isSome := by
  rcases leaf_node with _ | ⟨l, key⟩
  · cases h : r.list.pathRequired <;> simp [Rfc9420.createPath, h, guard, hr.tree, commit_secret, Signing.value]
    exact ⟨rfl, fun _ _ _ => rfl⟩
  have joiners : st.joiners.map (·.1) = numbers (r.added.map (·.1)) := by simp [hr.added]
  cases hs : random.path_secret_0 with
  | none => simp [Rfc9420.createPath, hs, input, Rfc9420Second.updatePath]
  | some secret =>
    have up := updatePath C hr.tree r.leaf l old.group_id key secret random.leaf random.leafSignature random.encap
    simp only [Rfc9420.createPath, hs, input, join_bind, join_lift, Option.bind_some, Option.map_some,
        Option.mapM_some, value_map, hr.leaf, joiners]
    generalize Option.join (updateDirectPath ..).run = x, e : Signing.value _ = y at *
    cases up with
    | none => simp
    | @some x u same =>
      have enc (c) := encryptPath C same (r.added.map (·.1)) c random.encap
      simp only [List.map_map, List.filterMap_map, Function.comp_def] at enc
      simp [Option.bind_eq_some_iff, eq_ok, enc, Option.isSome_iff_exists, Function.comp_def]
      refine ⟨?_, fun H => by have := H _ same.tree; grind⟩
      rintro _ _ _ _ c hc nodes hn rfl rfl rfl rfl
      refine ⟨same.tree, fun M ne => ?_, ⟨_, rfl, same.leaf.symm⟩, same.keys, by
        simp [commit_secret, path_secret, same.commit], fun M => ?_, by grind⟩
      · simp only [Rfc9420Second.updatePath, value_bind, value_lift, value_pure, Option.bind_eq_some_iff,
          Option.some.injEq] at e
        obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := e
        exact (leaf_withPath (by rw [hr.tree.depth]; exact (index_lt r.leaf).1)).trans (if_no ne ..)
      · simp only [meeting same.tree, commonPathSecret, same.secrets, path_secret, Option.mapM_some]
        cases hi : List.findIdx? _ _ <;> simp
        simp [(List.findIdx?_eq_some_iff_getElem.1 hi).1]

/-- 2.1. -/
theorem struct_isSome (l : List (Option Bytes)) : (Rfc9420.struct l).isSome ↔ ∀ x ∈ l, x.isSome := by
  unfold Rfc9420.struct; induction l <;> simp_all [Option.isSome_iff_exists, Option.bind_eq_some_iff]

/-- 12.4.1: the provisional context has the fields of the old context, which is signed, and of the new one. -/
private theorem write_provisional (h : g₁.Same g) {t s x} (leaf : committerLeaf t s = some x) {extensions c}
    (hc : provisionalContext C g₁.context t₁ extensions = some c) {signer w a b data content signature}
    (signed : (Rfc9420Second.signContent C.second signer w ⟨a, b, s.second, data, content⟩ g.context).value =
      some signature) {init commit psk w x e} (he : g.advance C.second c.second init commit psk w x signature = .ok e) :
    (write c).isSome := by
  have type : s.second.type ∈ [1, 4] := by
    rcases s with ⟨_ | _ | _ | _, _⟩ <;> simp [committerLeaf, Sender.second, Sender.type] at leaf ⊢
  have old : (write g₁.context).isSome := by
    simp only [Rfc9420Second.signContent, Rfc9420Second.sign, value_bind, value_lift, Option.bind_eq_some_iff, ← eq_ok,
      FramedContentTBS, versioned, Format.after, Format.pair, Format.encode, toBeSigned, Format.onlyIf, Format.made,
      type, ↓reduceIte, bind_ok, orElse_ok, Option.some.injEq, exists_eq_left', id] at signed
    obtain ⟨_, ⟨_, -, _, ⟨_, -, _, ⟨_, -, _, e, -⟩, -⟩, -⟩, -⟩ := signed
    rw [← groupContext.write, ← h.context, e]; rfl
  simp only [bind_ok, Group.advance, Rfc9420Second.joinerSecret] at he
  obtain ⟨x, -, -, ⟨-, -, _, new, -⟩, -⟩ := he
  replace new := (groupContext.write { c with confirmed_transcript_hash := x }).symm.trans (eq_ok.1 new)
  simp only [provisionalContext, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
  obtain ⟨_, -, _, -, rfl⟩ := hc
  replace new := Option.isSome_iff_exists.2 ⟨_, new⟩
  erw [struct_isSome] at old new ⊢
  simp_all

structure Committed.Same (x : Rfc9420.AuthenticatedContent × Rfc9420.Member C ×
    List (Rfc9420.KeyPackage × Rfc9420.GroupSecrets)) (c : Committed C.second) : Prop where
  message : c.message = x.1.second
  member : x.2.1.Same c.member
  joiners : (c.joiners.map fun j => (j.1, ⟨c.epoch.joiner_secret, j.2.map (·.toList), c.psks⟩)) =
    x.2.2.map fun j => (j.1.second, j.2.second)

private theorem replaces (h : g₁.Same g) (hr : r.Same C g st) {s : Rfc9420.Sender}
    (kept : s.second ≠ .new_member_commit → st.tree.leaf st.leaf = g.tree.leaf st.leaf ∧ (g.tree.leaf st.leaf).isSome)
    (free : s.second = .new_member_commit → st.tree.leaf st.leaf = none) (l : Rfc9420.LeafNode) :
    Replaces C g s.second st l.second ↔ r.tree.tree.encryption_key ⟨r.leaf⟩ ≠ some l.encryption_key ∧
      (s.sender_type = .new_member_commit → (Rfc9420.replacesKey g₁.ratchet_tree r.list l).isSome) := by
  have : r.tree.tree.encryption_key ⟨r.leaf⟩ = (st.tree.leaf st.leaf).map (·.fields.encryption_key) := by
    simp [← key hr.tree, hr.leaf, Tree.key, Tree.entry, AnyPlace.second, Place.second, Function.comp_def]
  rcases s with ⟨_ | _ | _ | _, _⟩ <;> simp [Sender.second] at kept free
  case new_member_commit => simp [Sender.second, replacesKey C h hr, this, free, isSome_unit]
  all_goals simp [Replaces, Sender.second, this, kept.1]; grind [Option.isSome_iff_exists]

private theorem joiners (hr : r.Same C g st) (added : ∀ j ∈ r.added, (st.tree.leaf j.1.toNat).isSome)
    {f : Nat → Result (Option C.Secret)} {f₁ : Rfc9420.Leaf r.tree.d → Option (Option PathSecret)}
    (hf : ∀ M, (f M.index).toOption.map (Option.map Vector.toList) = (f₁ M).map (Option.map (·.path_secret)))
    (joiner : Bytes) : (st.joiners.mapM fun j => (j.2, ·) <$> f j.1).toOption.map
      (List.map fun j => (j.1, GroupSecrets.mk joiner (j.2.map (·.toList)) (Proposed.psks st.proposals))) =
      (r.added.mapM (m := Option) fun j => do
        return (j.2, Rfc9420.GroupSecrets.mk joiner (← f₁ (← Place.leaf _ j.1)) r.list.psks)).map
        (List.map fun j => (j.1.second, j.2.second)) := by
  rw [toOption_mapM, ← mapM_map_right, ← mapM_map_right, hr.added, List.mapM_map, hr.list, psks_eq]
  refine Option.ext fun _ => ?_
  rw [mapM_eq_some, mapM_eq_some, List.map_congr_left fun j hj => ?_]
  obtain ⟨M, hM⟩ := exists_leaf (hr.tree.depth ▸ leaf_lt (Option.get_mem (added j hj)))
  have := hf M
  simp only [Function.comp, leaf_eq_some.2 hM, ← hM, toOption_map]
  cases h : f₁ M <;> cases h' : (f M.index).toOption <;> simp_all [GroupSecrets.second]

/-- 12.4.1: for a sender who is a member of the group, or who joins it, and lifetimes that cover the time. -/
theorem commit (hC : C.Hmac) (hA : Plain A psks operation) (h : g₁.Same g) (hc : Received C g received cache)
    (s : Rfc9420.Sender) (hm : ∀ L, s.second = .member L → (g.tree.leaf L).isSome) (keys : PrivateKeys C)
    (init : C.Secret) (key) (commit : List Rfc9420.ProposalOrRef) (leaf_node w data now)
    (current : ∀ x ∈ commit, x.current now) (random : CommitRandom C) :
    Option.Rel (Committed.Same C)
      (createCommit C g₁ keys init s key commit received operation psks leaf_node w data now random).run.join
      (g.commit C.second A cache s.second keys init (commit.map (·.second)) (leaf_node.map (input C random))
        w.second data (key, random.contentSignature)).value := by
  let content (path) : Rfc9420.FramedContent :=
    ⟨g₁.context.group_id, g₁.context.epoch, s, data, .commit, ⟨commit, path⟩⟩
  have sign (path) := signContent C (content path) w g₁.context key random.contentSignature
  have id : g.context.group_id = g₁.context.group_id := h.context ▸ rfl
  have epoch : g.context.epoch = g₁.context.epoch.toNat := h.context ▸ rfl
  rw [← h.context] at sign
  refine rel_iff.2 ⟨fun x e => ?_, fun c e => ?_⟩ <;>
    simp only [createCommit, join_bind, join_lift, join_pure, Option.bind_eq_some_iff, guard_eq_some, exists_unit,
      Option.some.injEq, Group.commit, value_bind, value_lift, value_pure, ← eq_ok, require_ok, id, epoch,
      Option.isSome_iff_exists (x := Option.bind ..)] at e ⊢
  · obtain ⟨-, list, res, val, ⟨t, extensions, added⟩, ap, ⟨t', L⟩, leaf, x, hx, rep, _, hs, psk, hpsk, signature, hsig,
      n, hn, i, hint, groups, hg, index, hi, rfl⟩ := e
    let r : Front C := ⟨list, extensions, added, t', L, psk⟩
    obtain ⟨same, listed, kept, free, -, present, stage⟩ :=
      stage_of_front C hA h hc (r := r) ⟨res, val, ⟨t, ap, leaf⟩, hpsk⟩ hm
    generalize staged _ _ _ _ = st at *
    obtain ⟨u, hu, ht, req, keeps, leaves, fresh, secret, paths, enc⟩ :=
      (createPath C same random leaf_node g₁.context).1 x hx
    obtain rfl := Option.some.inj (hs.symm.trans secret)
    have adv := advance C hC hA h same ht w (content x.2.1) rfl signature init (u.elim (zero C.second)
        (·.commit_secret)) psk
    erw [hn, Option.bind_some, hint] at adv
    obtain ⟨e, he, se, -⟩ := some_rel adv
    simp only [← eq_ok, bind_ok, require_ok, exists_const] at he
    obtain ⟨lv, c, hcx, he⟩ := he
    obtain ⟨c₁, hc₁, rfl⟩ := Option.map_eq_some_iff.1 ((provisional C h same ht c).2 ⟨hcx, fits he⟩)
    have written := write_provisional C h leaf hc₁ ((sign _).trans hsig) he
    have js := joiners C same present (f := fun M => u.mapM fun v => do
      orElse .unknown v.path_secrets[← (u.elim st.tree (·.tree)).meeting st.leaf M]?) paths n.2.1.toList
    erw [hg] at js
    obtain ⟨js, hjs, ejs⟩ := Option.map_eq_some_iff.1 js
    refine ⟨_, ⟨st, stage _ keeps lv, u, hu, (admits C hA ..).2 ⟨by simpa [same.list, pathRequired] using req, listed,
      fun l hl => ?_, lv⟩, _, hcx, _, enc _ hc₁ written, signature, (sign _).trans hsig, e, same.psk_secret ▸ he, js,
      eq_ok.2 hjs, rfl⟩, se.tag ▸ rfl, ⟨⟨se.context, ht, by simpa [hint, eq_comm] using se.interim⟩, ?_,
      fresh ▸ retain C ht _, se.secrets⟩, se.joiner ▸ ejs⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (leaves ▸ hl)
      exact (replaces C h same kept free _).2 (rep p hp)
    · simp only [uint, Option.dite_none_right_eq_some, Option.some.injEq] at hi
      obtain ⟨_, rfl⟩ := hi
      simpa using same.leaf
  · obtain ⟨st, stage, u, hu, adm, c, hcx, path, enc, signature, hsig, e, he, js, hjs, -⟩ := e
    obtain ⟨req, listed, rep, lv⟩ := (admits C hA ..).1 adm
    obtain ⟨_, hash, -⟩ := bind_ok.1 hcx
    have depth : st.tree.depth ≤ 32 := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (depth_le hash)
      rcases leaf_node with _ | l <;> simp at hu
      · rw [← hu]; rfl
      simp only [Rfc9420Second.updatePath, value_bind, value_lift, value_pure, Option.bind_eq_some_iff,
        Option.some.injEq] at hu
      obtain ⟨_, ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩, rfl⟩ := hu; rfl
    obtain ⟨r, holds, rfl⟩ := front_of_stage C hA h hc stage listed depth
    obtain ⟨same, -, kept, free, -, present, -⟩ := stage_of_front C hA h hc holds hm
    obtain ⟨res, val, ⟨t, ap, leaf⟩, hpsk⟩ := holds
    generalize staged _ _ _ _ = st at *
    have prov {t₁ : Rfc9420.Tree r.tree.d} (ht : t₁.Same _) :=
      Option.map_eq_some_iff.1 ((provisional C h same ht c).2 ⟨hcx, fits he⟩)
    have ⟨forth, back⟩ := createPath C same random leaf_node g₁.context
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (back u hu (by simpa [same.list, pathRequired] using req) fun t₁ ht =>
      let ⟨c₁, hc₁, e⟩ := prov ht; ⟨c₁, hc₁, path, e ▸ enc⟩)
    obtain ⟨_, hu', ht, -, -, leaves, -, secret, paths, enc'⟩ := forth x hx
    obtain rfl := Option.some.inj (hu.symm.trans hu')
    obtain ⟨c₁, hc₁, rfl⟩ := prov ht
    obtain rfl := Except.ok.inj ((enc' _ hc₁ (write_provisional C h leaf hc₁ hsig he)).symm.trans enc)
    have adv := advance C hC hA h same ht w (content x.2.1) rfl signature init (u.elim (zero C.second)
        (·.commit_secret)) r.psk_secret
    rw [eq_ok.1 (bind_ok.2 ⟨(), require_ok.2 lv, bind_ok.2 ⟨_, hcx, same.psk_secret ▸ he⟩⟩)] at adv
    obtain ⟨_, hn, -⟩ := rel_some adv
    obtain ⟨n, hn', hint⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨i, hint', rfl⟩ := Option.map_eq_some_iff.1 hint
    have js := joiners C same present (f := fun M => u.mapM fun v => do
      orElse .unknown v.path_secrets[← (u.elim st.tree (·.tree)).meeting st.leaf M]?) paths n.2.1.toList
    erw [eq_ok.1 hjs] at js
    obtain ⟨groups, hg, -⟩ := Option.map_eq_some_iff.1 js.symm
    have : r.leaf.index < 2 ^ 32 :=
        (index_lt r.leaf).1.trans_le (Nat.pow_le_pow_right two_pos (same.tree.depth ▸ depth))
    exact ⟨_, current, _, res, val, _, ap, _, leaf, x, hx, fun p hp => (replaces C h same kept free _).1
      (rep _ (leaves ▸ Option.mem_map_of_mem _ hp)), _, secret, _, hpsk, _, (sign _).symm.trans hsig, _, hn', _,
          hint', _,
      hg, _, dif_yes this .., rfl⟩

end Standards.Rfc9420Second.Agree
