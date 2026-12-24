import Theorems.Rfc9420Second.Proposals

/-! The two texts of RFC 9420 agree on the steps that creating and processing a Commit share. They make their checks in
different orders, so each part is compared in both directions. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032 Proposed Mathematics
open Rfc9846 (uint16 uint32 uint64)
variable (C : Rfc9420.Suite) {A : Application} {psks : PSKs} {operation : ResumptionPSKUsage}
  {g₁ : Rfc9420.Group} {g : Group} {received : List Rfc9420.AuthenticatedContent} {cache : Cache}

/-- 2.1: a value that has an encoding is a value of the first text. -/
theorem of_encode {α β : Type} [Syntax α] {T : Format β} {f : α → β} (h : Agrees T f) {b X} (e : T.encode b = .ok X) :
    ∃ a, f a = b := by
  have := (read_iff T (rest := [])).2 ⟨X, e, rfl⟩
  obtain ⟨a, _, e⟩ := Option.map_eq_some_iff.1 (h.read _ ▸ this)
  exact ⟨a.1, congrArg Prod.fst e⟩

/-- 12.1: the cache holds the messages that were received. -/
abbrev Received (g : Group) (received : List Rfc9420.AuthenticatedContent) (cache : Cache) : Prop :=
  List.Forall₂ (fun a c => g.receive C.second a.second = .ok c) received cache

/-- 12.4: all proposals are given by value. -/
def byValue (commit : List ProposalOrRef) : Bool := commit.all fun | .proposal _ => true | _ => false

private theorem lookup (h : g₁.Same g) (hc : Received C g received cache) (r : Bytes) :
    cache.lookup r = ((received.find? (·.ref C = some r)).bind fun m =>
      (guard (m.content.epoch = g₁.context.epoch) : Option Unit).bind fun _ => match m.content with
        | { sender, content_type := .proposal, select := p, .. } => some (sender, p)
        | _ => none).map fun p : Rfc9420.Sender × Rfc9420.Proposal => (p.1.second, p.2.second) := by
  induction hc with
  | nil => rfl
  | @cons a c _ _ e _ ih =>
    have ref := MakeProposalRef C a
    rcases a with ⟨w, ⟨_, _, _, _, _ | _ | _, p⟩, _⟩ <;>
      simp [Group.receive, AuthenticatedContent.second, FramedContent.second, Rfc9420.FramedContent.content,
        h.context, GroupContext.second, BitVec.toNat_inj, eq_ok, Option.bind_eq_some_iff] at e ref
    obtain ⟨epoch, -, x, hx, rfl⟩ := e
    rw [List.find?_cons, ← ref, hx, List.lookup_cons, ih]
    by_cases e : r = x
    · simp [e, epoch]
    · simp [beq_false_of_ne e, Ne.symm e]

theorem resolve (h : g₁.Same g) (hc : Received C g received cache) (s : Rfc9420.Sender)
    (commit : List Rfc9420.ProposalOrRef) :
    (Rfc9420.resolve C g₁.context.epoch s received commit).map (·.second) =
      (guard (s.sender_type ≠ .member → byValue (commit.map (·.second))) : Option Unit).bind fun _ =>
        ((commit.map (·.second)).mapM (resolve cache s.second)).toOption := by
  simp only [Rfc9420.resolve, toOption_mapM, byValue]
  erw [← mapM_map_right]
  induction commit with
  | nil => simp [guard]
  | cons p commit ih =>
    rw [List.mapM_cons, ih]
    rcases p with ⟨_ | _, p⟩ <;> ext <;>
      simp [ProposalOrRef.second, Rfc9420Second.resolve, lookup C h hc, Option.bind_eq_some_iff] <;> grind

/-- 12.4.1: the steps of the first text that come before the path, and the PSK secret. -/
structure Front where
  list : Proposals
  extensions : List Rfc9420.Extension
  added : List (uint32 × Rfc9420.KeyPackage)
  tree : RatchetTree
  leaf : Rfc9420.Leaf tree.d
  psk_secret : C.Secret

def Front.Holds (r : Front C) (g₁ : Rfc9420.Group) (psks : PSKs) (operation : ResumptionPSKUsage)
    (received : List Rfc9420.AuthenticatedContent) (s : Rfc9420.Sender) (commit : List Rfc9420.ProposalOrRef) : Prop :=
  Rfc9420.resolve C g₁.context.epoch s received commit = some r.list ∧ r.list.validate C g₁ operation s = some () ∧
    (∃ t, r.list.apply g₁ = some (t, r.extensions, r.added) ∧ committerLeaf t s = some ⟨r.tree, r.leaf⟩) ∧
    psks.secret C r.list.psks = some r.psk_secret

structure Front.Same (r : Front C) (g : Group) (s : Staged C.second) : Prop where
  list : s.proposals = r.list.second
  context : s.context = { g.context with epoch := g.context.epoch + 1, extensions := r.extensions.map (·.second) }
  added : s.joiners = r.added.map fun j => (j.1.toNat, j.2.second)
  tree : r.tree.Same s.tree
  leaf : s.leaf = r.leaf.index
  psk_secret : s.psk_secret = r.psk_secret

/-- 12.2: the rules on the list as a whole. -/
def Listed (A : Application) (g : Group) (sender : Sender) (commit : List ProposalOrRef) (L : Nat)
    (ps : List Proposed) : Prop :=
  if sender = .new_member_commit then
    (inits ps).length = 1 ∧ (removes ps).length ≤ 1 ∧ (∀ type ∈ types ps, type ∈ [3, 4, 6]) ∧ byValue commit
  else Rfc9420Second.regular A g.tree L ps

/-- 12.4.1: what `Group.stage` returns. -/
def staged {S : Suite} (g : Group) (sender : Sender) (ps : List Proposed) (psk : S.Secret) : Staged S :=
  let (tree, joiners) := applyToTree g.tree ps
  let context := { applyToContext g.context ps with epoch := g.context.epoch + 1 }
  match sender with
  | .member L => ⟨ps, tree, context, joiners, L, psk⟩
  | _ => ⟨ps, tree.roomy, context, joiners, tree.vacancy, psk⟩

theorem stage_iff {S : Suite} {sender commit s} : g.stage S A cache sender commit = .ok s ↔
    ∃ ps psk, staged g sender ps psk = s ∧ commit.mapM (Rfc9420Second.resolve cache sender) = .ok ps ∧
      (∀ p ∈ ps, Proposed.valid S A g.tree s.context p) ∧ Rfc9420Second.pskSecretOf S A (Proposed.psks ps) = .ok psk ∧
      (sender = .new_member_commit ∨ ∃ L, sender = .member L ∧ ((applyToTree g.tree ps).1.leaf L).isSome) := by
  cases sender <;> simp [Group.stage, eq_ok, Option.bind_eq_some_iff, staged] <;> grind

private theorem distinct {sender commit L ps} (listed : Listed A g sender commit L ps)
    (valid : ∀ L ∈ (updates ps).map (·.1) ++ removes ps, (g.tree.leaf L).isSome) :
    Distinct g.tree ps ∧ (sender ≠ .new_member_commit → L ∉ (updates ps).map (·.1) ++ removes ps) := by
  unfold Listed at listed
  split at listed
  · have : updates ps = [] := List.filterMap_eq_nil_iff.2 fun p hp => by
      have := listed.2.2.1 _ (List.mem_map_of_mem hp)
      rcases p with ⟨_, _ | _ | _ | _ | _ | _ | _⟩ <;> simp [Proposal.type] at this ⊢
    refine ⟨⟨?_, valid⟩, fun h => absurd ‹_› h⟩
    have := listed.2.1
    rcases h : removes ps with _ | ⟨_, _ | _⟩ <;> simp_all
  · simp only [Rfc9420Second.regular, decide_eq_true_eq, List.nodup_cons] at listed
    exact ⟨⟨listed.1.2, valid⟩, fun _ => listed.1.1⟩

private theorem staged_eq {S : Suite} (g : Group) (s ps) (psk : S.Secret) : (staged g s ps psk).proposals = ps ∧
    (staged g s ps psk).context.cipher_suite = g.context.cipher_suite ∧
    (∀ M, (staged g s ps psk).tree.leaf M = (applyToTree g.tree ps).1.leaf M) ∧
    (s = .new_member_commit → (applyToTree g.tree ps).1.leaf (staged g s ps psk).leaf = none) := by
  have (l : List (List Extension)) (c : GroupContext) :
      (l.foldl (fun c extensions => { c with extensions }) c).cipher_suite = c.cipher_suite := by
    induction l generalizing c <;> simp [*]
  cases s <;> simp [staged, applyToContext, this, roomy_spec, (vacancy_isLeast _).1.out]

private theorem staged_same {s : Rfc9420.Sender} {r : Front C} {t}
    (ht : t.Same (applyToTree g.tree r.list.second).1)
    (he : (applyToContext g.context r.list.second).extensions = r.extensions.map (·.second))
    (ha : (applyToTree g.tree r.list.second).2 = r.added.map fun j => (j.1.toNat, j.2.second))
    (leaf : committerLeaf t s = some ⟨r.tree, r.leaf⟩) : r.Same C g (staged g s.second r.list.second r.psk_secret) ∧
      (s.second = .new_member_commit ∨ ∃ L,
          s.second = .member L ∧ ((applyToTree g.tree r.list.second).1.leaf L).isSome) := by
  have (l : List (List Extension)) (c : GroupContext) : l.foldl (fun c extensions => { c with extensions }) c =
      { c with extensions := (l.foldl (fun c extensions => { c with extensions }) c).extensions } := by
    induction l generalizing c with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have context := this (extensions r.list.second) g.context
  rw [← applyToContext, he] at context
  rcases r with ⟨_, _, _, _, _, _⟩
  rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp [committerLeaf, Option.bind_eq_some_iff] at leaf
  · obtain ⟨L, ⟨x, e⟩, rfl, e'⟩ := leaf
    obtain rfl := eq_of_heq e'
    exact ⟨⟨rfl, by simp [staged, Sender.second, context], ha, ht, (index_member e).symm, rfl⟩,
      .inr ⟨_, rfl, by simp [member ht, e]⟩⟩
  · have := freeLeaf ht
    rw [leaf] at this
    exact ⟨⟨rfl, by simp [staged, Sender.second, context], ha, this.1, this.2.symm, rfl⟩, .inl rfl⟩

private theorem present (h : g₁.Same g) {list : Proposals}
    (valid : ∀ p ∈ list, p.2.validate C g₁ operation p.1 = some ()) :
    (∀ x ∈ list.ofType .update, x.1.leaf_index.isSome) ∧
      ∀ L ∈ (updates list.second).map (·.1) ++ removes list.second, (g.tree.leaf L).isSome := by
  have mem {t x} (hx : x ∈ list.ofType t) : (x.1, ⟨t, x.2⟩) ∈ list := by
    obtain ⟨⟨_, _, _⟩, h, e⟩ := List.mem_filterMap.1 hx
    simp only at e; split at e <;> cases e
    subst t; exact h
  have up (x) (hx : x ∈ list.ofType .update) := valid _ (mem hx)
  have re (x) (hx : x ∈ list.ofType .remove) := valid _ (mem hx)
  simp only [Proposal.validate, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some] at up re
  simp only [updates_eq, removes_eq, List.mem_append, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
  refine ⟨by grind, ?_⟩
  rintro _ (⟨_, ⟨x, hx, i, e, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩) <;> simp only [member h.tree, Option.isSome_map] <;> grind

private theorem validate_iff (hA : Plain A psks operation) (g : Group) {s : Rfc9420.Sender} {list : Proposals}
    {commit : List Rfc9420.ProposalOrRef} {L} (psk : (psks.secret C list.psks).isSome)
    (hs : s.second = .new_member_commit ∨ s.second = .member L) :
    list.validate C g₁ operation s = some () ∧ (s.sender_type ≠ .member → byValue (commit.map (·.second))) ↔
      (∀ p ∈ list, p.2.validate C g₁ operation p.1 = some ()) ∧
        Listed A g s.second (commit.map (·.second)) L list.second := by
  rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp [Sender.second] at hs
  · simp [regular C list hA g.tree i (psks_write C psk), Listed, Sender.second, ← hs]
  · simp only [external C list ⟨.new_member_commit, i⟩ rfl, Listed, Sender.second]; simp [and_assoc]

variable (hA : Plain A psks operation) (h : g₁.Same g) (hc : Received C g received cache) {s : Rfc9420.Sender}
  {commit : List Rfc9420.ProposalOrRef}
include hA h hc

/-- 12.4.1: the second text checks new leaves at once, which the first does in the new tree. -/
theorem stage_of_front {r : Front C} (hr : r.Holds C g₁ psks operation received s commit)
    (hm : ∀ L, s.second = .member L → (g.tree.leaf L).isSome) :
    let st := staged g s.second r.list.second r.psk_secret
    r.Same C g st ∧ Listed A g s.second (commit.map (·.second)) st.leaf st.proposals ∧
      (s.second ≠ .new_member_commit → st.tree.leaf st.leaf = g.tree.leaf st.leaf ∧ (g.tree.leaf st.leaf).isSome) ∧
      (s.second = .new_member_commit → st.tree.leaf st.leaf = none) ∧
      (∀ L ∉ removes st.proposals, (g.tree.leaf L).isSome → (st.tree.leaf L).isSome) ∧
      (∀ j ∈ r.added, (st.tree.leaf j.1.toNat).isSome) ∧
      ∀ tree : Tree, (∀ M ≠ st.leaf, tree.leaf M = st.tree.leaf M) → tree.leavesValid C.second A st.context →
        g.stage C.second A cache s.second (commit.map (·.second)) = .ok st := by
  obtain ⟨res, val, ⟨t, ap, leaf⟩, psk⟩ := hr
  have ⟨_, byV, hps⟩ := Option.bind_eq_some_iff.1 ((resolve C h hc s commit).symm.trans (congrArg _ res))
  obtain ⟨e₁, e₂, e₃, e₄⟩ := staged_eq (S := C.second) g s.second r.list.second r.psk_secret
  dsimp only
  generalize e : staged (S := C.second) g s.second r.list.second r.psk_secret = st at *
  have kind : s.second = .new_member_commit ∨ s.second = .member st.leaf := by
    subst e; rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp [committerLeaf, Sender.second, staged] at leaf ⊢
  have ⟨valid₁, listed⟩ := (validate_iff C hA g (by simp [psk]) kind).1 ⟨val, guard_eq_some.1 byV⟩
  have ⟨members, pres⟩ := present C h valid₁
  have ⟨dist, notin⟩ := distinct listed pres
  have ⟨ht, he, ha⟩ := (apply r.list h members dist).1 _ ap
  have ⟨same, sender⟩ := staged_same C ht he ha leaf
  have ⟨up, adds, added, rest⟩ := applyToTree_leaf dist
  refine ⟨e ▸ same, e₁ ▸ listed, by grind, by grind, by grind, fun j hj => by
    rw [e₃, added (j.1.toNat, j.2.second) (ha ▸ List.mem_map_of_mem hj)]; rfl, fun tree keep lv => stage_iff.2
    ⟨_, _, e, eq_ok.2 hps, fun p hp => ?_, by rw [psks_eq, eq_ok, pskSecretOf C hA, psk], sender⟩⟩
  have sound (M l) (hM : (applyToTree g.tree r.list.second).1.leaf M = some l)
      (ne : s.second ≠ .new_member_commit → M ≠ st.leaf) : l.sound C.second A st.context M := by
    have : M ≠ st.leaf := by grind
    exact ((of_decide_eq_true lv) (M, l) (mem_members.2 (by rw [keep M this, e₃, hM]))).2
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have sub {β} (f : Proposed → Option β) (b) (hb : b ∈ [(q.1.second, q.2.second)].filterMap f) :
      b ∈ r.list.second.filterMap f := (List.singleton_sublist.2 hp).filterMap f |>.subset hb
  refine (valid C hA h _ (by rw [e₂, h.context]; rfl) ..).2 ⟨valid₁ q hq, fun k hk => ?_,
    fun u hu => sound _ _ (up u (sub _ _ hu)) fun ne e =>
      notin ne (List.mem_append_left _ (e ▸ List.mem_map_of_mem (sub _ _ hu)))⟩
  have hk' : k ∈ Proposed.adds r.list.second := sub _ _ hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (adds ▸ hk')
  have source : j.2.fields.leaf_node.fields.source.type = 1 := by
    have := valid₁ q hq
    rcases q with ⟨_, _ | _ | _ | _ | _ | _ | _, x⟩ <;> simp [Proposed.adds, Proposal.second] at hk
    simp only [Proposal.validate, KeyPackage.validate, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some] at this
    exact hk ▸ (source_type _).1.2 (by grind)
  simpa only [LeafNode.sound, Leaf.toBeSigned, source, ne_eq, not_true,
      ↓reduceIte] using sound _ _ (added j hj) (by grind)

theorem front_of_stage {st} (hs : g.stage C.second A cache s.second (commit.map (·.second)) = .ok st)
    (listed : Listed A g s.second (commit.map (·.second)) st.leaf st.proposals) (depth : st.tree.depth ≤ 32) :
    ∃ r : Front C, r.Holds C g₁ psks operation received s commit ∧
      staged g s.second r.list.second r.psk_secret = st := by
  obtain ⟨ps, psk, e, hps, valid₂, hpsk, sender⟩ := stage_iff.1 hs
  have res := resolve C h hc s commit
  have byV : s.sender_type ≠ .member → byValue (commit.map (·.second)) := by
    rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp_all [Sender.second, Listed]
  rw [guard_eq_some (u := ()).2 byV, hps] at res
  obtain ⟨list, hl, rfl⟩ := Option.map_eq_some_iff.1 res
  rw [psks_eq, eq_ok, pskSecretOf C hA] at hpsk
  obtain ⟨e₁, e₂, e₃, -⟩ := e ▸ staged_eq g s.second list.second psk
  have valid₁ (p) (hp : p ∈ list) :=
    ((valid C hA h _ (by rw [e₂, h.context]; rfl) ..).1 (valid₂ _ (List.mem_map_of_mem hp))).1
  have kind : s.second = .new_member_commit ∨ s.second = .member st.leaf :=
    sender.imp id fun ⟨L, hL, _⟩ => by rw [← e, hL]; rfl
  have ⟨members, pres⟩ := present C h valid₁
  have dist := (distinct (e₁ ▸ listed) pres).1
  have ⟨same, total⟩ := apply list h members dist
  obtain ⟨⟨t, extensions, added⟩, ap⟩ := Option.isSome_iff_exists.1 <| total fun j hj =>
    (leaf_lt ((e₃ _).trans ((applyToTree_leaf dist).2.2.1 j hj))).trans_le (Nat.pow_le_pow_right two_pos depth)
  obtain ⟨⟨t', L⟩, leaf⟩ : ∃ x, committerLeaf t s = some x := by
    have := member (same _ ap).1
    rcases s with ⟨_ | _ | _ | _, i⟩ <;> simp_all [committerLeaf, Sender.second, Option.isSome_iff_exists,
      Option.bind_eq_some_iff, -Sigma.exists]
  exact ⟨⟨list, extensions, added, t', L, psk⟩, ⟨hl,
    ((validate_iff C hA g (by simp [hpsk]) kind).2 ⟨valid₁, e₁ ▸ listed⟩).1, ⟨t, ap, leaf⟩, hpsk⟩, e⟩

end Standards.Rfc9420Second.Agree
