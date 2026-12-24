import Theorems.Rfc9420Second.Commit

/-! The two texts of RFC 9420 agree on creating and joining a group. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032 Mathematics
open Rfc9846 (uint16 uint32 uint64)
variable (C : Rfc9420.Suite) {A : Application} {psks : PSKs} {operation : ResumptionPSKUsage}
  {d : Nat} {t₁ : Rfc9420.Tree d} {t : Tree}

/-- 11. -/
theorem create (hC : C.Hmac) (l : Rfc9420.LeafNode) (key) (group_id : Bytes) (e : List Rfc9420.Extension) (random) :
    Option.Rel Member.Same (createGroup C l key group_id e random)
      (create C.second group_id (e.map (·.second)) l.second key random).toOption := by
  have same : (Rfc9420.Tree.leaf l).Same ⟨0, fun _ => l.second, fun _ => none⟩ :=
    ⟨rfl, fun L => by rw [index_inj.1 (show L.index = Place.root.index from Nat.lt_one_iff.1 (index_lt L).1)]; rfl,
      fun P => absurd (index_lt P).2 (by simp)⟩
  simp only [createGroup, Rfc9420Second.create, toOption_bind, root same, hash C same, toOption_orElse, toOption_pure,
    Option.bind_eq_bind, Option.bind_map, Function.comp_def, interimHash]
  refine rel_bind_same fun hash _ => rel_bind_same fun secret _ => ?_
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (deriveSecrets_isSome C secret)
  erw [hs, Option.bind_some, confirmationTag C hC hs ⟨{}, C.value, group_id, 0, hash, [], e⟩]
  exact rel_bind_same fun _ _ => rel_bind_same fun _ _ => .some ⟨⟨rfl, same, rfl⟩, rfl, rfl, hs⟩

/-- 12.4.1: the first text leaves the welcome secret to the caller. -/
theorem welcome (c : Committed C.second) (info : Rfc9420.GroupInfo) {joiners new}
    (h : (joiners.map fun j => (j.1, ⟨c.epoch.joiner_secret, j.2.map (·.toList), c.psks⟩)) =
      new.map fun j : Rfc9420.KeyPackage × Rfc9420.GroupSecrets => (j.1.second, j.2.second)) (encap) :
    (welcome C.second c info.second joiners encap).toOption =
      ((welcome_secret C c.epoch.joiner_secret c.epoch.psk_secret).bind (createWelcome C info · new encap)).map
        (·.second) := by
  have each {β : Type} (F : KeyPackage → GroupSecrets → Nat → Option β) :
      (joiners.zipIdx.mapM fun a => F a.1.1 ⟨c.epoch.joiner_secret, a.1.2.map (·.toList), c.psks⟩ a.2) =
        new.zipIdx.mapM fun a => F a.1.1.second a.1.2.second a.2 := by
    simpa [List.zipIdx_map, List.mapM_map, Function.comp_def] using
      congrArg (·.zipIdx.mapM fun a => F a.1.1 a.1.2 a.2) h
  simp [Rfc9420Second.welcome, createWelcome, welcomeKey, groupInfo.write, Option.bind_assoc, Option.map_bind, Seal,
    Option.bind_map]
  iterate 5 refine Option.bind_congr fun _ _ => ?_
  erw [each fun k g i => (GroupSecrets.format.encode g).toOption.bind fun g =>
    (Rfc9420Second.MakeKeyPackageRef C.second k).toOption.bind fun r => (Rfc9420Second.EncryptWithLabel C.second
      k.fields.init_key (ascii "Welcome") _ g (encap i)).toOption.map (r, ·)]
  refine .trans (congrArg _ ((congrFun (congrArg _ (funext fun a => ?_)) _).trans
    (mapM_map_right _ EncryptedGroupSecrets.second _))) (by rw [Option.map_map, Option.map_eq_bind]; rfl)
  ext
  simp [groupSecrets.write, MakeKeyPackageRef, EncryptWithLabel, Option.bind_eq_some_iff, EncryptedGroupSecrets.second,
    show a.1.1.second.fields.init_key = a.1.1.init_key from rfl]
  grind

/-- 12.4.3.1. -/
theorem linking (ids : List Rfc9420.PreSharedKeyID) :
    linking (ids.map (·.second)) = (continued ids).map (Rfc9420.PreSharedKeyID.name .resumption) := by
  rw [Rfc9420Second.linking, continued, List.map_map, ← List.filterMap_eq_filter, List.filterMap_map,
    List.map_filterMap]
  congr; funext ⟨type, x, _⟩
  cases type <;> simp [PreSharedKeyID.second, Rfc9420.PreSharedKeyID.name, Option.guard, ResumptionPSKUsage.reinit,
    ResumptionPSKUsage.branch, ← BitVec.toNat_inj]

/-- 11.2, 11.3. -/
theorem continuation (groups) (new : Rfc9420.GroupContext) (id) : verifyContinuation groups new id = some () ↔
    new.second.epoch = 1 ∧ continues groups new.second (Rfc9420.PreSharedKeyID.name .resumption id) := by
  have inj : Function.Injective Rfc9420.Extension.second := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    simpa [Extension.second, BitVec.toNat_inj] using h
  have one : new.epoch.toNat = 1 ↔ new.epoch = 1 := BitVec.toNat_inj (y := 1)
  have two : id.usage.toNat = 2 ↔ id.usage = .reinit := BitVec.toNat_inj (y := 2)
  have version (v : uint16) : v.toNat = Rfc9420Second.mls10 ↔ v = Rfc9420.mls10 := BitVec.toNat_inj (y := 1)
  simp only [verifyContinuation, continues, Rfc9420.PreSharedKeyID.name, GroupContext.second, matchesReInit,
    Proposal.second, one, two, version, BitVec.toNat_inj, List.map_inj_right fun _ _ => @inj _ _]
  cases groups.find? _ <;> split <;> simp [Option.bind_eq_some_iff, Option.any_eq_true]
  grind

theorem openWelcome (hA : Plain A psks operation) (k : Rfc9420.KeyPackage) (key) (w : Rfc9420.Welcome) :
    (openWelcome C.second A k.second key w.second).toOption = (w.decrypt C k key psks).bind fun (secrets, info) => do
      guard ((continued secrets.psks).length ≤ 1)
      return (secrets.second, ← psks.secret C secrets.psks, info.second) := by
  have find (r : Bytes) : w.second.secrets.lookup r =
      (w.secrets.find? (·.new_member = r)).map (·.encrypted_group_secrets.second) := by
    simp only [Welcome.second]
    induction w.secrets with
    | nil => rfl
    | cons a _ ih =>
      rw [List.map_cons, List.find?_cons, EncryptedGroupSecrets.second, List.lookup_cons, ih]
      by_cases e : r = a.new_member <;> [simp [e]; simp [beq_false_of_ne e, Ne.symm e]]
  have psk (x : Rfc9420.GroupSecrets) : _ = psks.secret C x.psks := pskSecretOf C hA x.psks
  have suite : (w.second.cipher_suite = C.second.value ∧ k.second.fields.cipher_suite = w.second.cipher_suite) ↔
    (w.cipher_suite = C.value ∧ k.cipher_suite = w.cipher_suite) := and_congr BitVec.toNat_inj BitVec.toNat_inj
  by_cases h : w.cipher_suite = C.value ∧ k.cipher_suite = w.cipher_suite <;>
    simp [Rfc9420Second.openWelcome, Welcome.decrypt, MakeKeyPackageRef, find, DecryptWithLabel, decode groupSecrets,
      decode groupInfo, welcomeKey, Open, suite, h, guard, Option.bind_map, Option.bind_assoc]
  iterate 3 refine Option.bind_congr fun _ _ => ?_
  refine Option.bind_congr fun x _ => ?_
  erw [psk, linking, List.length_map]
  cases psks.secret C x.psks <;> simp
  split <;> simp [Option.map_eq_bind, Function.comp_def]; rfl

/-- 12.4.3. -/
theorem group (hA : Plain A psks operation) (x : Rfc9420.GroupInfo) {fetched₁ fetched}
    (h : Option.Rel RatchetTree.Same fetched₁ fetched) :
    Option.Rel Group.Same (x.verify C fetched₁) (x.second.group C.second A fetched).toOption := by
  have tree : Option.Rel RatchetTree.Same ((Rfc9420.extension x.extensions .ratchet_tree).elim fetched₁
      (Rfc9420.decode RatchetTree)) (do
        let inside ← (← Rfc9420Second.extension Rfc9420Second.ratchet_tree 2 x.second.fields.extensions).mapM
            Tree.ofEntries
        orElse .unknown (inside <|> fetched) : Result _).toOption := by
    have : x.second.fields.extensions.find? (·.extension_type = 2) =
        (x.extensions.find? (·.extension_type = .ratchet_tree)).map (·.second) := by
      simp [GroupInfo.second, List.find?_map, Function.comp_def, Extension.second, ExtensionType.ratchet_tree,
        ← BitVec.toNat_inj]
    simp only [Rfc9420Second.extension, Rfc9420.extension, this]
    cases x.extensions.find? _ with
    | none => simpa using h
    | some e => simpa [Option.bind_map, Option.bind_assoc] using! ofEntries e.extension_data
  simp only [GroupInfo.verify, GroupInfo.group, toOption_bind, Option.bind_eq_bind] at tree ⊢
  simp only [← Option.bind_assoc (Except.toOption (Rfc9420Second.extension ..))] at tree ⊢
  rw [← Option.bind_assoc (Option.bind ..)]
  refine rel_bind tree fun t₁ t _ _ same => ?_
  have signed : (∃ l ∈ t.leaf x.signer.toNat, x.second.signedBy C.second l.fields.signature_key) ↔
      ∃ m ∈ t₁.tree.member x.signer, ∃ tbs ∈ Rfc9420.GroupInfoTBS x,
        Rfc9420.VerifyWithLabel C m.2.signature_key (ascii "GroupInfoTBS") tbs x.signature = some () := by
    simp [member same, signedBy, isSome_unit, Option.bind_eq_some_iff]
  have valid := tree_valid C hA same x.group_context
  have suite : x.group_context.second.cipher_suite = C.value.toNat ↔ _ := BitVec.toNat_inj
  refine rel_iff.2 ⟨fun g e => ?_, fun g e => ?_⟩ <;>
    simp only [toOption_require] at * <;>
    simp only [GroupInfo.second, Option.bind_eq_some_iff, guard_eq_some, exists_unit, toOption_pure,
      interimHash, hA.supports, Option.isSome_iff_exists (x := Option.bind ..), Option.map_eq_some_iff, suite,
      Option.pure_def, Option.some.injEq] at e signed valid ⊢
  · obtain ⟨m, hm, tbs, ht, hv, hs, ht', i, hi, rfl⟩ := e
    exact ⟨_, ⟨guard_eq_some.2 (signed.2 ⟨m, hm, tbs, ht, hv⟩), ⟨hs, fun _ _ => trivial, valid.2 ht'⟩, _, ⟨i, hi,
        rfl⟩, rfl⟩, rfl, same, rfl⟩
  · obtain ⟨hv, ⟨hs, -, ht'⟩, _, ⟨i, hi, -⟩, -⟩ := e
    obtain ⟨m, hm, tbs, ht, hv⟩ := signed.1 (guard_eq_some.1 hv)
    exact ⟨_, m, hm, tbs, ht, hv, hs, valid.1 ht', i, hi, rfl⟩


/-- 12.4.3.1. -/
theorem sharedKeys (h : t₁.Same t) (signer : uint32) (hs : (t₁.member signer).isSome) (me : Rfc9420.Leaf d)
    (secret : Option PathSecret) :
    ((secret.map (·.path_secret)).elim (.ok []) fun s => do
      (·.1) <$> Rfc9420Second.recover C.second s (← t.sharedKeys signer.toNat me.index) : Result _).toOption =
      pathKeys C t₁ signer me secret := by
  rcases secret with _ | ⟨⟨s⟩⟩
  · rfl
  obtain ⟨⟨L, l⟩, e⟩ := Option.isSome_iff_exists.1 hs
  have drop {α : Type} (p : α → Bool) (l : List α) :
      (l.findIdx? p).elim [] (l.drop ·) = l.dropWhile (!p ·) ∧ ∀ i ∈ l.findIdx? p, l.drop i ≠ [] := by
    refine ⟨?_, fun i hi => by simpa using (List.findIdx?_eq_some_iff_getElem.1 hi).1⟩
    induction l with
    | nil => rfl
    | cons a l ih => cases h : p a <;> simp [List.findIdx?_cons, h, ← ih]; cases l.findIdx? p <;> simp
  have := drop (fun x : Step d => me ∈ x.copathChild.leaves) (t₁.filteredDirectPath L)
  simp [pathKeys, e, Tree.sharedKeys, ← index_member e, meeting h, filteredDirectPath h, ← this.1]
  cases hi : List.findIdx? _ _ with
  | none => simp [show ¬∃ x ∈ _, _ by simpa using hi, guard]
  | some i =>
    have ⟨_, hx, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    have found : ∃ x ∈ t₁.filteredDirectPath L, me ∈ x.copathChild.leaves :=
      ⟨_, List.getElem_mem _, of_decide_eq_true hx⟩
    simp [guard, found, ← recover C t₁ _ (this.2 i hi), ← List.map_drop,
      List.mapM_map, Function.comp_def, ← key h, AnyPlace.second, Option.bind_assoc, Option.map_eq_bind]

theorem join (hC : C.Hmac) (hA : Plain A psks operation) (k : Rfc9420.KeyPackage) (init leaf) (w : Rfc9420.Welcome)
    {fetched₁ fetched} (h : Option.Rel RatchetTree.Same fetched₁ fetched) {groups}
    (hG : ∀ name context t, A.continues name context t = continues groups context name) :
    Option.Rel Member.Same (processWelcome C w k init leaf psks fetched₁ groups)
      (join C.second A k.second init leaf w.second fetched).toOption := by
  simp only [processWelcome, Rfc9420Second.join, toOption_bind, openWelcome C hA, Option.bind_eq_bind,
      Option.bind_assoc,
    Option.pure_def, Option.bind_some]
  refine rel_bind_same fun ⟨secrets, info⟩ hd => rel_bind_same fun _ special => ?_
  obtain ⟨psk, hpsk⟩ : ∃ psk, psks.secret C secrets.psks = some psk := by
    simp only [Welcome.decrypt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd; grind
  obtain ⟨mine, hm⟩ : ∃ mine, write k.leaf_node = some mine := by
    simp only [Welcome.decrypt, KeyPackage.ref, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
    obtain ⟨_, ⟨_, e, -⟩, -⟩ := hd
    have := Option.isSome_iff_exists.2 ⟨_, e⟩
    erw [struct_isSome] at this
    exact Option.isSome_iff_exists.1 (this _ (by simp))
  simp only [hpsk, hm, Option.bind_some]
  refine rel_bind (group C hA info h) fun g₁ g hg _ same => ?_
  have ⟨signer, depth⟩ : (g₁.ratchet_tree.tree.member info.signer).isSome ∧ g₁.ratchet_tree.d ≤ 32 := by
    simp only [GroupInfo.verify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨_, -, _, e, _, -, _, -, _, -, _, valid, _, -, rfl⟩ := hg
    exact ⟨by simp [e], same.tree.depth ▸ depth_le (of_decide_eq_true ((tree_valid C hA same.tree _).2 valid)).1⟩
  have find : g.tree.members.find? (·.2 = k.second.fields.leaf_node) =
      (g₁.ratchet_tree.tree.members.find? (write ·.2 = some mine)).map fun m => (m.1.index, m.2.second) := by
    simp only [members same.tree, List.find?_map, Function.comp_def, write_inj leafNode hm]; rfl
  rw [toOption_orElse, find, Option.bind_map]
  refine rel_bind_same fun ⟨L, l⟩ hl => ?_
  have key : l.encryption_key = k.leaf_node.encryption_key :=
    congrArg (·.fields.encryption_key) ((write_inj leafNode hm).1 (by simpa using List.find?_some hl))
  erw [Function.comp, sharedKeys C same.tree _ signer, same.context, epochSecret]
  refine rel_bind_same fun keys _ => rel_bind_same fun secret _ => ?_
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (deriveSecrets_isSome C secret)
  rw [hs, Option.bind_some, confirmationTag C hC hs]
  refine rel_bind_same fun tag _ => ?_
  have fits : L.index < 2 ^ 32 := (index_lt L).1.trans_le (Nat.pow_le_pow_right two_pos depth)
  have links : (∀ name ∈ Rfc9420Second.linking secrets.second.psks, g₁.context.second.epoch = 1 ∧
      A.continues name g₁.context.second g.tree) ↔
      (continued secrets.psks).forM (verifyContinuation groups g₁.context) = some () := by
    change (∀ name ∈ Rfc9420Second.linking (secrets.psks.map _), _) ↔ _
    simp only [linking, forM_eq_some, continuation, hG, List.forall_mem_map]
  have unit (x : Option Unit) : guard (x = some ()) = x := by cases x <;> simp [guard]
  simp only [toOption_require, links, unit, uint, fits, ↓reduceDIte, Option.bind_some, toOption_pure]
  by_cases e : tag = info.confirmation_tag
  · erw [guard_eq_some (u := ()).2 e, guard_eq_some (u := ()).2 e.symm]
    rw [Option.bind_some, Option.bind_some]
    refine rel_bind_same fun _ _ => .some ?_
    exact ⟨same, by simp, by simp [key], hs⟩
  · simp [guard, e, show ¬info.second.fields.confirmation_tag = tag from Ne.symm e]

/-- 12.4.3.2: the first text prepares the arguments of `createCommit`. -/
theorem joinExternally (hC : C.Hmac) (hA : Plain A psks operation) (x : Rfc9420.GroupInfo) {fetched₁ fetched}
    (h : Option.Rel RatchetTree.Same fetched₁ fetched) (encap) (others : List Rfc9420.Proposal) (key l data now)
    (current : ∀ x ∈ others, x.current now) (random) :
    Option.Rel (Committed.Same C) ((prepareExternalCommit C x fetched₁ encap).bind fun (g, init, secret) =>
        (createCommit C g [] secret ⟨.new_member_commit, ()⟩ key ((⟨.external_init, init⟩ :: others).map (⟨.proposal,
            ·⟩))
          [] operation psks (some l) .mls_public_message data now random).run.join)
      (joinExternally C.second A x.second fetched encap (others.map (·.second)) (input C random l) data
        (key, random.contentSignature)).value := by
  simp only [prepareExternalCommit, Rfc9420Second.joinExternally, value_bind, value_lift, Option.bind_eq_bind,
    Option.bind_assoc, Option.pure_def, Option.bind_some, sendInit, toOption_orElse]
  refine rel_bind (group C hA x h) fun g₁ g _ _ same => ?_
  erw [extension externalPub .external_pub x.extensions]
  cases Rfc9420.extension x.extensions .external_pub <;> simp [Option.bind_map]
  refine rel_bind_same fun _ _ => rel_bind_same fun ⟨kem, secret⟩ _ => ?_
  simpa [Function.comp_def] using! commit C hC hA same .nil ⟨.new_member_commit, ()⟩ nofun [] secret key
    ((⟨.external_init, ⟨kem⟩⟩ :: others).map (⟨.proposal, ·⟩)) (some l) .mls_public_message data now
    (List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨rfl, current⟩)) random

/-- 12.1. -/
theorem receive {g₁ : Rfc9420.Group} {g} (h : g₁.Same g) (a : Rfc9420.AuthenticatedContent) :
    (g.receive C.second a.second).toOption.isSome ↔ a.content.content_type = .proposal ∧
      a.content.epoch = g₁.context.epoch ∧ (a.verifySignature C g₁.context g₁.ratchet_tree.tree).isSome ∧
      (a.ref C).isSome := by
  rw [← verify C h.tree, ← MakeProposalRef, ← h.context]
  have : g.context.epoch = g₁.context.epoch.toNat := h.context ▸ rfl
  rcases a with ⟨_, ⟨_, _, _, _, _ | _ | _, _⟩, _⟩ <;>
    simp [Group.receive, AuthenticatedContent.second, FramedContent.second, Rfc9420.FramedContent.content, this,
      Option.isSome_iff_exists, Option.bind_eq_some_iff, BitVec.toNat_inj]

/-- 12.4.2. -/
theorem unprotect (hC : C.Hmac) {m₁ : Rfc9420.Member C} {m} (h : m₁.Same m) :
    let checked (x : MLSMessage) : Result _ := do
      let a ← m.unprotect C.second x
      a.verify C.second m.tree m.context
      return a
    (∀ x : Rfc9420.PublicMessage, (write x.select).isSome → (checked (.public_message x.second)).toOption =
      (x.unprotect C m₁.context m₁.ratchet_tree.tree m₁.secrets.membership_key).map (·.second)) ∧
    ∀ x : Rfc9420.PrivateMessage, (checked (.private_message x.second)).toOption = (x.unprotect C m₁.context
      m₁.ratchet_tree.tree m₁.secrets.encryption_secret m₁.secrets.sender_data_secret).map (·.second) := by
  simp only [Member.unprotect, derive C h.secrets, h.group.context]
  exact ⟨unprotectPublic C hC h.group.tree _ _, unprotectPrivate C h.group.tree _ _ _⟩

/-- 5.3.1: the hypotheses can be met. -/
theorem exists_plain (psk : PSKName → Option Bytes) (operation : ResumptionPSKUsage) (groups) :
    ∃ A, Plain A (fun id => psk id.second.name) operation ∧
      ∀ name context t, A.continues name context t = continues groups context name :=
  ⟨⟨fun _ _ => true, fun _ _ => true, fun _ _ => false, none, 2 ^ 64, fun _ => true, psk, (· = operation.toNat),
    fun name context _ => continues groups context name⟩, by constructor <;> simp, fun _ _ _ => rfl⟩

/-- 4.1.1. -/
theorem exists_same (t₁ : Rfc9420.Tree d) : ∃ t, t₁.Same t := by
  classical
  refine ⟨⟨d, fun i => if h : ∃ L : Rfc9420.Leaf d, L.index = i then (t₁.leafNode h.choose).map (·.second) else none,
    fun n => if h : ∃ P : Place d (n.level - 1 + 1), P.index = n.offset then (t₁.parentNode h.choose).map (·.second)
      else none⟩, rfl, fun L => ?_, fun P => ?_⟩
  · have h : ∃ M : Rfc9420.Leaf d, M.index = L.index := ⟨L, rfl⟩
    exact (if_yes (index_lt L).1 ..).trans ((dif_yes h ..).trans (by rw [index_inj.1 h.choose_spec]))
  · have h : ∃ Q : Place d _, Q.index = P.index := ⟨P, rfl⟩
    exact (if_yes ⟨Nat.succ_pos _, within_second P⟩ ..).trans
      ((dif_yes h ..).trans (congrArg (fun Q => (t₁.parentNode Q).map _) (index_inj.1 h.choose_spec)))

end Standards.Rfc9420Second.Agree
