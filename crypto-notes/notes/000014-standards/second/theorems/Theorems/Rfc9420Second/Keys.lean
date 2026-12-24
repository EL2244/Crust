import Theorems.Basic
import Theorems.Rfc9420Second.Encodings

/-! The two texts of RFC 9420 agree on labels, signatures, the key schedule and the secret tree. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420 Rfc8032 Mathematics
open Rfc9846 (uint32)
variable {α β : Type} (C : Rfc9420.Suite) {d k : Nat}

/-- 5.1. -/
@[simp] theorem ascii_empty : ascii "" = [] := rfl
theorem Hash (x : Bytes) : (C.second.Hash x).toOption = C.Hash x := by
  unfold Suite.Hash Rfc9420.Suite.Hash; split <;> rfl
theorem MAC (h : C.Hmac) (key x : Bytes) : (C.second.MAC key x).toOption.map (·.toList) = C.MAC key x := by
  rw [h]; unfold Suite.MAC HMAC; split <;> rfl
theorem Extract (salt ikm : Bytes) : (C.second.Extract salt ikm).toOption = C.Extract salt ikm := by
  unfold Suite.Extract Rfc9420.Suite.Extract; split <;> rfl
theorem decode_secret {n : Nat} (x : Vector Byte n) : Rfc9420.decode (Vector Byte n) x = some x := by
  rw [← exactly, Rfc9420Second.exactly, dif_yes (by simp)]; simp [← Vector.toList_inj, List.take_of_length_le]
theorem Expand (prk : C.Secret) (info : Bytes) (L : Nat) :
    (C.second.Expand prk info L).toOption = C.Expand prk info L := by
  simp only [Suite.Expand, Rfc9420.Suite.Expand, decode_secret, Option.bind_eq_bind, Option.bind_some]; split <;> rfl
theorem keyPair (x) : (C.second.keyPair x).toOption =
    x.map fun p => ((C.KEM.SerializePublicKey p.2).toList, p.1) := toOption_orElse ..
theorem DeriveKeyPair (x : C.Secret) :
    (C.second.DeriveKeyPair x).toOption = (C.DeriveKeyPair x).map Prod.swap := by
  unfold Suite.DeriveKeyPair Rfc9420.Suite.DeriveKeyPair
  split <;> simp [keyPair C, Option.map_eq_bind, Option.bind_assoc]
theorem sender (key info : Bytes) (r) : (C.second.sender key info r).toOption.join = C.SetupBaseS key info r := by
  simp only [Suite.sender, Suite.SetupBaseS, toOption_bind, exactly, toOption_orElse, Option.join, Option.bind_assoc,
    Option.bind_eq_bind]
  split <;> rfl
theorem receiver (enc : Bytes) (sk) (info : Bytes) :
    (C.second.receiver enc sk info).toOption.join = C.SetupBaseR enc sk info := by
  simp only [Suite.receiver, Suite.SetupBaseR, toOption_bind, exactly, Option.join, Option.bind_assoc,
    Option.bind_eq_bind]
  split <;> rfl
/-- 5.1.2. -/
theorem labeled (a b : Bytes) : (labeled.encode (a, b)).toOption = Rfc9420.struct [write a, write b] := by
  simp [Rfc9420Second.labeled, write_octets]
theorem SignWithLabel (key r) (label content : Bytes) : (SignWithLabel C.second (key, r) label content).run.map
    (·.toOption) = (Rfc9420.SignWithLabel C key label content r).run := by
  unfold Rfc9420Second.SignWithLabel Rfc9420.SignWithLabel
  rw [show SignContent label content = _ from (labeled (prefixed label) _).symm]
  rcases Rfc9420Second.labeled.encode (prefixed label, content) with _ | x
  · rfl
  · show Option.map _ (ExceptT.run (dite ..)) = Rfc9420.Signing.run (dite ..)
    split
    · rcases C.Signature.sign key r x _ with _ | _ | _ <;> rfl
    · rfl
theorem value_SignWithLabel (key r) (label content : Bytes) : (Rfc9420Second.SignWithLabel C.second (key, r) label
    content).value = (Rfc9420.SignWithLabel C key label content r).run.join := by
  rw [← SignWithLabel, Signing.value]; cases ExceptT.run _ <;> rfl
theorem VerifyWithLabel (key label content signature : Bytes) : VerifyWithLabel C.second key label content signature =
    (Rfc9420.VerifyWithLabel C key label content signature).isSome := by
  unfold Rfc9420Second.VerifyWithLabel Rfc9420.VerifyWithLabel
  rw [show SignContent label content = _ from (labeled (prefixed label) _).symm]
  rcases Rfc9420Second.labeled.encode (prefixed label, content) with _ | x <;> cases e : C.signaturePublicKey key <;>
    simp [e]
  split <;> simp [*, guard]
  split <;> simp [*]
theorem signs_eq (key : Bytes) (label : String) (T : Format α) (x : α) (signature : Bytes) :
    signs C.second key label T x signature =
      ((T.encode x).toOption.bind (Rfc9420.VerifyWithLabel C key (ascii label) · signature)).isSome := by
  unfold Rfc9420Second.signs; cases T.encode x <;> simp [VerifyWithLabel C]
theorem sign_eq (key r) (label : String) (T : Format α) (x : α) : (sign C.second (key, r) label T x).value =
    (T.encode x).toOption.bind fun c => (Rfc9420.SignWithLabel C key (ascii label) c r).run.join := by
  simp [Rfc9420Second.sign, value_SignWithLabel C]
/-- 5.1.3. -/
theorem EncryptWithLabel (key label context x : Bytes) (r) :
    (EncryptWithLabel C.second key label context x r).toOption =
      (Rfc9420.EncryptWithLabel C key label context x r).map (·.second) := by
  simp only [Rfc9420Second.EncryptWithLabel, Rfc9420.EncryptWithLabel, toOption_bind, labeled, ← sender C,
    toOption_orElse, Option.bind_eq_bind, Option.map_bind]
  refine congrArg _ (funext fun info => ?_)
  dsimp only [Function.comp]
  rcases (C.second.sender key info r).toOption with _ | setup
  · rfl
  · show Option.bind (Rfc9180.Seal setup [] x) _ = Option.map _ (Option.bind (Rfc9180.Seal setup [] x) _)
    cases Rfc9180.Seal setup [] x <;> rfl
theorem DecryptWithLabel (sk) (label context : Bytes) (c : Rfc9420.HPKECiphertext) :
    (DecryptWithLabel C.second sk label context c.second).toOption =
      Rfc9420.DecryptWithLabel C sk label context c.kem_output c.ciphertext := by
  simp only [Rfc9420Second.DecryptWithLabel, Rfc9420.DecryptWithLabel, toOption_bind, labeled, ← receiver C,
    toOption_orElse, Option.bind_eq_bind]
  refine congrArg _ (funext fun info => ?_)
  dsimp only [Rfc9420.HPKECiphertext.second]
  cases (C.second.receiver c.kem_output sk info).toOption <;> rfl
/-- 5.2. -/
theorem hashOf (T : Format α) (x : α) :
    (hashOf C.second T x).toOption = ((T.encode x).toOption.bind C.Hash).map (·.toList) := by
  simp [Rfc9420Second.hashOf, Hash C, Option.map_bind]
theorem RefHash (label value : Bytes) :
    (RefHash C.second label value).toOption = (Rfc9420.RefHash C label value).map (·.toList) := by
  rw [Rfc9420Second.RefHash, hashOf, labeled]; rfl
theorem MakeKeyPackageRef (x : Rfc9420.KeyPackage) : (MakeKeyPackageRef C.second x.second).toOption = x.ref C := by
  simp [Rfc9420Second.MakeKeyPackageRef, KeyPackage.ref, keyPackage.write, RefHash C, Rfc9420.MakeKeyPackageRef,
    Option.map_eq_bind]
theorem MakeProposalRef (x : Rfc9420.AuthenticatedContent) :
    (MakeProposalRef C.second x.second).toOption = x.ref C := by
  simp [Rfc9420Second.MakeProposalRef, AuthenticatedContent.ref, authenticatedContent.write, RefHash C,
    Rfc9420.MakeProposalRef, Option.map_eq_bind]

/-- 7.2. -/
theorem leaf_sign (x : Rfc9420.LeafNode) (group_id : Bytes) (L : Nat) (key r) :
    (x.second.fields.sign C.second (key, r) group_id L).value =
      (x.sign C group_id L key r).run.join.map (·.second) := by
  simp only [Leaf.sign, LeafNode.sign, value_bind, sign_eq C, leafNodeTBS, join_bind, join_lift, Option.map_bind,
    Option.bind_assoc, Function.comp_def]
  rfl
theorem leaf_signs (x : Rfc9420.LeafNode) (group_id : Bytes) (L : Nat) :
    signs C.second x.signature_key "LeafNodeTBS" LeafNodeTBS (x.second.fields.toBeSigned group_id L) x.signature =
      ((Rfc9420.LeafNodeTBS x group_id L).bind
        (Rfc9420.VerifyWithLabel C x.signature_key (ascii "LeafNodeTBS") · x.signature)).isSome := by
  rw [signs_eq, leafNodeTBS]
/-- 10. -/
theorem keyPackage_sign (x : Rfc9420.KeyPackage) (key r) :
    (x.second.fields.sign C.second (key, r)).value = (x.sign C key r).run.join.map (·.second) := by
  simp only [KeyPackageTBS.sign, KeyPackage.sign, value_bind, sign_eq C, keyPackageTBS, join_bind, join_lift,
    Option.map_bind, Option.bind_assoc, Function.comp_def]
  rfl
theorem keyPackage_signs (x : Rfc9420.KeyPackage) (key : Bytes) :
    signs C.second key "KeyPackageTBS" KeyPackageTBS.format x.second.fields x.signature =
      ((Rfc9420.KeyPackageTBS x).bind
        (Rfc9420.VerifyWithLabel C key (ascii "KeyPackageTBS") · x.signature)).isSome := by
  rw [signs_eq, keyPackageTBS]
/-- 12.4.3. -/
theorem signedBy (x : Rfc9420.GroupInfo) (key : Bytes) : x.second.signedBy C.second key =
    ((Rfc9420.GroupInfoTBS x).bind (Rfc9420.VerifyWithLabel C key (ascii "GroupInfoTBS") · x.signature)).isSome := by
  rw [GroupInfo.signedBy, signs_eq, groupInfoTBS]; rfl
/-- 6.1. -/
theorem framedContentTBS (w : WireFormat) (x : Rfc9420.FramedContent) (context : Rfc9420.GroupContext) :
    (FramedContentTBS.encode (toBeSigned w.second x.second context.second)).toOption =
      Rfc9420.FramedContentTBS w x context := by
  have : x.second.sender = x.sender.second := rfl
  have wire : (Format.uint16.encode w.second).toOption = write w := by cases w <;> rfl
  simp only [FramedContentTBS, toBeSigned, versioned_write, encode_pair, encode_seq, framedContent.write, this, wire,
    Rfc9420.FramedContentTBS]
  obtain ⟨_ | _ | _ | _, _⟩ := x.sender <;> simp [Rfc9420.Sender.second, Sender.type, groupContext.write]
theorem signContent (x : Rfc9420.FramedContent) (w : WireFormat) (context : Rfc9420.GroupContext) (key r) :
    (signContent C.second (key, r) w.second x.second context.second).value = (x.sign C w context key r).run.join := by
  simp [Rfc9420Second.signContent, sign_eq C, framedContentTBS, FramedContent.sign]

/-- 8. -/
theorem kdfLabel (label context : Bytes) (L : Nat) :
    (KDFLabel.encode (L, prefixed label, context)).toOption = Rfc9420.KDFLabel label context L := by
  simp [KDFLabel, Rfc9420.KDFLabel, encode_uint16, write_octets, Option.bind_assoc, prefixed]
theorem ExpandWithLabel (s : C.Secret) (label context : Bytes) (L : Nat) :
    (ExpandWithLabel C.second s label context L).toOption = Rfc9420.ExpandWithLabel C s label context L := by
  simp [Rfc9420Second.ExpandWithLabel, Rfc9420.ExpandWithLabel, kdfLabel, Expand C]
theorem DeriveSecret (s : C.Secret) (label : Bytes) :
    (DeriveSecret C.second s label).toOption = Rfc9420.DeriveSecret C s label := ExpandWithLabel ..
/-- 8: a string of another length is not expanded. -/
theorem DeriveSecret_bytes (s label : Bytes) : Rfc9420.DeriveSecret C s label =
    (Rfc9420Second.exactly _ s).toOption.bind fun s : C.Secret => Rfc9420.DeriveSecret C s label := by
  simp only [exactly, Rfc9420.DeriveSecret, Rfc9420.ExpandWithLabel, Rfc9420.Suite.Expand, decode_secret]
  cases Rfc9420.KDFLabel .. <;> cases Rfc9420.decode C.Secret s <;> rfl
/-- 8: short labels are within the limits of every suite. -/
theorem DeriveSecret_isSome (s : C.Secret) (label : Bytes) (h : label.length ≤ 18) :
    (Rfc9420.DeriveSecret C s label).isSome := by
  have := C.HPKE.sizes
  have := C.HPKE.KDF.max_L_lt
  obtain ⟨info, e, _⟩ : ∃ info, Rfc9420.KDFLabel label [] C.HPKE.KDF.Nh = some info ∧ info.length ≤ 30 := by
    simp [Rfc9420.KDFLabel, Rfc9420.uint, show C.HPKE.KDF.Nh < 65536 by omega, write, WriteVarint,
      show 8 + label.length ≤ 63 by omega]; omega
  simp only [Rfc9420.DeriveSecret, Rfc9420.ExpandWithLabel, show ascii "" = [] from rfl, e, Rfc9420.Suite.Expand,
    decode_secret, Option.bind_eq_bind, Option.bind_some, Suite.KDF]
  rw [dif_yes (by omega)]; rfl
/-- Figure 22. -/
theorem joinerSecret (init commit : C.Secret) (x : Rfc9420.GroupContext) :
    (joinerSecret C.second init commit x.second).toOption = joiner_secret C init commit x := by
  simp [Rfc9420Second.joinerSecret, joiner_secret, Extract C, ExpandWithLabel C, groupContext.write]
theorem welcomeSecret (joiner : Bytes) (psk : C.Secret) :
    (welcomeSecret C.second joiner psk).toOption = welcome_secret C joiner psk := by
  simp [Rfc9420Second.welcomeSecret, welcome_secret, Extract C, DeriveSecret C]
theorem epochSecret (joiner : Bytes) (psk : C.Secret) (x : Rfc9420.GroupContext) :
    (epochSecret C.second joiner psk x.second).toOption = epoch_secret C joiner psk x := by
  simp [Rfc9420Second.epochSecret, epoch_secret, Extract C, ExpandWithLabel C, groupContext.write]
/-- Table 4. -/
def field (s : EpochSecrets C) : Derived → C.Secret
  | .sender_data_secret => s.sender_data_secret
  | .encryption_secret => s.encryption_secret
  | .exporter_secret => s.exporter_secret
  | .external_secret => s.external_secret
  | .confirmation_key => s.confirmation_key
  | .membership_key => s.membership_key
  | .resumption_psk => s.resumption_psk
  | .epoch_authenticator => s.epoch_authenticator
  | .init_secret => s.init_secret
theorem derive {e : C.Secret} {s} (h : deriveSecrets C e = some s) (x : Derived) :
    derive C.second e x = .ok (field C s x) := by
  simp only [deriveSecrets, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rw [eq_ok, Rfc9420Second.derive, DeriveSecret]
  cases x <;> simp only [Derived.label, field, *]
theorem deriveSecrets_isSome (e : C.Secret) : (deriveSecrets C e).isSome := by
  have (label : String) (h : (ascii label).length ≤ 18 := by decide) :=
    Option.isSome_iff_exists.1 (DeriveSecret_isSome C e (ascii label) h)
  obtain ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₅⟩, ⟨_, h₆⟩, ⟨_, h₇⟩, ⟨_, h₈⟩, ⟨_, h₉⟩⟩ :=
    And.intro (this "sender data") <| And.intro (this "encryption") <| And.intro (this "exporter") <|
    And.intro (this "external") <| And.intro (this "confirm") <| And.intro (this "membership") <|
    And.intro (this "resumption") <| And.intro (this "authentication") (this "init")
  simp [deriveSecrets, *]
/-- 8. -/
theorem externalPair {e : C.Secret} {s} (h : deriveSecrets C e = some s) :
    (externalPair C.second e).toOption = (externalKeyPair C s.external_secret).map Prod.swap := by
  rw [Rfc9420Second.externalPair, derive C h]; exact DeriveKeyPair ..
/-- 6.1. -/
theorem confirmationTag (hC : C.Hmac) {e : C.Secret} {s} (h : deriveSecrets C e = some s) (x : Rfc9420.GroupContext) :
    (confirmationTag C.second e x.second).toOption = confirmation_tag C s.confirmation_key x := by
  rw [Rfc9420Second.confirmationTag, derive C h, confirmation_tag, ← MAC C hC]; simp; rfl
/-- 12.4.3. -/
theorem groupInfo_sign (h : C.Hmac) {m₁ : Rfc9420.Member C} {m} (same : m₁.Same m) (e : List Rfc9420.Extension)
    (key r) : (m.groupInfo C.second (e.map (·.second)) (key, r)).value =
      (createGroupInfo C m₁ e key r).run.join.map (·.second) := by
  simp only [Member.groupInfo, createGroupInfo, GroupInfoTBS.sign, value_bind, value_lift, same.group.context,
    same.leaf, confirmationTag C h same.secrets, sign_eq C, join_bind, join_lift, Option.map_bind, Option.bind_assoc,
    ← groupInfoTBS, Function.comp_def]
  rfl
/-- 8.2. -/
theorem confirmedHash (interim : Bytes) (w : WireFormat) (x : Rfc9420.FramedContent) (signature : Bytes)
    (h : x.content_type = .commit) : (confirmedHash C.second interim w.second x.second signature).toOption =
      (confirmed_transcript_hash C interim w x signature).map (·.toList) := by
  have wire : (Format.uint16.encode w.second).toOption = write w := by cases w <;> rfl
  simp [Rfc9420Second.confirmedHash, confirmed_transcript_hash, h, ContentType.second, guard, Hash C, wire,
    ConfirmedTranscriptHashInput, Rfc9420.ConfirmedTranscriptHashInput, framedContent.write, write_octets,
    Option.map_bind, Function.comp_def]
theorem interimHash (confirmed tag : Bytes) : (interimHash C.second confirmed tag).toOption =
    (interim_transcript_hash C confirmed tag).map (·.toList) := by
  simp [Rfc9420Second.interimHash, interim_transcript_hash, Hash C, InterimTranscriptHashInput,
    Rfc9420.InterimTranscriptHashInput, write_octets, Option.map_bind]
/-- 8.3. -/
theorem sendInit (key : Bytes) (r) : (sendInit C.second key r).toOption = externalInitS C key r := by
  simp only [Rfc9420Second.sendInit, externalInitS, exportInitSecret, ← sender C, toOption_bind, ascii_empty,
    externalLabel]
  rcases (C.second.sender key [] r).toOption with _ | _ | ⟨_, _⟩ <;> simp <;> split <;> rfl
theorem receiveInit (enc : Bytes) (sk) : (receiveInit C.second enc sk).toOption = externalInitR C enc sk := by
  unfold Rfc9420Second.receiveInit externalInitR exportInitSecret
  rw [← receiver, toOption_bind, ascii_empty]
  rcases (C.second.receiver enc sk []).toOption with _ | _ | _
  · rfl
  all_goals rw [Option.bind_some]; split <;> rename_i h
  · rfl
  · rfl
  all_goals show _ = dite ..; split <;> first | rfl | contradiction
/-- 8.4. -/
theorem pskLabel (id : Rfc9420.PreSharedKeyID) (i n : Nat) :
    (PSKLabel.encode (id.second, i, n)).toOption = Rfc9420.PSKLabel id i n := by
  simp [PSKLabel, Rfc9420.PSKLabel, preSharedKeyID.write, encode_uint16]
theorem pskSecret (psks : List (Rfc9420.PreSharedKeyID × Bytes)) :
    (pskSecret C.second (psks.map fun p => (p.1.second, p.2))).toOption = psk_secret C psks := by
  simp [Rfc9420Second.pskSecret, psk_secret, List.zipIdx_map, List.foldlM_map, Extract C, ExpandWithLabel C, pskLabel]
  rfl
theorem pskSecretOf {A psks operation} (h : Plain A psks operation) (ids : List Rfc9420.PreSharedKeyID) :
    (pskSecretOf C.second A (ids.map (·.second))).toOption = psks.secret C ids := by
  have : ids.mapM (fun id => (psks id).map (id.second, ·)) =
      (ids.mapM fun id => (id, ·) <$> psks id).map (List.map fun p => (p.1.second, p.2)) := by
    induction ids <;> simp [*]; simp [Option.map_eq_bind, Option.bind_assoc]
  simp only [Rfc9420Second.pskSecretOf, PSKs.secret, toOption_bind, toOption_mapM, toOption_map, toOption_orElse,
    List.mapM_map, Function.comp_def, h.psk, ← pskSecret C, Option.bind_eq_bind, this, Option.bind_map]
private theorem of_foldlM {f : β → α → Option β} {p : α → Prop} (hf : ∀ b a, (f b a).isSome → p a) {l : List α} {b}
    (h : (l.foldlM f b).isSome) : ∀ a ∈ l, p a := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    cases e : f b a <;> simp [e] at h
    simpa using ⟨hf b a (by simp [e]), ih h⟩
/-- 8.4: the identifiers that enter the secret have encodings. -/
theorem psks_write {psks : PSKs} {ids : List Rfc9420.PreSharedKeyID} (h : (psks.secret C ids).isSome) :
    (ids.mapM write).isSome := by
  obtain ⟨l, e, h'⟩ : ∃ l, ids.mapM (fun id => (id, ·) <$> psks id) = some l ∧ (psk_secret C l).isSome := by
    unfold PSKs.secret at h
    cases e : ids.mapM (fun id => (id, ·) <$> psks id) <;> simp_all
  have all : ∀ a ∈ l, (write a.1).isSome := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine of_foldlM (p := fun a => (write a.1.1).isSome) (fun b a => ?_) h' (l[i], i)
      (by simp [List.mem_zipIdx_iff_getElem?, hi])
    cases e : write a.1.1 <;> simp [Rfc9420.PSKLabel, e]
  clear h h'
  induction ids generalizing l with
  | nil => rfl
  | cons id ids ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, ⟨_, -, rfl⟩, l, e, rfl⟩ := e
    obtain ⟨⟨_, h₁⟩, _, h₂⟩ := And.intro (Option.isSome_iff_exists.1 (all _ (.head _)))
      (Option.isSome_iff_exists.1 (ih l e fun a ha => all a (.tail _ ha)))
    simp [show write id = _ from h₁, h₂]
/-- 8.5. -/
theorem MLS_Exporter (s : C.Secret) (label context : Bytes) (L : Nat) :
    (MLS_Exporter C.second s label context L).toOption = Rfc9420.MLS_Exporter C s label context L := by
  simp [Rfc9420Second.MLS_Exporter, Rfc9420.MLS_Exporter, DeriveSecret C, Hash C, ExpandWithLabel C]

/-- Figure 25. -/
theorem treeSecret (s : C.Secret) (x : Place d k) :
    (treeSecret C.second s d x.second).toOption = tree_node_secret C s x := by
  have le {k} (x : Place d k) : k ≤ d := by induction x <;> omega
  induction x with
  | root => rw [Place.second, Place.index, treeSecret_root]; rfl
  | left P ih | right P ih =>
    simp [Place.second, Place.index, treeSecret_children _ _ (le P), tree_node_secret, ← ih, ExpandWithLabel C]
/-- 9.1. -/
theorem DeriveTreeSecret (s : C.Secret) (label : Bytes) (j : uint32) (L : Nat) :
    (DeriveTreeSecret C.second s label j.toNat L).toOption = Rfc9420.DeriveTreeSecret C s label j L := by
  simp [Rfc9420Second.DeriveTreeSecret, Rfc9420.DeriveTreeSecret, number32.write, ExpandWithLabel C]
/-- Figure 26. -/
theorem ratchetSecret (s : C.Secret) (type j : Nat) : (ratchetSecret C.second s type j).toOption =
    (if type = 1 then application_ratchet_secret_0 C s else handshake_ratchet_secret_0 C s).bind
      (ratchet_secret C · j) := by
  induction j with
  | zero => rw [ratchetSecret_zero, ExpandWithLabel]; split <;> exact (Option.bind_fun_some _).symm
  | succ j ih =>
    simp only [ratchetSecret_succ, toOption_bind, ih, ratchet_secret, Rfc9420Second.DeriveTreeSecret, encode_uint32,
      Rfc9420.DeriveTreeSecret, ExpandWithLabel C, Option.bind_eq_bind, Option.bind_assoc]
/-- 6.3.1. -/
theorem contentKeys (s : C.Secret) (L : Rfc9420.Leaf d) (t : ContentType) (x : Rfc9420.SenderData) :
    (ratchetKey C.second s d L.index t.second x.generation.toNat).toOption.map (guarded C.second · x.reuse_guard) =
      contentKeys C s L t x := by
  have guard (key) (nonce : Vector Byte C.AEAD.Nn) : guarded C.second (key, nonce) x.reuse_guard =
      (key, nonce ^^^ first C.AEAD.Nn (x.reuse_guard ++ Vector.replicate C.AEAD.Nn (0 : Byte)).toList) := by
    refine Prod.ext rfl (Vector.ext fun i hi => ?_)
    rw [getElem_xor_bytes]
    by_cases h : i < 4 <;> simp [guarded, h, List.getElem_append]
  have := treeSecret C s L
  simp only [ratchetKey, keyAndNonce, Rfc9420.contentKeys, toOption_bind, ratchetSecret, number32.write,
    ExpandWithLabel C, ← this, Place.second, Node.leaf, ratchet_key, ratchet_nonce, Rfc9420.DeriveTreeSecret]
  cases t <;> simp [ContentType.second, guard, write, Option.map_eq_bind, Option.bind_assoc]
/-- 6.3.2. -/
theorem senderDataKey (s : C.Secret) (x : Bytes) : (senderDataKey C.second s x).toOption =
    (do return (← sender_data_key C s x, ← sender_data_nonce C s x)) := by
  have : (first (min C.second.Nh x.length) x).toList = ciphertext_sample C x := by
    unfold ciphertext_sample Suite.KDF Suite.Nh; split <;> simp; omega
  simp [Rfc9420Second.senderDataKey, keyAndNonce, sender_data_key, sender_data_nonce, ExpandWithLabel C, this,
    -toList_first, Option.map_eq_bind]
/-- 12.4.3.1. -/
theorem welcomeKey (joiner : Bytes) (psk : C.Secret) : (welcomeKey C.second joiner psk).toOption =
    (welcome_secret C joiner psk).bind fun s => do return (← welcome_key C s, ← welcome_nonce C s) := by
  simp [Rfc9420Second.welcomeKey, keyAndNonce, welcome_key, welcome_nonce, ExpandWithLabel C, welcomeSecret C,
    Option.map_eq_bind]

/-- Table 7. -/
def firstSuites (e : Equation) : List Rfc9420.Suite := [MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 e,
  MLS_128_DHKEMP256_AES128GCM_SHA256_P256, MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 e,
  MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 e, MLS_256_DHKEMP521_AES256GCM_SHA512_P521,
  MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 e, MLS_256_DHKEMP384_AES256GCM_SHA384_P384]
theorem suites (e : Equation) : suites e = (firstSuites e).map (·.second) ∧ ∀ C ∈ firstSuites e, C.Hmac := by
  have (n : Nat) : edwardsKey n = eddsaKey n := funext (exactly n)
  have {K : Fq} (D : Domain K) : weierstrassKey D = ecdsaKey D := funext fun x => by
    simp [weierstrassKey, ecdsaKey, exactly, Option.map_eq_bind]
  exact ⟨by simp only [Rfc9420Second.suites, *]; rfl, by simp [firstSuites]⟩

end Standards.Rfc9420Second.Agree
