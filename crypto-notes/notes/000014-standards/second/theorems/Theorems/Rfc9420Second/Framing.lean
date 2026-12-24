import Theorems.Rfc9420Second.Trees

/-! The two texts of RFC 9420 agree on the framing of messages. The first checks the signature when it unprotects. -/
namespace Standards.Rfc9420Second.Agree
open Rfc9420
open Rfc9846 (uint32)
variable (C : Rfc9420.Suite) {d : Nat} {t₁ : Rfc9420.Tree d} {t : Tree}

/-- 6.1. -/
theorem senderKey (h : t₁.Same t) (context : Rfc9420.GroupContext) (x : Rfc9420.FramedContent) :
    (senderKey t context.second x.second).toOption = x.signatureKey context t₁ := by
  obtain ⟨_, _, ⟨_ | _ | _ | _, i⟩, _, _ | _ | _, c⟩ := x <;>
    simp only [Rfc9420Second.senderKey, FramedContent.signatureKey, Rfc9420.FramedContent.second, Rfc9420.Sender.second,
      Rfc9420.FramedContent.content, toOption_orElse, toOption_error, member h, Option.map_map] <;> try rfl
  · have := extension external_senders .external_senders context.extensions
    have types : c.second.type ∈ externalTypes ↔ c.proposal_type ∈ externalSenderTypes := by
      obtain ⟨_ | _ | _ | _ | _ | _ | _, _⟩ := c <;> simp [Rfc9420.Proposal.second, Proposal.type] <;> decide
    simp only [toOption_bind, toOption_require, toOption_orElse, types, Rfc9420.GroupContext.second,
      show 5 = ExtensionType.external_senders.toNat from rfl, this]
    cases Rfc9420.extension .. <;> simp [Option.map_eq_bind, Option.bind_assoc, ExternalSender.second]
  · obtain ⟨_ | _ | _ | _ | _ | _ | _, _⟩ := c <;> rfl
  · obtain ⟨_, _ | _⟩ := c <;> rfl
theorem verify (h : t₁.Same t) (context : Rfc9420.GroupContext) (x : Rfc9420.AuthenticatedContent) :
    (x.second.verify C.second t context.second).toOption = x.verifySignature C context t₁ := by
  have : x.auth.second.signature = x.auth.signature := by obtain ⟨_, ⟨_, _, _, _, _ | _ | _, _⟩, _⟩ := x <;> rfl
  simp only [AuthenticatedContent.verify, AuthenticatedContent.verifySignature, toOption_bind, toOption_require, this,
    signs_eq, Rfc9420.AuthenticatedContent.second, senderKey h, framedContentTBS, Option.bind_eq_bind]
  refine congrArg _ (funext fun key => ?_)
  cases Option.bind (Rfc9420.FramedContentTBS ..) _ <;> rfl
/-- 6.2. -/
theorem membershipTag (hC : C.Hmac) (key : C.Secret) (context : Rfc9420.GroupContext)
    (x : Rfc9420.AuthenticatedContent) : (membershipTag C.second key context.second x.second).toOption =
      (membership_tag C key x context x.content.sender.sender_type).map (PublicMessage.tag _) := by
  have : (AuthenticatedContentTBM.encode (toBeSigned x.second.wire_format x.second.content context.second,
      x.second.auth)).toOption = Rfc9420.AuthenticatedContentTBM x context := by
    simp [AuthenticatedContentTBM, Rfc9420.AuthenticatedContentTBM, Rfc9420.AuthenticatedContent.second,
      framedContentTBS, show ∀ w c y, (toBeSigned w c y).2.1 = c from fun _ _ _ => rfl, (authData _).write]
  unfold Rfc9420Second.membershipTag
  rw [show x.second.content.sender = x.content.sender.second from rfl]
  generalize x.content.sender = s
  obtain ⟨_ | _ | _ | _, _⟩ := s <;> try rfl
  simp [Rfc9420.Sender.second, Sender.type, this, membership_tag, ← MAC C hC, Option.map_bind, Function.comp_def,
    PublicMessage.tag]
theorem protectPublic (hC : C.Hmac) (key : C.Secret) (context : Rfc9420.GroupContext)
    (x : Rfc9420.AuthenticatedContent) : (protectPublic C.second key context.second x.second).toOption =
      (PublicMessage.protect C x context key).map (·.second) := by
  have : x.second.wire_format = 1 ∧ x.second.content.content.type ≠ 1 ↔
      x.wire_format = .mls_public_message ∧ x.content.content_type ≠ .application := by
    simp only [Rfc9420.AuthenticatedContent.second, framed_type]
    cases x.wire_format <;> cases x.content.content_type <;> simp [WireFormat.second, ContentType.second]
  simp only [Rfc9420Second.protectPublic, PublicMessage.protect, toOption_bind, toOption_require, this,
    membershipTag C hC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, Option.bind_map]
  rfl
/-- 6.2: for a tag that has an encoding. -/
theorem unprotectPublic (hC : C.Hmac) (h : t₁.Same t) (key : C.Secret) (context : Rfc9420.GroupContext)
    (m : Rfc9420.PublicMessage) (received : (write m.select).isSome) :
    (do let a ← unprotectPublic C.second key context.second m.second
        a.verify C.second t context.second
        return a : Result _).toOption = (m.unprotect C context t₁ key).map (·.second) := by
  obtain ⟨X, e⟩ := Option.isSome_iff_exists.1 received
  have same (y : PublicMessage.Select m.content.sender.sender_type) : ((write y).bind fun Y => guard (X = Y)) =
      (guard (PublicMessage.tag _ m.select = PublicMessage.tag _ y) : Option Unit) := by
    simp only [eq_comm (b := PublicMessage.tag _ y), ← write_inj (membership m.content.sender) e]
    cases write y <;> simp [guard, eq_comm]
  simp only [Rfc9420Second.unprotectPublic, PublicMessage.unprotect, toOption_bind, toOption_require, toOption_pure,
    Option.bind_eq_bind, Option.bind_assoc, Option.bind_some, e, Option.map_bind, Function.comp_def, ← verify C h]
  refine (congrArg (Option.bind · _) (membershipTag C hC key context ⟨.mls_public_message, _, m.auth⟩)).trans ?_
  simp only [Option.bind_map, Function.comp_def, ← Option.bind_assoc, same]
  rfl
/-- 6.3.2. -/
theorem senderDataAAD (g : Bytes) (e : Rfc9846.uint64) (t : ContentType) :
    (SenderDataAAD.encode (g, e.toNat, t.second)).toOption = Rfc9420.SenderDataAAD g e t := by
  have : (Format.uint8.encode t.second).toOption = write t := by cases t <;> rfl
  simp [SenderDataAAD, Rfc9420.SenderDataAAD, write_octets, number64.write, this]
/-- 6.3.1. -/
theorem contentAAD (g : Bytes) (e : Rfc9846.uint64) (t : ContentType) (x : Bytes) :
    (PrivateContentAAD.encode ((g, e.toNat, t.second), x)).toOption = Rfc9420.PrivateContentAAD g e t x := by
  simp [PrivateContentAAD, senderDataAAD, Rfc9420.SenderDataAAD, Rfc9420.PrivateContentAAD, write_octets,
    Option.map_eq_bind, Option.bind_assoc]
theorem padded (t : ContentType) (x : Rfc9420.PrivateMessageContent t) :
    ((PrivateMessageContent t.second).encode (Rfc9420.FramedContent.content t x.select, x.auth.second)).toOption.map
      (· ++ .replicate x.padding.length_of_padding 0) = write x := by
  show _ = Rfc9420.struct [_, _, some _]
  simp [PrivateMessageContent, (content t).write, (authData t).write, Option.map_eq_bind, Option.bind_assoc]
theorem unpadded (t : ContentType) (X : Bytes) :
    (((PrivateMessageContent t.second).read X).bind fun p => if ∀ b ∈ p.2, b = 0 then some p.1 else none) =
      (Rfc9420.decode (Rfc9420.PrivateMessageContent t) X).map fun x =>
        (Rfc9420.FramedContent.content t x.select, x.auth.second) := by
  show _ = Option.map _ (Rfc9846.decode (_ >>= _) X)
  simp only [PrivateMessageContent, read_pair, (content t).read, (authData t).read, Rfc9846.decode, read_bind,
    Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Option.bind_eq_bind, Option.bind_some, read_pure]
  refine congrArg _ (funext fun p => congrArg _ (funext fun q => ?_))
  show _ = Option.bind (ite ..) _
  split <;> simp [*]
/-- 5.1. -/
theorem Seal (key : C.second.Key) (aad x : Bytes) :
    (C.second.Seal key aad x).toOption = (C.AEAD.Seal key.1 key.2 aad x).map (·.toList) := toOption_orElse ..
theorem Open (key : C.second.Key) (aad x : Bytes) :
    (C.second.Open key aad x).toOption = C.AEAD.Open key.1 key.2 aad x := toOption_orElse ..
/-- 6.3. -/
theorem protectPrivate (data encryption : C.Secret) (d : Nat) (x : Rfc9420.AuthenticatedContent) (j : uint32) (n r) :
    (protectPrivate C.second data encryption d x.second j.toNat n r).toOption =
      (PrivateMessage.protect C x d encryption data j n r).map (·.second) := by
  obtain ⟨w, ⟨g, ep, ⟨_ | _ | _ | _, i⟩, ad, ct, c⟩, auth⟩ := x
  case member =>
    have wire : w.second = 2 ↔ w = .mls_private_message := by cases w <;> simp [WireFormat.second]
    simp only [Rfc9420Second.protectPrivate, PrivateMessage.protect, Rfc9420.AuthenticatedContent.second,
      Rfc9420.FramedContent.second, Rfc9420.Sender.second, Sender.leaf_index, toOption_bind, toOption_require,
      toOption_orElse, toOption_pure, content_type, wire, senderDataAAD, contentAAD, Seal, senderDataKey,
      Option.bind_eq_bind, Option.bind_some, ← leaf_isSome]
    rcases r with _ | r
    · simp only [Option.bind_none, Option.bind_fun_none, Option.map_none]
    cases e : Place.leaf d i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, and_false, Option.bind_none, Option.bind_fun_none]; rfl
    | some L =>
      simp only [Option.bind_some, ← contentKeys C encryption L, ← padded, ← senderData.write, leaf_eq_some.1 e,
        Option.isSome_some, and_true, Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Option.pure_def]
      rfl
  all_goals
    show none = Option.map _ (Option.bind (guard _) fun _ => none)
    rw [Option.bind_fun_none]; rfl
theorem unprotectPrivate (h : t₁.Same t) (data encryption : C.Secret) (context : Rfc9420.GroupContext)
    (m : Rfc9420.PrivateMessage) :
    (do let a ← unprotectPrivate C.second data encryption t m.second
        a.verify C.second t context.second
        return a : Result _).toOption = (m.unprotect C context t₁ encryption data).map (·.second) := by
  simp only [Rfc9420Second.unprotectPrivate, PrivateMessage.unprotect, Rfc9420.PrivateMessage.second, toOption_bind,
    toOption_require, toOption_orElse, toOption_pure, senderDataAAD, contentAAD, Open, senderDataKey,
    decode senderData, Option.bind_eq_bind, Option.bind_assoc, Option.bind_map, Option.map_bind, Function.comp_def,
    Option.pure_def, Option.bind_some, Rfc9420.SenderData.second, member h]
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  rename_i x
  cases e : t₁.member x.leaf_index with
  | none => rfl
  | some p =>
    have index : p.1.index = x.leaf_index.toNat := by
      simp only [Rfc9420.Tree.member, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at e
      obtain ⟨L, e, _, -, ⟨rfl⟩⟩ := e
      exact leaf_eq_some.1 e
    simp only [Option.bind_some, ← contentKeys C encryption p.1, index, h.depth, Option.bind_map, Function.comp_def,
      ← verify C h]
    refine (Option.bind_some ..).trans ?_
    iterate 3 refine congrArg _ (funext fun _ => ?_)
    rename_i plaintext
    have := congrArg (Option.bind · fun c => ((AuthenticatedContent.verify C.second ⟨2, ⟨m.group_id, m.epoch.toNat,
      .member x.leaf_index.toNat, m.authenticated_data, c.1⟩, c.2⟩ t context.second).toOption.bind fun _ =>
      some (⟨2, ⟨m.group_id, m.epoch.toNat, .member x.leaf_index.toNat, m.authenticated_data, c.1⟩, c.2⟩ :
        AuthenticatedContent))) (unpadded m.content_type plaintext)
    simp only [Option.bind_assoc, Option.bind_map, Function.comp_def] at this
    refine .trans (congrArg _ (funext fun p => ?_)) this
    unfold guard; split <;> rfl

end Standards.Rfc9420Second.Agree
