import Standards.Rfc9420
import Standards.Rfc9420Second
import Mathlib.Data.List.Forall2

/-! How values of the first text of RFC 9420 are read in the second. `x.second` is the value itself, and `Same` relates
trees and states, which the second text keeps as functions. -/
namespace Standards.Rfc9420
open Rfc9846 (uint16 uint32)

abbrev numbers {w : Nat} (x : List (BitVec w)) : List Nat := x.map (·.toNat)

abbrev Suite.second (C : Suite) : Rfc9420Second.Suite :=
  ⟨C.value.toNat, C.HPKE, C.hash, C.Signature, C.signaturePublicKey⟩

/-- The MAC is HMAC with the hash function, as in all suites of 17.1. -/
abbrev Suite.Hmac (C : Suite) : Prop := C.MAC = HMAC C.hash

def HPKECiphertext.second (x : HPKECiphertext) : Rfc9420Second.HPKECiphertext := ⟨x.kem_output, x.ciphertext⟩

def Credential.second : Credential → Rfc9420Second.Credential
  | ⟨.basic, identity⟩ => .basic identity
  | ⟨.x509, certificates⟩ => .x509 (certificates.map (·.cert_data))

def ParentNode.second (x : ParentNode) : Rfc9420Second.ParentNode :=
  ⟨x.encryption_key, x.parent_hash, numbers x.unmerged_leaves⟩

def Capabilities.second (x : Capabilities) : Rfc9420Second.Capabilities :=
  ⟨numbers x.versions, numbers x.cipher_suites, numbers x.extensions, numbers x.proposals, numbers x.credentials⟩

def Extension.second (x : Extension) : Rfc9420Second.Extension := ⟨x.extension_type.toNat, x.extension_data⟩

def LeafNode.source : (s : LeafNodeSource) → LeafNode.Select s → Rfc9420Second.Source
  | .key_package, lifetime => .key_package lifetime.not_before.toNat lifetime.not_after.toNat
  | .update, _ => .update
  | .commit, parent_hash => .commit parent_hash

def LeafNode.second (x : LeafNode) : Rfc9420Second.LeafNode :=
  ⟨⟨x.encryption_key, x.signature_key, x.credential.second, x.capabilities.second, source _ x.select,
    x.extensions.map (·.second)⟩, x.signature⟩

def GroupContext.second (x : GroupContext) : Rfc9420Second.GroupContext :=
  ⟨x.cipher_suite.toNat, x.group_id, x.epoch.toNat, x.tree_hash, x.confirmed_transcript_hash,
    x.extensions.map (·.second)⟩

def RequiredCapabilities.second (x : RequiredCapabilities) : Rfc9420Second.RequiredCapabilities :=
  ⟨numbers x.extension_types, numbers x.proposal_types, numbers x.credential_types⟩

def UpdatePathNode.second (x : UpdatePathNode) : Rfc9420Second.UpdatePathNode :=
  ⟨x.encryption_key, x.encrypted_path_secret.map (·.second)⟩

def UpdatePath.second (x : UpdatePath) : Rfc9420Second.UpdatePath := ⟨x.leaf_node.second, x.nodes.map (·.second)⟩

def PreSharedKeyID.name : (t : PSKType) → PreSharedKeyID.Select t → Rfc9420Second.PSKName
  | .external, psk_id => .external psk_id
  | .resumption, x => .resumption x.usage.toNat x.psk_group_id x.psk_epoch.toNat

def PreSharedKeyID.second (x : PreSharedKeyID) : Rfc9420Second.PreSharedKeyID := ⟨name _ x.select, x.psk_nonce⟩

def KeyPackage.second (x : KeyPackage) : Rfc9420Second.KeyPackage :=
  ⟨⟨x.version.toNat, x.cipher_suite.toNat, x.init_key, x.leaf_node.second, x.extensions.map (·.second)⟩, x.signature⟩

def Proposal.second : Proposal → Rfc9420Second.Proposal
  | ⟨.add, x⟩ => .add x.key_package.second
  | ⟨.update, x⟩ => .update x.leaf_node.second
  | ⟨.remove, x⟩ => .remove x.removed.toNat
  | ⟨.psk, x⟩ => .psk x.psk.second
  | ⟨.reinit, x⟩ => .reinit x.group_id x.version.toNat x.cipher_suite.toNat (x.extensions.map (·.second))
  | ⟨.external_init, x⟩ => .external_init x.kem_output
  | ⟨.group_context_extensions, x⟩ => .group_context_extensions (x.extensions.map (·.second))

def ExternalSender.second (x : ExternalSender) : Bytes × Rfc9420Second.Credential :=
  (x.signature_key, x.credential.second)

def ProposalOrRef.second : ProposalOrRef → Rfc9420Second.ProposalOrRef
  | ⟨.proposal, x⟩ => .proposal x.second
  | ⟨.reference, x⟩ => .reference x

def Commit.second (x : Commit) : Rfc9420Second.Commit := ⟨x.proposals.map (·.second), x.path.map (·.second)⟩

def GroupInfo.second (x : GroupInfo) : Rfc9420Second.GroupInfo :=
  ⟨⟨x.group_context.second, x.extensions.map (·.second), x.confirmation_tag, x.signer.toNat⟩, x.signature⟩

def GroupSecrets.second (x : GroupSecrets) : Rfc9420Second.GroupSecrets :=
  ⟨x.joiner_secret, x.path_secret.map (·.path_secret), x.psks.map (·.second)⟩

def EncryptedGroupSecrets.second (x : EncryptedGroupSecrets) : Bytes × Rfc9420Second.HPKECiphertext :=
  (x.new_member, x.encrypted_group_secrets.second)

def Welcome.second (x : Welcome) : Rfc9420Second.Welcome :=
  ⟨x.cipher_suite.toNat, x.secrets.map (·.second), x.encrypted_group_info⟩

def Node.second : Node → Rfc9420Second.Entry
  | ⟨.leaf, x⟩ => .leaf x.second
  | ⟨.parent, x⟩ => .parent x.second

def ContentType.second : ContentType → Nat
  | .application => 1
  | .proposal => 2
  | .commit => 3

def Sender.second : Sender → Rfc9420Second.Sender
  | ⟨.member, leaf_index⟩ => .member leaf_index.toNat
  | ⟨.external, sender_index⟩ => .external sender_index.toNat
  | ⟨.new_member_proposal, _⟩ => .new_member_proposal
  | ⟨.new_member_commit, _⟩ => .new_member_commit

def WireFormat.second : WireFormat → Nat
  | .mls_public_message => 1
  | .mls_private_message => 2
  | .mls_welcome => 3
  | .mls_group_info => 4
  | .mls_key_package => 5

def FramedContent.content : (t : ContentType) → FramedContent.Select t → Rfc9420Second.Content
  | .application, x => .application x
  | .proposal, x => .proposal x.second
  | .commit, x => .commit x.second

def FramedContent.second (x : FramedContent) : Rfc9420Second.FramedContent :=
  ⟨x.group_id, x.epoch.toNat, x.sender.second, x.authenticated_data, content _ x.select⟩

def FramedContentAuthData.second : {t : ContentType} → FramedContentAuthData t → Rfc9420Second.FramedContentAuthData
  | .commit, x => ⟨x.signature, some x.select⟩
  | .application, x | .proposal, x => ⟨x.signature, none⟩

def AuthenticatedContent.second (x : AuthenticatedContent) : Rfc9420Second.AuthenticatedContent :=
  ⟨x.wire_format.second, x.content.second, x.auth.second⟩

def PublicMessage.tag : (t : SenderType) → PublicMessage.Select t → Option Bytes
  | .member, membership_tag => some membership_tag
  | .external, _ | .new_member_commit, _ | .new_member_proposal, _ => none

def PublicMessage.second (x : PublicMessage) : Rfc9420Second.PublicMessage :=
  ⟨x.content.second, x.auth.second, tag _ x.select⟩

def PrivateMessage.second (x : PrivateMessage) : Rfc9420Second.PrivateMessage :=
  ⟨x.group_id, x.epoch.toNat, x.content_type.second, x.authenticated_data, x.encrypted_sender_data, x.ciphertext⟩

def SenderData.second (x : SenderData) : Rfc9420Second.SenderData :=
  ⟨x.leaf_index.toNat, x.generation.toNat, x.reuse_guard⟩

def MLSMessage.second : MLSMessage → Rfc9420Second.MLSMessage
  | ⟨_, .mls_public_message, x⟩ => .public_message x.second
  | ⟨_, .mls_private_message, x⟩ => .private_message x.second
  | ⟨_, .mls_welcome, x⟩ => .welcome x.second
  | ⟨_, .mls_group_info, x⟩ => .group_info x.second
  | ⟨_, .mls_key_package, x⟩ => .key_package x.second

def Proposals.second (x : Proposals) : List Rfc9420Second.Proposed := x.map fun p => (p.1.second, p.2.second)

variable {d k : Nat}

def Place.second (x : Place d k) : Rfc9420Second.Node := ⟨k, x.index⟩
def AnyPlace.second (x : AnyPlace d) : Rfc9420Second.Node := x.place.second

/-- The two trees have the same depth and the same values at all nodes. -/
structure Tree.Same (t₁ : Tree d) (t : Rfc9420Second.Tree) : Prop where
  depth : t.depth = d
  leaf : ∀ L : Leaf d, t.leaf L.index = (t₁.leafNode L).map (·.second)
  parent : ∀ {k} (P : Place d (k + 1)), t.parent P.second = (t₁.parentNode P).map (·.second)

abbrev RatchetTree.Same (t₁ : RatchetTree) (t : Rfc9420Second.Tree) : Prop := t₁.tree.Same t

structure Group.Same (g₁ : Group) (g : Rfc9420Second.Group) : Prop where
  context : g.context = g₁.context.second
  tree : g₁.ratchet_tree.Same g.tree
  interim : g.interim_transcript_hash = g₁.interim_transcript_hash

structure Member.Same {C : Suite} (m₁ : Member C) (m : Rfc9420Second.Member C.second) : Prop where
  group : m₁.toGroup.Same m.toGroup
  leaf : m.leaf = m₁.leaf_index.toNat
  keys : m.keys = m₁.keys
  secrets : deriveSecrets C m.epoch_secret = some m₁.secrets

/-- The application accepts what the first text leaves to its caller. -/
structure Plain (A : Rfc9420Second.Application) (psks : PSKs) (operation : ResumptionPSKUsage) : Prop where
  authentic : ∀ c k, A.authentic c k
  succeeds : ∀ c c', A.succeeds c c'
  same : ∀ l m, ¬A.same l m
  now : A.now = none
  longest : 2 ^ 64 ≤ A.longest
  supports : ∀ type, A.supports type
  psk : ∀ id, A.psk id.second.name = psks id
  underWay : ∀ usage, A.underWay usage ↔ usage = operation.toNat

/-- What the second text leaves to the application when a new group continues one of these groups. -/
def continues (groups : List Referenced) (new : Rfc9420Second.GroupContext) : Rfc9420Second.PSKName → Bool
  | .resumption usage group_id epoch => (groups.find? (·.context.group_id = group_id)).any fun old =>
    if usage = 2 then old.reinit.any fun x =>
      epoch = old.context.epoch.toNat ∧ Rfc9420Second.matchesReInit new (Proposal.second ⟨.reinit, x⟩)
    else new.cipher_suite = old.context.cipher_suite.toNat
  | .external _ => true

end Standards.Rfc9420

namespace Standards.Rfc9420Second
variable {α β : Type}

/-- The result of a computation that signs, if it ends without a fault. -/
def Signing.value (x : Signing α) : Option α := x.run.bind (·.toOption)

/-- The format writes `f a` as the first text writes `a`, and reads what it reads. -/
structure Agrees [Rfc9420.Syntax α] (T : Format β) (f : α → β) : Prop where
  write : ∀ a, (T.encode (f a)).toOption = Rfc9420.write a
  read : ∀ X, T.read X = ((Rfc9420.read : Rfc9846.Reader α) X).map fun x => (f x.1, x.2)

namespace Agree

/-! 2.1: faults are forgotten. -/

@[simp] theorem toOption_bind (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl
@[simp] theorem toOption_map (f : α → β) (x : Result α) : (f <$> x).toOption = x.toOption.map f := by cases x <;> rfl
@[simp] theorem toOption_pure (a : α) : (pure a : Result α).toOption = some a := rfl
@[simp] theorem toOption_ok (a : α) : (Except.ok a : Result α).toOption = some a := rfl
@[simp] theorem toOption_error (e : Fault) : (Except.error e : Result α).toOption = none := rfl
@[simp] theorem toOption_throw (e : Fault) : (throw e : Result α).toOption = none := rfl
@[simp] theorem toOption_orElse (e : Fault) (x : Option α) : (orElse e x).toOption = x := by cases x <;> rfl
@[simp] theorem toOption_require (e : Fault) (p : Prop) [Decidable p] : (require e p).toOption = guard p := by
  unfold require guard; split <;> rfl
theorem eq_ok {x : Result α} {a : α} : x = .ok a ↔ x.toOption = some a := by cases x <;> simp
@[simp] theorem toOption_mapM (f : α → Result β) (l : List α) :
    (l.mapM f).toOption = l.mapM fun a => (f a).toOption := by
  induction l <;> simp [*, Option.map_eq_bind, Function.comp_def]
@[simp] theorem toOption_foldlM (f : β → α → Result β) (b : β) (l : List α) :
    (l.foldlM f b).toOption = l.foldlM (fun b a => (f b a).toOption) b := by induction l generalizing b <;> simp [*]
@[simp] theorem toOption_foldrM (f : α → β → Result β) (b : β) (l : List α) :
    (l.foldrM f b).toOption = l.foldrM (fun a b => (f a b).toOption) b := by
  rw [List.foldrM, List.foldrM, toOption_foldlM]
@[simp] theorem toOption_optionMapM (f : α → Result β) (x : Option α) :
    (x.mapM f).toOption = x.mapM fun a => (f a).toOption := by cases x <;> simp

@[simp] theorem value_bind (x : Signing α) (f : α → Signing β) :
    (x >>= f).value = x.value.bind fun a => (f a).value := by rcases x with _ | _ | _ <;> rfl
@[simp] theorem value_pure (a : α) : (pure a : Signing α).value = some a := rfl
@[simp] theorem value_lift (x : Result α) : (liftM x : Signing α).value = x.toOption := rfl
@[simp] theorem join_bind (x : Rfc9420.Signing α) (f : α → Rfc9420.Signing β) :
    (x >>= f).run.join = x.run.join.bind fun a => (f a).run.join := by rcases x with _ | _ | _ <;> rfl
@[simp] theorem join_pure (a : α) : (pure a : Rfc9420.Signing α).run.join = some a := rfl
@[simp] theorem join_lift (x : Option α) : (liftM x : Rfc9420.Signing α).run.join = x := rfl

end Agree
end Standards.Rfc9420Second
