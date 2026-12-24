import Standards.Rfc9180
import Standards.Rfc9846

/-!
# RFC 9420, The Messaging Layer Security (MLS) Protocol (July 2023), second text

The cryptographic computations, read from the prose, the figures and the examples.

* The presentation language is a data type, `Format`. Each structure of the text is a term of it, and one encoder and
  one decoder serve them all. Numbers are natural numbers, and one that does not fit its field is not encoded.
* A node is the interval of leaves below it, so that paths, children and positions are arithmetic, and a tree labels
  the nodes under its root.
* A member finds a private key by its public key. What the text asks to verify is a property.

A clause stands before the first clause that uses it. All structures come first.
-/
namespace Standards.Rfc9420Second
open Rfc8032 (ascii)

variable {α β : Type}

/-- 2.1: why a computation has no result. -/
inductive Fault
  /-- A value exceeds its field, or the limit of a primitive. -/
  | overflow
  /-- Octets that encode no value, or a value that has no encoding. -/
  | malformed
  /-- A signature, a MAC or a ciphertext is refused. -/
  | unauthentic
  /-- A required property fails. -/
  | invalid
  /-- A leaf, a key, a proposal or a PSK is not at hand. -/
  | unknown
  /-- A primitive or the random bit generator fails. -/
  | primitive
  deriving DecidableEq

abbrev Result := Except Fault

/-- 2.1: a computation that signs, and so may not end. -/
abbrev Signing := ExceptT Fault IfEnds

instance [DecidableEq α] : DecidableEq (Result α)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

def orElse (fault : Fault) : Option α → Result α
  | some a => .ok a
  | none => .error fault

def require (fault : Fault) (p : Prop) [Decidable p] : Result Unit := if p then .ok () else .error fault

/-- 2.1: `X` as a string of `n` octets. -/
def exactly (n : Nat) (X : Bytes) : Result (Vector Byte n) :=
  if _ : X.length = n then .ok (first n X) else .error .malformed

/-! ## 2.1 Presentation language -/

/-- 2.1: the formats of values of a type. In `seq`, the second format may depend on the first value. `view` carries a
format along a bijection between parts of two types. -/
inductive Format : Type → Type 1
  | uint (n : Nat) : Format Nat
  | array (n : Nat) : Format (Vector Byte n)
  | octets : Format Bytes
  | vector {α : Type} (T : Format α) : Format (List α)
  | seq {α β : Type} (T : Format α) (U : α → Format β) : Format (α × β)
  | view {α β : Type} (T : Format α) (lower : β → Option α) (raise : α → Option β)
      (inverse : ∀ a b, lower b = some a ↔ raise a = some b) : Format β

/-- 2.1: `x` in `n` octets, in network byte order. -/
def digits (n x : Nat) : Result (Vector Byte n) :=
  if h : x < 2 ^ (8 * n) then .ok (bytesBE (.ofNatLT x h)) else .error .overflow

/-- 2.1: the first `n` octets and the rest. -/
def split (n : Nat) (X : Bytes) : Option (Vector Byte n × Bytes) :=
  if _ : n ≤ X.length then some (first n X, X.drop n) else none

/-- Table 1: the usable bits under the prefix `k`. -/
def usable (k : Nat) : Nat := 8 * 2 ^ k - 2

/-- 2.1.2: the number with the least prefix `k` that admits the length above it, in `2^k` octets. -/
def header (length : Nat) : Result Bytes := do
  let k ← orElse .overflow ([0, 1, 2].find? fun k => length < 2 ^ usable k)
  digits (2 ^ k) (k * 2 ^ usable k + length)

/-- 2.1.2: the length whose header begins `X`. -/
def readHeader (X : Bytes) : Option (Nat × Bytes) := do
  let k := (← X.head?).toNat / 2 ^ 6
  let (head, rest) ← split (2 ^ k) X
  let length := natOfBytesBE head % 2 ^ usable k
  if header length = .ok head then some (length, rest) else none

/-- 2.1.2: a vector with the contents `x`. -/
def framed (x : Bytes) : Result Bytes := do return (← header x.length) ++ x

def unframed (X : Bytes) : Option (Bytes × Bytes) := do
  let (length, X) ← readHeader X
  let (x, rest) ← split length X
  return (x, rest)

/-- 2.1.2: the elements whose encodings, none of them empty, make up `X`. -/
def elements (read : Bytes → Option (α × Bytes)) (X : Bytes) : Option (List α) :=
  if X = [] then some [] else do
    let (a, rest) ← read X
    if rest.length < X.length then return a :: (← elements read rest) else none
termination_by X.length

namespace Format

/-- 2.1: the encoding of a value. -/
def encode : {α : Type} → Format α → α → Result Bytes
  | _, uint n, x => digits n x
  | _, array _, x => .ok x
  | _, octets, x => framed x
  | _, vector T, x => do
    let parts ← x.mapM T.encode
    require .malformed ([] ∉ parts)
    framed parts.flatten
  | _, seq T U, (a, b) => do return (← T.encode a) ++ (← (U a).encode b)
  | _, view T lower _ _, b => do T.encode (← orElse .malformed (lower b))

/-- 2.1: the value whose encoding begins `X`, and the rest. -/
def read : {α : Type} → Format α → Bytes → Option (α × Bytes)
  | _, uint n, X => (split n X).map fun (x, rest) => (natOfBytesBE x, rest)
  | _, array n, X => split n X
  | _, octets, X => unframed X
  | _, vector T, X => do
    let (x, rest) ← unframed X
    return (← elements T.read x, rest)
  | _, seq T U, X => do
    let (a, X) ← T.read X
    let (b, X) ← (U a).read X
    return ((a, b), X)
  | _, view T _ raise _, X => do
    let (a, rest) ← T.read X
    return (← raise a, rest)

/-- 2.1: the value whose encoding is `X`. -/
def decode (T : Format α) (X : Bytes) : Result α :=
  match T.read X with
  | some (a, []) => .ok a
  | _ => .error .malformed

abbrev uint8 := uint 1
abbrev uint16 := uint 2
abbrev uint32 := uint 4
abbrev uint64 := uint 8

/-- 2.1: two fields. -/
def pair (T : Format α) (U : Format β) : Format (α × β) := seq T fun _ => U

@[inherit_doc pair] scoped infixr:35 " ⊗ " => pair

/-- 2.1: `struct{}`, and the format of a case that the text does not list. -/
def empty : Format Unit := view (array 0) (fun _ => some #v[]) (fun _ => some ()) (by simp [Vector.eq_empty])
def void : Format α := view (array 0) (fun _ => none) (fun _ => none) (by simp)

/-- 2.1: the values that `make` builds from their fields. -/
def made (T : Format α) (make : α → β) (fields : β → Option α) (inverse : ∀ a b, fields b = some a ↔ make a = b) :
    Format β :=
  view T fields (some ∘ make) (by simpa using inverse)

/-- 2.1: a selector of `n` octets, then the case that it selects. -/
def select (n : Nat) (selector : α → Nat) (case : Nat → Format α) : Format α :=
  view (seq (uint n) case) (fun a => some (selector a, a)) (fun (t, a) => if selector a = t then some a else none)
    (by grind)

/-- 2.1: a field that has one case `T`, selected if `p` holds, and is otherwise `struct{}`. -/
def onlyIf (p : Prop) [Decidable p] (T : Format α) : Format (Option α) :=
  if p then made T some id (by simp [eq_comm])
  else made empty (fun _ => none) (fun a => if a.isNone then some () else none) (by intro _ a; cases a <;> simp)

/-- 2.1: `U` after a field with the fixed value `a`. -/
def after [DecidableEq α] (T : Format α) (a : α) (U : Format β) : Format β :=
  view (T ⊗ U) (fun b => some (a, b)) (fun (x, b) => if x = a then some b else none) (by grind)

/-- 2.1: the values of `T` in a list. -/
def among [DecidableEq α] (T : Format α) (values : List α) : Format α :=
  view T (fun a => if a ∈ values then some a else none) (fun a => if a ∈ values then some a else none) (by grind)

/-- 2.1.1. -/
def optional (T : Format α) : Format (Option α) :=
  select 1 (·.isSome.toNat) fun present => if present ≤ 1 then onlyIf (present = 1) T else void

end Format
open Format

/-- 2.1: `struct c { x : T; … }` is the format of the values that the constructor `c` builds from the fields `x, …`,
which are encoded in this order. A format may name the fields before it. -/
macro "struct " c:term:max "{" fields:(ident " : " term ";")* "}" : term => do
  let xs : Array Lean.Ident := fields.map (⟨·.raw[0]⟩)
  let T ← fields.foldrM (fun f U => `(seq $(⟨f.raw[2]⟩) fun $(⟨f.raw[0]⟩):ident => $U)) (← `(empty))
  let t ← xs.foldrM (fun x t => `(($x:ident, $t))) (← `(()))
  let value := Lean.Syntax.mkApp c (← xs.mapM fun x => (⟨·.raw[1][0]⟩) <$> `($c ($x:ident := $x)))
  `(set_option match.ignoreUnusedAlts true in set_option linter.unusedVariables false in
    made $T (fun $t => $value) (fun | $value => some $t | _ => none)
      (by intro $t:term b; cases b <;> simp [eq_comm]))

/-- 5.1.2: a structure that ends with the signature on the fields before it. -/
structure Signed (α : Type) where
  fields : α
  signature : Bytes
  deriving DecidableEq

def signed (T : Format α) : Format (Signed α) := struct .mk { fields : T; signature : octets; }

/-! ## The structures -/

/-- 6: the only `ProtocolVersion`, and a structure that begins with it. -/
def mls10 : Nat := 1
def versioned (T : Format α) : Format α := after uint16 mls10 T

/-- 5.1.2, 5.1.3, 5.2: `SignContent`, `EncryptContext` and `RefHashInput`. -/
def labeled : Format (Bytes × Bytes) := octets ⊗ octets

/-- 5.3. -/
inductive Credential
  | basic (identity : Bytes)
  | x509 (certificates : List Bytes)
  deriving DecidableEq

def Credential.type : Credential → Nat
  | basic _ => 1
  | x509 _ => 2

def Credential.format : Format Credential := select 2 type fun
  | 1 => struct .basic { identity : octets; }
  | 2 => struct .x509 { certificates : vector octets; }
  | _ => void

/-- 5.3.3. -/
def application_id : Format Bytes := octets

/-- 7.1. -/
structure ParentNode where
  encryption_key : Bytes
  parent_hash : Bytes
  unmerged_leaves : List Nat
  deriving DecidableEq

def ParentNode.format : Format ParentNode := struct .mk {
  encryption_key : octets; parent_hash : octets; unmerged_leaves : vector uint32; }

/-- 7.2. -/
structure Capabilities where
  (versions cipher_suites extensions proposals credentials : List Nat)
  deriving DecidableEq

def Capabilities.format : Format Capabilities := struct .mk {
  versions : vector uint16; cipher_suites : vector uint16; extensions : vector uint16; proposals : vector uint16;
  credentials : vector uint16; }

structure Extension where
  extension_type : Nat
  extension_data : Bytes
  deriving DecidableEq

def Extension.format : Format Extension := struct .mk { extension_type : uint16; extension_data : octets; }

/-- 7.2: `leaf_node_source` with what it selects. -/
inductive Source
  | key_package (not_before not_after : Nat)
  | update
  | commit (parent_hash : Bytes)
  deriving DecidableEq

def Source.type : Source → Nat
  | key_package .. => 1
  | update => 2
  | commit _ => 3

def Source.format : Format Source := select 1 type fun
  | 1 => struct .key_package { not_before : uint64; not_after : uint64; }
  | 2 => struct .update {}
  | 3 => struct .commit { parent_hash : octets; }
  | _ => void

/-- 7.2: the fields of a `LeafNode` above the signature. -/
structure Leaf where
  (encryption_key signature_key : Bytes)
  credential : Credential
  capabilities : Capabilities
  source : Source
  extensions : List Extension
  deriving DecidableEq

def Leaf.format : Format Leaf := struct .mk {
  encryption_key : octets; signature_key : octets; credential : Credential.format;
  capabilities : Capabilities.format; source : Source.format; extensions : vector Extension.format; }

abbrev LeafNode := Signed Leaf
def LeafNode.format : Format LeafNode := signed Leaf.format

/-- 7.2: with `group_id` and `leaf_index`. -/
def LeafNodeTBS : Format (Leaf × Option (Bytes × Nat)) :=
  seq Leaf.format fun leaf => onlyIf (leaf.source.type ≠ 1) (octets ⊗ uint32)

/-- 7.6. -/
structure HPKECiphertext where
  (kem_output ciphertext : Bytes)

def HPKECiphertext.format : Format HPKECiphertext := struct .mk { kem_output : octets; ciphertext : octets; }

structure UpdatePathNode where
  encryption_key : Bytes
  encrypted_path_secret : List HPKECiphertext

def UpdatePathNode.format : Format UpdatePathNode := struct .mk {
  encryption_key : octets; encrypted_path_secret : vector HPKECiphertext.format; }

structure UpdatePath where
  leaf_node : LeafNode
  nodes : List UpdatePathNode

def UpdatePath.format : Format UpdatePath := struct .mk {
  leaf_node : LeafNode.format; nodes : vector UpdatePathNode.format; }

/-- 7.8. -/
inductive TreeHashInput
  | leaf (leaf_index : Nat) (leaf_node : Option LeafNode)
  | parent (parent_node : Option ParentNode) (left_hash right_hash : Bytes)

def TreeHashInput.format : Format TreeHashInput := select 1 (fun | leaf .. => 1 | parent .. => 2) fun
  | 1 => struct .leaf { leaf_index : uint32; leaf_node : optional LeafNode.format; }
  | 2 => struct .parent { parent_node : optional ParentNode.format; left_hash : octets; right_hash : octets; }
  | _ => void

/-- 7.9: `encryption_key`, `parent_hash` and `original_sibling_tree_hash`. -/
def ParentHashInput : Format (Bytes × Bytes × Bytes) := octets ⊗ octets ⊗ octets

/-- 8: `length`, `label` and `context`. -/
def KDFLabel : Format (Nat × Bytes × Bytes) := uint16 ⊗ octets ⊗ octets

/-- 8.1. -/
structure GroupContext where
  cipher_suite : Nat
  group_id : Bytes
  epoch : Nat
  (tree_hash confirmed_transcript_hash : Bytes)
  extensions : List Extension

def GroupContext.format : Format GroupContext := versioned <| struct .mk {
  cipher_suite : uint16; group_id : octets; epoch : uint64; tree_hash : octets;
  confirmed_transcript_hash : octets; extensions : vector Extension.format; }

/-- 8.4: `psktype` with what it selects. -/
inductive PSKName
  | external (psk_id : Bytes)
  | resumption (usage : Nat) (psk_group_id : Bytes) (psk_epoch : Nat)
  deriving DecidableEq

def PSKName.format : Format PSKName := select 1 (fun | external _ => 1 | resumption .. => 2) fun
  | 1 => struct .external { psk_id : octets; }
  | 2 => struct .resumption { usage : uint8; psk_group_id : octets; psk_epoch : uint64; }
  | _ => void

structure PreSharedKeyID where
  name : PSKName
  psk_nonce : Bytes
  deriving DecidableEq

def PreSharedKeyID.format : Format PreSharedKeyID := struct .mk { name : PSKName.format; psk_nonce : octets; }

/-- 8.4: `id`, `index` and `count`. -/
def PSKLabel : Format (PreSharedKeyID × Nat × Nat) := PreSharedKeyID.format ⊗ uint16 ⊗ uint16

/-- 10. -/
structure KeyPackageTBS where
  (version cipher_suite : Nat)
  init_key : Bytes
  leaf_node : LeafNode
  extensions : List Extension

def KeyPackageTBS.format : Format KeyPackageTBS := struct .mk {
  version : uint16; cipher_suite : uint16; init_key : octets; leaf_node : LeafNode.format;
  extensions : vector Extension.format; }

abbrev KeyPackage := Signed KeyPackageTBS
def KeyPackage.format : Format KeyPackage := signed KeyPackageTBS.format

/-- 11.1. -/
structure RequiredCapabilities where
  (extension_types proposal_types credential_types : List Nat)

def RequiredCapabilities.format : Format RequiredCapabilities := struct .mk {
  extension_types : vector uint16; proposal_types : vector uint16; credential_types : vector uint16; }

/-- 12.1, 12.1.1 to 12.1.7. -/
inductive Proposal
  | add (key_package : KeyPackage)
  | update (leaf_node : LeafNode)
  | remove (removed : Nat)
  | psk (id : PreSharedKeyID)
  | reinit (group_id : Bytes) (version cipher_suite : Nat) (extensions : List Extension)
  | external_init (kem_output : Bytes)
  | group_context_extensions (extensions : List Extension)

/-- Table 10. -/
def Proposal.type : Proposal → Nat
  | add _ => 1
  | update _ => 2
  | remove _ => 3
  | psk _ => 4
  | reinit .. => 5
  | external_init _ => 6
  | group_context_extensions _ => 7

/-- 12.1: the structure for each type. -/
def Proposal.case : Nat → Format Proposal
  | 1 => struct .add { key_package : KeyPackage.format; }
  | 2 => struct .update { leaf_node : LeafNode.format; }
  | 3 => struct .remove { removed : uint32; }
  | 4 => struct .psk { id : PreSharedKeyID.format; }
  | 5 => struct .reinit {
    group_id : octets; version : uint16; cipher_suite : uint16; extensions : vector Extension.format; }
  | 6 => struct .external_init { kem_output : octets; }
  | 7 => struct .group_context_extensions { extensions : vector Extension.format; }
  | _ => void

def Proposal.format : Format Proposal := select 2 type case

/-- 12.1.8.1: `signature_key` and `credential`. -/
def external_senders : Format (List (Bytes × Credential)) := vector (octets ⊗ Credential.format)

/-- 12.4. -/
inductive ProposalOrRef
  | proposal (value : Proposal)
  | reference (value : Bytes)

def ProposalOrRef.format : Format ProposalOrRef := select 1 (fun | proposal _ => 1 | reference _ => 2) fun
  | 1 => struct .proposal { value : Proposal.format; }
  | 2 => struct .reference { value : octets; }
  | _ => void

structure Commit where
  proposals : List ProposalOrRef
  path : Option UpdatePath

def Commit.format : Format Commit := struct .mk {
  proposals : vector ProposalOrRef.format; path : optional UpdatePath.format; }

/-- 12.4.3. -/
structure GroupInfoTBS where
  group_context : GroupContext
  extensions : List Extension
  confirmation_tag : Bytes
  signer : Nat

def GroupInfoTBS.format : Format GroupInfoTBS := struct .mk {
  group_context : GroupContext.format; extensions : vector Extension.format; confirmation_tag : octets;
  signer : uint32; }

abbrev GroupInfo := Signed GroupInfoTBS
def GroupInfo.format : Format GroupInfo := signed GroupInfoTBS.format

/-- 12.4.3.1. -/
structure GroupSecrets where
  joiner_secret : Bytes
  path_secret : Option Bytes
  psks : List PreSharedKeyID

def GroupSecrets.format : Format GroupSecrets := struct .mk {
  joiner_secret : octets; path_secret : optional octets; psks : vector PreSharedKeyID.format; }

/-- 12.4.3.1: `secrets` pairs `new_member` with `encrypted_group_secrets`. -/
structure Welcome where
  cipher_suite : Nat
  secrets : List (Bytes × HPKECiphertext)
  encrypted_group_info : Bytes

def Welcome.format : Format Welcome := struct .mk {
  cipher_suite : uint16; secrets : vector (octets ⊗ HPKECiphertext.format); encrypted_group_info : octets; }

/-- 12.4.3.2. -/
def ExternalPub : Format Bytes := octets

/-- 12.4.3.3: `Node`. -/
inductive Entry
  | leaf (leaf_node : LeafNode)
  | parent (parent_node : ParentNode)

def Entry.format : Format Entry := select 1 (fun | leaf _ => 1 | parent _ => 2) fun
  | 1 => struct .leaf { leaf_node : LeafNode.format; }
  | 2 => struct .parent { parent_node : ParentNode.format; }
  | _ => void

def ratchet_tree : Format (List (Option Entry)) := vector (optional Entry.format)

/-- 6. -/
inductive Sender
  | member (leaf_index : Nat)
  | external (sender_index : Nat)
  | new_member_proposal
  | new_member_commit
  deriving DecidableEq

def Sender.type : Sender → Nat
  | member _ => 1
  | external _ => 2
  | new_member_proposal => 3
  | new_member_commit => 4

def Sender.format : Format Sender := select 1 type fun
  | 1 => struct .member { leaf_index : uint32; }
  | 2 => struct .external { sender_index : uint32; }
  | 3 => struct .new_member_proposal {}
  | 4 => struct .new_member_commit {}
  | _ => void

/-- 6: what `content_type` selects. -/
inductive Content
  | application (application_data : Bytes)
  | proposal (value : Proposal)
  | commit (value : Commit)

def Content.type : Content → Nat
  | application _ => 1
  | proposal _ => 2
  | commit _ => 3

def Content.case : Nat → Format Content
  | 1 => struct .application { application_data : octets; }
  | 2 => struct .proposal { value : Proposal.format; }
  | 3 => struct .commit { value : Commit.format; }
  | _ => void

structure FramedContent where
  group_id : Bytes
  epoch : Nat
  sender : Sender
  authenticated_data : Bytes
  content : Content

def FramedContent.format : Format FramedContent := struct .mk {
  group_id : octets; epoch : uint64; sender : Sender.format; authenticated_data : octets;
  content : select 1 Content.type Content.case; }

/-- 6.1. -/
structure FramedContentAuthData where
  signature : Bytes
  confirmation_tag : Option Bytes

def FramedContentAuthData.format (content_type : Nat) : Format FramedContentAuthData := struct .mk {
  signature : octets; confirmation_tag : onlyIf (content_type = 3) octets; }

/-- 6. -/
structure AuthenticatedContent where
  wire_format : Nat
  content : FramedContent
  auth : FramedContentAuthData

def AuthenticatedContent.format : Format AuthenticatedContent := struct .mk {
  wire_format : among uint16 [1, 2, 3, 4, 5]; content : FramedContent.format;
  auth : FramedContentAuthData.format content.content.type; }

/-- 6.1: `wire_format`, `content` and `context`. -/
def FramedContentTBS : Format (Nat × FramedContent × Option GroupContext) :=
  versioned <| uint16 ⊗ seq FramedContent.format fun content =>
    onlyIf (content.sender.type ∈ [1, 4]) GroupContext.format

/-- 6.2. -/
structure PublicMessage where
  content : FramedContent
  auth : FramedContentAuthData
  membership_tag : Option Bytes

def PublicMessage.format : Format PublicMessage := struct .mk {
  content : FramedContent.format; auth : FramedContentAuthData.format content.content.type;
  membership_tag : onlyIf (content.sender.type = 1) octets; }

def AuthenticatedContentTBM : Format ((Nat × FramedContent × Option GroupContext) × FramedContentAuthData) :=
  seq FramedContentTBS fun (_, content, _) => FramedContentAuthData.format content.content.type

/-- 6.3. -/
structure PrivateMessage where
  group_id : Bytes
  (epoch content_type : Nat)
  (authenticated_data encrypted_sender_data ciphertext : Bytes)

def PrivateMessage.format : Format PrivateMessage := struct .mk {
  group_id : octets; epoch : uint64; content_type : among uint8 [1, 2, 3]; authenticated_data : octets;
  encrypted_sender_data : octets; ciphertext : octets; }

/-- 6.3.1: the fields before the padding. -/
def PrivateMessageContent (content_type : Nat) : Format (Content × FramedContentAuthData) :=
  Content.case content_type ⊗ FramedContentAuthData.format content_type

/-- 6.3.2: the first three fields of `PrivateMessage`. -/
def SenderDataAAD : Format (Bytes × Nat × Nat) := octets ⊗ uint64 ⊗ uint8

/-- 6.3.1: these and `authenticated_data`. -/
def PrivateContentAAD : Format ((Bytes × Nat × Nat) × Bytes) := SenderDataAAD ⊗ octets

/-- 6.3.2. -/
structure SenderData where
  (leaf_index generation : Nat)
  reuse_guard : Vector Byte 4

def SenderData.format : Format SenderData := struct .mk {
  leaf_index : uint32; generation : uint32; reuse_guard : array 4; }

/-- 6, Table 8. -/
inductive MLSMessage
  | public_message (message : PublicMessage)
  | private_message (message : PrivateMessage)
  | welcome (message : Welcome)
  | group_info (message : GroupInfo)
  | key_package (message : KeyPackage)

def MLSMessage.wire_format : MLSMessage → Nat
  | public_message _ => 1
  | private_message _ => 2
  | welcome _ => 3
  | group_info _ => 4
  | key_package _ => 5

def MLSMessage.format : Format MLSMessage := versioned <| select 2 wire_format fun
  | 1 => struct .public_message { message : PublicMessage.format; }
  | 2 => struct .private_message { message : PrivateMessage.format; }
  | 3 => struct .welcome { message : Welcome.format; }
  | 4 => struct .group_info { message : GroupInfo.format; }
  | 5 => struct .key_package { message : KeyPackage.format; }
  | _ => void

/-- 8.2: `wire_format`, `content` and `signature`. -/
def ConfirmedTranscriptHashInput : Format (Nat × FramedContent × Bytes) := uint16 ⊗ FramedContent.format ⊗ octets

/-- 8.2: `confirmation_tag`. -/
def InterimTranscriptHashInput : Format Bytes := octets

/-- 13.4: the extension of a type, if the list has one. -/
def extension (T : Format α) (type : Nat) (extensions : List Extension) : Result (Option α) :=
  (extensions.find? (·.extension_type = type)).mapM fun e => T.decode e.extension_data

/-- 13.4: at most one extension of each type. -/
def distinct (extensions : List Extension) : Bool := (extensions.map (·.extension_type)).Nodup

/-- 13.5. -/
def GREASE : List Nat := (List.range 15).map fun i => 0x0A0A + 0x1010 * i

/-! ## 5.1, 5.2 Cipher suites and references -/

/-- 5.1: the MAC is HMAC with the hash function, by 17.1. -/
structure Suite where
  value : Nat
  HPKE : Rfc9180.Ciphersuite
  hash : Hash
  signature : Rfc9846.SignatureScheme
  /-- 5.1.1: the key that a `SignaturePublicKey` holds. -/
  signatureKey : Bytes → Option signature.PublicKey

namespace Suite
variable (S : Suite)

abbrev Nh := S.HPKE.KDF.Nh
abbrev Secret := Vector Byte S.Nh
abbrev PrivateKey := S.HPKE.KEM.PrivateKey
abbrev EncapRandom := S.HPKE.KEM.EncapRandom

/-- 5.1: the primitives, on inputs within their limits. -/
def Hash (x : Bytes) : Result (Vector Byte S.hash.L) :=
  if h : _ then .ok (S.hash x h) else .error .overflow

def MAC (key x : Bytes) : Result (Vector Byte S.hash.L) :=
  if h : _ then .ok (Rfc2104.HMAC S.hash key x h) else .error .overflow

def Extract (salt ikm : Bytes) : Result S.Secret :=
  if h : _ then .ok (S.HPKE.KDF.Extract salt ikm h) else .error .overflow

def Expand (prk : S.Secret) (info : Bytes) (L : Nat) : Result (Vector Byte L) :=
  if h : _ then .ok (S.HPKE.KDF.Expand prk info L h) else .error .overflow

/-- 5.1: a key and a nonce of the AEAD algorithm. -/
abbrev Key := Vector Byte S.HPKE.AEAD.Nk × Vector Byte S.HPKE.AEAD.Nn

def Seal (key : S.Key) (aad plaintext : Bytes) : Result Bytes :=
  orElse .overflow ((·.toList) <$> S.HPKE.AEAD.Seal key.1 key.2 aad plaintext)

def Open (key : S.Key) (aad ciphertext : Bytes) : Result Bytes :=
  orElse .unauthentic (S.HPKE.AEAD.Open key.1 key.2 aad ciphertext)

/-- 5.1.1: an `HPKEPublicKey` with its private key. -/
abbrev KeyPair := Bytes × S.PrivateKey

def keyPair (pair : Option (S.PrivateKey × S.HPKE.KEM.PublicKey)) : Result S.KeyPair :=
  orElse .primitive (pair.map fun (sk, pk) => (S.HPKE.KEM.SerializePublicKey pk, sk))

def DeriveKeyPair (secret : S.Secret) : Result S.KeyPair :=
  if h : _ then S.keyPair (S.HPKE.KEM.DeriveKeyPair secret h) else .error .overflow

/-- 5.1.3, 8.3: the contexts of HPKE in the base mode. -/
def sender (PublicKey info : Bytes) (random : S.EncapRandom) : Result (Rfc9180.SetupS S.HPKE) := do
  let pkR ← orElse .malformed (S.HPKE.KEM.DeserializePublicKey (← exactly _ PublicKey))
  if h : _ then return Rfc9180.SetupBaseS S.HPKE pkR info random h else throw Fault.overflow

def receiver (kem_output : Bytes) (skR : S.PrivateKey) (info : Bytes) : Result (Rfc9180.SetupR S.HPKE) := do
  let enc ← exactly _ kem_output
  if h : _ then return Rfc9180.SetupBaseR S.HPKE enc skR info h else throw Fault.overflow

end Suite

variable (S : Suite)

/-- 5.1.2, 5.1.3, 8. -/
def prefixed (Label : Bytes) : Bytes := ascii "MLS 1.0 " ++ Label

/-- 5.1.2: a private key, and what one signature draws. -/
abbrev Signer := S.signature.PrivateKey × S.signature.Randomness

def SignWithLabel (signer : Signer S) (Label Content : Bytes) : Signing Bytes := do
  let SignContent ← labeled.encode (prefixed Label, Content)
  if h : _ then orElse .primitive (← S.signature.sign signer.1 signer.2 SignContent h) else throw Fault.overflow

def VerifyWithLabel (VerificationKey Label Content SignatureValue : Bytes) : Bool :=
  match S.signatureKey VerificationKey, labeled.encode (prefixed Label, Content) with
  | some key, .ok SignContent => ∃ h, S.signature.verify key SignContent SignatureValue h
  | _, _ => false

/-- 5.1.2: the signature is on the encoding of `x`. -/
def signs (key : Bytes) (Label : String) (T : Format α) (x : α) (signature : Bytes) : Bool :=
  match T.encode x with
  | .ok Content => VerifyWithLabel S key (ascii Label) Content signature
  | .error _ => false

def sign (signer : Signer S) (Label : String) (T : Format α) (x : α) : Signing Bytes := do
  SignWithLabel S signer (ascii Label) (← T.encode x)

/-- 5.1.3. -/
def EncryptWithLabel (PublicKey Label Context Plaintext : Bytes) (random : S.EncapRandom) : Result HPKECiphertext := do
  let setup ← S.sender PublicKey (← labeled.encode (prefixed Label, Context)) random
  let (kem_output, ciphertext) ← orElse .primitive (Rfc9180.Seal setup [] Plaintext)
  return ⟨kem_output, ciphertext⟩

def DecryptWithLabel (PrivateKey : S.PrivateKey) (Label Context : Bytes) (c : HPKECiphertext) : Result Bytes := do
  let setup ← S.receiver c.kem_output PrivateKey (← labeled.encode (prefixed Label, Context))
  orElse .unauthentic (Rfc9180.Open setup [] c.ciphertext)

/-- 5.2, 7.8, 7.9: the hash of an encoding. -/
def hashOf (T : Format α) (x : α) : Result Bytes := do S.Hash (← T.encode x)

/-- 5.2. -/
def RefHash (label value : Bytes) : Result Bytes := hashOf S labeled (label, value)

def MakeKeyPackageRef (value : KeyPackage) : Result Bytes := do
  RefHash S (ascii "MLS 1.0 KeyPackage Reference") (← KeyPackage.format.encode value)

def MakeProposalRef (value : AuthenticatedContent) : Result Bytes := do
  RefHash S (ascii "MLS 1.0 Proposal Reference") (← AuthenticatedContent.format.encode value)

/-! ## 4.1 Trees -/

/-- 4.1: the head of the subtree whose leaves are the `2^level` indices from `offset * 2^level` on. -/
structure Node where
  (level offset : Nat)
  deriving DecidableEq

namespace Node
variable (n : Node)

/-- 4.1.1: the leaf with index `L`. -/
def leaf (L : Nat) : Node := ⟨0, L⟩

/-- 4.1: the ancestor `j` levels up. -/
def up (j : Nat) : Node := ⟨n.level + j, n.offset / 2 ^ j⟩

abbrev parent : Node := n.up 1

/-- 4.1: the other node with the same parent. -/
def sibling : Node := ⟨n.level, 4 * (n.offset / 2) + 1 - n.offset⟩

/-- 4.1: the subtree contains the leaf `L`. -/
def covers (L : Nat) : Bool := (leaf L).up n.level = n

/-- 4.1: the node is in the tree of depth `d`. -/
def within (d : Nat) : Bool := (n.offset + 1) * 2 ^ n.level ≤ 2 ^ d

/-- 4.1: a value computed from the leaves up. `f` gives it for a leaf, and `g` for a parent from those of its left
and right child. -/
def fold (f : Nat → α) (g : Node → α → α → α) : (level offset : Nat) → α
  | 0, L => f L
  | k + 1, i => g ⟨k + 1, i⟩ (fold f g k (2 * i)) (fold f g k (2 * i + 1))

/-- 4.1.2: in the tree of depth `d`. -/
def directPath (d : Nat) : List Node := (List.range (d - n.level)).map fun j => n.up (j + 1)

def copath (d : Nat) : List Node := (List.range (d - n.level)).map fun j => (n.up j).sibling

/-- 12.4.3.3: the nodes of the subtree, in order. -/
def inorder : List Node := fold (fun L => [leaf L]) (fun p left right => left ++ p :: right) n.level n.offset

/-- C: the index of the node in the array. -/
def position : Nat := (2 * n.offset + 1) * 2 ^ n.level - 1

end Node

/-- 4.1.1: a ratchet tree. Only the labels under the root count, and `leaf` and `parent` read these. -/
structure Tree where
  depth : Nat
  leaves : Nat → Option LeafNode
  parents : Node → Option ParentNode

namespace Tree
variable (t : Tree)

def root : Node := ⟨t.depth, 0⟩

def leaf (L : Nat) : Option LeafNode := if L < 2 ^ t.depth then t.leaves L else none

def parent (n : Node) : Option ParentNode := if 0 < n.level ∧ n.within t.depth then t.parents n else none

/-- 4.1.1: the value of a node. -/
def entry (n : Node) : Option Entry :=
  if n.level = 0 then .leaf <$> t.leaf n.offset else .parent <$> t.parent n

/-- 4.1.1: the HPKE public key of a node. -/
def key (n : Node) : Option Bytes :=
  (t.entry n).map fun | .leaf l => l.fields.encryption_key | .parent p => p.encryption_key

/-- 4.2: the leaves that are not blank, from the left. -/
def members : List (Nat × LeafNode) := (List.range (2 ^ t.depth)).filterMap fun L => (L, ·) <$> t.leaf L

/-- 7.1: the lists of unmerged leaves increase. -/
def sorted : Bool := ∀ n ∈ t.root.inorder, ∀ p ∈ t.parent n, p.unmerged_leaves.Pairwise (· < ·)

/-- 4.1.1. -/
def resolution (n : Node) : List Node :=
  Node.fold (fun L => if (t.leaf L).isSome then [.leaf L] else [])
    (fun p left right => match t.parent p with
      | some value => p :: (value.unmerged_leaves.filter (· < 2 ^ t.depth)).map .leaf
      | none => left ++ right) n.level n.offset

/-- 4.1.2: the children on the copath of `L` whose resolution is not empty. -/
def filteredCopath (L : Nat) : List Node := ((Node.leaf L).copath t.depth).filter (t.resolution · ≠ [])

def filteredDirectPath (L : Nat) : List Node := (t.filteredCopath L).map (·.parent)

/-! ## 7.7 to 7.9 Leaves and hashes -/

/-- 7.7, 12.1.3: the tree of depth `d` with the labels that it has in common with `t`. -/
def resize (d : Nat) : Tree := ⟨d, t.leaf, t.parent⟩

/-- 7.7. -/
def extend : Tree := t.resize (t.depth + 1)

def truncate (_h : 0 < t.depth := by bound) : Tree := t.resize (t.depth - 1)

/-- 7.8: the tree hash of a node. -/
def hash (n : Node) : Result Bytes :=
  Node.fold (fun L => hashOf S TreeHashInput.format (.leaf L (t.leaf L)))
    (fun p left right => do hashOf S TreeHashInput.format (.parent (t.parent p) (← left) (← right))) n.level n.offset

/-- 7.9: the leaves `gone` are blanked and removed from all lists of unmerged leaves. -/
def without (gone : List Nat) : Tree :=
  { t with
    leaves L := if L ∈ gone then none else t.leaves L
    parents n := (t.parents n).map fun p => { p with unmerged_leaves := p.unmerged_leaves.filter (· ∉ gone) } }

/-- 7.9: the parent hash of a node with the value `P` and the copath child `sibling`. -/
def parentHash (P : ParentNode) (sibling : Node) : Result Bytes := do
  hashOf S ParentHashInput (P.encryption_key, P.parent_hash, ← (t.without P.unmerged_leaves).hash S sibling)

/-- 7.9: the value of a node for its parent hash, with a zero-length `parent_hash` at the root. -/
def hashed (n : Node) : Option ParentNode :=
  (t.parent n).map fun P => if n = t.root then { P with parent_hash := [] } else P

/-- 7.9.1: the field `parent_hash` of a node. -/
def parentHashField (n : Node) : Option Bytes :=
  match t.entry n with
  | some (.parent p) => p.parent_hash
  | some (.leaf ⟨{ source := .commit parent_hash, .. }, _⟩) => parent_hash
  | _ => none

/-- 7.9.2: the parent hash in `D` is valid with respect to the parent of `C`. -/
def link (D C : Node) : Bool :=
  ∃ P ∈ t.hashed C.parent, ∃ field ∈ t.parentHashField D,
    D.level ≤ C.level ∧ D.up (C.level - D.level) = C ∧ D ∈ t.resolution C ∧
    (∀ L ∈ P.unmerged_leaves, C.covers L → .leaf L ∈ t.resolution C ∧ .leaf L ≠ D) ∧
    (∀ n ∈ t.resolution C, n ≠ D → n.level = 0 ∧ n.offset ∈ P.unmerged_leaves ∧ C.covers n.offset) ∧
    t.parentHash S P C.sibling = .ok field

/-- 7.9.2: the descendants of a node of the level `k + 1` whose parent hash is valid with respect to it. -/
def links (k i : Nat) : List Node :=
  [⟨k, 2 * i⟩, ⟨k, 2 * i + 1⟩].flatMap fun C => (t.resolution C).eraseDups.filter (t.link S · C)

/-- 7.9.2: the nodes of a subtree at which a chain from a leaf ends. -/
def chained (n : Node) : List Node :=
  Node.fold (fun L => [.leaf L])
    (fun p left right => if ∃ D ∈ left ++ right, t.link S D (D.up (p.level - 1 - D.level)) then p :: left ++ right
      else left ++ right) n.level n.offset

/-- 7.9.2: each parent node that is not blank is parent-hash valid. -/
def parentHashValid : Bool := ∀ n ∈ t.root.inorder, (t.parent n).isSome → n ∈ t.chained S t.root

/-- 7.9.2: the check "top down". -/
def topDown : Bool :=
  ∀ n ∈ t.root.inorder, (t.parent n).isSome → (t.links S (n.level - 1) n.offset).length = 1

/-! ## 12.4.3.3 The tree as a vector -/

def entries : List (Option Entry) := ((t.root.inorder.map t.entry).reverse.dropWhile (·.isNone)).reverse

end Tree

/-- 12.1.3, 12.4.3.3: the least `d` with `L < 2^d`. -/
def depthFor (L : Nat) : Nat := if L = 0 then 0 else L.log2 + 1

/-- 12.4.3.3. -/
def Tree.ofEntries (x : List (Option Entry)) : Result Tree := do
  require .malformed (x.getLast?.join.isSome)
  require .malformed <| x.zipIdx.all fun
    | (some (.leaf _), i) => i % 2 = 0
    | (some (.parent _), i) => i % 2 = 1
    | (none, _) => true
  return {
    depth := depthFor (x.length / 2)
    leaves L := match x[(Node.leaf L).position]? with | some (some (.leaf l)) => l | _ => none
    parents n := match x[n.position]? with | some (some (.parent p)) => p | _ => none }

/-! ## 8 Key schedule -/

def ExpandWithLabel (Secret : S.Secret) (Label Context : Bytes) (Length : Nat) : Result (Vector Byte Length) := do
  S.Expand Secret (← KDFLabel.encode (Length, prefixed Label, Context)) Length

def DeriveSecret (Secret : S.Secret) (Label : Bytes) : Result S.Secret := ExpandWithLabel S Secret Label [] S.Nh

/-- 8: `0`. -/
def zero : S.Secret := .replicate _ 0

/-- 6.3.2, 9.1, 12.4.3.1: a key and a nonce from one secret and context. -/
def keyAndNonce (Secret : S.Secret) (Context : Bytes) : Result S.Key := do
  return (← ExpandWithLabel S Secret (ascii "key") Context _, ← ExpandWithLabel S Secret (ascii "nonce") Context _)

/-- Figure 22. -/
def joinerSecret (init_secret commit_secret : S.Secret) (context : GroupContext) : Result S.Secret := do
  ExpandWithLabel S (← S.Extract init_secret commit_secret) (ascii "joiner") (← GroupContext.format.encode context) S.Nh

def welcomeSecret (joiner_secret : Bytes) (psk_secret : S.Secret) : Result S.Secret := do
  DeriveSecret S (← S.Extract joiner_secret psk_secret) (ascii "welcome")

def epochSecret (joiner_secret : Bytes) (psk_secret : S.Secret) (context : GroupContext) : Result S.Secret := do
  ExpandWithLabel S (← S.Extract joiner_secret psk_secret) (ascii "epoch") (← GroupContext.format.encode context) S.Nh

/-- Table 4, with `init_secret` of Figure 22. -/
inductive Derived
  | sender_data_secret | encryption_secret | exporter_secret | external_secret | confirmation_key | membership_key
  | resumption_psk | epoch_authenticator | init_secret

def Derived.label : Derived → String
  | sender_data_secret => "sender data"
  | encryption_secret => "encryption"
  | exporter_secret => "exporter"
  | external_secret => "external"
  | confirmation_key => "confirm"
  | membership_key => "membership"
  | resumption_psk => "resumption"
  | epoch_authenticator => "authentication"
  | init_secret => "init"

def derive (epoch_secret : S.Secret) (secret : Derived) : Result S.Secret :=
  DeriveSecret S epoch_secret (ascii secret.label)

/-- 8: `external_pub` and `external_priv`. -/
def externalPair (epoch_secret : S.Secret) : Result S.KeyPair := do
  S.DeriveKeyPair (← derive S epoch_secret .external_secret)

/-- 8.2: for a Commit. -/
def confirmedHash (interim : Bytes) (wire_format : Nat) (content : FramedContent) (signature : Bytes) :
    Result Bytes := do
  require .invalid (content.content.type = 3)
  S.Hash (interim ++ (← ConfirmedTranscriptHashInput.encode (wire_format, content, signature)))

def interimHash (confirmed confirmation_tag : Bytes) : Result Bytes := do
  S.Hash (confirmed ++ (← InterimTranscriptHashInput.encode confirmation_tag))

/-- 6.1. -/
def confirmationTag (epoch_secret : S.Secret) (context : GroupContext) : Result Bytes := do
  S.MAC (← derive S epoch_secret .confirmation_key) context.confirmed_transcript_hash

/-- 8.3. -/
def externalLabel : Bytes := ascii "MLS 1.0 external init secret"

def sendInit (external_pub : Bytes) (random : S.EncapRandom) : Result (Bytes × S.Secret) := do
  let setup ← S.sender external_pub [] random
  if h : _ then
    let (kem_output, init_secret) ← orElse .primitive (Rfc9180.SendExport setup externalLabel S.Nh h)
    return (kem_output, init_secret)
  else throw Fault.overflow

def receiveInit (kem_output : Bytes) (external_priv : S.PrivateKey) : Result S.Secret := do
  let setup ← S.receiver kem_output external_priv []
  if h : _ then orElse .primitive (Rfc9180.ReceiveExport setup externalLabel S.Nh h) else throw Fault.overflow

/-- 8.4: from the identifiers with their keys. -/
def pskSecret (psks : List (PreSharedKeyID × Bytes)) : Result S.Secret :=
  psks.zipIdx.foldlM (init := zero S) fun secret ((id, psk), index) => do
    let input ← ExpandWithLabel S (← S.Extract (zero S) psk) (ascii "derived psk")
      (← PSKLabel.encode (id, index, psks.length)) S.Nh
    S.Extract input secret

/-- 8.5. -/
def MLS_Exporter (exporter_secret : S.Secret) (Label Context : Bytes) (Length : Nat) : Result (Vector Byte Length) := do
  ExpandWithLabel S (← DeriveSecret S exporter_secret Label) (ascii "exported") (← S.Hash Context) Length

/-! ## 9 Secret tree -/

/-- Figure 25: the way from the root of depth `d` to a node is spelt by the bits of its offset. -/
def treeSecret (encryption_secret : S.Secret) (d : Nat) (n : Node) : Result S.Secret :=
  (List.range (d - n.level)).foldrM (init := encryption_secret) fun j secret =>
    ExpandWithLabel S secret (ascii "tree") (ascii (if n.offset.testBit j then "right" else "left")) S.Nh

/-- 9.1. -/
def DeriveTreeSecret (Secret : S.Secret) (Label : Bytes) (Generation Length : Nat) : Result (Vector Byte Length) := do
  ExpandWithLabel S Secret Label (← uint32.encode Generation) Length

/-- Figure 26, 9.1: the secret of a generation, in the ratchet that protects a type of content. -/
def ratchetSecret (leaf_secret : S.Secret) (content_type generation : Nat) : Result S.Secret := do
  let start ← DeriveSecret S leaf_secret (ascii (if content_type = 1 then "application" else "handshake"))
  (List.range generation).foldlM (init := start) fun secret j => DeriveTreeSecret S secret (ascii "secret") j S.Nh

/-- 9.1: the key and the nonce of a generation, for the leaf `L` of a tree of depth `d`. -/
def ratchetKey (encryption_secret : S.Secret) (d L content_type generation : Nat) : Result S.Key := do
  let secret ← ratchetSecret S (← treeSecret S encryption_secret d (.leaf L)) content_type generation
  keyAndNonce S secret (← uint32.encode generation)

/-! ## 6.1 to 6.3 Framing -/

/-- 6.1: the value of `FramedContentTBS`. -/
def toBeSigned (wire_format : Nat) (content : FramedContent) (context : GroupContext) :
    Nat × FramedContent × Option GroupContext :=
  (wire_format, content, if content.sender.type ∈ [1, 4] then context else none)

def signContent (signer : Signer S) (wire_format : Nat) (content : FramedContent) (context : GroupContext) :
    Signing Bytes :=
  sign S signer "FramedContentTBS" FramedContentTBS (toBeSigned wire_format content context)

/-- 12.1.8, Table 10: the types of proposals that an external sender may send. -/
def externalTypes : List Nat := [1, 3, 4, 5, 7]

/-- 6.1: the key of the sender, if the sender may send such content. -/
def senderKey (t : Tree) (context : GroupContext) (content : FramedContent) : Result Bytes :=
  match content.sender, content.content with
  | .member L, _ => orElse .unknown ((t.leaf L).map (·.fields.signature_key))
  | .external i, .proposal p => do
    require .malformed (p.type ∈ externalTypes)
    let senders ← orElse .unknown (← extension external_senders 5 context.extensions)
    orElse .unknown (senders[i]?.map (·.1))
  | .new_member_commit, .commit ⟨_, some path⟩ => .ok path.leaf_node.fields.signature_key
  | .new_member_proposal, .proposal (.add k) => .ok k.fields.leaf_node.fields.signature_key
  | _, _ => .error .invalid

/-- 6.1: the sender signed the content. -/
def AuthenticatedContent.verify (a : AuthenticatedContent) (t : Tree) (context : GroupContext) : Result Unit := do
  require .unauthentic (signs S (← senderKey t context a.content) "FramedContentTBS" FramedContentTBS
    (toBeSigned a.wire_format a.content context) a.auth.signature)

/-- 6.2: the tag that the message of a member carries. -/
def membershipTag (membership_key : S.Secret) (context : GroupContext) (a : AuthenticatedContent) :
    Result (Option Bytes) := do
  if a.content.sender.type ≠ 1 then return none
  S.MAC membership_key (← AuthenticatedContentTBM.encode (toBeSigned a.wire_format a.content context, a.auth))

def protectPublic (membership_key : S.Secret) (context : GroupContext) (a : AuthenticatedContent) :
    Result PublicMessage := do
  require .invalid (a.wire_format = 1 ∧ a.content.content.type ≠ 1)
  return ⟨a.content, a.auth, ← membershipTag S membership_key context a⟩

def unprotectPublic (membership_key : S.Secret) (context : GroupContext) (m : PublicMessage) :
    Result AuthenticatedContent := do
  let a := ⟨1, m.content, m.auth⟩
  require .unauthentic (m.membership_tag = (← membershipTag S membership_key context a))
  return a

/-- 6.3.1: the nonce with the reuse guard on its first four octets. -/
def guarded (key : S.Key) (reuse_guard : Vector Byte 4) : S.Key :=
  (key.1, .ofFn fun i => if _ : i.val < 4 then key.2[i] ^^^ reuse_guard[i.val] else key.2[i])

/-- 6.3.2. -/
def senderDataKey (sender_data_secret : S.Secret) (ciphertext : Bytes) : Result S.Key :=
  keyAndNonce S sender_data_secret (first (min S.Nh ciphertext.length) ciphertext)

/-- 6.3: in a group whose tree has the depth `d`. -/
def protectPrivate (sender_data_secret encryption_secret : S.Secret) (d : Nat) (a : AuthenticatedContent)
    (generation length_of_padding : Nat) (reuse_guard : RBG 4) : Result PrivateMessage := do
  let { group_id, epoch, sender := .member leaf_index, authenticated_data, content } := a.content | throw .invalid
  require .invalid (a.wire_format = 2 ∧ leaf_index < 2 ^ d)
  let reuse_guard ← orElse .primitive reuse_guard
  let head := (group_id, epoch, content.type)
  let key ← ratchetKey S encryption_secret d leaf_index content.type generation
  let ciphertext ← S.Seal (guarded S key reuse_guard) (← PrivateContentAAD.encode (head, authenticated_data))
    ((← (PrivateMessageContent content.type).encode (content, a.auth)) ++ .replicate length_of_padding 0)
  let encrypted_sender_data ← S.Seal (← senderDataKey S sender_data_secret ciphertext) (← SenderDataAAD.encode head)
    (← SenderData.format.encode { leaf_index, generation, reuse_guard })
  return { group_id, epoch, content_type := content.type, authenticated_data, encrypted_sender_data, ciphertext }

def unprotectPrivate (sender_data_secret encryption_secret : S.Secret) (t : Tree) (m : PrivateMessage) :
    Result AuthenticatedContent := do
  let head := (m.group_id, m.epoch, m.content_type)
  let data ← SenderData.format.decode (← S.Open (← senderDataKey S sender_data_secret m.ciphertext)
    (← SenderDataAAD.encode head) m.encrypted_sender_data)
  require .unknown (t.leaf data.leaf_index).isSome
  let key ← ratchetKey S encryption_secret t.depth data.leaf_index m.content_type data.generation
  let plaintext ← S.Open (guarded S key data.reuse_guard) (← PrivateContentAAD.encode (head, m.authenticated_data))
    m.ciphertext
  let ((content, auth), padding) ← orElse .malformed ((PrivateMessageContent m.content_type).read plaintext)
  require .malformed (∀ b ∈ padding, b = 0)
  return ⟨2, ⟨m.group_id, m.epoch, .member data.leaf_index, m.authenticated_data, content⟩, auth⟩

/-! ## 7.3, 10.1 Valid leaves and key packages -/

/-- 5.3.1, 7.2, 8.4, 12.2: what the application decides or holds. -/
structure Application where
  /-- The Authentication Service accepts the credential with the signature key. -/
  authentic : Credential → Bytes → Bool
  /-- The second credential may follow the first. -/
  succeeds : Credential → Credential → Bool
  /-- The two leaves represent the same client. -/
  same : LeafNode → LeafNode → Bool
  /-- The time, if lifetimes are checked against it, and the longest lifetime. -/
  now : Option Nat
  longest : Nat
  /-- The types of extensions that the client implements. -/
  supports : Nat → Bool
  psk : PSKName → Option Bytes
  /-- A reinitialization (usage 2) or a branching (usage 3) is under way. -/
  underWay : Nat → Bool
  /-- A new group continues the group that the PSK names, as 11.2 or 11.3 requires. -/
  continues : PSKName → GroupContext → Tree → Bool

variable (A : Application)

/-- 7.2: the types that are supported without being listed. -/
def defaultProposals : List Nat := [1, 2, 3, 4, 5, 6, 7]
def defaultExtensions : List Nat := [1, 2, 3, 4, 5]

def Capabilities.hasExtension (c : Capabilities) (type : Nat) : Bool := type ∈ defaultExtensions ∨ type ∈ c.extensions
def Capabilities.hasProposal (c : Capabilities) (type : Nat) : Bool := type ∈ defaultProposals ∨ type ∈ c.proposals

/-- 7.2: no default type is listed. -/
def Capabilities.lean (c : Capabilities) : Bool :=
  (∀ type ∈ c.extensions, type ∉ defaultExtensions) ∧ ∀ type ∈ c.proposals, type ∉ defaultProposals

/-- 7.2: the value of `LeafNodeTBS`. -/
def Leaf.toBeSigned (leaf : Leaf) (group_id : Bytes) (L : Nat) : Leaf × Option (Bytes × Nat) :=
  (leaf, if leaf.source.type ≠ 1 then (group_id, L) else none)

def Leaf.sign (leaf : Leaf) (signer : Signer S) (group_id : Bytes) (L : Nat) : Signing LeafNode := do
  return ⟨leaf, ← Rfc9420Second.sign S signer "LeafNodeTBS" LeafNodeTBS (leaf.toBeSigned group_id L)⟩

/-- 7.2, 7.3: the lifetime, if there is one. -/
def Source.current : Source → Bool
  | .key_package not_before not_after =>
    not_after ≤ not_before + A.longest ∧ ∀ now ∈ A.now, not_before ≤ now ∧ now ≤ not_after
  | _ => true

/-- 7.3, 11.1, 13.4: the client supports what the group uses and requires. -/
def Capabilities.meet (c : Capabilities) (context : GroupContext) : Bool :=
  mls10 ∈ c.versions ∧ context.cipher_suite ∈ c.cipher_suites ∧
  (∀ e ∈ context.extensions, c.hasExtension e.extension_type) ∧
  ∃ required ∈ (extension RequiredCapabilities.format 3 context.extensions).toOption, ∀ r ∈ required,
    (∀ type ∈ r.extension_types, c.hasExtension type) ∧ (∀ type ∈ r.proposal_types, c.hasProposal type) ∧
    ∀ type ∈ r.credential_types, type ∈ c.credentials

/-- 7.3: the steps that concern one leaf, at the index `L`. -/
def LeafNode.sound (l : LeafNode) (context : GroupContext) (L : Nat) : Bool :=
  A.authentic l.fields.credential l.fields.signature_key ∧
  signs S l.fields.signature_key "LeafNodeTBS" LeafNodeTBS (l.fields.toBeSigned context.group_id L) l.signature ∧
  l.fields.capabilities.meet context ∧ l.fields.source.current A ∧
  ∀ e ∈ l.fields.extensions, l.fields.capabilities.hasExtension e.extension_type

/-- 7.3: the steps that concern two members. -/
def LeafNode.supports (l m : LeafNode) : Bool := m.fields.credential.type ∈ l.fields.capabilities.credentials

def LeafNode.apart (l m : LeafNode) : Bool :=
  l.fields.signature_key ≠ m.fields.signature_key ∧ l.fields.encryption_key ≠ m.fields.encryption_key

/-- 7.3: the leaf `l` may replace `old`. -/
def LeafNode.replaces (l old : LeafNode) : Bool :=
  l.fields.encryption_key ≠ old.fields.encryption_key ∧
  (l.fields.credential ≠ old.fields.credential → A.succeeds old.fields.credential l.fields.credential)

/-- 7.3: all leaves of the tree are valid. -/
def Tree.leavesValid (t : Tree) (context : GroupContext) : Bool :=
  ∀ l ∈ t.members, (∀ m ∈ t.members, l.2.supports m.2 ∧ (l.1 ≠ m.1 → l.2.apart m.2)) ∧ l.2.sound S A context l.1

/-- 10. -/
def KeyPackageTBS.sign (k : KeyPackageTBS) (signer : Signer S) : Signing KeyPackage := do
  return ⟨k, ← Rfc9420Second.sign S signer "KeyPackageTBS" KeyPackageTBS.format k⟩

/-- 10: what the creator has to list. -/
def KeyPackageTBS.listed (k : KeyPackageTBS) : Bool :=
  ∀ e ∈ k.extensions ++ k.leaf_node.fields.extensions, k.leaf_node.fields.capabilities.hasExtension e.extension_type

/-- 10.1. -/
def KeyPackage.valid (k : KeyPackage) (context : GroupContext) : Bool :=
  k.fields.cipher_suite = context.cipher_suite ∧ k.fields.version = mls10 ∧
  k.fields.leaf_node.fields.source.type = 1 ∧ k.fields.leaf_node.sound S A context 0 ∧
  signs S k.fields.leaf_node.fields.signature_key "KeyPackageTBS" KeyPackageTBS.format k.fields k.signature ∧
  k.fields.leaf_node.fields.encryption_key ≠ k.fields.init_key

/-! ## 7.4 to 7.6 Update paths -/

/-- 7.4: `n` path secrets from the first on, and the one after them. -/
def pathSecrets (secret : S.Secret) : (n : Nat) → Result (List S.Secret × S.Secret)
  | 0 => .ok ([], secret)
  | n + 1 => do
    let (later, last) ← pathSecrets (← DeriveSecret S secret (ascii "path")) n
    return (secret :: later, last)

def nodePair (path_secret : S.Secret) : Result S.KeyPair := do
  S.DeriveKeyPair (← DeriveSecret S path_secret (ascii "node"))

/-- 4.2: the private keys that a member knows, each under its public key. -/
abbrev Keyring := List S.KeyPair

namespace Tree
variable (t : Tree)

/-- 7.4, 12.1.2, 12.1.3: the leaf `L` gets a new value, and its direct path is blank. -/
def reset (L : Nat) (value : Option LeafNode) : Tree :=
  { t with
    leaves M := if M = L then value else t.leaves M
    parents n := if n.covers L then none else t.parents n }

/-- 7.5, 7.9: the new values of the nodes on the filtered direct path of `L`, and the parent hash of the leaf. -/
def newPath (L : Nat) (keys : List Bytes) : Result (List (Node × ParentNode) × Bytes) := do
  require .invalid (keys.length = (t.filteredCopath L).length)
  ((t.filteredCopath L).zip keys).foldrM (init := ([], [])) fun (sibling, key) (above, parent_hash) => do
    let P := ⟨key, parent_hash, []⟩
    return ((sibling.parent, P) :: above, ← t.parentHash S P sibling)

/-- 7.5: the tree with these values. -/
def withPath (L : Nat) (l : LeafNode) (path : List (Node × ParentNode)) : Tree :=
  { t.reset L l with parents n := if n.covers L then path.lookup n else t.parents n }

/-- 7.5: the recipient merges an `UpdatePath`. -/
def merge (L : Nat) (path : UpdatePath) : Result Tree := do
  let (nodes, parent_hash) ← t.newPath S L (path.nodes.map (·.encryption_key))
  require .invalid (path.leaf_node.fields.source = .commit parent_hash)
  return t.withPath L path.leaf_node nodes

/-- 7.5, 7.6: for each node on the filtered direct path of `L`, the keys to which its path secret is encrypted. -/
def recipients (L : Nat) (joiners : List Nat) : Result (List (List Bytes)) :=
  (t.filteredCopath L).mapM fun sibling =>
    ((t.resolution sibling).filter (· ∉ joiners.map .leaf)).mapM fun n => orElse .unknown (t.key n)

/-- 7.5, 12.4.1: the place of the lowest common ancestor of `L` and `M` on the filtered direct path of `L`. -/
def meeting (L M : Nat) : Result Nat := orElse .unknown ((t.filteredCopath L).findIdx? (·.covers M))

/-- 4.2, 7.5: the keys that are still in the tree. -/
def retain (keys : Keyring S) : Keyring S := keys.filter fun pair => ∃ n ∈ t.root.inorder, t.key n = pair.1

end Tree

/-- 7.4, 7.5: what a member draws and chooses for a new path. -/
structure PathInput where
  path_secret : RBG S.Nh
  leaf_key : S.HPKE.KEM.KeyRandom
  /-- The contents of the new leaf, but for the key and the source. -/
  leaf : Leaf
  signer : Signer S
  /-- For each node and recipient. -/
  encap : Nat → Nat → S.EncapRandom

/-- 7.5: the result of updating a direct path. -/
structure Updated where
  tree : Tree
  leaf_node : LeafNode
  path_secrets : List S.Secret
  commit_secret : S.Secret
  leaf_pair : S.KeyPair
  node_pairs : Keyring S

/-- 7.4, 7.5: the member at `L` updates its direct path. -/
def updatePath (t : Tree) (group_id : Bytes) (L : Nat) (input : PathInput S) : Signing (Updated S) := do
  let (path_secrets, commit_secret) ←
    pathSecrets S (← orElse .primitive input.path_secret) (t.filteredCopath L).length
  let node_pairs ← path_secrets.mapM (m := Result) (nodePair S)
  let (nodes, parent_hash) ← t.newPath S L (node_pairs.map (·.1))
  let leaf_pair ← S.keyPair (S.HPKE.KEM.GenerateKeyPair input.leaf_key)
  let leaf := { input.leaf with encryption_key := leaf_pair.1, source := .commit parent_hash }
  let leaf_node ← leaf.sign S input.signer group_id L
  return { tree := t.withPath L leaf_node nodes, leaf_node, path_secrets, commit_secret, leaf_pair, node_pairs }

/-- 7.5, 7.6: the member encrypts the path secrets to the group. -/
def encryptPath (u : Updated S) (L : Nat) (joiners : List Nat) (context : GroupContext)
    (encap : Nat → Nat → S.EncapRandom) : Result UpdatePath := do
  let group_context ← GroupContext.format.encode context
  let rows := (← u.tree.recipients L joiners).zip (u.path_secrets.zip u.node_pairs)
  let nodes ← rows.zipIdx.mapM fun ((keys, secret, pair), i) => do
    return ⟨pair.1, ← keys.zipIdx.mapM fun (key, j) =>
      EncryptWithLabel S key (ascii "UpdatePathNode") group_context secret (encap i j)⟩
  return ⟨u.leaf_node, nodes⟩

/-- 7.5, 12.4.3.1: the key pairs that follow from a path secret, which have to be those of the given public keys,
and the next path secret. -/
def recover (path_secret : Bytes) (expected : List Bytes) : Result (Keyring S × S.Secret) := do
  let (secrets, next) ← pathSecrets S (← exactly _ path_secret) expected.length
  let pairs ← secrets.mapM (nodePair S)
  require .invalid (pairs.map (·.1) = expected)
  return (pairs, next)

/-- 7.5, 7.6: the path secret for the member at `me`, and the number of nodes on the path below its node. -/
def decryptSecret (t : Tree) (L : Nat) (joiners : List Nat) (context : GroupContext) (path : UpdatePath) (me : Nat)
    (keys : Keyring S) : Result (Bytes × Nat) := do
  let recipients ← t.recipients L joiners
  require .invalid (path.nodes.map (·.encrypted_path_secret.length) = recipients.map (·.length))
  let i ← t.meeting L me
  let (row, node) ← orElse .unknown (recipients.zip path.nodes)[i]?
  let (key, c) ← orElse .unknown <| (row.zip node.encrypted_path_secret).findSome? fun (key, c) =>
    (·, c) <$> keys.lookup key
  return (← DecryptWithLabel S key (ascii "UpdatePathNode") (← GroupContext.format.encode context) c, i)

/-- 7.5: the new key pairs and the commit secret. -/
def decryptPath (t : Tree) (L : Nat) (joiners : List Nat) (context : GroupContext) (path : UpdatePath) (me : Nat)
    (keys : Keyring S) : Result (Keyring S × S.Secret) := do
  let (path_secret, i) ← decryptSecret S t L joiners context path me keys
  recover S path_secret ((path.nodes.drop i).map (·.encryption_key))

/-! ## 12.1 to 12.3 Proposals -/

namespace Tree
variable (t : Tree)

/-- 12.1.1: the leftmost empty leaf, once the tree has one, and the tree that has it. -/
def vacancy : Nat := (List.range (2 ^ t.depth)).findIdx fun L => (t.leaf L).isNone

def roomy : Tree := if t.vacancy < 2 ^ t.depth then t else t.extend

/-- 12.1.1, 7.1. -/
def add (l : LeafNode) : Tree :=
  let L := t.vacancy
  { t.roomy with
    leaves M := if M = L then l else t.leaf M
    parents n := (t.parent n).map fun p =>
      if n.covers L then
        let (less, rest) := p.unmerged_leaves.span (· < L)
        { p with unmerged_leaves := less ++ L :: rest }
      else p }

/-- 12.1.3. -/
def remove (L : Nat) : Tree :=
  let t := t.reset L none
  t.resize (depthFor ((t.members.map (·.1)).foldl max 0))

end Tree

/-- 12.2: a proposal with its sender. -/
abbrev Proposed := Sender × Proposal

namespace Proposed

/-- 12.2, 12.3: the proposals of each type. -/
def adds (ps : List Proposed) : List KeyPackage := ps.filterMap fun | (_, .add k) => k | _ => none
def updates (ps : List Proposed) : List (Nat × LeafNode) :=
  ps.filterMap fun | (.member L, .update l) => (L, l) | _ => none
def removes (ps : List Proposed) : List Nat := ps.filterMap fun | (_, .remove L) => L | _ => none
def psks (ps : List Proposed) : List PreSharedKeyID := ps.filterMap fun | (_, .psk id) => id | _ => none
def inits (ps : List Proposed) : List Bytes := ps.filterMap fun | (_, .external_init k) => k | _ => none
def extensions (ps : List Proposed) : List (List Extension) :=
  ps.filterMap fun | (_, .group_context_extensions e) => e | _ => none
def types (ps : List Proposed) : List Nat := ps.map (·.2.type)

/-- 12.1.1 to 12.1.7: in the old tree, under the new extensions. -/
def valid (t : Tree) (context : GroupContext) : Proposed → Bool
  | (_, .add k) => k.valid S A context
  | (.member L, .update l) => l.fields.source = .update ∧ (∃ old ∈ t.leaf L, l.replaces A old) ∧ l.sound S A context L
  | (_, .update _) => false
  | (_, .remove L) => (t.leaf L).isSome
  | (_, .psk ⟨.resumption usage .., nonce⟩) => nonce.length = S.Nh ∧ (usage ∈ [2, 3] → A.underWay usage)
  | (_, .psk ⟨.external _, nonce⟩) => nonce.length = S.Nh
  | (_, .reinit _ version ..) => mls10 ≤ version
  | (_, .external_init _) | (_, .group_context_extensions _) => true

end Proposed
open Proposed

/-- 12.2: the list of a Commit from the member at `L`. -/
def regular (t : Tree) (L : Nat) (ps : List Proposed) : Bool :=
  (L :: ((updates ps).map (·.1) ++ removes ps)).Nodup ∧
  (adds ps).Pairwise (fun k k' => ¬A.same k.fields.leaf_node k'.fields.leaf_node) ∧
  (∀ k ∈ adds ps, ∀ m ∈ t.members, A.same k.fields.leaf_node m.2 → m.1 ∈ removes ps) ∧
  (psks ps).Nodup ∧ (extensions ps).length ≤ 1 ∧ (5 ∈ types ps → ps.length = 1) ∧ 6 ∉ types ps

/-- 12.2, 12.4.3.2: the list of an external Commit. -/
def external (t : Tree) (commit : List ProposalOrRef) (ps : List Proposed) (l : LeafNode) : Bool :=
  (inits ps).length = 1 ∧ (removes ps).length ≤ 1 ∧ (∀ type ∈ types ps, type ∈ [3, 4, 6]) ∧
  (∀ L ∈ removes ps, ∃ old ∈ t.leaf L, l.replaces A old) ∧ commit.all fun | .proposal _ => true | _ => false

/-- 12.3: the new tree, and the leaves of the new members with their key packages. -/
def applyToTree (t : Tree) (ps : List Proposed) : Tree × List (Nat × KeyPackage) :=
  let t := (updates ps).foldl (fun t (L, l) => t.reset L l) t
  let t := (removes ps).foldl Tree.remove t
  (adds ps).foldl (fun (t, joiners) k => (t.add k.fields.leaf_node, joiners ++ [(t.vacancy, k)])) (t, [])

/-- 12.3, 12.1.7: the new extensions. -/
def applyToContext (context : GroupContext) (ps : List Proposed) : GroupContext :=
  (extensions ps).foldl (fun context extensions => { context with extensions }) context

/-- 8.4, 12.3: the PSKs are looked up. -/
def pskSecretOf (ids : List PreSharedKeyID) : Result S.Secret := do
  pskSecret S (← ids.mapM fun id => (id, ·) <$> orElse .unknown (A.psk id.name))

/-! ## 11, 12.4 Groups and Commits -/

/-- 8.1, 8.2: the public state of a group. -/
structure Group where
  context : GroupContext
  tree : Tree
  interim_transcript_hash : Bytes

/-- 4.2, 8: the state of a member. -/
structure Member extends Group where
  leaf : Nat
  keys : Keyring S
  epoch_secret : S.Secret

/-- 11. -/
def create (group_id : Bytes) (extensions : List Extension) (l : LeafNode) (key : S.PrivateKey) (random : RBG S.Nh) :
    Result (Member S) := do
  let tree : Tree := ⟨0, fun _ => l, fun _ => none⟩
  let context := ⟨S.value, group_id, 0, ← tree.hash S tree.root, [], extensions⟩
  let epoch_secret ← orElse .primitive random
  let interim_transcript_hash ← interimHash S [] (← confirmationTag S epoch_secret context)
  return { context, tree, interim_transcript_hash, leaf := 0, keys := [(l.fields.encryption_key, key)], epoch_secret }

/-- 11.2: the new group has the parameters of the proposal. -/
def matchesReInit (context : GroupContext) : Proposal → Bool
  | .reinit group_id version cipher_suite extensions => group_id = context.group_id ∧ version = mls10 ∧
    cipher_suite = context.cipher_suite ∧ extensions = context.extensions ∧ context.epoch = 1
  | _ => false

/-- 12.4.2: the content of a message, under the keys of the epoch. -/
def Member.unprotect (m : Member S) : MLSMessage → Result AuthenticatedContent
  | .public_message x => do unprotectPublic S (← derive S m.epoch_secret .membership_key) m.context x
  | .private_message x => do
    unprotectPrivate S (← derive S m.epoch_secret .sender_data_secret) (← derive S m.epoch_secret .encryption_secret)
      m.tree x
  | _ => .error .invalid

/-- 12.1: the proposals received in an epoch, under their references. -/
abbrev Cache := List (Bytes × Proposed)

def Group.receive (g : Group) (a : AuthenticatedContent) : Result (Bytes × Proposed) := do
  let .proposal p := a.content.content | throw .invalid
  require .invalid (a.content.epoch = g.context.epoch)
  a.verify S g.tree g.context
  return (← MakeProposalRef S a, a.content.sender, p)

/-- 12.4. -/
def resolve (cache : Cache) (committer : Sender) : ProposalOrRef → Result Proposed
  | .proposal p => .ok (committer, p)
  | .reference r => orElse .unknown (cache.lookup r)

def pathRequired (ps : List Proposed) : Bool := ps = [] ∨ ∃ type ∈ types ps, type ∉ [1, 4, 5]

/-- 12.4.1, 12.4.2: the group after the proposals and before the path. -/
structure Staged where
  proposals : List Proposed
  tree : Tree
  context : GroupContext
  joiners : List (Nat × KeyPackage)
  /-- The leaf of the committer. -/
  leaf : Nat
  psk_secret : S.Secret

/-- 12.4.1, 12.4.2: the proposals are checked and applied. -/
def Group.stage (g : Group) (cache : Cache) (committer : Sender) (commit : List ProposalOrRef) : Result (Staged S) := do
  let proposals ← commit.mapM (resolve cache committer)
  let context := { applyToContext g.context proposals with epoch := g.context.epoch + 1 }
  require .invalid (∀ p ∈ proposals, p.valid S A g.tree context)
  let psk_secret ← pskSecretOf S A (psks proposals)
  let (tree, joiners) := applyToTree g.tree proposals
  match committer with
  | .member leaf =>
    require .unknown (tree.leaf leaf).isSome
    return { proposals, tree, context, joiners, leaf, psk_secret }
  | .new_member_commit => return { proposals, tree := tree.roomy, context, joiners, leaf := tree.vacancy, psk_secret }
  | _ => throw .invalid

/-- 12.2, 12.4, 12.4.2: the Commit is valid, given the new leaf of the committer and the new tree. -/
def Group.admits (g : Group) (committer : Sender) (commit : List ProposalOrRef) (s : Staged S)
    (leaf_node : Option LeafNode) (tree : Tree) : Bool :=
  (pathRequired s.proposals → leaf_node.isSome) ∧
  (if committer = .new_member_commit then ∃ l ∈ leaf_node, external A g.tree commit s.proposals l
    else regular A g.tree s.leaf s.proposals ∧ ∀ l ∈ leaf_node, ∃ old ∈ g.tree.leaf s.leaf, l.replaces A old) ∧
  tree.leavesValid S A s.context

/-- 12.4.2: no key of the path is in the tree. -/
def UpdatePath.fresh (path : UpdatePath) (t : Tree) : Bool :=
  ∀ key ∈ path.leaf_node.fields.encryption_key :: path.nodes.map UpdatePathNode.encryption_key,
    ∀ n ∈ t.root.inorder, t.key n ≠ key

/-- 12.4.1: the provisional context. -/
def Staged.provisional (s : Staged S) (tree : Tree) : Result GroupContext := do
  return { s.context with tree_hash := ← tree.hash S tree.root }

/-- 12.4.1, 12.4.2: the values of the new epoch. -/
structure Epoch where
  context : GroupContext
  (joiner_secret psk_secret epoch_secret : S.Secret)
  (confirmation_tag interim_transcript_hash : Bytes)

def Group.advance (g : Group) (provisional : GroupContext) (init_secret commit_secret psk_secret : S.Secret)
    (wire_format : Nat) (content : FramedContent) (signature : Bytes) : Result (Epoch S) := do
  let confirmed_transcript_hash ← confirmedHash S g.interim_transcript_hash wire_format content signature
  let context := { provisional with confirmed_transcript_hash }
  let joiner_secret ← joinerSecret S init_secret commit_secret context
  let epoch_secret ← epochSecret S joiner_secret psk_secret context
  let confirmation_tag ← confirmationTag S epoch_secret context
  let interim_transcript_hash ← interimHash S confirmed_transcript_hash confirmation_tag
  return { context, joiner_secret, psk_secret, epoch_secret, confirmation_tag, interim_transcript_hash }

/-- 12.4.1: a Commit, the new state of its sender, and what the Welcome messages need. -/
structure Committed where
  message : AuthenticatedContent
  member : Member S
  epoch : Epoch S
  psks : List PreSharedKeyID
  /-- The new members, with their path secrets. -/
  joiners : List (KeyPackage × Option S.Secret)

/-- 12.4.1, 12.4.3.2: a member or a joiner creates a Commit. -/
def Group.commit (g : Group) (cache : Cache) (sender : Sender) (keys : Keyring S) (init_secret : S.Secret)
    (proposals : List ProposalOrRef) (input : Option (PathInput S)) (wire_format : Nat) (authenticated_data : Bytes)
    (signer : Signer S) : Signing (Committed S) := do
  let s ← g.stage S A cache sender proposals
  let update ← input.mapM (updatePath S s.tree g.context.group_id s.leaf)
  let tree := update.elim s.tree (·.tree)
  require .invalid (g.admits S A sender proposals s (update.map (·.leaf_node)) tree)
  let provisional ← s.provisional S tree
  let path ← (update.bind fun u => (u, ·) <$> input).mapM (m := Result) fun (u, input) =>
    encryptPath S u s.leaf (s.joiners.map (·.1)) provisional input.encap
  let content := ⟨g.context.group_id, g.context.epoch, sender, authenticated_data, .commit ⟨proposals, path⟩⟩
  let signature ← signContent S signer wire_format content g.context
  let e ← g.advance S provisional init_secret (update.elim (zero S) (·.commit_secret)) s.psk_secret wire_format content
    signature
  let joiners ← s.joiners.mapM (m := Result) fun (M, k) => (k, ·) <$> update.mapM fun u => do
    orElse .unknown u.path_secrets[← tree.meeting s.leaf M]?
  let keys := tree.retain S (update.elim [] (fun u => u.leaf_pair :: u.node_pairs) ++ keys)
  return {
    message := ⟨wire_format, content, signature, e.confirmation_tag⟩
    member := ⟨⟨e.context, tree, e.interim_transcript_hash⟩, s.leaf, keys, e.epoch_secret⟩
    epoch := e, psks := psks s.proposals, joiners }

/-- 8.3, 12.3: the init secret for a list of proposals. -/
def Member.initSecret (m : Member S) (ps : List Proposed) : Result S.Secret :=
  match inits ps with
  | [] => derive S m.epoch_secret .init_secret
  | kem_output :: _ => do receiveInit S kem_output (← externalPair S m.epoch_secret).2

/-- 12.4.2: the new state, or none for a member that the Commit removes. -/
def Member.process (m : Member S) (cache : Cache) (a : AuthenticatedContent) : Result (Option (Member S)) := do
  let .commit ⟨proposals, path⟩ := a.content.content | throw .invalid
  require .invalid (a.content.epoch = m.context.epoch)
  a.verify S m.tree m.context
  let s ← m.stage S A cache a.content.sender proposals
  require .invalid (∀ p ∈ path, p.fresh s.tree)
  let tree ← path.elim (.ok s.tree) (s.tree.merge S s.leaf)
  require .invalid (m.admits S A a.content.sender proposals s (path.map (·.leaf_node)) tree)
  if m.leaf ∈ removes s.proposals then return none
  let provisional ← s.provisional S tree
  let (pairs, commit_secret) ← path.elim (.ok ([], zero S)) fun p =>
    decryptPath S tree s.leaf (s.joiners.map (·.1)) provisional p m.leaf m.keys
  let e ← m.advance S provisional (← m.initSecret S s.proposals) commit_secret s.psk_secret a.wire_format a.content
    a.auth.signature
  require .unauthentic (a.auth.confirmation_tag = e.confirmation_tag)
  return some ⟨⟨e.context, tree, e.interim_transcript_hash⟩, m.leaf, tree.retain S (pairs ++ m.keys), e.epoch_secret⟩

/-! ## 12.4.3 Adding members -/

/-- 12.4.3. -/
def GroupInfoTBS.sign (info : GroupInfoTBS) (signer : Signer S) : Signing GroupInfo := do
  return ⟨info, ← Rfc9420Second.sign S signer "GroupInfoTBS" GroupInfoTBS.format info⟩

def GroupInfo.signedBy (info : GroupInfo) (key : Bytes) : Bool :=
  signs S key "GroupInfoTBS" GroupInfoTBS.format info.fields info.signature

/-- 12.4.1, 12.4.3: the member describes its group. -/
def Member.groupInfo (m : Member S) (extensions : List Extension) (signer : Signer S) : Signing GroupInfo := do
  GroupInfoTBS.sign S ⟨m.context, extensions, ← confirmationTag S m.epoch_secret m.context, m.leaf⟩ signer

/-- 12.4.3.1. -/
def welcomeKey (joiner_secret : Bytes) (psk_secret : S.Secret) : Result S.Key := do
  keyAndNonce S (← welcomeSecret S joiner_secret psk_secret) []

/-- 12.4.1, 12.4.3.1: a Welcome message for some of the new members. -/
def welcome (c : Committed S) (info : GroupInfo) (joiners : List (KeyPackage × Option S.Secret))
    (encap : Nat → S.EncapRandom) : Result Welcome := do
  let encrypted_group_info ← S.Seal (← welcomeKey S c.epoch.joiner_secret c.epoch.psk_secret) []
    (← GroupInfo.format.encode info)
  let secrets ← joiners.zipIdx.mapM fun ((k, path_secret), i) => do
    let group_secrets ← GroupSecrets.format.encode ⟨c.epoch.joiner_secret, path_secret.map (·.toList), c.psks⟩
    return (← MakeKeyPackageRef S k,
      ← EncryptWithLabel S k.fields.init_key (ascii "Welcome") encrypted_group_info group_secrets (encap i))
  return ⟨S.value, secrets, encrypted_group_info⟩

/-- 12.4.3.1: the PSKs of reinitialization and branching. -/
def linking (ids : List PreSharedKeyID) : List PSKName :=
  (ids.map (·.name)).filter fun | .resumption usage .. => usage ∈ [2, 3] | _ => false

/-- 12.4.3.1: the two decryptions. -/
def openWelcome (k : KeyPackage) (init_key_priv : S.PrivateKey) (w : Welcome) :
    Result (GroupSecrets × S.Secret × GroupInfo) := do
  require .invalid (w.cipher_suite = S.value ∧ k.fields.cipher_suite = w.cipher_suite)
  let c ← orElse .unknown (w.secrets.lookup (← MakeKeyPackageRef S k))
  let secrets ← GroupSecrets.format.decode
    (← DecryptWithLabel S init_key_priv (ascii "Welcome") w.encrypted_group_info c)
  let psk_secret ← pskSecretOf S A secrets.psks
  require .invalid ((linking secrets.psks).length ≤ 1)
  let info ← S.Open (← welcomeKey S secrets.joiner_secret psk_secret) [] w.encrypted_group_info
  return (secrets, psk_secret, ← GroupInfo.format.decode info)

/-- 12.4.3.1: the unmerged leaves and the keys of the parent nodes. -/
def Tree.parentsValid (t : Tree) : Bool :=
  ∀ n ∈ t.root.inorder, ∀ p ∈ t.parent n,
    (∀ L ∈ p.unmerged_leaves, n.covers L ∧ (t.leaf L).isSome ∧
      ∀ between ∈ (Node.leaf L).directPath n.level, ∀ q ∈ t.parent between, L ∈ q.unmerged_leaves) ∧
    ∀ other ∈ t.root.inorder, other ≠ n → t.key other ≠ p.encryption_key

/-- 12.4.3.1: the integrity of the tree. -/
def Tree.valid (t : Tree) (context : GroupContext) : Bool :=
  t.hash S t.root = .ok context.tree_hash ∧ t.parentsValid ∧ t.topDown S ∧ t.leavesValid S A context

/-- 12.4.3, 12.4.3.3: the group that a `GroupInfo` describes. The tree is in it or comes from elsewhere. -/
def GroupInfo.group (info : GroupInfo) (elsewhere : Option Tree) : Result Group := do
  let { group_context := context, extensions, confirmation_tag, signer } := info.fields
  let inside ← (← extension ratchet_tree 2 extensions).mapM Tree.ofEntries
  let tree ← orElse .unknown (inside <|> elsewhere)
  require .unauthentic (∃ l ∈ tree.leaf signer, info.signedBy S l.fields.signature_key)
  require .invalid (context.cipher_suite = S.value ∧ (∀ e ∈ context.extensions, A.supports e.extension_type) ∧
    tree.valid S A context)
  return ⟨context, tree, ← interimHash S context.confirmed_transcript_hash confirmation_tag⟩

/-- 12.4.3.1: the public keys on the filtered direct path of the signer, from the common ancestor with `me` on. -/
def Tree.sharedKeys (t : Tree) (signer me : Nat) : Result (List Bytes) := do
  ((t.filteredDirectPath signer).drop (← t.meeting signer me)).mapM fun n => orElse .invalid (t.key n)

/-- 12.4.3.1. -/
def join (k : KeyPackage) (init_key_priv leaf_priv : S.PrivateKey) (w : Welcome) (elsewhere : Option Tree) :
    Result (Member S) := do
  let (secrets, psk_secret, info) ← openWelcome S A k init_key_priv w
  let g ← info.group S A elsewhere
  let (my_leaf, l) ← orElse .unknown (g.tree.members.find? (·.2 = k.fields.leaf_node))
  let pairs ← secrets.path_secret.elim (.ok []) fun path_secret => do
    (·.1) <$> recover S path_secret (← g.tree.sharedKeys info.fields.signer my_leaf)
  let epoch_secret ← epochSecret S secrets.joiner_secret psk_secret g.context
  require .unauthentic (info.fields.confirmation_tag = (← confirmationTag S epoch_secret g.context))
  require .invalid (∀ name ∈ linking secrets.psks, g.context.epoch = 1 ∧ A.continues name g.context g.tree)
  return ⟨g, my_leaf, (l.fields.encryption_key, leaf_priv) :: pairs, epoch_secret⟩

/-- 12.4.3.2: a joiner creates an external Commit, with further proposals. -/
def joinExternally (info : GroupInfo) (elsewhere : Option Tree) (random : S.EncapRandom) (others : List Proposal)
    (input : PathInput S) (authenticated_data : Bytes) (signer : Signer S) : Signing (Committed S) := do
  let g ← info.group S A elsewhere
  let external_pub ← orElse .unknown (← extension ExternalPub 4 info.fields.extensions)
  let (kem_output, init_secret) ← sendInit S external_pub random
  g.commit S A [] .new_member_commit [] init_secret ((.external_init kem_output :: others).map .proposal) input 1
    authenticated_data signer

/-! ## 17.1 Cipher suites -/

section
open Fips180 Rfc9180 Rfc9846 Sp800186

/-- 5.1.1: the keys of EdDSA and ECDSA. -/
def edwardsKey (n : Nat) (x : Bytes) : Option (Vector Byte n) := (exactly n x).toOption

def weierstrassKey {K : Fq} (D : Domain K) (x : Bytes) : Option (Point K) :=
  (exactly _ x).toOption.bind fun x => some <$> validatePoint D x

/-- Table 6, Table 7, with either equation that RFC 8032 allows for verification. -/
def suites (e : Rfc8032.Equation) : List Suite := [
  ⟨1, { KEM := DHKEM_X25519.toKEM, KDF := HKDF_SHA256, AEAD := AES_128_GCM }, SHA256.bytes, ed25519 e, edwardsKey 32⟩,
  ⟨2, { KEM := DHKEM_P256.toKEM, KDF := HKDF_SHA256, AEAD := AES_128_GCM }, SHA256.bytes, ecdsa_secp256r1_sha256,
    weierstrassKey P256⟩,
  ⟨3, { KEM := DHKEM_X25519.toKEM, KDF := HKDF_SHA256, AEAD := ChaCha20Poly1305 }, SHA256.bytes, ed25519 e,
    edwardsKey 32⟩,
  ⟨4, { KEM := DHKEM_X448.toKEM, KDF := HKDF_SHA512, AEAD := AES_256_GCM }, SHA512.bytes, ed448 e, edwardsKey 57⟩,
  ⟨5, { KEM := DHKEM_P521.toKEM, KDF := HKDF_SHA512, AEAD := AES_256_GCM }, SHA512.bytes, ecdsa_secp521r1_sha512,
    weierstrassKey P521⟩,
  ⟨6, { KEM := DHKEM_X448.toKEM, KDF := HKDF_SHA512, AEAD := ChaCha20Poly1305 }, SHA512.bytes, ed448 e,
    edwardsKey 57⟩,
  ⟨7, { KEM := DHKEM_P384.toKEM, KDF := HKDF_SHA384, AEAD := AES_256_GCM }, SHA384.bytes, ecdsa_secp384r1_sha384,
    weierstrassKey P384⟩]

end

end Standards.Rfc9420Second
