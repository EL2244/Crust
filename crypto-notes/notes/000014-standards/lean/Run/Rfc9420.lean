import Run.Domain
import Standards.Rfc9420

/-! Suites are given by their values, structures by their encodings, nodes by their positions in the array, and an
absent input by `fail`. All random inputs of an operation are cut from one string, after two bytes that tell them apart. -/
namespace Run.Rfc9420
open Standards Standards.Rfc9420 Run.Domain

def draw (seed : Bytes) (a b n : Nat) : Vector Byte n :=
  first n (.ofNat 8 a :: .ofNat 8 b :: seed ++ .replicate n 0)

/-- A suite, with the forms of its private keys and random inputs. -/
structure Keyed where
  C : Suite
  priv : Bytes → Option C.KEM.PrivateKey
  showPriv : C.KEM.PrivateKey → Bytes
  signer : Bytes → Option C.Signature.PrivateKey
  keyRandom : Bytes → Nat → Nat → C.KEM.KeyRandom
  encapRandom : Bytes → Nat → Nat → C.KEM.EncapRandom
  signRandom : Bytes → Nat → C.Signature.Randomness

def scalar (n : Nat) (x : Bytes) : Option (Fips186.Interval n) :=
  if h : _ then some ⟨natOfBytesBE x, h⟩ else none
def nonce (n : Nat) (h : 1 ≤ n - 1) (seed : Bytes) (a _i : Nat) : Fips186.Interval n :=
  (scalar n (1 :: draw seed a 0 16)).getD ⟨1, Nat.le_refl 1, h⟩
def rbg (n : Nat) (seed : Bytes) (a b : Nat) : RBG n := draw seed a b n
def number (n x : Nat) : Bytes := bytesBE (n := n) (.ofNat _ x)

def suites : List Keyed := [
  ⟨MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 .plain, vector? _, (·), vector? _, rbg _, rbg _, fun _ _ => ()⟩,
  ⟨MLS_128_DHKEMP256_AES128GCM_SHA256_P256, (natOfBytesBE ·), number 32, scalar _, rbg _, rbg _,
    nonce _ (by decide +kernel)⟩,
  ⟨MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 .plain, vector? _, (·), vector? _, rbg _, rbg _, fun _ _ => ()⟩,
  ⟨MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 .plain, vector? _, (·), vector? _, rbg _, rbg _, fun _ _ => ()⟩,
  ⟨MLS_256_DHKEMP521_AES256GCM_SHA512_P521, (natOfBytesBE ·), number 66, scalar _, rbg _, rbg _,
    nonce _ (by decide +kernel)⟩,
  ⟨MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 .plain, vector? _, (·), vector? _, rbg _, rbg _, fun _ _ => ()⟩,
  ⟨MLS_256_DHKEMP384_AES256GCM_SHA384_P384, (natOfBytesBE ·), number 48, scalar _, rbg _, rbg _,
    nonce _ (by decide +kernel)⟩]

def result (x : Option (List Value)) : List Value := x.getD [.fail]
def out (x : Option Bytes) : Value := x.elim .fail .bytes
def fixedOut {n : Nat} (x : Option (Vector Byte n)) : Value := out (x.map (·.toList))
def passes (x : Option Unit) : Value := .bits [x.isSome]
def wrote {T : Type} [Syntax T] (x : T) : Value := out (write x)
def signed {α : Type} (x : Signing α) (f : α → List Value) : Reader (List Value) := do pure (result (f <$> (← x.run)))

/-- An argument that has to be an encoding. -/
def arg (T : Type) [Syntax T] : Reader T := do decode T (← bytes)
def maybe {α : Type} (r : Reader α) : Reader (Option α) := fun
  | .fail :: rest => some (none, rest)
  | args => (some <$> r) args
def u32 : Reader (BitVec 32) := do uint 32 (← nat)
def times {α : Type} (r : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => r
def place (d : Nat) : Reader (AnyPlace d) := do (Place.subtree .root)[← nat]?
def leaf (d : Nat) : Reader (Leaf d) := do Place.leaf d (← u32)
def positions {d : Nat} (l : List (AnyPlace d)) : List Value := l.map fun x => .int x.place.position
def usage : Reader ResumptionPSKUsage := arg _

def withSuite (name : String) (f : Keyed → Reader (List Value)) : Op := op name do
  let id ← nat
  match suites.find? (·.C.value.toNat = id) with
  | some K => f K
  | none => failure

section
variable (K : Keyed)

def secret : Reader K.C.Secret := do vector? _ (← bytes)
def priv : Reader K.C.KEM.PrivateKey := do K.priv (← bytes)
def signer : Reader K.C.Signature.PrivateKey := do K.signer (← bytes)
def keys : Reader (PrivateKeys K.C) := times do pure (← bytes, ← priv K)
def showKeys (l : PrivateKeys K.C) : List Value := l.flatMap fun (pk, sk) => [.bytes pk, .bytes (K.showPriv sk)]

/-- Pairs of the encoding of a PreSharedKeyID with an empty nonce and the key. -/
def lookup (l : List (Bytes × Bytes)) : PSKs := fun id => do l.lookup (← write { id with psk_nonce := [] })
def pskPairs : Reader (List (Bytes × Bytes)) := times do pure (← bytes, ← bytes)

def group : Reader Group := do pure ⟨← arg _, ← arg _, ← bytes⟩
/-- The group, the leaf index, the keys and the epoch secret. -/
def member : Reader (Member K.C) := do pure ⟨← group, ← u32, ← keys K, ← deriveSecrets K.C (← secret K)⟩
def showGroup (x : Group) : List Value := [wrote x.context, wrote x.ratchet_tree, .bytes x.interim_transcript_hash]
def showMember (x : Member K.C) : List Value :=
  showGroup x.toGroup ++ [.int x.leaf_index.toNat, .bytes x.secrets.epoch_authenticator] ++ showKeys K x.keys

def unprotect (x : Member K.C) : MLSMessage → Option AuthenticatedContent
  | ⟨_, .mls_public_message, m⟩ => m.unprotect K.C x.context x.ratchet_tree.tree x.secrets.membership_key
  | ⟨_, .mls_private_message, m⟩ =>
    m.unprotect K.C x.context x.ratchet_tree.tree x.secrets.encryption_secret x.secrets.sender_data_secret
  | _ => none

/-- The seed of the operations that make a value and check it again. -/
def sevens : Bytes := .replicate 70 7

def signs (key : K.C.Signature.PrivateKey) (pub label content : Bytes) : Signing Bool := do
  return (VerifyWithLabel K.C pub label content (← SignWithLabel K.C key label content (K.signRandom sevens 0))).isSome

def belongs (key : K.C.KEM.PrivateKey) (pub : Option HPKEPublicKey) : Bool :=
  (K.C.KEM.pk key).any fun x => pub = some (K.C.KEM.SerializePublicKey x).toList

/-- The epoch authenticators of a member who receives proposals and Commits. -/
def watch (x : Member K.C) (psks : List (Bytes × Bytes)) (epochs : List (GroupContext × Bytes)) :
    List (List MLSMessage × MLSMessage) → List Value
  | [] => [.bytes x.secrets.epoch_authenticator]
  | (proposals, commit) :: rest => .bytes x.secrets.epoch_authenticator :: result do
    let epochs := (x.context, x.secrets.resumption_psk.toList) :: epochs
    let received ← proposals.mapM (unprotect K x)
    let x ← processCommit K.C x (← unprotect K x commit) received .application
      (.of (lookup psks ⟨.external, ·, []⟩) epochs)
    pure (watch x psks epochs rest)

end

/-- A tree with two leaves, the second of which has this signature key. -/
def pair (signature_key : Bytes) : Tree 1 :=
  .parent none (.leaf none) (.leaf (some ⟨[], signature_key, ⟨.basic, []⟩, ⟨[], [], [], [], []⟩, .update, (), [], []⟩))

def recode (name : String) (T : Type) [Syntax T] : Op := op s!"recode-{name}" do pure [out (decode T (← bytes) >>= write)]

def proposals : Reader Proposals := times do pure (← arg _, ← arg _)

/-- A credential is validated for the key that ends its encoding, and succeeds those with a shorter encoding. -/
def service : AS where
  validated x key := ∃ y ∈ write x, key.isSuffixOf y
  successor old new := ∃ a ∈ write old, ∃ b ∈ write new, a.length < b.length

def applied : Reader (Option RatchetTree) := do
  let (t, proposal, sender) := (← arg RatchetTree, ← arg Proposal, ← u32)
  pure (match proposal with
    | ⟨.add, x⟩ => (·.1) <$> x.apply t
    | ⟨.update, x⟩ => x.apply sender t
    | ⟨.remove, x⟩ => x.apply t
    | _ => none)

def ops : List Op := [
  op "WriteVarint" do pure [out (WriteVarint (← nat))],
  op "ReadVarint" do pure (result ((ReadVarint (← bytes)).map fun (v, rest) => [.int v, .bytes rest])),
  op "uint" do
    let (w, n) := (← nat, ← nat)
    pure [(uint w n).elim .fail (.int ·.toNat)],
  recode "optional" (Option (BitVec 16)), recode "vector" (List (BitVec 32)), recode "opaque" Bytes,
  recode "application_id" application_id, recode "MLSMessage" MLSMessage, recode "ratchet_tree" RatchetTree,
  recode "GroupSecrets" GroupSecrets, recode "Add" Add, recode "Update" Update, recode "Remove" Remove,
  recode "PreSharedKey" PreSharedKey, recode "ReInit" ReInit, recode "ExternalInit" ExternalInit,
  recode "GroupContextExtensions" GroupContextExtensions, recode "Commit" Commit, recode "Proposal" Proposal,
  recode "Credential" Credential, recode "Sender" Sender, recode "LeafNode" LeafNode, recode "GroupContext" GroupContext,
  recode "AuthenticatedContent" AuthenticatedContent, recode "external_senders" external_senders,
  recode "RequiredCapabilities" RequiredCapabilities, recode "ExternalPub" ExternalPub, recode "SenderData" SenderData,
  recode "application" (PrivateMessageContent .application),
  op "key_package" do pure [((← arg MLSMessage).key_package).elim .fail wrote],
  op "extension" do pure [out (extension (← arg _) (← uint 16 (← nat)))],
  op "usages" do pure [.bytes [ResumptionPSKUsage.application, ResumptionPSKUsage.reinit, ResumptionPSKUsage.branch]],
  op "defaults" do pure [wrote defaultProposals, wrote defaultExtensions, wrote externalSenderTypes,
    wrote Proposals.pathRequiredTypes],
  op "covers" do pure [.bits [(← arg Lifetime).covers (← uint 64 (← nat))]],
  op "atMost" do pure [.bits [(← arg Lifetime).atMost (← nat)]],
  op "current" do pure [.bits [(← arg ProposalOrRef).current (← uint 64 (← nat))]],
  op "distinctTypes" do pure [.bits [distinctTypes (← arg _)]],
  op "omitsDefaults" do pure [.bits [(← arg Capabilities).omitsDefaults]],
  op "listsExtensions" do pure [.bits [(← arg KeyPackage).listsExtensions]],
  op "GREASE" do pure [wrote GREASE],
  op "PermittedCredential" do pure [.bits [(← arg LeafNode).PermittedCredential]],
  op "PermittedUnmerged" do pure [.bits [(← arg ParentNode).PermittedUnmerged]],
  op "PermittedGenerations" do pure [.bits [PermittedGenerations (← arg _)]],
  op "PermittedInitKeys" do pure [.bits [PermittedInitKeys (← arg _)]],
  withSuite "PermittedKeys" fun K => do pure [.bits [(← arg KeyPackage).PermittedKeys K.C]],
  op "PermittedProposalType" do pure [.bits [PermittedProposalType (← uint 16 (← nat)) (← arg _)]],
  withSuite "PermittedWelcomes" fun K => do pure [.bits [PermittedWelcomes K.C (← arg _) (← arg _)]],
  op "PermittedJoin" do pure [.bits [(← arg GroupInfo).PermittedJoin (← arg _) (← arg _)]],
  op "PermittedOwn" do pure [.bits [(← arg Capabilities).PermittedOwn]],
  op "PermittedValues-context" do pure [.bits [(← arg GroupContext).PermittedValues]],
  op "PermittedValues-proposal" do pure [.bits [(← arg Proposal).PermittedValues]],
  -- In a KeyPackage, a LeafNode, a GroupContext and a GroupInfo
  op "PermittedExtensions" do
    let x ← arg (List Extension)
    pure [.bits ([.KP, .LN, .GC, .GI].map (PermittedExtensions · x))],
  op "PermittedKeys-tree" do pure [.bits [(← arg RatchetTree).tree.PermittedKeys]],
  op "PermittedSuites" do pure [.bits [PermittedSuites (← arg _)]],
  op "RecommendedHandshakeFormat" do pure [.bits [RecommendedHandshakeFormat (← arg _) (← flag)]],
  op "RecommendedGREASE-capabilities" do pure [.bits [(← arg Capabilities).RecommendedGREASE]],
  op "RecommendedGREASE" do pure [.bits [RecommendedGREASE (← arg _)]],
  op "PermittedNonces" do pure [.bits [PermittedNonces (← arg _)]],
  op "RecommendedLabels" do pure [.bits [RecommendedLabels (← arg _)]],
  op "RecommendedUses" do pure [.bits [RecommendedUses (← arg _) (← arg _)]],
  op "RecommendedChoice" do pure [.bits [(← proposals).RecommendedChoice (← proposals)]],
  -- A list is valid if it removes no leaf twice.
  op "RecommendedComplete" do
    pure [.bits [(← proposals).RecommendedComplete (← proposals) fun l => ((l.ofType .remove).map (·.2.removed)).Nodup]],
  op "PermittedApplicationData" do pure [.bits [PermittedApplicationData (← proposals) (← arg _)]],
  op "RecommendedSteps" do pure [.bits [RecommendedSteps (← u32) (← u32) (← nat)]],
  op "PermittedCertificates" do pure [.bits [(← arg Credential).PermittedCertificates]],
  op "PermittedAlgorithm" do pure [.bits [(← arg LeafNode).PermittedAlgorithm (← X690.decode (← bytes))]],
  op "PermittedIdentity" do pure [.bits [(← arg LeafNode).PermittedIdentity (← arg _) service]],
  op "PermittedExternalSenders" do pure [.bits [PermittedExternalSenders (← arg _) service]],
  op "PermittedVersion" do pure [.bits [(← arg ReInit).PermittedVersion]],
  op "PermittedValues-leaf" do pure [.bits [(← arg LeafNode).PermittedValues]],
  op "PermittedCapabilities" do pure [.bits [(← arg LeafNode).PermittedCapabilities]],
  op "PermittedCredentialType" do pure [.bits [(← arg RatchetTree).tree.PermittedCredentialType (← arg _)]],
  op "truncation-root" do
    let @RatchetTree.mk (_ + 1) t ← arg RatchetTree | failure
    pure [.bits [t.extend.PermittedTruncation, t.PermittedTruncation, t.PermittedRoot]],
  op "PermittedRoot" do pure [.bits [(← arg RatchetTree).tree.PermittedRoot]],
  op "PermittedUsage" do pure [.bits [(← usage).Permitted]],
  withSuite "PermittedTreeHash" fun K => do pure [.bits [(← group).PermittedTreeHash K.C]],
  op "PermittedModification" do pure [.bits [(← arg LeafNode).PermittedModification (← arg _)]],
  op "PermittedValues-key-package" do pure [.bits [(← arg KeyPackage).PermittedValues]],
  withSuite "PermittedPublicKeys" fun K => do pure [.bits [(← arg RatchetTree).tree.PermittedPublicKeys K.C]],
  op "acknowledged" do
    let ⟨t⟩ ← arg RatchetTree
    pure [.bits [t.acknowledged (← leaf _) (← times (leaf _))]],
  op "PermittedListing" do pure [.bits [(← arg Capabilities).PermittedListing (← arg _)]],
  op "PermittedGroupExtensions" do pure [.bits [PermittedGroupExtensions (← arg _) (← arg _)]],
  op "RecommendedCurrent" do pure [.bits [(← arg RatchetTree).tree.RecommendedCurrent (← uint 64 (← nat))]],
  op "RecommendedEpochs" do
    pure [.bits [RecommendedEpochs (← times do pure (← arg _, ← bytes)) (← arg _) (← nat)]],
  op "PermittedSequence" do pure [.bits [PermittedSequence (← arg _)]],
  -- Each value is its kind (node, secret, nonce, key) and its position or generation.
  op "consumed" do
    pure ((consumed (← leaf (← nat)) (← nat)).flatMap fun
      | .node x => [.int 0, .int x.place.position]
      | .secret j => [.int 1, .int j]
      | .nonce j => [.int 2, .int j]
      | .key j => [.int 3, .int j]),
  op "PermittedSupport" do pure [.bits [(← arg KeyPackage).PermittedSupport (← arg _)]],
  withSuite "PermittedLengths" fun K => do pure [.bits [(← arg GroupSecrets).PermittedLengths K.C]],
  op "PermittedData" do pure [.bits [(← arg Extension).PermittedData]],
  withSuite "PermittedContext" fun K => do pure [.bits [(← arg FramedContent).PermittedContext K.C (← arg _)]],
  op "handshake-application" do
    let m ← arg MLSMessage
    pure [.bits [m.handshake, m.application]],
  op "RecommendedPadding" do pure [.bits [(← arg MLSMessage).RecommendedPadding (← nat) (← nat)]],
  op "choice" do
    let (x, key_packages) := (← arg GroupContext, ← arg _)
    pure [.bits [x.PermittedChoice key_packages, x.RecommendedChoice key_packages]],
  op "PermittedOperation" do pure [.bits [PermittedOperation (← usage) (← arg _)]],
  op "processing" do pure [wrote ((← proposals).processing (← arg RatchetTree).tree)],
  op "PermittedPSKs" do pure [.bits [(← proposals).PermittedPSKs (← arg _)]],
  op "PermittedSending" do pure [.bits [(← proposals).PermittedSending (← u32)]],
  withSuite "PermittedExtensions-member" fun K => do
    pure [.bits [(← member K).PermittedExtensions K.C (← arg _)]],
  op "PermittedContinuation" do
    pure [.bits [PermittedContinuation (← usage) ⟨← arg _, ← arg _⟩ (← arg _) (← arg _)]],
  -- In Tables 6, 8, 9, 10 and 11: reserved, named, GREASE, private use, unassigned; then the column Recommended
  op "registries" do
    let value ← uint 16 (← nat)
    let entries := [cipherSuiteRegistry, wireFormatRegistry, extensionTypeRegistry, proposalTypeRegistry,
      credentialTypeRegistry].map (· value)
    pure (entries.map (.int <| [Entry.reserved, .named, .GREASE, .privateUse, .unassigned].idxOf ·) ++
      [.bits (entries.map (·.recommended))]),
  op "labels" do pure [wrote signatureLabels, wrote encryptionLabels],
  op "RecommendedLabels-extensions" do
    let labels ← arg (List Bytes)
    pure [.bits [RecommendedSignatureLabels labels, RecommendedEncryptionLabels labels]],
  op "mediaTypeVersion" do pure [(mediaTypeVersion (← maybe bytes)).elim .fail (.int ·.toNat)],
  op "PSKs" do
    let external ← pskPairs
    pure [out (PSKs.of (external.lookup ·) (← times do pure (← arg _, ← bytes)) (← arg _))],
  -- Trees without cryptography
  op "root" do
    let d ← nat
    pure [.int (Place.root : Place d d).position, .int (Place.subtree (.root : Place d d)).length],
  op "positions" do pure (positions (Place.subtree (.root : Place (← nat) _))),
  -- The left child, the right child, the parent and the sibling
  op "relations" do
    let x ← place (← nat)
    let children : List Value := match x with
      | @AnyPlace.mk _ 0 _ => [.fail, .fail]
      | @AnyPlace.mk _ (_ + 1) P => [.int P.left.position, .int P.right.position]
    pure (children ++ [(positions x.place.directPath).headD .fail, (positions x.place.copath).headD .fail]),
  op "directPath" do pure (positions (← place (← nat)).place.directPath),
  op "copath" do pure (positions (← place (← nat)).place.copath),
  op "leaves" do pure ((← place (← nat)).place.leaves.map (.int ·.index)),
  op "resolutions" do
    let ⟨t⟩ ← arg RatchetTree
    pure ((Place.subtree .root).flatMap fun x => positions (t.resolution x.place) ++ [.fail]),
  op "filteredDirectPath" do
    let ⟨t⟩ ← arg RatchetTree
    pure (positions ((t.filteredDirectPath (← leaf _)).map (⟨·.node⟩))),
  op "members" do pure ((← arg RatchetTree).tree.members.map (.int ·.1.index)),
  op "extend" do
    let t : RatchetTree := ⟨(← arg RatchetTree).tree.extend⟩
    pure [.int t.d, .int t.tree.nodes.length, wrote t],
  op "verifyParentNodes" do pure [passes (verifyParentNodes (← arg RatchetTree).tree .root)],
  -- The depth and the tree after one proposal
  op "apply" do pure (result ((← applied).map fun t => [.int t.d, wrote t])),
  op "apply-tree" do pure [(← applied).elim .fail wrote],
  op "apply-list" do
    let (g, list) := (← group, ← proposals)
    pure (result do
      let (t, extensions, added) ← list.apply g
      pure ([wrote t, wrote extensions, wrote list.psks, .bits [list.pathRequired]] ++
        added.flatMap fun (L, x) => [.int L.toNat, wrote x])),
  -- 5
  withSuite "sizes" fun K => pure (([K.C.KEM.kem_id, K.C.KDF.kdf_id, K.C.AEAD.aead_id, K.C.Signature.value].map (·.toNat) ++
    [K.C.hash.L]).map fun n : Nat => .int n),
  withSuite "MAC" fun K => do pure [out (K.C.MAC (← bytes) (← bytes))],
  withSuite "RefHash" fun K => do pure [fixedOut (RefHash K.C (← bytes) (← bytes))],
  withSuite "refs" fun K => do
    let x ← bytes
    pure [fixedOut (MakeKeyPackageRef K.C x), fixedOut (MakeProposalRef K.C x)],
  withSuite "ExpandWithLabel" fun K => do
    let (s, label, context, n) := (← bytes, ← bytes, ← bytes, ← nat)
    pure [fixedOut (ExpandWithLabel K.C s label context n)],
  withSuite "DeriveSecret" fun K => do pure [fixedOut (DeriveSecret K.C (← bytes) (← bytes))],
  withSuite "DeriveTreeSecret" fun K => do
    let (s, label, generation, n) := (← bytes, ← bytes, ← u32, ← nat)
    pure [fixedOut (DeriveTreeSecret K.C s label generation n)],
  withSuite "SignWithLabel" fun K => do
    signed (SignWithLabel K.C (← signer K) (← bytes) (← bytes) (K.signRandom (← bytes) 0)) ([.bytes ·]),
  withSuite "VerifyWithLabel" fun K => do pure [passes (VerifyWithLabel K.C (← bytes) (← bytes) (← bytes) (← bytes))],
  withSuite "EncryptWithLabel" fun K => do
    pure [(EncryptWithLabel K.C (← bytes) (← bytes) (← bytes) (← bytes) (K.encapRandom (← bytes) 0 0)).elim .fail wrote],
  withSuite "DecryptWithLabel" fun K => do
    pure [out (DecryptWithLabel K.C (← priv K) (← bytes) (← bytes) (← bytes) (← bytes))],
  withSuite "sign-verify" fun K => do signed (signs K (← signer K) (← bytes) (← bytes) (← bytes)) ([.bits [·]]),
  withSuite "encrypt-decrypt" fun K => do
    let (key, pub, label, context, plaintext) := (← priv K, ← bytes, ← bytes, ← bytes, ← bytes)
    pure [out do
      let c ← EncryptWithLabel K.C pub label context plaintext (K.encapRandom sevens 0 0)
      DecryptWithLabel K.C key label context c.kem_output c.ciphertext],
  -- 6
  withSuite "sender-data" fun K => do
    let (s, ciphertext) := (← secret K, ← bytes)
    pure [fixedOut (sender_data_key K.C s ciphertext), fixedOut (sender_data_nonce K.C s ciphertext)],
  op "signatureKey" do
    let (context, ⟨t⟩, content) := (← arg GroupContext, ← arg RatchetTree, ← arg FramedContent)
    pure [out (content.signatureKey context t)],
  withSuite "sign-content" fun K => do
    signed ((← arg FramedContent).sign K.C (← arg _) (← arg _) (← signer K) (K.signRandom (← bytes) 0)) ([.bytes ·]),
  withSuite "protect-public" fun K => do
    pure [(PublicMessage.protect K.C (← arg _) (← arg _) (← secret K)).elim .fail wrote],
  withSuite "protect-private" fun K => do
    pure [(PrivateMessage.protect K.C (← arg _) (← nat) (← secret K) (← secret K) (← u32) (← nat)
      ((← maybe bytes).bind (vector? 4))).elim .fail wrote],
  -- The content of a message from leaf 1
  withSuite "unprotect" fun K => do
    let (context, t, m) := (← arg GroupContext, pair (← bytes), ← arg MLSMessage)
    let (encryption_secret, sender_data_secret, membership_key) := (← secret K, ← secret K, ← secret K)
    pure (result do
      let x ← match m with
        | ⟨_, .mls_public_message, m⟩ => m.unprotect K.C context t membership_key
        | ⟨_, .mls_private_message, m⟩ => m.unprotect K.C context t encryption_secret sender_data_secret
        | _ => none
      pure [wrote x.content.select]),
  -- A message from leaf 1 is protected again, with its signature and with a new one. The results are the first
  -- message, the content of the second, and whether the two are equal.
  withSuite "protect-again" fun K => do
    let (context, key, t, m) := (← arg GroupContext, ← signer K, pair (← bytes), ← arg MLSMessage)
    let (encryption_secret, sender_data_secret, membership_key) := (← secret K, ← secret K, ← secret K)
    let unprotect : MLSMessage → Option AuthenticatedContent
      | ⟨_, .mls_public_message, m⟩ => m.unprotect K.C context t membership_key
      | ⟨_, .mls_private_message, m⟩ => m.unprotect K.C context t encryption_secret sender_data_secret
      | _ => none
    let protect (x : AuthenticatedContent) : Option MLSMessage := match m with
      | ⟨_, .mls_private_message, m⟩ => do
        let data ← decode SenderData (← K.C.AEAD.Open (← sender_data_key K.C sender_data_secret m.ciphertext)
          (← sender_data_nonce K.C sender_data_secret m.ciphertext) (← SenderDataAAD m.group_id m.epoch m.content_type)
          m.encrypted_sender_data)
        let padded (n : Nat) :=
          PrivateMessage.protect K.C x 1 encryption_secret sender_data_secret data.generation n data.reuse_guard
        pure ⟨{}, .mls_private_message, ← padded (m.ciphertext.length - (← padded 0).ciphertext.length)⟩
      | _ => do pure ⟨{}, .mls_public_message, ← PublicMessage.protect K.C x context membership_key⟩
    let some x := unprotect m | pure [.fail]
    signed (x.content.sign K.C x.wire_format context key (K.signRandom sevens 0)) fun signature => result do
      let (same, new) := (← protect x, ← protect { x with auth.signature := signature })
      pure [wrote same, wrote (← unprotect new).content.select, .bits [write same = write new]],
  -- 7
  withSuite "treeHash" fun K => do
    let ⟨t⟩ ← arg RatchetTree
    pure ((Place.subtree .root).map fun x => fixedOut (treeHash K.C t x.place)),
  withSuite "rootHash" fun K => do pure [fixedOut (treeHash K.C (← arg RatchetTree).tree .root)],
  withSuite "verifyParentHashes" fun K => do pure [passes (verifyParentHashes K.C (← arg RatchetTree).tree .root)],
  withSuite "verifyParentHashes-bottom-up" fun K => do
    pure [passes (BottomUp.verifyParentHashes K.C (← arg RatchetTree).tree)],
  -- The nodes whose parent hash is valid with respect to a node
  withSuite "links" fun K => do
    let ⟨t⟩ ← arg RatchetTree
    let @AnyPlace.mk _ (_ + 1) P ← place _ | failure
    pure (positions ((Place.subtree .root).filter (validWithRespectTo K.C t · P |>.isSome))),
  withSuite "validateLeaves" fun K => do pure [passes ((← arg RatchetTree).tree.validateLeaves K.C (← arg _))],
  withSuite "validateLeaf" fun K => do
    let (⟨t⟩, context) := (← arg RatchetTree, ← arg GroupContext)
    let (L, x) ← t.member (← u32)
    pure [passes (x.validate K.C context t L)],
  withSuite "verifyTree" fun K => do pure [passes (verifyTree K.C (← arg _) (← arg RatchetTree).tree)],
  withSuite "sign-leaf" fun K => do
    signed ((← arg LeafNode).sign K.C (← bytes) (← nat) (← signer K) (K.signRandom (← bytes) 0)) ([wrote ·]),
  withSuite "nodeKeyPair" fun K => do pure [out ((·.2) <$> nodeKeyPair K.C (← bytes))],
  -- Whether the private keys of a leaf, and those from path secrets for the nodes at these positions, fit the tree
  withSuite "private-state" fun K => do
    let ⟨t⟩ ← arg RatchetTree
    let (L, x) ← t.member (← u32)
    let (leaf_priv, key, secrets) := (← priv K, ← signer K, ← times do pure (← place _, ← bytes))
    signed (signs K key x.signature_key [] []) fun s => [.bits [belongs K leaf_priv (t.encryption_key ⟨L⟩), s,
      secrets.all fun (node, s) => (nodeKeyPair K.C s).any (t.encryption_key node = some ·.2)]],
  -- A new path from the sender, and for each recipient whether it finds the same tree and commit secret
  withSuite "treekem-new" fun K => do
    let (context, ⟨t⟩) := (← arg GroupContext, ← arg RatchetTree)
    let (sender, x) ← t.member (← u32)
    let (key, others) := (← signer K, ← times do pure (← leaf _, ← priv K, ← times bytes))
    let path_secret_0 : K.C.Secret := draw sevens 255 0 _
    signed (updateDirectPath K.C t sender x context.group_id key path_secret_0 (K.keyRandom sevens 0 1)
      (K.signRandom sevens 0)) fun (new, leaf_node, _) => result do
        let context := { context with tree_hash := ← treeHash K.C new .root }
        let path : UpdatePath := ⟨leaf_node, ← encryptPathSecrets K.C new sender [] context path_secret_0 (K.encapRandom sevens)⟩
        let merged ← mergeUpdatePath K.C t sender path
        guard ((← treeHash K.C merged .root) = context.tree_hash)
        let want ← path_secret K.C path_secret_0 path.nodes.length
        pure [.bits (← others.mapM fun (L, leaf_priv, secrets) => do
          let keys := (← t.encryption_key ⟨L⟩, leaf_priv) :: (← secrets.mapM (nodeKeyPair K.C)).map Prod.swap
          pure ((← decryptPathSecrets K.C merged sender L [] context path keys).2 = want))],
  -- The tree hash after the merge, and for a recipient who has a leaf key and path secrets, the commit secret and
  -- whether the lowest new key comes from the last argument
  withSuite "treekem" fun K => do
    let (context, ⟨t⟩) := (← arg GroupContext, ← arg RatchetTree)
    let (sender, path, recipient, leaf_priv, secrets) := (← leaf _, ← arg UpdatePath, ← leaf _, ← priv K, ← times bytes)
    let lowest ← bytes
    pure (result do
      let keys := (← t.encryption_key ⟨recipient⟩, leaf_priv) :: (← secrets.mapM (nodeKeyPair K.C)).map Prod.swap
      let t ← mergeUpdatePath K.C t sender path
      let tree_hash ← treeHash K.C t .root
      let (new, commit_secret) ← decryptPathSecrets K.C t sender recipient [] { context with tree_hash } path keys
      verifyParentHashes K.C t .root
      pure [.bytes tree_hash, .bytes commit_secret, .bits [new.head?.map (·.1) = some (← nodeKeyPair K.C lowest).2]]),
  withSuite "path_secret" fun K => do pure [out (path_secret K.C (← bytes) (← nat))],
  -- 8, 9
  withSuite "schedule" fun K => do
    let (init_secret, commit_secret, psk_secret, context) := (← bytes, ← bytes, ← bytes, ← arg GroupContext)
    pure (result do
      let joiner ← joiner_secret K.C init_secret commit_secret context
      let s ← deriveSecrets K.C (← epoch_secret K.C joiner psk_secret context)
      pure (([joiner, ← welcome_secret K.C joiner psk_secret, s.init_secret, s.sender_data_secret, s.encryption_secret,
        s.exporter_secret, s.epoch_authenticator, s.external_secret, s.confirmation_key, s.membership_key,
        s.resumption_psk].map (.bytes ·.toList)) ++ [.bytes (← externalKeyPair K.C s.external_secret).2])),
  withSuite "MLS-Exporter" fun K => do
    let (s, label, context, n) := (← secret K, ← bytes, ← bytes, ← nat)
    pure [fixedOut (MLS_Exporter K.C s label context n)],
  withSuite "resumptionID" fun K => do
    pure [(resumptionID K.C (← arg _) (← usage) ((← maybe bytes).bind (vector? _))).elim .fail wrote],
  withSuite "psk_secret" fun K => do pure [fixedOut (psk_secret K.C (← times do pure (← arg _, ← bytes)))],
  withSuite "transcript" fun K => do
    let (confirmation_key, interim, x) := (← secret K, ← bytes, ← arg AuthenticatedContent)
    pure (result do
      let ⟨wire_format, content@{ content_type := .commit, .. }, signature, tag⟩ := x | none
      let confirmed ← confirmed_transcript_hash K.C interim wire_format content signature
      guard ((← confirmation_tag K.C confirmation_key ⟨{}, 0, [], 0, [], confirmed, []⟩) = tag)
      pure [.bytes confirmed, .bytes (← interim_transcript_hash K.C confirmed tag)]),
  withSuite "externalInitS" fun K => do
    pure (result ((externalInitS K.C (← bytes) (K.encapRandom (← bytes) 0 0)).map fun (a, b) => [.bytes a, .bytes b])),
  withSuite "externalInitR" fun K => do pure [fixedOut (externalInitR K.C (← bytes) (← priv K))],
  withSuite "secret-tree" fun K => do
    let (s, L, j) := (← secret K, ← leaf (← nat), ← u32)
    pure (result do
      let node ← tree_node_secret K.C s L
      let h ← ratchet_secret K.C (← handshake_ratchet_secret_0 K.C node) j.toNat
      let a ← ratchet_secret K.C (← application_ratchet_secret_0 K.C node) j.toNat
      pure [fixedOut (ratchet_key K.C h j), fixedOut (ratchet_nonce K.C h j), fixedOut (ratchet_key K.C a j),
        fixedOut (ratchet_nonce K.C a j)]),
  -- 10 to 12
  withSuite "sign-key-package" fun K => do
    signed ((← arg KeyPackage).sign K.C (← signer K) (K.signRandom (← bytes) 0)) ([wrote ·]),
  -- Whether the private keys belong to init_key, encryption_key and signature_key
  withSuite "key-package-keys" fun K => do
    let (x, init_priv, leaf_priv) := (← (← arg MLSMessage).key_package, ← priv K, ← priv K)
    signed (signs K (← signer K) x.leaf_node.signature_key [] []) fun s =>
      [.bits [belongs K init_priv x.init_key, belongs K leaf_priv x.leaf_node.encryption_key, s]],
  withSuite "validate-key-package" fun K => do pure [passes ((← arg KeyPackage).validate K.C (← arg _))],
  withSuite "validate-list" fun K => do
    let (g, operation, committer, list) := (← group, ← usage, ← arg Sender, ← proposals)
    pure [passes (list.validate K.C g operation committer)],
  withSuite "createGroup" fun K => do
    pure (result (showMember K <$> createGroup K.C (← arg _) (← priv K) (← bytes) (← arg _)
      ((← maybe bytes).bind (vector? _)))),
  withSuite "createCommit" fun K => do
    let (old, keys, init_secret, sender, key) := (← group, ← keys K, ← secret K, ← arg Sender, ← signer K)
    let (proposals, received, operation, psks) := (← arg _, ← arg _, ← usage, ← pskPairs)
    let leaf_node ← maybe do pure (← arg LeafNode, ← signer K)
    let (wire_format, authenticated_data, now, seed) := (← arg _, ← bytes, ← uint 64 (← nat), ← bytes)
    let random : CommitRandom K.C :=
      ⟨rbg _ seed 255 0, K.keyRandom seed 255 1, K.encapRandom seed, K.signRandom seed 1, K.signRandom seed 2⟩
    signed (createCommit K.C old keys init_secret sender key proposals received operation (lookup psks) leaf_node
      wire_format authenticated_data now random) fun (x, m, new) =>
        wrote x :: showMember K m ++ new.flatMap fun (a, b) => [wrote a, wrote b],
  withSuite "processCommit" fun K => do
    pure (result (showMember K <$> processCommit K.C (← member K) (← arg _) (← arg _) (← usage) (lookup (← pskPairs)))),
  withSuite "createGroupInfo" fun K => do
    signed (createGroupInfo K.C (← member K) (← arg _) (← signer K) (K.signRandom (← bytes) 0)) ([wrote ·]),
  withSuite "createWelcome" fun K => do
    pure [(createWelcome K.C (← arg _) (← secret K) (← times do pure (← arg _, ← arg _))
      (K.encapRandom (← bytes) 0)).elim .fail wrote],
  -- The Welcome is decrypted, and the signature and the confirmation tag are checked without a tree.
  withSuite "welcome" fun K => do
    let (⟨_, .mls_welcome, x⟩, m) := (← arg MLSMessage, ← arg MLSMessage) | failure
    let (init_priv, signer_pub) := (← priv K, ← bytes)
    pure [passes do
      let (s, info) ← x.decrypt K.C (← m.key_package) init_priv fun _ => none
      VerifyWithLabel K.C signer_pub (Rfc8032.ascii "GroupInfoTBS") (← GroupInfoTBS info) info.signature
      let secrets ← deriveSecrets K.C (← epoch_secret K.C s.joiner_secret (zero K.C) info.group_context)
      guard ((← confirmation_tag K.C secrets.confirmation_key info.group_context) = info.confirmation_tag)],
  withSuite "processWelcome" fun K => do
    pure (result (showMember K <$> processWelcome K.C (← arg _) (← arg _) (← priv K) (← priv K) (lookup (← pskPairs))
      (← maybe (arg _)) (← times do pure ⟨← arg _, ← arg _⟩))),
  withSuite "prepareExternalCommit" fun K => do
    pure (result ((prepareExternalCommit K.C (← arg _) (← maybe (arg _)) (K.encapRandom (← bytes) 0 0)).map
      fun (g, x, s) => showGroup g ++ [wrote x, .bytes s])),
  withSuite "passive" fun K => do
    let (m, init_priv, leaf_priv, psks) := (← arg MLSMessage, ← priv K, ← priv K, ← pskPairs)
    let (⟨_, .mls_welcome, x⟩, tree) := (← arg MLSMessage, ← maybe (arg RatchetTree)) | failure
    let epochs ← times do pure (← times (arg MLSMessage), ← arg MLSMessage)
    pure (result do
      pure (watch K (← processWelcome K.C x (← m.key_package) init_priv leaf_priv (lookup psks) tree []) psks [] epochs))]

end Run.Rfc9420
