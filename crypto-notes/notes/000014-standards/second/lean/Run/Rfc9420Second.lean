import Run.Domain
import Standards.Rfc9420Second

/-! A suite is given by its value, a structure by its encoding, a node by its position and a list by its length and
its elements. Every fault is `fail`. -/
namespace Run.Rfc9420Second
open Standards Standards.Rfc9420Second Run.Domain

/-- A suite, and how its private keys and random inputs are read. -/
structure Keys where
  S : Suite
  hpke : Bytes → Option S.PrivateKey
  signer : Bytes → Option (Signer S)
  encap : Bytes → S.EncapRandom
  pair : Bytes → S.HPKE.KEM.KeyRandom

def nth (i : Fin 7) : Suite := (suites .multiplied)[i.val]'(by simp [suites])
def edwards (n : Nat) (x : Bytes) : Option (Vector Byte n × Unit) := (·, ()) <$> vector? n x
/-- The secret number of a signature is 5. -/
def scalar (n : Nat) (x : Bytes) : Option (Fips186.Interval n × (Nat → Fips186.Interval n)) :=
  if h : _ then if h' : _ then some (⟨natOfBytesBE x, h⟩, fun _ => ⟨5, h'⟩) else none else none
def number (x : Bytes) : Option Nat := natOfBytesBE x
/-- `n` octets that repeat the seed. -/
def stretch (n : Nat) (x : Bytes) : RBG n := vector? n ((List.replicate n x).flatten.take n)

def keys : List Keys := [
  ⟨nth 0, vector? 32, edwards 32, stretch _, stretch _⟩, ⟨nth 1, number, scalar _, stretch _, stretch _⟩,
  ⟨nth 2, vector? 32, edwards 32, stretch _, stretch _⟩, ⟨nth 3, vector? 56, edwards 57, stretch _, stretch _⟩,
  ⟨nth 4, number, scalar _, stretch _, stretch _⟩, ⟨nth 5, vector? 56, edwards 57, stretch _, stretch _⟩,
  ⟨nth 6, number, scalar _, stretch _, stretch _⟩]

variable {α : Type}

/-- An operation reads its arguments, and may end with a fault. -/
abbrev Action := ExceptT Fault Reader

instance : MonadLift Signing Action := ⟨fun x => ExceptT.mk (show Reader _ from fun s => (·, s) <$> x.run)⟩

def act (name : String) (f : Action (List Value)) : Op :=
  (name, fun args => do
    match ← f.run args with
    | (.ok r, []) => some r
    | (.error _, _) => some [.fail]
    | _ => none)

def given (x : Option α) : Action α := (x : Reader α)
def suite (name : String) (f : (K : Keys) → Action (List Value)) : Op := act name do
  let value ← nat
  match keys.find? (·.S.value = value) with
  | some K => f K
  | none => given none

def many (f : Action α) : Action (List α) := do (List.range (← nat)).mapM fun _ => f
def optional (f : Bytes → Action α) : Action (Option α) := do
  match ← value with
  | .bytes x => f x
  | _ => pure none
def read (T : Format α) : Action α := do T.decode (← bytes)
def write (T : Format α) (x : α) : Action Value := do return .bytes (← T.encode x)
def secret {n : Nat} : Action (Vector Byte n) := do given (vector? n (← bytes))
def treeOf (x : Bytes) : Action Tree := do Tree.ofEntries (← ratchet_tree.decode x)
def tree : Action Tree := do treeOf (← bytes)
def writeTree (t : Tree) : Action Value := write ratchet_tree t.entries
def nodeAt (d : Nat) : Action Node := do given (Node.mk d 0).inorder[← nat]?
def positions (x : List Node) : List Value := .int x.length :: x.map fun n => .int n.position
def keyPackage : Action KeyPackage := do
  let .key_package k ← read MLSMessage.format | throw .invalid
  return k
def welcomeMessage : Action Welcome := do
  let .welcome w ← read MLSMessage.format | throw .invalid
  return w
def out {n : Nat} (x : Vector Byte n) : Value := .bytes x

/-- An application that accepts every credential, knows clients by their signature keys and holds these PSKs. -/
def application (psks : List (PSKName × Bytes) := []) (now : Option Nat := none) : Application where
  authentic _ _ := true
  succeeds _ _ := true
  same l m := l.fields.signature_key = m.fields.signature_key
  now := now
  longest := 2 ^ 64
  supports _ := true
  psk name := psks.lookup name
  underWay _ := false
  continues _ _ _ := true

/-- The formats that `again` decodes and encodes. -/
def formats : List (Σ α : Type, Format α) := [
  ⟨_, MLSMessage.format⟩, ⟨_, ratchet_tree⟩, ⟨_, GroupSecrets.format⟩, ⟨_, Commit.format⟩, ⟨_, Proposal.format⟩,
  ⟨_, AuthenticatedContent.format⟩, ⟨_, GroupContext.format⟩, ⟨_, RequiredCapabilities.format⟩, ⟨_, external_senders⟩,
  ⟨_, ExternalPub⟩, ⟨_, application_id⟩, ⟨_, Credential.format⟩, ⟨_, Sender.format⟩, ⟨_, PreSharedKeyID.format⟩,
  ⟨_, LeafNode.format⟩, ⟨_, SenderData.format⟩, ⟨_, .optional (.uint 1)⟩, ⟨_, .vector (.uint 2)⟩]

/-- A group of two, in which only the signature key of the second member counts. -/
def pairWith (signature_key : Bytes) : Tree :=
  ⟨1, fun L => if L = 1 then some ⟨⟨[], signature_key, .basic [], ⟨[], [], [], [], []⟩, .update, []⟩, []⟩ else none,
    fun _ => none⟩

/-- The private key of a leaf and the path secrets of a member. -/
def keyring (K : Keys) (t : Tree) (L : Nat) : Action (Keyring K.S) := do
  let leaf ← given (K.hpke (← bytes))
  let pairs ← many do nodePair K.S (← secret)
  return (← given (t.key (.leaf L)), leaf) :: pairs

def authenticator {S : Suite} (m : Member S) : Action Value := out <$> derive S m.epoch_secret .epoch_authenticator

def resumption {S : Suite} (m : Member S) : Action (PSKName × Bytes) := do
  return (.resumption 1 m.context.group_id m.context.epoch, ← derive S m.epoch_secret .resumption_psk)

/-- A client for the round trips, from a seed: its key package, with the private keys. -/
def client (K : Keys) (signer : Signer K.S) (signature_key : Bytes) (seed : Byte) :
    Action (KeyPackage × K.S.PrivateKey × K.S.PrivateKey) := do
  let init ← K.S.keyPair (K.S.HPKE.KEM.GenerateKeyPair (K.pair [seed, 1]))
  let leaf ← K.S.keyPair (K.S.HPKE.KEM.GenerateKeyPair (K.pair [seed, 2]))
  let l ← Leaf.sign K.S ⟨leaf.1, signature_key, .basic [seed], ⟨[1], [K.S.value], [], [], [1]⟩, .key_package 0 9, []⟩
    signer [] 0
  return (← KeyPackageTBS.sign K.S ⟨1, K.S.value, init.1, l, []⟩ signer, init.2, leaf.2)

def pathInput (K : Keys) (k : KeyPackage) (signer : Signer K.S) (seed : Byte) : PathInput K.S :=
  ⟨stretch _ [seed, 3], K.pair [seed, 4], k.fields.leaf_node.fields, signer,
    fun i j => K.encap [seed, .ofNat 8 i, .ofNat 8 j]⟩

def describe {S : Suite} (m : Member S) (signer : Signer S) : Action GroupInfo := do
  m.groupInfo S [⟨2, ← ratchet_tree.encode m.tree.entries⟩,
    ⟨4, ← ExternalPub.encode (← externalPair S m.epoch_secret).1⟩] signer

/-- The members process a Commit that was sent as a public or a private message. -/
def deliver {S : Suite} (A : Application) (cache : Cache) (sender : Option (Member S)) (c : Committed S)
    (members : List (Member S)) : Action (List (Member S)) :=
  members.filterMapM fun m => do
    let e := (sender.getD m).epoch_secret
    let (membership, data, encryption) :=
      (← derive S e .membership_key, ← derive S e .sender_data_secret, ← derive S e .encryption_secret)
    let message ← if c.message.wire_format = 1 then .public_message <$> protectPublic S membership m.context c.message
      else .private_message <$> protectPrivate S data encryption m.tree.depth c.message 1 3 (stretch _ [7])
    m.process S A cache (← m.unprotect S (← MLSMessage.format.decode (← MLSMessage.format.encode message)))

def agree {S : Suite} (members : List (Member S)) : Action (List Value) := do
  let views ← members.mapM fun m => do
    return [← authenticator m, ← write GroupContext.format m.context, ← writeTree m.tree,
        .bytes m.interim_transcript_hash]
  return [.int members.length, truth (views.all (some · == views.head?)), .int (members.map (·.keys.length)).sum]

def ops : List Op := [
  act "header" do return [.bytes (← header (← nat))],
  act "length" do
    let (n, rest) ← orElse .malformed (readHeader (← bytes))
    return [.int n, .bytes rest],
  act "again" do
    let i ← nat
    match formats[i]? with
    | some ⟨_, T⟩ => return [← write T (← read T)]
    | none => given none,
  act "proposal" do
    let T := Proposal.case (← nat)
    return [← write T (← read T)],
  act "tree" do return [← writeTree (← tree)],
  act "grease" do return GREASE.map fun n : Nat => .int n,
  act "depth" do return [.int (depthFor (← nat))],
  act "size" do
    let root : Node := ⟨← nat, 0⟩
    return [.int root.inorder.length, .int root.position],
  act "node" do
    let d ← nat
    let n ← nodeAt d
    let children := Node.fold (fun L => (Node.leaf L, [])) (fun p l r => (p, [l.1, r.1])) n.level n.offset
    let above := if n.parent.within d then [n.parent, n.sibling] else []
    return positions children.2 ++ positions above,
  act "paths" do
    let d ← nat
    let n ← nodeAt d
    return positions (n.directPath d) ++ positions (n.copath d),
  act "meeting" do return [.int (← (← tree).meeting (← nat) (← nat))],
  act "distinct" do return [truth (distinct (← read GroupContext.format).extensions)],
  act "resolution" do
    let t ← tree
    return positions (t.resolution (← nodeAt t.depth)),
  act "filtered" do return positions ((← tree).filteredDirectPath (← nat)),
  act "resize" do
    let t ← tree
    return [.int t.extend.depth, ← writeTree t.extend] ++
      (← if h : _ then do pure [.int (t.truncate h).depth, ← writeTree (t.truncate h)] else pure []),
  act "without" do return [← writeTree ((← tree).without (← many nat))],
  act "parents" do
    let t ← tree
    return [truth t.parentsValid, truth t.sorted],
  act "lean" do
    let k ← keyPackage
    return [truth k.fields.leaf_node.fields.capabilities.lean, truth k.fields.listed],
  act "reinit" do return [truth (matchesReInit (← read GroupContext.format) (← read Proposal.format))],
  suite "ref" fun K => do return [.bytes (← RefHash K.S (← bytes) (← bytes))],
  suite "expand" fun K => do return [out (← ExpandWithLabel K.S (← secret) (← bytes) (← bytes) (← nat))],
  suite "derive" fun K => do return [out (← DeriveSecret K.S (← secret) (← bytes))],
  suite "derive-tree" fun K => do return [out (← DeriveTreeSecret K.S (← secret) (← bytes) (← nat) (← nat))],
  suite "verify" fun K => do return [truth (VerifyWithLabel K.S (← bytes) (← bytes) (← bytes) (← bytes))],
  suite "sign" fun K => do return [.bytes (← SignWithLabel K.S (← given (K.signer (← bytes))) (← bytes) (← bytes))],
  suite "sign-verify" fun K => do
    let (signer, key, label, content) := (← given (K.signer (← bytes)), ← bytes, ← bytes, ← bytes)
    return [truth (VerifyWithLabel K.S key label content (← SignWithLabel K.S signer label content))],
  suite "decrypt" fun K => do
    return [.bytes (← DecryptWithLabel K.S (← given (K.hpke (← bytes))) (← bytes) (← bytes) ⟨← bytes, ← bytes⟩)],
  suite "encrypt" fun K => do
    let c ← EncryptWithLabel K.S (← bytes) (← bytes) (← bytes) (← bytes) (K.encap (← bytes))
    return [.bytes c.kem_output, .bytes c.ciphertext],
  suite "encrypt-decrypt" fun K => do
    let (key, pub, label, context) := (← given (K.hpke (← bytes)), ← bytes, ← bytes, ← bytes)
    let c ← EncryptWithLabel K.S pub label context (← bytes) (K.encap [9])
    return [.bytes (← DecryptWithLabel K.S key label context c)],
  suite "context" fun K => do return [← write GroupContext.format ⟨K.S.value, ← bytes, ← nat, ← bytes, ← bytes, []⟩],
  suite "schedule" fun K => do
    let (init, commit, psk, context) := (← secret, ← secret, ← secret, ← read GroupContext.format)
    let joiner ← joinerSecret K.S init commit context
    let epoch ← epochSecret K.S joiner psk context
    let derived ← [Derived.sender_data_secret, .encryption_secret, .exporter_secret, .external_secret,
      .confirmation_key, .membership_key, .resumption_psk, .epoch_authenticator, .init_secret].mapM
      fun d => derive K.S epoch d
    return [out joiner, out (← welcomeSecret K.S joiner psk)] ++ derived.map out ++
      [.bytes (← externalPair K.S epoch).1],
  suite "external" fun K => do
    let pair ← externalPair K.S (← secret)
    let (kem_output, init) ← sendInit K.S pair.1 (K.encap (← bytes))
    return [.bytes kem_output, out init, out (← receiveInit K.S kem_output pair.2)],
  suite "export" fun K => do return [out (← MLS_Exporter K.S (← secret) (← bytes) (← bytes) (← nat))],
  suite "psk" fun K => do
    return [out (← pskSecret K.S (← many do return (⟨.external (← bytes), ← bytes⟩, ← bytes)))],
  suite "sender-data" fun K => do
    let key ← senderDataKey K.S (← secret) (← bytes)
    return [out key.1, out key.2],
  suite "ratchet" fun K => do
    let key ← ratchetKey K.S (← secret) (← nat) (← nat) (← nat) (← nat)
    return [out key.1, out key.2],
  suite "transcript" fun K => do
    let (key, interim, a) := (← bytes, ← bytes, ← read AuthenticatedContent.format)
    let confirmed ← confirmedHash K.S interim a.wire_format a.content a.auth.signature
    let tag ← K.S.MAC key confirmed
    return [.bytes confirmed, .bytes (← interimHash K.S confirmed tag), truth (a.auth.confirmation_tag = tag.toList)],
  -- The content of a public message, and the message that it gives again.
  suite "public" fun K => do
    let (context, key, membership) := (← read GroupContext.format, ← bytes, ← secret)
    let .public_message m ← read MLSMessage.format | throw .invalid
    let a ← unprotectPublic K.S membership context m
    a.verify K.S (pairWith key) context
    return [← write (Content.case a.content.content.type) a.content.content,
      ← write MLSMessage.format (.public_message (← protectPublic K.S membership context a))],
  suite "private" fun K => do
    let (context, key, sender, encryption) := (← read GroupContext.format, ← bytes, ← secret, ← secret)
    let .private_message m ← read MLSMessage.format | throw .invalid
    let a ← unprotectPrivate K.S sender encryption (pairWith key) m
    a.verify K.S (pairWith key) context
    let data ← SenderData.format.decode (← K.S.Open (← senderDataKey K.S sender m.ciphertext)
      (← SenderDataAAD.encode (m.group_id, m.epoch, m.content_type)) m.encrypted_sender_data)
    let content ← (PrivateMessageContent m.content_type).encode (a.content.content, a.auth)
    let padding := m.ciphertext.length - K.S.HPKE.AEAD.Nt - content.length
    let again ← protectPrivate K.S sender encryption 1 a data.generation padding data.reuse_guard
    return [← write (Content.case a.content.content.type) a.content.content,
      ← write MLSMessage.format (.private_message again)],
  -- Application data as a public message.
  suite "application" fun K => do
    let (context, membership) := (← read GroupContext.format, ← secret)
    let a := ⟨1, ⟨context.group_id, context.epoch, .member 1, [], .application (← bytes)⟩, [], none⟩
    return [← write PublicMessage.format (← protectPublic K.S membership context a)],
  suite "welcome" fun K => do
    let (k, init, key) := (← keyPackage, ← given (K.hpke (← bytes)), ← bytes)
    let (secrets, psk, info) ← openWelcome K.S (application) k init (← welcomeMessage)
    let context := info.fields.group_context
    let tag ← confirmationTag K.S (← epochSecret K.S secrets.joiner_secret psk context) context
    return [truth (info.signedBy K.S key), truth (tag = info.fields.confirmation_tag)],
  suite "hashes" fun K => do
    let t ← tree
    t.root.inorder.mapM fun n => .bytes <$> t.hash K.S n,
  suite "valid" fun K => do
    let (t, group_id) := (← tree, ← bytes)
    let context := ⟨K.S.value, group_id, 0, ← t.hash K.S t.root, [], []⟩
    return [truth (t.parentHashValid K.S), truth (t.topDown K.S), truth (t.valid K.S (application) context)],
  suite "apply" fun K => do
    let (t, sender, p) := (← tree, ← nat, ← read Proposal.format)
    let after := (applyToTree t [(.member sender, p)]).1
    return [.bytes (← t.hash K.S t.root), ← writeTree after, .bytes (← after.hash K.S after.root)],
  -- The context but for the tree hash, the tree, the sender, the path and a recipient with its keys.
  suite "treekem" fun K => do
    let (context, t, L, path, me) := (← read GroupContext.format, ← tree, ← nat, ← read UpdatePath.format, ← nat)
    let ring ← keyring K t me
    require .invalid ((t.retain K.S ring).length = ring.length ∧ path.fresh t)
    let after ← t.merge K.S L path
    let context := { context with tree_hash := ← after.hash K.S after.root }
    require .invalid (after.parentHashValid K.S)
    return [.bytes context.tree_hash, .bytes (← decryptSecret K.S after L [] context path me ring).1,
      out (← decryptPath K.S after L [] context path me ring).2],
  suite "leaf" fun K => do
    let (group_id, L, l) := (← bytes, ← nat, (← read UpdatePath.format).leaf_node)
    return [truth (l.sound K.S (application) ⟨K.S.value, group_id, 0, [], [], []⟩ L)],
  -- Whether a path is required, and whether the list is valid for a Commit from a member and from outside.
  suite "list" fun K => do
    let (t, L, l) := (← tree, ← nat, ← read LeafNode.format)
    let ps ← many do return (← read Sender.format, ← read Proposal.format)
    let context := applyToContext ⟨K.S.value, [], 0, [], [], []⟩ ps
    return [truth (pathRequired ps), truth (regular (application) t L ps),
      truth (external (application) t (ps.map (.proposal ·.2)) ps l),
      .bits (ps.map (Proposed.valid K.S (application) t context)), ← write GroupContext.format context],
  suite "meet" fun _ => do
    return [truth ((← read Capabilities.format).meet (← read GroupContext.format))],
  -- A new path from the sender, merged and decrypted by the recipient.
  suite "treekem-new" fun K => do
    let (context, t, L, signer, me) := (← read GroupContext.format, ← tree, ← nat, ← given (K.signer (← bytes)), ← nat)
    let ring ← keyring K t me
    let old ← given (t.leaf L)
    let input : PathInput K.S := ⟨stretch _ [1], K.pair [2], old.fields, signer, fun i j => K.encap [.ofNat 8 (i + j)]⟩
    let u ← updatePath K.S t context.group_id L input
    let context := { context with tree_hash := ← u.tree.hash K.S u.tree.root }
    let path ← encryptPath K.S u L [] context input.encap
    let after ← t.merge K.S L path
    return [truth ((← writeTree after) == (← writeTree u.tree)), truth (after.valid K.S (application) context),
      truth ((← decryptPath K.S after L [] context path me ring).2 = u.commit_secret)],
  suite "passive" fun K => do
    let (k, init, leaf) := (← keyPackage, ← given (K.hpke (← bytes)), ← given (K.hpke (← bytes)))
    let mut psks : List (PSKName × Bytes) ← many do return (.external (← bytes), ← bytes)
    let mut m ← join K.S (application psks) k init leaf (← welcomeMessage) (← optional treeOf)
    let mut views := [← authenticator m]
    for _ in List.range (← nat) do
      psks := (← resumption m) :: psks
      let current := m
      let cache ← many do current.receive K.S (← current.unprotect K.S (← read MLSMessage.format))
      let a ← m.unprotect K.S (← read MLSMessage.format)
      m ← orElse .invalid (← m.process K.S (application psks) cache a)
      views := views ++ [← authenticator m]
    return views,
  -- A creates a group and adds B and C without a path, B removes A and adds D, E joins from outside and C commits.
  suite "story" fun K => do
    let signers ← many do return (← given (K.signer (← bytes)), ← bytes)
    let clients ← signers.zipIdx.mapM fun ((signer, key), i) => (signer, ·) <$> client K signer key (.ofNat 8 i)
    let [(sA, kA, _, lA), (sB, kB, iB, lB), (sC, kC, iC, lC), (_, kD, iD, lD), (sE, kE, _)] := clients | given none
    let A := application [(.external [1], [2])] (some 5)
    let psk : Proposal := .psk ⟨.external [1], .replicate K.S.Nh 3⟩
    let commit (m : Member K.S) signer ps path wire cache : Action (Committed K.S) := do
      m.commit K.S A cache (.member m.leaf) m.keys (← m.initSecret K.S []) ps path wire [8] signer
    let admit (c : Committed K.S) signer (new : List (KeyPackage × K.S.PrivateKey × K.S.PrivateKey)) := do
      let w ← welcome K.S c (← describe c.member signer) c.joiners fun i => K.encap [6, .ofNat 8 i]
      new.mapM fun (k, init, leaf) => (join K.S A k init leaf w none : Action _)
    let a ← create K.S [5] [] kA.fields.leaf_node lA (stretch _ [4])
    let c₁ ← commit a sA [.proposal (.add kB), .proposal psk, .proposal (.add kC)] none 1 []
    let [b, c] ← admit c₁ sA [(kB, iB, lB), (kC, iC, lC)] | given none
    let content := ⟨c.context.group_id, c.context.epoch, .member c.leaf, [], .proposal (.remove 0)⟩
    let cached ← b.receive K.S ⟨1, content, ← signContent K.S sC 1 content c.context, none⟩
    let c₂ ← commit b sB [.reference cached.1, .proposal (.add kD)] (pathInput K kB sB 20) 2 [cached]
    let second := c₂.member :: (← deliver A [cached] b c₂ [c₁.member, c]) ++ (← admit c₂ sB [(kD, iD, lD)])
    let c₃ ← joinExternally K.S A (← describe c₂.member sB) none (K.encap [5]) [psk] (pathInput K kE sE 30) [] sE
    let third ← deliver A [] none c₃ second
    let [b, c, d] := third | given none
    let c₄ ← commit c sC [] (pathInput K kC sC 40) 1 []
    let fourth := c₄.member :: (← deliver A [] c c₄ [b, d, c₃.member])
    return (← agree [c₁.member]) ++ (← agree second) ++ (← agree (c₃.member :: third)) ++ (← agree fourth)]

end Run.Rfc9420Second
