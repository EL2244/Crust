import Standards.Rfc9420.Kernel
import Standards.X690.Lemmas
import Theorems.Fips186.Ecdsa
import Theorems.Rfc8032
import Theorems.Rfc9180
import Theorems.Rfc9420.TreeHash
import Theorems.Rfc9846

/-! What a sender computes, a receiver accepts, and both arrive at the same secrets. -/
namespace Standards.Rfc9420
open Rfc8032 (ascii)
open Rfc9846 (uint32)

/-! ## What the primitives are to do -/

namespace Suite
variable (C : Suite)

class Correct : Prop extends kem : C.KEM.Correct, aead : C.AEAD.Correct where
  Deserialize_Serialize {sk pk} :
    C.KEM.pk sk = some pk → C.KEM.DeserializePublicKey (C.KEM.SerializePublicKey pk) = some pk
  pk_DeriveKeyPair {ikm h sk pk} : C.KEM.DeriveKeyPair ikm h = some (sk, pk) → C.KEM.pk sk = some pk

/-- The private key belongs to the public key. -/
def Pair (key : HPKEPublicKey) (sk : C.KEM.PrivateKey) : Prop :=
  ∃ pk, C.KEM.pk sk = some pk ∧ key = C.KEM.SerializePublicKey pk

/-- The signatures that the private key makes are valid under the public key. -/
def SignaturePair (key : SignaturePublicKey) (sk : C.Signature.PrivateKey) : Prop :=
  ∃ pk, C.signaturePublicKey key = some pk ∧
    ∀ r M h S, C.Signature.sign sk r M h = some (some S) → C.Signature.verify pk M S h

end Suite

variable {C : Suite} {d : Nat} {α β : Type}

/-- The procedure ends without an error and returns `a`. -/
def Signing.Returns (x : Signing α) (a : α) : Prop := x.run = some (some a)

@[simp] private theorem returns_pure {a b : α} : (pure a : Signing α).Returns b ↔ a = b := by
  simp [Signing.Returns, pure]
@[simp] private theorem returns_lift {x : Option α} {a} : (liftM x : Signing α).Returns a ↔ x = some a := by
  simp [Signing.Returns, liftM, monadLift, MonadLift.monadLift]
@[simp] private theorem returns_bind {x : Signing α} {f : α → Signing β} {b} :
    (x >>= f).Returns b ↔ ∃ a, x.Returns a ∧ (f a).Returns b := by
  obtain ⟨_ | _ | a⟩ := x <;> simp [Signing.Returns, bind]
instance : LawfulMonad Signing := .mk' _ (by rintro _ ⟨_ | _ | _⟩ <;> rfl) (by intros; rfl)
  (by rintro _ _ _ ⟨_ | _ | _⟩ _ _ <;> rfl)

private theorem returns_mapM {l : List α} {f : α → Signing β} {g : α → Option β} {r}
    (e : ∀ a b, (f a).Returns b ↔ g a = some b) : (l.mapM f).Returns r ↔ l.mapM g = some r := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => simp [-bind_pure_comp, e, ih, Option.bind_eq_some_iff]

@[simp] private theorem guard_eq_some {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

/-- Takes a successful run of a procedure apart. -/
local macro "unbind" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [Option.bind_eq_bind,
  Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.map_eq_map, Option.map_eq_some_iff,
  Option.dite_none_right_eq_some, guard_eq_some, returns_bind, returns_pure, returns_lift, Prod.exists, exists_const,
  exists_and_left, exists_eq_left, exists_eq_left'] $l)

private theorem decode_vector {n} (x : Vector Byte n) : decode (Vector Byte n) x = some x := decode_write rfl

/-! ## 5 Cryptographic objects -/

/-- 5.1.2. -/
theorem VerifyWithLabel_SignWithLabel {key sk} (p : C.SignaturePair key sk) {Label Content r S}
    (h : (SignWithLabel C sk Label Content r).Returns S) : VerifyWithLabel C key Label Content S = some () := by
  obtain ⟨pk, e, p⟩ := p
  unfold SignWithLabel at h; unbind at h
  obtain ⟨M, hM, h⟩ := h
  split at h
  · simp [VerifyWithLabel, *, p _ _ _ _ h]
  · simp at h

/-- 7.2. -/
theorem LeafNode.verify_sign {x y : LeafNode} {group_id leaf_index sk r} (p : C.SignaturePair x.signature_key sk)
    (h : (x.sign C group_id leaf_index sk r).Returns y) : LeafNodeTBS y group_id leaf_index >>=
      (VerifyWithLabel C y.signature_key (ascii "LeafNodeTBS") · y.signature) = some () := by
  unfold sign at h; unbind at h
  obtain ⟨_, e, _, h, rfl⟩ := h
  exact Option.bind_eq_some_iff.2 ⟨_, e, VerifyWithLabel_SignWithLabel p h⟩

/-- 10.1. -/
theorem KeyPackage.validate_sign {x y : KeyPackage} {context sk r} (p : C.SignaturePair x.leaf_node.signature_key sk)
    (h : (x.sign C sk r).Returns y) : y.validate C context = some () ↔ x.cipher_suite = context.cipher_suite ∧
      x.version = mls10 ∧ x.leaf_node.leaf_node_source = .key_package ∧ x.leaf_node.encryption_key ≠ x.init_key := by
  unfold sign at h; unbind at h
  obtain ⟨_, e, _, h, rfl⟩ := h
  simp only [KeyPackageTBS] at e
  simp [validate, KeyPackageTBS, e, VerifyWithLabel_SignWithLabel p h, Option.bind_eq_some_iff, and_assoc]

/-- 16.7: the keys in the leaves of a valid tree are distinct. -/
theorem keys_distinct {t : Tree d} {context} (h : t.validateLeaves C context = some ()) {L M x y}
    (hx : t.leafNode L = some x) (hy : t.leafNode M = some y) (ne : M ≠ L) :
    y.signature_key ≠ x.signature_key ∧ y.encryption_key ≠ x.encryption_key := by
  have all {l : List (Leaf d × LeafNode)} (h : l.forM (fun (L, x) => x.validate C context t L) = some ()) :
      ∀ z ∈ l, z.2.validate C context t z.1 = some () := by
    induction l with
    | nil => simp
    | cons z l ih =>
      obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h
      simpa using ⟨a, by simpa using ih b⟩
  have v := all h (L, x) (t.mem_members.2 hx)
  unfold LeafNode.validate at v; unbind at v
  obtain ⟨_, -, _, -, -, -, v⟩ := v
  have : y ∈ (t.members.filter (·.1 ≠ L)).map (·.2) := List.mem_map.2 ⟨(M, y), by simp [t.mem_members, hy, ne], rfl⟩
  split at v <;> unbind at v
  · obtain ⟨_, -, -, -, -, -, -, -, v⟩ := v; exact v y this
  · exact v.2.2.2 y this

variable [c : C.Correct]

private theorem setup_agree {key sk} (p : C.Pair key sk) {info r} :
    Rfc9180.Agree (C.SetupBaseS key info r) (C.SetupBaseR · sk info) := fun enc s h => by
  obtain ⟨pk, e, rfl⟩ := p
  simp only [Suite.SetupBaseS, decode_vector, Option.bind_eq_bind, Option.bind_some, c.Deserialize_Serialize e,
    Option.dite_none_right_eq_some] at h
  obtain ⟨l, h⟩ := h
  obtain ⟨R, h, m⟩ := Rfc9180.SetupBase_agree (c := c.kem) e l _ _ h
  refine ⟨R, ?_, m⟩
  simp only [Suite.SetupBaseR, decode_vector, Option.bind_eq_bind, Option.bind_some]
  split <;> simp_all

/-- 5.1.3. -/
theorem DecryptWithLabel_EncryptWithLabel {key sk} (p : C.Pair key sk) {Label Context Plaintext r x}
    (h : EncryptWithLabel C key Label Context Plaintext r = some x) :
    DecryptWithLabel C sk Label Context x.kem_output x.ciphertext = some Plaintext := by
  unfold EncryptWithLabel at h; unbind at h
  obtain ⟨info, e, _, _, h, rfl⟩ := h
  have := c.aead
  simpa [DecryptWithLabel, e] using Rfc9180.Open_Seal (setup_agree p) h

/-- 5.1: a derived key pair is a key pair. -/
theorem Suite.pair_DeriveKeyPair {ikm sk key} (h : C.DeriveKeyPair ikm = some (sk, key)) : C.Pair key sk := by
  unfold Suite.DeriveKeyPair at h
  split at h <;> unbind at h
  · obtain ⟨_, pk, h, rfl, rfl⟩ := h
    exact ⟨pk, c.pk_DeriveKeyPair h, rfl⟩
  · simp at h

/-- 8.3. -/
theorem externalInitR_externalInitS {secret sk key r kem_output init_secret}
    (p : externalKeyPair C secret = some (sk, key)) (h : externalInitS C key r = some (kem_output, init_secret)) :
    externalInitR C kem_output sk = some init_secret := by
  unfold externalInitS at h; unbind at h
  obtain ⟨_, s, e, _, h, rfl, rfl⟩ := h
  obtain ⟨R, e, m⟩ := setup_agree (Suite.pair_DeriveKeyPair p) _ _ e
  simp only [exportInitSecret, Rfc9180.Export_eq m] at h
  simpa [externalInitR, exportInitSecret, e] using h

/-! ## 6 Message framing -/

omit c in
/-- 6.1. -/
theorem verifySignature_sign {x : AuthenticatedContent} {context} {t : Tree d} {key sk r}
    (k : x.content.signatureKey context t = some key) (p : C.SignaturePair key sk)
    (h : (x.content.sign C x.wire_format context sk r).Returns x.auth.signature) :
    x.verifySignature C context t = some () := by
  unfold FramedContent.sign at h; unbind at h
  obtain ⟨_, e, h⟩ := h
  simp [AuthenticatedContent.verifySignature, k, e, VerifyWithLabel_SignWithLabel p h]

omit c in
/-- 6.2. -/
theorem PublicMessage.unprotect_protect {x context key m} {t : Tree d} (v : x.verifySignature C context t = some ())
    (h : protect C x context key = some m) (w : (write m).isSome) : m.unprotect C context t key = some x := by
  unfold protect at h; unbind at h
  obtain ⟨⟨e, -⟩, tag, h, rfl⟩ := h
  obtain ⟨_, _, _⟩ := x
  obtain rfl : _ = WireFormat.mls_public_message := e
  obtain ⟨T, w⟩ : ∃ T, write tag = some T := by
    by_contra! n
    simp [write, struct, Option.eq_none_iff_forall_ne_some.2 n] at w
  simp [unprotect, h, v, w]

/-- 6.3. -/
theorem PrivateMessage.unprotect_protect {x context s₁ s₂ generation padding guard m} {t : Tree d}
    (v : x.verifySignature C context t = some ()) (h : protect C x d s₁ s₂ generation padding guard = some m) :
    m.unprotect C context t s₁ s₂ = some x := by
  obtain ⟨_, ⟨group_id, epoch, ⟨sender_type, i⟩, data, content_type, select⟩, auth⟩ := x
  unfold protect at h; unbind at h
  obtain ⟨rfl, j, e, g, -, L, hL, key, nonce, keys, aad, haad, P, hP, ct, hct, k, hk, n, hn, A, hA, D, hD,
    e', he, rfl⟩ := h
  cases sender_type <;> cases e
  have v' := v
  unfold AuthenticatedContent.verifySignature at v'; unbind at v'
  obtain ⟨_, v', -⟩ := v'
  simp only [FramedContent.signatureKey] at v'; unbind at v'
  obtain ⟨M, y, v', -⟩ := v'
  obtain rfl : M = L := Place.index_injective (((t.member_eq_some).1 v').1.trans (Place.leaf_eq_some.1 hL).symm)
  simp [unprotect, *, c.Open_Seal he, c.Open_Seal hct, decode_write hD, decode_PrivateMessageContent.2 hP]

omit c

/-- 6.3.1: the reuse guard changes the first four bytes of the nonce, and nothing else. -/
theorem contentKeys_guard {s} {L : Leaf d} {type i j guard key nonce}
    (h : contentKeys C s L type ⟨i, j, .replicate 4 0⟩ = some (key, nonce)) :
    contentKeys C s L type ⟨i, j, guard⟩ =
      some (key, .ofFn fun n => if h : n.val < 4 then nonce[n] ^^^ guard[n.val] else nonce[n]) := by
  have xor {n} (x y : Vector Byte n) : x ^^^ y = Vector.zipWith (· ^^^ ·) x y := rfl
  unfold contentKeys at h ⊢
  cases type <;> unbind at h ⊢ <;> obtain ⟨a, ha, b, hb, s, hs, k, hk, n, hn, rfl, rfl⟩ := h <;>
    refine ⟨a, ha, b, hb, s, hs, k, hk, n, hn, rfl, Vector.ext fun i hi => ?_⟩ <;>
    simp only [xor] <;> simp [first, List.getElem_append] <;> split <;> simp

/-- 6.3.2. -/
theorem ciphertext_sample_eq (ciphertext : Bytes) : ciphertext_sample C ciphertext = ciphertext.take C.KDF.Nh := by
  unfold ciphertext_sample; split
  · rw [List.take_of_length_le (by omega)]
  · simp [first]

/-! ## 8 Key schedule -/

/-- 8.4: without PSKs the secret is the all-zero vector. -/
theorem psk_secret_nil : psk_secret C [] = some (zero C) := rfl

/-- 12.4. -/
theorem pathRequired_iff (list : Proposals) : list.pathRequired ↔
    list = [] ∨ ∃ p ∈ list, p.2.proposal_type ∉ [ProposalType.add, .psk, .reinit] := by
  have e (t : ProposalType) : t ∈ Proposals.pathRequiredTypes ↔ t ∉ [ProposalType.add, .psk, .reinit] := by
    cases t <;> decide
  have (b : Bool) : list.foldl (fun r p => r || decide (p.2.proposal_type ∈ Proposals.pathRequiredTypes)) b ↔
      b ∨ ∃ p ∈ list, p.2.proposal_type ∈ Proposals.pathRequiredTypes := by
    induction list generalizing b with
    | nil => simp
    | cons _ _ ih => simp [ih, or_assoc]
  simp only [← e]
  simp [Proposals.pathRequired, this]

/-! ## 7.4 to 7.6 Update paths -/

private theorem mapM_eq_some {l : List α} {f : α → Option β} {r} : l.mapM f = some r ↔ l.map f = r.map some := by
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons a l ih => cases r <;> simp [Option.bind_eq_some_iff, ih]

private theorem mapM_zipIdx {l : List α} {f : α × Nat → Option β} {r} : l.zipIdx.mapM f = some r ↔
    r.length = l.length ∧ ∀ i x y, l[i]? = some x → r[i]? = some y → f (x, i) = some y := by
  rw [mapM_eq_some, List.ext_getElem?_iff]
  simp only [List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  refine ⟨fun h => ⟨?_, fun i x y a b => by simpa [a, b] using h i⟩, fun ⟨e, h⟩ i => ?_⟩
  · have a := h l.length; have b := h r.length
    simp at a b; omega
  · by_cases c : i < l.length
    · simp [c, e, h i l[i] r[i] (by simp) (by simp)]
    · simp [Nat.le_of_not_lt c, e]

/-- 7.4: a member who learns a path secret derives the later ones. -/
theorem path_secret_add {s s' : Bytes} {n} (h : path_secret C s n = some s') (m) :
    path_secret C s' m = path_secret C s (n + m) := by
  induction m with
  | zero => exact h.symm
  | succ m ih => simp only [path_secret, ih, Nat.add_eq]

private theorem dropWhile_eq_drop {l : List α} {p : α → Prop} [DecidablePred p] {n}
    (h : l.findIdx? (p ·) = some n) : l.dropWhile (¬p ·) = l.drop n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    by_cases c : p a <;>
      simp only [List.findIdx?_cons, c, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at h
    · cases h; simp [c]
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa [c] using ih hm

section
variable {t t' : Tree d} {sender : Leaf d} {template leaf_node group_id sk s₀ r₁ r₂ fresh added context random nodes}
  (update : (updateDirectPath C t sender template group_id sk s₀ r₁ r₂).Returns (t', leaf_node, fresh))
  (encrypt : encryptPathSecrets C t' sender added context s₀ random = some nodes)

include update in
private theorem update_spec : ∃ pairs : List (C.KEM.PrivateKey × HPKEPublicKey), fresh.tail = pairs.map Prod.swap ∧
    pairs.length = (t.filteredDirectPath sender).length ∧
    (∀ i p, pairs[i]? = some p → path_secret C s₀ i >>= nodeKeyPair C = some p) ∧
    ∀ nodes : List UpdatePathNode, nodes.map (·.encryption_key) = pairs.map (·.2) →
      mergeUpdatePath C t sender ⟨leaf_node, nodes⟩ = some t' := by
  unfold updateDirectPath LeafNode.sign at update; unbind at update
  obtain ⟨pairs, hp, s, ph, hs, _, _, -, _, ⟨_, -, _, -, rfl⟩, rfl, rfl, rfl⟩ := update
  rw [returns_mapM (g := fun n => path_secret C s₀ n >>= nodeKeyPair C) (by simp [Option.bind_eq_some_iff]),
    mapM_eq_some] at hp
  have length := congrArg List.length hp
  refine ⟨pairs, rfl, by simpa using length.symm, fun i p h => ?_, fun nodes e => ?_⟩
  · have := congrArg (·[i]?) hp
    have lt := (List.getElem?_eq_some_iff.1 h).1
    simp at length
    simpa [h, show i < (t.filteredDirectPath sender).length by omega] using this
  · simp [mergeUpdatePath, e, hs, LeafNode.parent_hash]

include update encrypt

private theorem path_spec : mergeUpdatePath C t sender ⟨leaf_node, nodes⟩ = some t' ∧
    ∃ pairs : List (C.KEM.PrivateKey × HPKEPublicKey), fresh.tail = pairs.map Prod.swap ∧
    pairs.length = (t'.filteredDirectPath sender).length ∧ ∀ i x p, (t'.filteredDirectPath sender)[i]? = some x →
      pairs[i]? = some p → path_secret C s₀ i >>= nodeKeyPair C = some p ∧ t'.encryption_key ⟨x.node⟩ = some p.2 := by
  obtain ⟨pairs, a, length, derived, merge⟩ := update_spec update
  have m := merge (pairs.map fun p => ⟨p.2, []⟩) (by simp)
  have keys := encryption_key_merge m
  rw [← filteredDirectPath_merge m] at keys length
  have key (i : Nat) (x : Step d) (p : _ × HPKEPublicKey) (hx : (t'.filteredDirectPath sender)[i]? = some x)
      (hp : pairs[i]? = some p) : t'.encryption_key ⟨x.node⟩ = some p.2 := by simpa [hx, hp] using congrArg (·[i]?) keys
  refine ⟨merge _ ?_, pairs, a, length, fun i x p hx hp => ⟨derived i p hp, key i x p hx hp⟩⟩
  obtain ⟨l, e⟩ := mapM_zipIdx.1 encrypt
  refine List.ext_getElem (by simp [l, length]) fun i h₁ h₂ => ?_
  simp only [List.length_map] at h₁ h₂
  have e := e i (t'.filteredDirectPath sender)[i] nodes[i] (by simp) (by simp)
  unbind at e
  obtain ⟨_, -, _, -, k, hk, e⟩ := e
  have := key i (t'.filteredDirectPath sender)[i] pairs[i] (by simp) (by simp)
  simp_all [← e]

/-- 7.5: the recipient's copy of the tree is aligned to the sender's. -/
theorem mergeUpdatePath_updateDirectPath : mergeUpdatePath C t sender ⟨leaf_node, nodes⟩ = some t' :=
  (path_spec update encrypt).1

/-- 7.5: a recipient under the copath child of node `n` obtains the sender's private keys from that node on and the
commit secret, exactly if it has the private key for a node in the resolution. -/
theorem decryptPathSecrets_eq [C.Correct] {recipient : Leaf d} {keys : PrivateKeys C} {n x commit_secret}
    (pairs : ∀ p ∈ keys, C.Pair p.1 p.2) (hx : (t'.filteredDirectPath sender)[n]? = some x)
    (under : (t'.filteredDirectPath sender).findIdx? (recipient ∈ ·.copathChild.leaves) = some n)
    (last : path_secret C s₀ (t'.filteredDirectPath sender).length = some commit_secret) :
    decryptPathSecrets C t' sender recipient added context ⟨leaf_node, nodes⟩ keys =
      if ∃ key ∈ (recipients t' added x).getD [], (keys.lookup key).isSome then some (fresh.tail.drop n, commit_secret)
      else none := by
  obtain ⟨-, ps, tail, length, spec⟩ := path_spec update encrypt
  obtain ⟨l, e⟩ := mapM_zipIdx.1 encrypt
  generalize hF : t'.filteredDirectPath sender = F at *
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have each i (h : i < F.length) : ∃ R, recipients t' added F[i] = some R ∧
      nodes[i].encrypted_path_secret.length = R.length ∧ ∀ m key c, R[m]? = some key →
        nodes[i].encrypted_path_secret[m]? = some c → ∃ G s, write context = some G ∧ path_secret C s₀ i = some s ∧
          EncryptWithLabel C key (ascii "UpdatePathNode") G s (random i m) = some c := by
    have e := e i F[i] nodes[i] (by simp) (by simp)
    unbind at e
    obtain ⟨R, hR, cs, hc, _, -, e⟩ := e
    obtain ⟨a, b⟩ := mapM_zipIdx.1 hc
    refine ⟨R, hR, by simp [← e, a], fun m key c h₁ h₂ => ?_⟩
    have := b m key c h₁ (by simpa [← e] using h₂)
    unbind at this
    obtain ⟨G, a, s, b, c⟩ := this
    exact ⟨G, s, a, b, c⟩
  have counts : (forIn (F.zip nodes) PUnit.unit fun x _ => do
      guard (x.2.encrypted_path_secret.length = (← recipients t' added x.1).length)
      pure (ForInStep.yield PUnit.unit) : Option _) = some PUnit.unit := by
    have (z) (hz : z ∈ F.zip nodes) : ∃ R, recipients t' added z.1 = some R ∧
        z.2.encrypted_path_secret.length = R.length := by
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hz
      obtain ⟨R, a, b, -⟩ := each i (by simp at h; omega)
      exact ⟨R, by simpa using a, by simpa using b⟩
    generalize F.zip nodes = Z at this
    induction Z with
    | nil => rfl
    | cons z Z ih =>
      obtain ⟨R, a, b⟩ := this z (by simp)
      simpa [a, b] using ih fun z hz => this z (by simp [hz])
  have drop : (F.zip nodes).dropWhile (recipient ∉ ·.1.copathChild.leaves) = (F.zip nodes).drop n := by
    rw [← List.map_fst_zip (l₁ := F) (l₂ := nodes) (by omega), List.findIdx?_map] at under
    exact dropWhile_eq_drop under
  have derive s (hs : path_secret C s₀ n = some s) :
      derivePrivateKeys C t' (F.drop n) s = some (fresh.tail.drop n, commit_secret) := by
    have : (F.drop n).zipIdx.mapM (fun (x, i) => do
        let (node_priv, node_pub) ← nodeKeyPair C (← path_secret C s i)
        guard (t'.encryption_key ⟨x.node⟩ = some node_pub)
        return (node_pub, node_priv)) = some (fresh.tail.drop n) := by
      refine mapM_zipIdx.2 ⟨by simp [tail, length], fun i x y hx hy => ?_⟩
      simp only [tail, List.getElem?_drop, List.getElem?_map, Option.map_eq_some_iff] at hx hy
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨a, b⟩ := spec _ _ _ hx hp
      unbind at a
      obtain ⟨_, a, c⟩ := a
      simp [path_secret_add hs, a, b, c, Prod.swap]
    unfold derivePrivateKeys
    rw [this, path_secret_add hs, List.length_drop, show n + (F.length - n) = F.length by omega, last]
    rfl
  obtain ⟨R, hR, len, enc⟩ := each n lt
  have fst : ((F.zip nodes).drop n).map (·.1) = F.drop n := by rw [List.map_drop, List.map_fst_zip (by omega)]
  have head : ((F.zip nodes).drop n).head? = some (F[n], nodes[n]) := by simp [List.getElem?_zip_eq_some]
  simp only [Option.bind_eq_bind] at counts
  simp only [decryptPathSecrets, hF, counts, drop, head, fst, hR, Option.bind_eq_bind, Option.bind_some,
    Option.getD_some]
  cases found : (R.zip nodes[n].encrypted_path_secret).findSome? fun (key, c) => (·, c) <$> keys.lookup key with
  | none =>
    split; swap; · rfl
    obtain ⟨key, hk, some⟩ := ‹∃ _, _›
    obtain ⟨m, h, rfl⟩ := List.getElem_of_mem hk
    have := List.findSome?_eq_none_iff.1 found (R[m], nodes[n].encrypted_path_secret[m])
      (List.mem_iff_getElem.2 ⟨m, by simp; omega, by simp⟩)
    simp [Option.map_eq_none_iff.1 this] at some
  | some p =>
    obtain ⟨⟨key, c⟩, hz, hp⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨priv, look, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hz
    obtain ⟨G, s, hG, hs, hc⟩ := enc m key c (List.getElem?_zip_eq_some.1 hm).1 (List.getElem?_zip_eq_some.1 hm).2
    have pair : C.Pair key priv := pairs (key, priv) (by
      obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 look; simp)
    have : ∃ key ∈ R, (keys.lookup key).isSome := ⟨key, (List.of_mem_zip hz).1, by simp [look]⟩
    simp only [this, ↓reduceIte]
    simp [hG, DecryptWithLabel_EncryptWithLabel pair hc, derive s hs]

end

/-! ## 12.4 Commit -/

private theorem nextEpoch_spec {old : Group} {t : Tree d} {extensions w content signature a b psk}
    {context joiner secrets tag}
    (h : nextEpoch C old t extensions w content signature a b psk = some (context, joiner, secrets, tag)) :
    (context.group_id = old.context.group_id ∧ context.cipher_suite = old.context.cipher_suite ∧
      context.epoch.toNat = old.context.epoch.toNat + 1 ∧
      (treeHash C t .root).map (·.toList) = some context.tree_hash ∧ t.validateLeaves C context = some ()) ∧
    epoch_secret C joiner psk context >>= deriveSecrets C = some secrets ∧
    confirmation_tag C secrets.confirmation_key context = some tag := by
  unfold nextEpoch provisionalContext uint at h; unbind at h
  obtain ⟨_, ⟨_, ⟨_, rfl⟩, _, hash, rfl⟩, _, valid, _, -, _, -, _, e, _, s, _, c, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨⟨rfl, rfl, by simp, by simp [hash], valid⟩, by simp [e, s], c⟩

/-- 8.1: the general rules for the GroupContext. 12.2: the leaves of the new tree are valid. -/
theorem processCommit_context {old new : Member C} {x received operation psks}
    (h : processCommit C old x received operation psks = some new) :
    new.context.group_id = old.context.group_id ∧ new.context.cipher_suite = old.context.cipher_suite ∧
    new.context.epoch.toNat = old.context.epoch.toNat + 1 ∧
    (treeHash C new.ratchet_tree.tree .root).map (·.toList) = some new.context.tree_hash ∧
    new.ratchet_tree.tree.validateLeaves C new.context = some () := by
  unfold processCommit at h
  split at h; swap; · cases h
  unbind at h
  obtain ⟨-, _, -, _, -, -, _, _, _, -, _, -, -, _, _, _, -, _, -, _, -, _, _, _, _, next, -, _, -, rfl⟩ := h
  exact (nextEpoch_spec next).1

/-- The init secret of the sender is that of the last epoch, or comes from the external public key of the group. -/
def SenderInit (old : EpochSecrets C) (list : Proposals) (init_secret : C.Secret) : Prop :=
  match list.ofType .external_init with
  | [] => init_secret = old.init_secret
  | (_, x) :: _ => ∃ sk key r, externalKeyPair C old.external_secret = some (sk, key) ∧
    externalInitS C key r = some (x.kem_output, init_secret)

private theorem path_agree [C.Correct] {old : Member C} {list} {t t₁ t₂ : Tree d} {extensions L added random}
    {leaf_node path fresh₁ fresh₂ s₀ secret₁ secret₂} (pairs : ∀ p ∈ old.keys, C.Pair p.1 p.2)
    (create : (createPath C old.context list t extensions L added random leaf_node).Returns (t₁, path, fresh₁, s₀))
    (secret : commit_secret C t₁ L s₀ = some secret₁)
    (process : processPath C old list t extensions L added path = some (t₂, fresh₂, secret₂)) :
    t₂ = t₁ ∧ secret₂ = secret₁ ∧ fresh₂ <:+ fresh₁ := by
  rcases leaf_node with _ | ⟨_, _⟩ <;> unfold createPath at create <;> unbind at create
  · obtain ⟨-, rfl, rfl, rfl, rfl⟩ := create
    unfold processPath at process; unbind at process
    obtain ⟨-, rfl, rfl, rfl⟩ := process
    cases secret; simp
  obtain ⟨s, -, _, _, _, update, P, hP, _, encrypt, rfl, rfl, rfl, rfl⟩ := create
  unfold processPath at process; unbind at process
  obtain ⟨-, -, _, merge, P', hP', me, _, -, _, _, decrypt, rfl, rfl, rfl⟩ := process
  obtain rfl := Option.some.inj (merge.symm.trans (mergeUpdatePath_updateDirectPath update encrypt))
  obtain rfl := Option.some.inj (hP'.symm.trans hP)
  rename_i t₂ _ _ _
  have ⟨n, hn⟩ : ∃ n, (t₂.filteredDirectPath L).findIdx? (me ∈ ·.copathChild.leaves) = some n := by
    refine Option.ne_none_iff_exists'.1 fun none => ?_
    unfold decryptPathSecrets at decrypt; unbind at decrypt
    obtain ⟨-, -, x, node, head, -⟩ := decrypt
    have := List.mem_of_mem_head? head
    have a := head ▸ List.head?_dropWhile_not ..
    simp [List.findIdx?_eq_none_iff.1 none x (List.of_mem_zip ((List.dropWhile_sublist _).subset this)).1] at a
  rw [decryptPathSecrets_eq update encrypt pairs
    (List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.1 hn).1) hn secret] at decrypt
  split at decrypt <;> cases decrypt
  exact ⟨rfl, rfl, (List.drop_suffix ..).trans (List.tail_suffix _)⟩

/-- 12.4: a member who accepts a Commit arrives at the state and the secrets of its sender. -/
theorem processCommit_createCommit [C.Correct] {old new sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added} (pairs : ∀ p ∈ old.keys, C.Pair p.1 p.2)
    (init : ∀ list ∈ resolve C old.context.epoch sender received proposals, SenderInit old.secrets list init_secret)
    (create : (createCommit C old.toGroup keys init_secret sender sk proposals received operation psks leaf_node
      wire_format data now random).Returns (x, sent, added))
    (process : processCommit C old x received operation psks = some new) :
    new.toGroup = sent.toGroup ∧ new.secrets = sent.secrets := by
  unfold createCommit at create; unbind at create
  obtain ⟨-, list, hl, _, -, t, e, a, ha, ⟨⟨t⟩, L⟩, hL, t₁, path, fresh, s₀, cp, -, secret, cs, psk, hp, signature, -,
    context, joiner, secrets, tag, next, interim, hi, _, -, _, -, rfl, rfl, rfl⟩ := create
  simp only [processCommit, hl, ha, hL, hp, Option.bind_eq_bind, Option.bind_some] at process
  unbind at process
  obtain ⟨-, _, -, -, -, t₂, _, _, pp, init', hinit, _, _, _, _, next', -, _, hi', rfl⟩ := process
  obtain ⟨rfl, rfl, -⟩ := path_agree pairs cp cs pp
  obtain rfl : init' = init_secret := by
    have := init list hl
    unfold SenderInit at this; unfold initSecret at hinit
    split at this <;> rename_i h <;> rw [h] at hinit
    · simp_all
    · obtain ⟨_, _, _, a, b⟩ := this
      simpa [a, externalInitR_externalInitS a b] using hinit.symm
  cases next'.symm.trans next
  cases hi'.symm.trans hi
  exact ⟨rfl, rfl⟩

private theorem pairs_derive [C.Correct] {t : Tree d} {path secret keys next}
    (h : derivePrivateKeys C t path secret = some (keys, next)) : ∀ p ∈ keys, C.Pair p.1 p.2 := fun p hp => by
  unfold derivePrivateKeys at h; unbind at h
  obtain ⟨_, h, _, -, rfl, -⟩ := h
  obtain ⟨_, -, e⟩ := List.mem_map.1 (mapM_eq_some.1 h ▸ List.mem_map_of_mem hp : some p ∈ _)
  unfold nodeKeyPair at e; unbind at e
  obtain ⟨_, -, _, _, ⟨_, -, e⟩, -, rfl⟩ := e
  exact Suite.pair_DeriveKeyPair e

/-- 4.2: the keys that a member keeps remain key pairs. -/
theorem pairs_processCommit [C.Correct] {old new : Member C} {x received operation psks}
    (pairs : ∀ p ∈ old.keys, C.Pair p.1 p.2) (h : processCommit C old x received operation psks = some new) :
    ∀ p ∈ new.keys, C.Pair p.1 p.2 := by
  unfold processCommit at h
  split at h; swap; · cases h
  unbind at h
  obtain ⟨-, _, -, _, -, -, _, _, _, -, _, -, -, _, _, _, path, _, -, _, -, _, _, _, _, -, -, _, -, rfl⟩ := h
  refine fun p hp => List.forall_mem_append.2 ⟨?_, pairs⟩ p (List.mem_filter.1 hp).1
  unfold processPath decryptPathSecrets at path
  split at path <;> unbind at path
  · obtain ⟨-, -, _, -, _, -, _, _, -, _, _, ⟨_, -, _, _, -, _, -, _, _, -, _, -, _, -, h⟩, -, rfl, -⟩ := path
    exact pairs_derive h
  · obtain ⟨-, -, rfl, -⟩ := path; simp

/-- 7.5: a member keeps only the private keys for public keys in the new tree. -/
theorem keys_processCommit {old new : Member C} {x received operation psks}
    (h : processCommit C old x received operation psks = some new) :
    ∀ p ∈ new.keys, ∃ y, new.ratchet_tree.tree.encryption_key y = some p.1 := by
  unfold processCommit at h
  split at h; swap; · cases h
  unbind at h
  obtain ⟨-, _, -, _, -, -, _, _, _, -, _, -, -, _, _, _, -, _, -, _, -, _, _, _, _, -, -, _, -, rfl⟩ := h
  exact fun p hp => (of_decide_eq_true (List.mem_filter.1 hp).2).imp fun _ h => h.2

/-- 11.2, 11.3, 12.4.1: the identifier for an epoch is valid in its operation and refers to the PSK of that epoch, and
a new group with the parameters that the text prescribes continues the old one. -/
theorem resumptionID_spec {old new : Group} {usage nonce id psk external x s}
    (h : resumptionID C old.context usage nonce = some id) (epoch : new.context.epoch = 1) :
    Proposal.validate C new usage s ⟨.psk, ⟨id⟩⟩ = some () ∧ PSKs.of external [(old.context, psk)] id = some psk ∧
    (usage = .reinit → x = ⟨new.context.group_id, mls10, new.context.cipher_suite, new.context.extensions⟩ →
      (continued [id]).forM (verifyContinuation [⟨old.context, some x⟩] new.context) = some ()) ∧
    (usage = .branch → new.context.cipher_suite = old.context.cipher_suite →
      (continued [id]).forM (verifyContinuation [⟨old.context, none⟩] new.context) = some ()) := by
  unfold resumptionID at h; unbind at h
  obtain ⟨_, -, rfl⟩ := h
  refine ⟨by simp [Proposal.validate, PreSharedKeyID.usage], by simp [PSKs.of], ?_, ?_⟩ <;> rintro rfl e <;>
    simp [continued, verifyContinuation, e, epoch, ResumptionPSKUsage.reinit, ResumptionPSKUsage.branch]

/-- 13.5: no value is that of a cipher suite or a type in this document, and none is read as a proposal type or a
credential type. -/
theorem GREASE_unassigned : GREASE.all fun v => 7 < v ∧ v < 0xF000 ∧ (write v >>= decode ProposalType) = none ∧
    (write v >>= decode CredentialType) = none := by decide +kernel

/-- 17.2 to 17.5: the values with a name in a registry are the encodings of the types, or the default types. -/
theorem registry_named (v : BitVec 16) :
    (wireFormatRegistry v = .named ↔ ∃ t : WireFormat, write t = write v) ∧
    (extensionTypeRegistry v = .named ↔ v ∈ defaultExtensions) ∧
    (proposalTypeRegistry v = .named ↔ ∃ t : ProposalType, write t = write v) ∧
    (credentialTypeRegistry v = .named ↔ ∃ t : CredentialType, write t = write v) := by
  have named (last grease) : registry last grease v = .named ↔ v ≠ 0 ∧ v ≤ last := by grind [registry]
  have value {T} [Syntax T] (l : List (T × BitVec 16)) (h : ∀ t, ∃ p ∈ l, p.1 = t) (e : ∀ p ∈ l, write p.1 = write p.2) :
      (∃ t : T, write t = write v) ↔ v ∈ l.map (·.2) := by
    simp only [List.mem_map]
    refine ⟨fun ⟨t, w⟩ => ?_, fun ⟨p, m, w⟩ => ⟨p.1, w ▸ e p m⟩⟩
    obtain ⟨p, m, rfl⟩ := h t
    exact ⟨p, m, write_injective rfl (w.symm.trans (e p m))⟩
  rw [value [(.mls_public_message, 1), (.mls_private_message, 2), (.mls_welcome, 3), (.mls_group_info, 4),
      (.mls_key_package, 5)] (by intro t; cases t <;> simp) (by decide +kernel),
    value [(.add, 1), (.update, 2), (.remove, 3), (.psk, 4), (.reinit, 5), (.external_init, 6),
      (.group_context_extensions, 7)] (by intro t; cases t <;> simp) (by decide +kernel),
    value [(.basic, 1), (.x509, 2)] (by intro t; cases t <;> simp) (by decide +kernel)]
  simp only [wireFormatRegistry, extensionTypeRegistry, proposalTypeRegistry, credentialTypeRegistry, named]
  simp [defaultExtensions, ExtensionType.application_id, ExtensionType.ratchet_tree,
    ExtensionType.required_capabilities, ExtensionType.external_pub, ExtensionType.external_senders]
  bv_omega

/-! ## 12.4.3 Adding members to the group -/

/-- 12.4.3: the signature on a GroupInfo is valid. -/
theorem verify_createGroupInfo {m : Member C} {extensions sk r key x} (p : C.SignaturePair key sk)
    (h : (createGroupInfo C m extensions sk r).Returns x) : x.group_context = m.context ∧ x.signer = m.leaf_index ∧
      GroupInfoTBS x >>= (VerifyWithLabel C key (ascii "GroupInfoTBS") · x.signature) = some () := by
  unfold createGroupInfo at h; unbind at h
  obtain ⟨_, -, _, e, _, h, rfl⟩ := h
  exact ⟨rfl, rfl, Option.bind_eq_some_iff.2 ⟨_, e, VerifyWithLabel_SignWithLabel p h⟩⟩

/-- 12.4.3.1: each new member decrypts its secrets and the GroupInfo. -/
theorem decrypt_createWelcome [c : C.Correct] {info secret new random w key_package group_secrets sk psk} {psks : PSKs}
    (h : createWelcome C info secret new random = some w) (member : (key_package, group_secrets) ∈ new)
    (distinct : (new.map (·.1.ref C)).Nodup) (suite : key_package.cipher_suite = C.value)
    (p : C.Pair key_package.init_key sk)
    (e₁ : psks.secret C group_secrets.psks = some psk)
    (e₂ : welcome_secret C group_secrets.joiner_secret psk = some secret) :
    w.decrypt C key_package sk psks = some (group_secrets, info) := by
  unfold createWelcome at h; unbind at h
  obtain ⟨k, hk, n, hn, I, hI, ct, hct, secrets, hs, rfl⟩ := h
  obtain ⟨l, hs⟩ := mapM_zipIdx.1 hs
  have each i (h : i < new.length) := hs i new[i] secrets[i] (by simp) (by simp)
  obtain ⟨m, hm, em⟩ := List.getElem_of_mem member
  have := each m hm
  rw [em] at this; unbind at this
  obtain ⟨ref, href, G, hG, y, hy, es⟩ := this
  have found : secrets.find? (·.new_member = ref) = some ⟨ref, y⟩ := by
    refine List.find?_eq_some_iff_getElem.2 ⟨by simp, m, by omega, es.symm, fun j hj => ?_⟩
    have := each j (by omega)
    unbind at this
    obtain ⟨ref', href', _, -, _, -, es'⟩ := this
    have := List.pairwise_iff_getElem.1 distinct j m (by simp; omega) (by simpa) hj
    simp_all [← es']
  simp [Welcome.decrypt, href, found, suite, e₁, e₂, hk, hn, DecryptWithLabel_EncryptWithLabel p hy, decode_write hG,
    c.Open_Seal hct, decode_write hI]

/-- 12.4.1: one Welcome message for all new members covers them. -/
theorem permittedWelcomes_createWelcome {info secret new random w} (h : createWelcome C info secret new random = some w) :
    PermittedWelcomes C [w] (new.map (·.1)) := by
  unfold createWelcome at h; unbind at h
  obtain ⟨k, hk, n, hn, I, hI, ct, hct, secrets, hs, rfl⟩ := h
  obtain ⟨l, hs⟩ := mapM_zipIdx.1 hs
  simp only [PermittedWelcomes, decide_eq_true_eq, List.forall_mem_map, List.mem_singleton, exists_eq_left]
  intro x member
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem member
  have := hs m new[m] secrets[m] (by simp) (by simp)
  unbind at this
  obtain ⟨ref, href, G, hG, y, hy, es⟩ := this
  exact ⟨secrets[m], List.getElem_mem _, by simp [href, ← es]⟩

/-- 12.4.3.1: a new member who accepts the Welcome arrives at the state and the secrets of the sender of the Commit. -/
theorem processWelcome_createCommit {old : Group} {new sent : Member C} {keys init_secret sender sk proposals received}
    {operation psks leaf_node wire_format data now random x added extensions sk' r info} {w : Welcome}
    {key_package group_secrets init_priv leaf_priv fetched groups}
    (create : (createCommit C old keys init_secret sender sk proposals received operation psks leaf_node
      wire_format data now random).Returns (x, sent, added))
    (signed : (createGroupInfo C sent extensions sk' r).Returns info) (member : (key_package, group_secrets) ∈ added)
    (decrypt : w.decrypt C key_package init_priv psks = some (group_secrets, info))
    (process : processWelcome C w key_package init_priv leaf_priv psks fetched groups = some new) :
    new.context = sent.context ∧ new.interim_transcript_hash = sent.interim_transcript_hash ∧
    new.secrets = sent.secrets ∧ (treeHash C new.ratchet_tree.tree .root).map (·.toList) =
      (treeHash C sent.ratchet_tree.tree .root).map (·.toList) := by
  unfold createCommit at create; unbind at create
  obtain ⟨-, list, -, _, -, t, e, a, -, ⟨⟨t⟩, L⟩, -, t₁, path, fresh, s₀, -, -, secret, -, psk, hp, signature, -,
    context, joiner, secrets, tag, next, interim, hi, _, hg, _, -, rfl, rfl, rfl⟩ := create
  obtain ⟨⟨-, -, -, hash, -⟩, derived, htag⟩ := nextEpoch_spec next
  have : some (key_package, group_secrets) ∈ _ := mapM_eq_some.1 hg ▸ List.mem_map_of_mem member
  obtain ⟨_, -, this⟩ := List.mem_map.1 this
  unfold createGroupInfo at signed; unbind at signed this
  obtain ⟨_, -, _, -, -, rfl⟩ := this
  obtain ⟨_, htag', _, -, _, -, rfl⟩ := signed
  cases htag'.symm.trans htag
  simp only [processWelcome, decrypt, hp, GroupInfo.verify, verifyTree, hi, Option.bind_eq_bind, Option.bind_some]
    at process
  unbind at process
  obtain ⟨-, _, ⟨_, -, _, _, -, _, -, _, -, -, _, ⟨_, hash', e, -⟩, rfl⟩, _, -, _, _, -, _, -, _, e₁, _, e₂, _, -, -, _, -,
    _, -, rfl⟩ := process
  simp_all

/-! ## Limits and cipher suites -/

private theorem length_struct_le {x X : Bytes} (h : write x = some X) :
    X.length ≤ 4 + x.length ∧ x.length < 2 ^ 30 := by
  refine ⟨?_, (write_opaque_isSome x).1 (by simp [h])⟩
  simp only [write, struct, List.mapM_cons, List.mapM_nil, id] at h; unbind at h
  obtain ⟨_, ⟨Y, h, rfl⟩, rfl⟩ := h
  have := (length_WriteVarint h).1
  simp at this ⊢; omega

/-- 8: the function is defined for all arguments that `KDFLabel` and the KDF have room for. -/
theorem ExpandWithLabel_isSome (room : 2 ^ 32 ≤ C.KDF.max_info) (Secret Label Context Length) :
    (ExpandWithLabel C Secret Label Context Length).isSome ↔
      Secret.length = C.KDF.Nh ∧ 8 + Label.length < 2 ^ 30 ∧ Context.length < 2 ^ 30 ∧ Length ≤ C.KDF.max_L := by
  have := C.KDF.max_L_lt
  have l : (ascii "MLS 1.0 " ++ Label).length = 8 + Label.length := by simp
  simp only [Option.isSome_iff_exists, ExpandWithLabel, KDFLabel, Suite.Expand, uint, struct, List.mapM_cons,
    List.mapM_nil, id]
  unbind at ⊢
  constructor
  · rintro ⟨_, _, ⟨_, _, _, ⟨_, -, _, ⟨_, a, _, ⟨_, b, rfl⟩, rfl⟩, rfl⟩, rfl⟩, s, e, h, -⟩
    have e : some s.toList = some Secret := write_decode e
    exact ⟨by cases e; simp, l ▸ (length_struct_le a).2, (length_struct_le b).2, h.2⟩
  · rintro ⟨s, a, b, c⟩
    obtain ⟨A, a⟩ := Option.isSome_iff_exists.1 ((write_opaque_isSome _).2 (l ▸ a))
    obtain ⟨B, b⟩ := Option.isSome_iff_exists.1 ((write_opaque_isSome _).2 b)
    have := length_struct_le a; have := length_struct_le b
    exact ⟨_, _, ⟨_, ⟨by omega, rfl⟩, _, ⟨_, rfl, _, ⟨_, a, _, ⟨_, b, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      ⟨Secret.toArray, by simpa⟩, decode_write rfl, ⟨by simp; omega, c⟩, rfl⟩

/-- Table 7. -/
def suites (e : Rfc8032.Equation) : List Suite := [MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 e,
  MLS_128_DHKEMP256_AES128GCM_SHA256_P256, MLS_128_DHKEMX25519_CHACHA20POLY1305_SHA256_Ed25519 e,
  MLS_256_DHKEMX448_AES256GCM_SHA512_Ed448 e, MLS_256_DHKEMP521_AES256GCM_SHA512_P521,
  MLS_256_DHKEMX448_CHACHA20POLY1305_SHA512_Ed448 e, MLS_256_DHKEMP384_AES256GCM_SHA384_P384]

theorem table7 (e) : (suites e).map (fun C => (C.value, C.KEM.kem_id, C.KDF.kdf_id, C.AEAD.aead_id, 8 * C.hash.L,
    C.Signature.value)) = [(0x0001, 0x0020, 0x0001, 0x0001, 256, 0x0807), (0x0002, 0x0010, 0x0001, 0x0001, 256, 0x0403),
    (0x0003, 0x0020, 0x0001, 0x0003, 256, 0x0807), (0x0004, 0x0021, 0x0003, 0x0002, 512, 0x0808),
    (0x0005, 0x0012, 0x0003, 0x0002, 512, 0x0603), (0x0006, 0x0021, 0x0003, 0x0003, 512, 0x0808),
    (0x0007, 0x0011, 0x0002, 0x0002, 384, 0x0503)] := rfl

/-- 5.1: the limits of the primitives are far above the lengths of vectors, and nonces have room for the reuse guard. -/
theorem suites_room (e) : ∀ C ∈ suites e, 2 ^ 60 ≤ C.hash.max ∧ 2 ^ 60 ≤ C.KDF.max_salt ∧ 2 ^ 60 ≤ C.KDF.max_ikm ∧
    2 ^ 60 ≤ C.KDF.max_info ∧ 2 ^ 60 ≤ C.KEM.max_ikm ∧ C.KDF.Nh = C.hash.L ∧ 4 ≤ C.AEAD.Nn := by
  simp only [suites, List.forall_mem_cons]
  cases e <;> decide +kernel

open Rfc9180 in
theorem suites_correct (e) : ∀ C ∈ suites e, C.Correct := by
  have of {v} {D : DHKEM} {K A sizes H S key} (c : D.Correct) (a : AEAD.Correct A)
      (h : ∀ {ikm h sk pk}, D.DeriveKeyPair ikm h = some (sk, pk) → D.pk sk = some pk) :
      (suite v ⟨D.toKEM, K, A, sizes⟩ H S key).Correct :=
    { kem := D.Decap_Encap, aead := a, Deserialize_Serialize := c.Deserialize_Serialize, pk_DeriveKeyPair := h }
  have nist {p} [NeZero p] {T : Domain (.prime p)} {K s b ikm h z sk pkX}
      (e : NIST.DeriveKeyPair T K s b ikm h z = some (sk, pkX)) : NIST.pk T sk = some pkX := by
    unfold NIST.DeriveKeyPair at e; unbind at e
    obtain ⟨_, -, _, _, e, rfl, rfl⟩ := e
    exact e
  have xdh {n pk K s ikm h z sk pkX} (e : some (XDH.DeriveKeyPair (n := n) pk K s ikm h z) = some (sk, pkX)) :
      some (pk sk) = some pkX := by cases e; rfl
  obtain ⟨p256, p384, p521, x25519, x448⟩ := correct_KEMs
  obtain ⟨aes128, aes256, chacha⟩ := correct_AEADs
  simp only [suites, List.forall_mem_cons]
  exact ⟨of x25519 aes128 xdh, of p256 aes128 (nist (h := ‹_›)), of x25519 chacha xdh, of x448 aes256 xdh,
    of p521 aes256 (nist (h := ‹_›)), of x448 chacha xdh, of p384 aes256 (nist (h := ‹_›)), by simp⟩

private theorem first_toList {n} (x : Vector Byte n) (h) : first n x.toList h = x := by ext1; simp [first]

/-- 5.1.1, 5.1.2: the key pairs of the signature schemes. -/
theorem signaturePair_ed25519 (v P H e sk) : (suite v P H (Rfc9846.ed25519 e) (eddsaKey 32)).SignaturePair
    (Rfc8032.Ed25519.publicKey sk) sk :=
  ⟨_, decode_vector _, fun _ _ _ _ h => by
    rw [← Option.some.inj (Option.some.inj h)]
    simp only [Vector.length_toList, ↓reduceDIte, first_toList, Rfc8032.Ed25519.verify_sign]⟩

theorem signaturePair_ed448 (v P H e sk) : (suite v P H (Rfc9846.ed448 e) (eddsaKey 57)).SignaturePair
    (Rfc8032.Ed448.publicKey sk) sk :=
  ⟨_, decode_vector _, fun _ _ _ _ h => by
    rw [← Option.some.inj (Option.some.inj h)]
    simp only [Vector.length_toList, ↓reduceDIte, first_toList, Rfc8032.Ed448.verify_sign]⟩

theorem signaturePair_ecdsa {K : Fq} [K.Valid] (D : Domain K) [D.Valid] (v P H w b Hash h) (sk : Fips186.Interval D.n) :
    ∃ Q ∈ D.mul sk D.G, (suite v P H (Rfc9846.ecdsa w b D Hash h) (ecdsaKey D)).SignaturePair
      (Rfc9846.UncompressedPointRepresentation Q) sk := by
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.1 fun h : (sk.1 • D.base).1 = none => absurd
    (Nat.le_of_dvd sk.2.1 ((D.nsmul_base_eq_zero_iff _).1 (Curve.Point.val_eq_none.1 h))) (by have := sk.2; omega)
  have e : D.mul sk D.G = some Q := (Curve.Point.val_nsmul sk.1 D.base).symm.trans hQ
  refine ⟨Q, e, D.mul sk D.G, ?_, fun r M h S s => ?_⟩
  · simp [ecdsaKey, decode_vector, e, (Rfc9846.validatePoint_eq_some D).2 ⟨rfl, hQ ▸ (sk.1 • D.base).2⟩]
  unbind at s
  obtain ⟨σ, s, t⟩ := s
  obtain ⟨r, s, rfl, ok⟩ := Fips186.ECDSA.verify_sign _ _ s
  simp only [Option.some.injEq] at t
  simpa [X690.Value.decode_eq_some.2 t, Rfc9846.ECDSA_Sig_Value] using ok

end Standards.Rfc9420
