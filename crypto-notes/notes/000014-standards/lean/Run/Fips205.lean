import Run.Rfc2104
import Standards.Fips205.Fast
import Standards.Fips205.Requirements

/-! Keys are given as in Figures 15 and 16, a Boolean as 1 or `fail`, and NULL as `fail`. An empty `addrnd` selects the
deterministic variant. A pre-hash function is given by the last number of its OID. The operations `SHAKE.op` and
`SHA2.op` take `n h d a k lg_w` first. An operation whose name ends in `#` gives the SHA-256 digest of each result,
and one that ends in `#3` the SHA3-256 digest. -/
namespace Run.Fips205
open Standards Standards.Fips205

def one {a : Nat} (x : 𝔹 a) : List Value := [.bytes x]
def bool (b : Bool) : List Value := [if b then .int 1 else .fail]
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := (x.map f).getD [.fail]
def fin? (m x : Nat) : Option (Fin m) := if h : x < m then some ⟨x, h⟩ else none
def ints (x : List Nat) : List Value := x.map fun i : Nat => .int i

def random? (n : Nat) : Value → Option (RBG n)
  | .fail => some none
  | .bytes x => some <$> vector? n x
  | _ => none

def variant? (n : Nat) : Value → Option (Variant n)
  | .bytes [] => some .deterministic
  | v => .hedged <$> random? n v

def preHash? : Nat → Option PreHash
  | 1 => some .SHA_256 | 3 => some .SHA_512 | 11 => some .SHAKE128 | 12 => some .SHAKE256
  | i => do
    let name ← [(2, "SHA-384"), (4, "SHA-224"), (5, "SHA-512/224"), (6, "SHA-512/256"), (7, "SHA3-224"),
      (8, "SHA3-256"), (9, "SHA3-384"), (10, "SHA3-512")].lookup i
    some (.other (bytesBE (n := 11) (.ofNat _ (0x0609608648016503040200 + i))) (← Rfc2104.hashes.lookup name))

instance (PH : PreHash) (ℓ : Nat) : Decidable (PH.takes ℓ) := by
  cases PH <;> unfold PreHash.takes <;> infer_instance
instance [Parameters] (PH : PreHash) : Decidable PH.Appropriate := by
  cases PH <;> unfold PreHash.Appropriate <;> infer_instance
instance {n} (x : List (Variant n)) : Decidable (RecommendedVariants x) := by unfold RecommendedVariants; infer_instance
deriving instance DecidableEq for Version
instance (x) : Decidable (RecommendedVersions x) := by unfold RecommendedVersions; infer_instance
instance (x) : Decidable (PermittedSignatures x) := by unfold PermittedSignatures; infer_instance
instance [Parameters] (x) : Decidable (PermittedDigest x) := by unfold PermittedDigest; infer_instance
instance (x) : Decidable (PermittedWOTSAddress x) := by unfold PermittedWOTSAddress; infer_instance
instance (x) : Decidable (PermittedFORSAddress x) := by unfold PermittedFORSAddress; infer_instance
instance {n} (b) (v : Variant n) : Decidable (RecommendedVariant b v) := by unfold RecommendedVariant; infer_instance
instance [Parameters] (x) : Decidable (PermittedTree x) := by unfold PermittedTree; infer_instance
instance [Parameters] (x) : Decidable (PermittedWords x) := by unfold PermittedWords; infer_instance
instance (x) : Decidable (PermittedWOTSMessages x) := by unfold PermittedWOTSMessages; infer_instance
instance [Parameters] (x) : Decidable (PermittedXMSSMessages x) := by unfold PermittedXMSSMessages; infer_instance
instance [Parameters] (x) : Decidable (PermittedFORSIndex x) := by unfold PermittedFORSIndex; infer_instance

/-- The member functions in the order of Tables 1 and 3. -/
def members {ℓ : Nat} (set : List (𝔹 ℓ → Nat → 𝔹 ℓ)) (get : List (𝔹 ℓ → Nat)) : List Value → Option (List Value)
  | [.bytes A, .int (.ofNat i)] => do
    let A ← vector? ℓ A
    some (set.map (fun f => .bytes (f A i)) ++ ints (get.map (· A)))
  | _ => none

def general : List Op := [
  ("PermittedAddress", fun
    | [.bytes x] => do let A ← vector? 32 x; bool (PermittedWOTSAddress A) ++ bool (PermittedFORSAddress A)
    | _ => none),
  ("RecommendedVariants", fun x => do bool (RecommendedVariants (← x.mapM (variant? 1)))),
  ("RecommendedVariant", fun | [.int b, v] => do bool (RecommendedVariant (b = 1) (← variant? 1 v)) | _ => none),
  -- A bit is set for each pre-hash signature.
  ("RecommendedVersions", fun | [.bits x] => bool (RecommendedVersions (x.map (cond · .preHash .pure))) | _ => none),
  ("PermittedSignatures", fun | [.int (.ofNat x)] => bool (PermittedSignatures x) | _ => none),
  ("Trunc", fun | [.int (.ofNat ℓ), .bytes x] => if h : _ then one (Trunc ℓ x h) else some [.fail] | _ => none),
  ("gen_len2", fun
    | [.int (.ofNat n), .int (.ofNat b)] => if h : _ then ints [gen_len₂ n b h] else some [.fail]
    | _ => none),
  ("types", fun | [] => ints [WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF] | _ => none),
  ("strings", fun
    | [.int (.ofNat m), .int (.ofNat n), .bytes x] => do
      some ((strings (m := m) (n := n) (← vector? _ x)).toList.map fun s => .bytes s.toList)
    | _ => none),
  ("toInt", fun | [.bytes x] => do ints [toInt (← vector? x.length x)] | _ => none),
  ("toByte", fun | [.int (.ofNat x), .int (.ofNat n)] => one (toByte x n) | _ => none),
  ("base_2b", fun
    | [.bytes x, .int (.ofNat b), .int (.ofNat ℓ)] => do
      if h : _ then ints ((base_2b (← vector? x.length x) b ℓ h).toList.map Fin.val) else some [.fail]
    | _ => none),
  ("Table1", open Address in members [setLayerAddress, setTreeAddress, setTypeAndClear, setKeyPairAddress,
    setChainAddress, setTreeHeight, setHashAddress, setTreeIndex] [getKeyPairAddress, getTreeIndex]),
  ("Table3", open CompressedAddress in members [setLayerAddress, setTreeAddress, setTypeAndClear, setKeyPairAddress,
    setChainAddress, setTreeHeight, setHashAddress, setTreeIndex] [getKeyPairAddress, getTreeIndex]),
  ("compress", fun | [.bytes A] => do one (Address.c (← vector? _ A)) | _ => none),
  ("takes", fun | [.int (.ofNat PH), .int (.ofNat ℓ)] => do bool ((← preHash? PH).takes ℓ) | _ => none),
  ("switch", fun
    | [.int (.ofNat PH), .bytes M] => do
      let PH ← preHash? PH
      if h : _ then some [.bytes (PH.switch M h).1, .bytes (PH.switch M h).2] else none
    | _ => none),
  ("SHAKE", fun
    | [.bytes M, .int (.ofNat ℓ)] => one (SHAKE128 M (8 * ℓ) (ℓ := ℓ)) ++ one (SHAKE256 M (8 * ℓ) (ℓ := ℓ))
    | _ => none),
  ("MGF1", fun
    | [.bytes M, .int (.ofNat ℓ)] =>
      if h : _ ∧ _ then one (MGF1_SHA_256 M ℓ h.1) ++ one (MGF1_SHA_512 M ℓ h.2) else none
    | _ => none),
  ("MGF1-takes", fun
    | [.int (.ofNat ℓ)] => some <|
      (if h : _ then (fun _ => bool true) fun () => MGF1_SHA_256 [] ℓ h else bool false) ++
      if h : _ then (fun _ => bool true) fun () => MGF1_SHA_512 [] ℓ h else bool false
    | _ => none),
  ("HMAC", fun
    | [.bytes K, .bytes M] => if h : _ ∧ _ then one (HMAC_SHA_256 K M h.1) ++ one (HMAC_SHA_512 K M h.2) else none
    | _ => none)]

section
variable [ParameterSet]

def public? (x : Bytes) : Option PublicKey := PublicKeyCheck x

/-- The key without its regeneration. -/
def private? (x : Bytes) : Option PrivateKey := do
  let x := strings (m := 4) (← vector? _ x)
  some ⟨x[0], x[1], x[2], x[3]⟩

def pair (x : PrivateKey × PublicKey) : List Value := one x.1.bytes ++ one x.2.bytes

def requirements : List Op := [
  -- An address is given by its six numbers.
  ("PermittedWords", fun
    | [.int (.ofNat l), .int (.ofNat t), .int (.ofNat Y), .int (.ofNat x), .int (.ofNat y), .int (.ofNat z)] =>
      let A := toByte l 4 ++ toByte t 12 ++ toByte Y 4 ++ toByte x 4 ++ toByte y 4 ++ toByte z 4
      bool (PermittedTree A) ++ bool (PermittedWords A)
    | _ => none),
  ("PermittedMessages", fun
    | [.int (.ofNat x)] => bool (PermittedWOTSMessages x) ++ bool (PermittedXMSSMessages x)
    | _ => none),
  ("PermittedFORSIndex", fun | [.int (.ofNat x)] => bool (PermittedFORSIndex x) | _ => none),
  ("PermittedDigest", fun | [.bytes x] => bool (PermittedDigest x) | _ => none),
  ("Appropriate", fun | [.int (.ofNat i)] => do bool (← preHash? i).Appropriate | _ => none)]

/-- The FORS public key, from a signature on `md`. -/
def forsKey : Op :=
  ("fors_pk", fun
    | [.bytes md, .bytes s, .bytes p, .bytes A] => do
      let (md, p, A) := (← vector? _ md, ← vector? _ p, ← vector? _ A)
      one (fors_pkFromSig (fors_sign md (← vector? _ s) p A) md p A)
    | _ => none)

def parametrised : List Op := forsKey :: requirements ++ [
  ("values", fun | [] => ints [n, h, d, h', a, k, lg_w, m, w, len₁, len₂, len, t] | _ => none),
  ("category", fun | [] => ints [category, strength] | _ => none),
  ("fits", fun | [.int (.ofNat ℓ)] => bool (fits ℓ) | _ => none),
  -- PRF_msg and H_msg
  ("msg", fun
    | [.bytes x, .bytes y, .bytes z, .bytes M] => do
      let (x, y, z) := (← vector? n x, ← vector? n y, ← vector? n z)
      if h : _ then one (PRF_msg x y M h) ++ one (H_msg x y z M h) else none
    | _ => none),
  -- PRF, F and H
  ("PRF", fun
    | [.bytes s, .bytes A, .bytes x, .bytes y] => do
      let (s, A, x, y) := (← vector? n s, ← vector? 32 A, ← vector? n x, ← vector? n y)
      one (PRF s x A) ++ one (F s A x) ++ one (H s A (x ++ y))
    | _ => none),
  ("T", fun
    | [.int (.ofNat ℓ), .bytes s, .bytes A, .bytes M] => do
      if h : _ then one (T ℓ (← vector? _ s) (← vector? _ A) (← vector? _ M) h) else none
    | _ => none),
  ("T-takes", fun
    | [.int (.ofNat ℓ)] => if h : _ then (fun _ => bool true) fun s A M => T ℓ s A M h else bool false
    | _ => none),
  ("chain", fun
    | [.bytes X, .int (.ofNat i), .int (.ofNat s), .bytes p, .bytes A] => do
      if h : _ then one (chain (← vector? _ X) i s (← vector? _ p) (← vector? _ A) h) else some [.fail]
    | _ => none),
  ("wots_pkGen", fun
    | [.bytes s, .bytes p, .bytes A] => do one (wots_pkGen (← vector? _ s) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("wots_msg", fun | [.bytes M] => do ints ((wots_msg (← vector? _ M)).toList.map Fin.val) | _ => none),
  ("wots_sign", fun
    | [.bytes M, .bytes s, .bytes p, .bytes A] => do
      one (wots_sign (← vector? _ M) (← vector? _ s) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("wots_pkFromSig", fun
    | [.bytes sig, .bytes M, .bytes p, .bytes A] => do
      one (wots_pkFromSig (← vector? _ sig) (← vector? _ M) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("xmss_node", fun
    | [.bytes s, .int (.ofNat i), .int (.ofNat z), .bytes p, .bytes A] => do
      if h : _ then one (xmss_node (← vector? _ s) i z (← vector? _ p) (← vector? _ A) h) else some [.fail]
    | _ => none),
  ("xmss_sign", fun
    | [.bytes M, .bytes s, .int (.ofNat i), .bytes p, .bytes A] => do
      one (xmss_sign (← vector? _ M) (← vector? _ s) (← fin? _ i) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("xmss_pkFromSig", fun
    | [.int (.ofNat i), .bytes sig, .bytes M, .bytes p, .bytes A] => do
      one (xmss_pkFromSig (← fin? _ i) (← vector? _ sig) (← vector? _ M) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("ht_sign", fun
    | [.bytes M, .bytes s, .bytes p, .int (.ofNat i), .int (.ofNat j)] => do
      one (ht_sign (← vector? _ M) (← vector? _ s) (← vector? _ p) (← fin? _ i) (← fin? _ j))
    | _ => none),
  ("ht_verify", fun
    | [.bytes M, .bytes sig, .bytes p, .int (.ofNat i), .int (.ofNat j), .bytes r] => do
      bool (ht_verify (← vector? _ M) (← vector? _ sig) (← vector? _ p) (← fin? _ i) (← fin? _ j) (← vector? _ r))
    | _ => none),
  ("fors_skGen", fun
    | [.bytes s, .bytes p, .bytes A, .int (.ofNat i)] => do
      one (fors_skGen (← vector? _ s) (← vector? _ p) (← vector? _ A) i)
    | _ => none),
  ("fors_node", fun
    | [.bytes s, .int (.ofNat i), .int (.ofNat z), .bytes p, .bytes A] => do
      if h : _ then one (fors_node (← vector? _ s) i z (← vector? _ p) (← vector? _ A) h) else some [.fail]
    | _ => none),
  ("fors_sign", fun
    | [.bytes md, .bytes s, .bytes p, .bytes A] => do
      one (fors_sign (← vector? _ md) (← vector? _ s) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("fors_pkFromSig", fun
    | [.bytes sig, .bytes md, .bytes p, .bytes A] => do
      one (fors_pkFromSig (← vector? _ sig) (← vector? _ md) (← vector? _ p) (← vector? _ A))
    | _ => none),
  ("split", fun
    | [.bytes x] => do let (md, i, j) := split (← vector? _ x); one md ++ ints [i, j]
    | _ => none),
  ("PublicKeyCheck", fun | [.bytes pk] => orFail (one ·.bytes) (PublicKeyCheck pk) | _ => none),
  ("PrivateKeyCheck", fun | [.bytes sk] => orFail (one ·.bytes) (PrivateKeyCheck sk) | _ => none),
  ("slh_keygen_internal", fun
    | [.bytes x, .bytes y, .bytes z] => do pair (slh_keygen_internal (← vector? _ x) (← vector? _ y) (← vector? _ z))
    | _ => none),
  ("slh_sign_internal", fun
    | [.bytes M, .bytes SK, .bytes r] => do
      let r ← if r = [] then some none else some <$> vector? n r
      if h : _ then one (slh_sign_internal M (← private? SK) r h) else none
    | _ => none),
  ("slh_verify_internal", fun
    | [.bytes M, .bytes SIG, .bytes PK] => do
      if h : _ then bool (slh_verify_internal M SIG (← public? PK) h) else none
    | _ => none),
  ("slh_keygen", fun
    | [x, y, z] => do orFail pair (slh_keygen (← random? _ x) (← random? _ y) (← random? _ z))
    | _ => none),
  ("slh_sign", fun
    | [.bytes M, .bytes ctx, .bytes SK, r] => do
      if h : _ then orFail one (slh_sign M ctx (← private? SK) (← variant? _ r) h) else none
    | _ => none),
  ("hash_slh_sign", fun
    | [.bytes M, .bytes ctx, .int (.ofNat PH), .bytes SK, r] => do
      let PH ← preHash? PH
      let (SK, r) := (← private? SK, ← variant? _ r)
      if h : _ then (if h' : _ then orFail one (hash_slh_sign M ctx PH SK r h h') else none) else none
    | _ => none),
  ("slh_verify", fun
    | [.bytes M, .bytes SIG, .bytes ctx, .bytes PK] => do
      if h : _ then bool (slh_verify M SIG ctx (← public? PK) h) else none
    | _ => none),
  ("hash_slh_verify", fun
    | [.bytes M, .bytes SIG, .bytes ctx, .int (.ofNat PH), .bytes PK] => do
      let (PH, PK) := (← preHash? PH, ← public? PK)
      if h : _ then (if h' : _ then bool (hash_slh_verify M SIG ctx PH PK h h') else none) else none
    | _ => none)]
end

def SHA2 (P : Parameters) : Option ParameterSet :=
  if h : _ then some (SHA2_1 P h) else if h : _ then some (SHA2_3_5 P h) else none

/-- The operations on parameters that are given as arguments, which are refused outside their ranges. -/
def family (name : String) (f : Parameters → Option ParameterSet) : List Op :=
  (@parametrised SLH_DSA_SHAKE_128f).map fun (op, _) => (s!"{name}.{op}", fun
    | .int (.ofNat n) :: .int (.ofNat h) :: .int (.ofNat d) :: .int (.ofNat a) :: .int (.ofNat k) ::
        .int (.ofNat lg_w) :: args =>
      match if range : _ then f ⟨n, h, d, a, k, lg_w, range⟩ else none with
      | some P => do (← (@parametrised P).lookup op) args
      | none => some [.fail]
    | _ => none)

/-- Whether 11.2.1 and 11.2.2 take the parameters. -/
def SHA2.takes (P : Parameters) : List Value :=
  (if h : _ then (fun _ => bool true) (SHA2_1 P h) else bool false) ++
  if h : _ then (fun _ => bool true) (SHA2_3_5 P h) else bool false

def digest : Value → Value
  | .bytes x => if h : _ then .bytes (Fips180.SHA256.bytes x h) else .fail
  | v => v

def digest3 : Value → Value
  | .bytes x => .bytes (bytesOfBitsLsb (n := 32) (Fips202.SHA3_256 (bitsOfBytesLsb x)))
  | v => v

def ops : List Op :=
  let sets := [("SHA2-128s", SLH_DSA_SHA2_128s), ("SHAKE-128s", SLH_DSA_SHAKE_128s), ("SHA2-128f", SLH_DSA_SHA2_128f),
    ("SHAKE-128f", SLH_DSA_SHAKE_128f), ("SHA2-192s", SLH_DSA_SHA2_192s), ("SHAKE-192s", SLH_DSA_SHAKE_192s),
    ("SHA2-192f", SLH_DSA_SHA2_192f), ("SHAKE-192f", SLH_DSA_SHAKE_192f), ("SHA2-256s", SLH_DSA_SHA2_256s),
    ("SHAKE-256s", SLH_DSA_SHAKE_256s), ("SHA2-256f", SLH_DSA_SHA2_256f), ("SHAKE-256f", SLH_DSA_SHAKE_256f)]
  let takes : Op := ("SHA2-takes", fun | [] => some (sets.flatMap fun (_, P) => SHA2.takes P.toParameters) | _ => none)
  let all := takes :: general ++ family "SHAKE" (some <| SHAKE ·) ++ family "SHA2" SHA2 ++
    sets.flatMap fun (name, P) => (@parametrised P).map fun (op, f) => (s!"SLH-DSA-{name}.{op}", f)
  all ++ [("#", digest), ("#3", digest3)].flatMap fun (suffix, digest) =>
    all.map fun (op, f) => (op ++ suffix, fun args => (f args).map (·.map digest))

end Run.Fips205
