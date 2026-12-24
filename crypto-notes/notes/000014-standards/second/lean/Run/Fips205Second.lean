import Run.Value
import Standards.Fips205Second

/-! An array of strings is given as their concatenation, a key as its bytes, a Boolean as 1 or 0, and NULL as
`fail`. The deterministic variant is given as 0 in place of `addrnd`, and a pre-hash function as the last arc of
its OID. -/
namespace Run.Fips205Second
open Standards Standards.Fips205Second

def one {a : Nat} (x : 𝔹 a) : List Value := [.bytes x]
def nats (x : List Nat) : List Value := x.map fun x : Nat => .int x
def bool (b : Bool) : List Value := [.int b.toNat]
def orFail {α : Type} (f : α → List Value) (x : Option α) : List Value := (x.map f).getD [.fail]
def fin? (m : Nat) (x : Nat) : Option (Fin m) := if h : x < m then some ⟨x, h⟩ else none
def proof? (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

/-- All inputs here are shorter than this. -/
abbrev Short (ℓ : Nat) : Prop := ℓ < 2 ^ 32

def other (arc : Nat) (H : Hash) (h : 2 ^ 32 ≤ H.max := by decide) : {PH : PreHash // ∀ ℓ, Short ℓ → PH.Takes ℓ} :=
  ⟨⟨toByte (0x0609608648016503040200 + arc) 11, H.L, (· < H.max), @H.hash⟩, fun _ h' => Nat.lt_of_lt_of_le h' h⟩

def preHash? : Nat → Option {PH : PreHash // ∀ ℓ, Short ℓ → PH.Takes ℓ}
  | 1 => some ⟨.SHA256, fun _ h => Nat.lt_trans h (by decide)⟩
  | 3 => some ⟨.SHA512, fun _ h => Nat.lt_trans h (by decide)⟩
  | 11 => some ⟨.SHAKE128, fun _ _ => trivial⟩
  | 12 => some ⟨.SHAKE256, fun _ _ => trivial⟩
  | 2 => other 2 Fips180.SHA384.bytes
  | 4 => other 4 Fips180.SHA224.bytes
  | 5 => other 5 Fips180.SHA512_224.bytes
  | 6 => other 6 Fips180.SHA512_256.bytes
  | 7 => other 7 (.ofBitsLsb 144 28 (2 ^ 32) fun M _ => Fips202.SHA3_224 M)
  | 8 => other 8 (.ofBitsLsb 136 32 (2 ^ 32) fun M _ => Fips202.SHA3_256 M)
  | 9 => other 9 (.ofBitsLsb 104 48 (2 ^ 32) fun M _ => Fips202.SHA3_384 M)
  | 10 => other 10 (.ofBitsLsb 72 64 (2 ^ 32) fun M _ => Fips202.SHA3_512 M)
  | _ => none

def setter {a : Nat} (name : String) (f : 𝔹 a → Nat → 𝔹 a) : Op :=
  (name, fun | [.bytes A, .int (.ofNat i)] => do one (f (← vector? a A) i) | _ => none)
def getter {a : Nat} (name : String) (f : 𝔹 a → Nat) : Op :=
  (name, fun | [.bytes A] => do some [.int (f (← vector? a A))] | _ => none)

def general : List Op := [
  ("slice", fun
    | [.bytes X, .int (.ofNat i), .int (.ofNat j)] => do
      one (slice (← vector? X.length X) i j (j - i) (← proof? _).down)
    | _ => none),
  ("gen_len2", fun | [.int (.ofNat n), .int (.ofNat lgw)] => do some [.int (gen_len₂ n lgw (← proof? _).down)] | _ => none),
  ("strings", fun
    | [.bytes X, .int (.ofNat m), .int (.ofNat n)] => do (strings (← vector? (m * n) X)).toList.flatMap one
    | _ => none),
  ("toInt", fun | [.bytes X] => do some [.int (toInt (← vector? X.length X))] | _ => none),
  ("toByte", fun | [.int (.ofNat x), .int (.ofNat n)] => one (toByte x n) | _ => none),
  ("base_2b", fun
    | [.bytes X, .int (.ofNat b), .int (.ofNat l)] => do nats ((base_2b X b l (← proof? _).down).toList.map (·.val))
    | _ => none),
  ("types", fun
    | [] => nats [WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF]
    | _ => none),
  setter "setLayerAddress" Address.setLayerAddress, setter "setTreeAddress" Address.setTreeAddress,
  setter "setTypeAndClear" Address.setTypeAndClear, setter "setKeyPairAddress" Address.setKeyPairAddress,
  setter "setChainAddress" Address.setChainAddress, setter "setTreeHeight" Address.setTreeHeight,
  setter "setHashAddress" Address.setHashAddress, setter "setTreeIndex" Address.setTreeIndex,
  getter "getKeyPairAddress" Address.getKeyPairAddress, getter "getTreeIndex" Address.getTreeIndex,
  ("compress", fun | [.bytes A] => do one (Address.c (← vector? 32 A)) | _ => none),
  setter "c.setLayerAddress" Compressed.setLayerAddress, setter "c.setTreeAddress" Compressed.setTreeAddress,
  setter "c.setTypeAndClear" Compressed.setTypeAndClear, setter "c.setKeyPairAddress" Compressed.setKeyPairAddress,
  setter "c.setChainAddress" Compressed.setChainAddress, setter "c.setTreeHeight" Compressed.setTreeHeight,
  setter "c.setHashAddress" Compressed.setHashAddress, setter "c.setTreeIndex" Compressed.setTreeIndex,
  getter "c.getKeyPairAddress" Compressed.getKeyPairAddress, getter "c.getTreeIndex" Compressed.getTreeIndex,
  ("MGF1-SHA-256", fun | [.bytes s, .int (.ofNat l)] => do one (MGF1_SHA256 s l (← proof? _).down) | _ => none),
  ("MGF1-SHA-512", fun | [.bytes s, .int (.ofNat l)] => do one (MGF1_SHA512 s l (← proof? _).down) | _ => none),
  ("HMAC-SHA-256", fun | [.bytes K, .bytes M] => do one (HMAC_SHA256 K M (← proof? _).down) | _ => none),
  ("HMAC-SHA-512", fun | [.bytes K, .bytes M] => do one (HMAC_SHA512 K M (← proof? _).down) | _ => none),
  ("PH", fun
    | [.int (.ofNat arc), .bytes M] => do
      let ⟨PH, h⟩ ← preHash? arc
      some [.bytes PH.OID, .bytes (PH.hash M (h _ (← proof? _).down))]
    | _ => none)]

section
variable [Parameters]

def random? : Value → Option (RBG n)
  | .fail => some none
  | .bytes x => some <$> vector? n x
  | _ => none

def variant? : Value → Option Variant
  | .int 0 => some .deterministic
  | v => .hedged <$> random? v

def private? (x : Bytes) : Option PrivateKey := do
  let #[a, b, c, d] := (strings (← vector? (4 * n) x)).toArray | none
  some ⟨a, b, c, d⟩

def pair (x : PrivateKey × PublicKey) : List Value := one x.1.bytes ++ one x.2.bytes

def parametrised [Functions] (category : Nat) (takes : ∀ ℓ, Short ℓ → Takes ℓ) : List Op :=
  let s := vector? n
  let adrs := vector? 32
  let takes? (ℓ : Nat) : Option (PLift (Takes ℓ)) := do some ⟨takes ℓ (← proof? _).down⟩
  [("Table2", fun
    | [] => nats [n, h, d, h', a, k, lgw, m, category, 2 * n, (1 + k * (1 + a) + h + d * len) * n]
    | _ => none),
  ("derived", fun | [] => nats [w, len₁, len₂, len, t] | _ => none),
  ("PRF_msg", fun
    | [.bytes x, .bytes y, .bytes M] => do one (PRF_msg (← s x) (← s y) M (← takes? _).down)
    | _ => none),
  ("H_msg", fun
    | [.bytes x, .bytes y, .bytes z, .bytes M] => do one (H_msg (← s x) (← s y) (← s z) M (← takes? _).down)
    | _ => none),
  ("PRF", fun | [.bytes x, .bytes y, .bytes A] => do one (PRF (← s x) (← s y) (← adrs A)) | _ => none),
  ("T", fun
    | [.int (.ofNat ℓ), .bytes x, .bytes A, .bytes M] => do one (T ℓ (← s x) (← adrs A) (← vector? _ M) (← proof? _).down)
    | _ => none),
  ("H", fun | [.bytes x, .bytes A, .bytes M] => do one (H (← s x) (← adrs A) (← vector? _ M)) | _ => none),
  ("F", fun | [.bytes x, .bytes A, .bytes M] => do one (F (← s x) (← adrs A) (← s M)) | _ => none),
  ("chain", fun
    | [.bytes X, .int (.ofNat i), .int (.ofNat j), .bytes p, .bytes A] => do
      one (chain (← s X) i j (← s p) (← adrs A) (← proof? _).down)
    | _ => none),
  ("wots_pkGen", fun | [.bytes x, .bytes p, .bytes A] => do one (wots_pkGen (← s x) (← s p) (← adrs A)) | _ => none),
  ("wots_sign", fun
    | [.bytes M, .bytes x, .bytes p, .bytes A] => do one (wots_sign (← s M) (← s x) (← s p) (← adrs A)).flatten
    | _ => none),
  ("wots_pkFromSig", fun
    | [.bytes σ, .bytes M, .bytes p, .bytes A] => do
      one (wots_pkFromSig (strings (← vector? _ σ)) (← s M) (← s p) (← adrs A))
    | _ => none),
  ("xmss_node", fun
    | [.bytes x, .int (.ofNat i), .int (.ofNat z), .bytes p, .bytes A] => do
      one (xmss_node (← s x) i z (← s p) (← adrs A) (← proof? _).down)
    | _ => none),
  ("xmss_sign", fun
    | [.bytes M, .bytes x, .int (.ofNat i), .bytes p, .bytes A] => do
      one (xmss_sign (← s M) (← s x) (← fin? _ i) (← s p) (← adrs A))
    | _ => none),
  ("xmss_pkFromSig", fun
    | [.int (.ofNat i), .bytes σ, .bytes M, .bytes p, .bytes A] => do
      one (xmss_pkFromSig (← fin? _ i) (← vector? _ σ) (← s M) (← s p) (← adrs A))
    | _ => none),
  ("ht_sign", fun
    | [.bytes M, .bytes x, .bytes p, .int (.ofNat i), .int (.ofNat j)] => do
      one (ht_sign (← s M) (← s x) (← s p) (← fin? _ i) (← fin? _ j))
    | _ => none),
  ("ht_verify", fun
    | [.bytes M, .bytes σ, .bytes p, .int (.ofNat i), .int (.ofNat j), .bytes r] => do
      bool (ht_verify (← s M) (← vector? _ σ) (← s p) (← fin? _ i) (← fin? _ j) (← s r))
    | _ => none),
  ("fors_skGen", fun
    | [.bytes x, .bytes p, .bytes A, .int (.ofNat i)] => do one (fors_skGen (← s x) (← s p) (← adrs A) i)
    | _ => none),
  ("fors_node", fun
    | [.bytes x, .int (.ofNat i), .int (.ofNat z), .bytes p, .bytes A] => do
      one (fors_node (← s x) i z (← s p) (← adrs A) (← proof? _).down)
    | _ => none),
  ("fors_sign", fun
    | [.bytes md, .bytes x, .bytes p, .bytes A] => do one (fors_sign (← vector? _ md) (← s x) (← s p) (← adrs A))
    | _ => none),
  ("fors_pkFromSig", fun
    | [.bytes σ, .bytes md, .bytes p, .bytes A] => do
      one (fors_pkFromSig (← vector? _ σ) (← vector? _ md) (← s p) (← adrs A))
    | _ => none),
  ("checkPublicKey", fun | [.bytes pk] => orFail (fun PK => one PK.seed ++ one PK.root) (checkPublicKey pk) | _ => none),
  ("checkPrivateKey", fun | [.bytes sk] => orFail (one ·.bytes) (checkPrivateKey sk) | _ => none),
  ("slh_keygen_internal", fun
    | [.bytes x, .bytes y, .bytes z] => do pair (slh_keygen_internal (← s x) (← s y) (← s z))
    | _ => none),
  ("slh_sign_internal", fun
    | [.bytes M, .bytes sk, .int 0] => do one (slh_sign_internal M (← private? sk) none (← takes? _).down)
    | [.bytes M, .bytes sk, .bytes r] => do one (slh_sign_internal M (← private? sk) (some (← s r)) (← takes? _).down)
    | _ => none),
  ("slh_verify_internal", fun
    | [.bytes M, .bytes σ, .bytes pk] => do bool (slh_verify_internal M σ (← checkPublicKey pk) (← takes? _).down)
    | _ => none),
  ("slh_keygen", fun | [x, y, z] => do orFail pair (slh_keygen (← random? x) (← random? y) (← random? z)) | _ => none),
  ("slh_sign", fun
    | [.bytes M, .bytes ctx, .bytes sk, v] => do
      orFail one (slh_sign M ctx (← private? sk) (← variant? v) (← takes? _).down)
    | _ => none),
  ("hash_slh_sign", fun
    | [.bytes M, .bytes ctx, .int (.ofNat arc), .bytes sk, v] => do
      let ⟨PH, h⟩ ← preHash? arc
      orFail one (hash_slh_sign M ctx PH (← private? sk) (← variant? v) ⟨h _ (← proof? _).down, (← takes? _).down⟩)
    | _ => none),
  ("slh_verify", fun
    | [.bytes M, .bytes σ, .bytes ctx, .bytes pk] => do
      bool (slh_verify M σ ctx (← checkPublicKey pk) (← takes? _).down)
    | _ => none),
  ("hash_slh_verify", fun
    | [.bytes M, .bytes σ, .bytes ctx, .int (.ofNat arc), .bytes pk] => do
      let ⟨PH, h⟩ ← preHash? arc
      bool (hash_slh_verify M σ ctx PH (← checkPublicKey pk) ⟨h _ (← proof? _).down, (← takes? _).down⟩)
    | _ => none)]

end

def named (name : String) (P : ParameterSet) (takes : ∀ ℓ, Short ℓ → P.functions.Takes ℓ := by
    intro ℓ h
    first | trivial | exact (by omega : 64 + 16 + ℓ < 2 ^ 61) | exact (by omega : 128 + 24 + ℓ < 2 ^ 125)
          | exact (by omega : 128 + 32 + ℓ < 2 ^ 125)) : List Op :=
  (@parametrised P.values P.functions P.category takes).map fun (op, f) => (s!"SLH-DSA-{name}.{op}", f)

/-- Three sets of values outside Table 2 for which NIST has vectors. They have one layer and other values of `lgw`. -/
@[reducible] def values128 : Parameters := {n := 16, h := 22, d := 1, a := 24, k := 6, lgw := 2}
@[reducible] def values192 : Parameters := {n := 24, h := 21, d := 1, a := 25, k := 9, lgw := 3}
@[reducible] def values256 : Parameters := {n := 32, h := 21, d := 1, a := 25, k := 12, lgw := 2}

def ops : List Op := general ++
  named "SHA2-128s" SLH_DSA_SHA2_128s ++ named "SHAKE-128s" SLH_DSA_SHAKE_128s ++
  named "SHA2-128f" SLH_DSA_SHA2_128f ++ named "SHAKE-128f" SLH_DSA_SHAKE_128f ++
  named "SHA2-192s" SLH_DSA_SHA2_192s ++ named "SHAKE-192s" SLH_DSA_SHAKE_192s ++
  named "SHA2-192f" SLH_DSA_SHA2_192f ++ named "SHAKE-192f" SLH_DSA_SHAKE_192f ++
  named "SHA2-256s" SLH_DSA_SHA2_256s ++ named "SHAKE-256s" SLH_DSA_SHAKE_256s ++
  named "SHA2-256f" SLH_DSA_SHA2_256f ++ named "SHAKE-256f" SLH_DSA_SHAKE_256f ++
  named "SHA2-128-24" ⟨values128, @SHA2_category1 values128 rfl, 1⟩ ++
  named "SHAKE-128-24" ⟨values128, @SHAKE values128, 1⟩ ++
  named "SHA2-192-24" ⟨values192, @SHA2_categories3and5 values192 (.inl rfl), 3⟩ ++
  named "SHAKE-192-24" ⟨values192, @SHAKE values192, 3⟩ ++
  named "SHA2-256-24" ⟨values256, @SHA2_categories3and5 values256 (.inr rfl), 5⟩ ++
  named "SHAKE-256-24" ⟨values256, @SHAKE values256, 5⟩

end Run.Fips205Second
