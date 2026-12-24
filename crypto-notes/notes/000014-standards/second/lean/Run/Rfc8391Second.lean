import Run.Value
import Standards.Rfc8391Second

/-! Most operations begin with `f n w`. If `f` is in the registry of WOTS+, it gives the functions. If `f` is 0,
they are the first `n` bytes of SHA-256 of a byte that names the function, the key and the message, for any `n` and `w`
that are allowed. An array of strings is given as their concatenation. The private keys come from a seed, in the way
that Bouncy Castle derives them. Each name begins with `second.`. -/
namespace Run.Rfc8391Second
open Standards Standards.Rfc8391Second Standards.Rfc8391Second.Address

structure Suite where
  P : Functions
  fits : DecidablePred P.Fits

@[reducible] def within : (f : Family) → DecidablePred f.Within
  | .SHA2_256, _ | .SHA2_512, _ => Nat.decLt ..
  | .SHAKE128, _ | .SHAKE256, _ => isTrue trivial

def Suite.of (f : Family) : Suite := ⟨f.functions, fun _ => within f _⟩

def cut (n : Nat) (i : Byte) (KEY M : Bytes) : Str n :=
  if h : (i :: KEY ++ M).length < 2 ^ 61 then
    let d := Fips180.SHA256.bytes _ h
    .ofFn fun j => d.toList.getD j 0
  else .replicate n 0

def winternitz (n w : Nat) : Option Winternitz := if h : 0 < n ∧ (w = 4 ∨ w = 16) then some ⟨n, w, h.1, h.2⟩ else none

/-- The messages of `H_msg` are limited to 99 bytes. -/
def suite : Nat → Nat → Nat → Option Suite
  | 0, n, w => do
    let W ← winternitz n w
    if h : (len ≤ 2 ^ 32 ∧ len_2 * W.w.log2 % 8 ≠ 0) ∧ 4 ≤ W.n then
      some ⟨{
        toWinternitz := W, F := (cut _ 0 · ·), H := (cut _ 1 · ·), H_msg KEY M _ := cut _ 2 KEY M,
        PRF := (cut _ 3 · ·), Fits M := M.length < 100, len_le := h.1.1, len_2_bits := h.1.2, four_le := h.2},
        fun _ => Nat.decLt ..⟩
    else none
  | f, n, w => do
    let f ← WOTSP.registry.lookup f
    if f.winternitz.n = n ∧ f.winternitz.w = w then some (.of f) else none

def layers [Winternitz] (h d : Nat) : Option (PLift (Layers h d)) :=
  if H : 0 < h ∧ d ∣ h ∧ h / d ≤ 32 ∧ 8 * ceilDiv h 8 ≤ 64 + h / d ∧ ceilDiv h 8 ≤ n then
    some ⟨⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2⟩⟩
  else none

def height (h : Nat) : Option (PLift (Height h)) := if H : h ≤ 32 then some ⟨⟨H⟩⟩ else none

def bytes (x y : Nat) : Str y := bytesBE (.ofNat _ x)
def bool (b : Bool) : Value := .int b.toNat
def result : Option (List Value) → Option (List Value) | some r => some r | none => some [.fail]

section
variable [Functions]

def chains (x : Bytes) : Option Chains := strings <$> vector? _ x

/-- Draw `j` for key `i` of a tree. -/
def draw (S : Str n) (layer tree i j : Nat) : Str n :=
  PRF (PRF S ((bytes layer 4 ++ bytes tree 8 ++ bytes 0 4 ++ bytes i 4 ++ bytes 0 12).cast rfl)) (bytes j 32)

def key (h : Nat) (S : Str n) (layer tree idx : Nat) (SK_PRF root SEED : Str n) : PrivateKey h :=
  ⟨idx, fun i => .ofFn fun j => draw S layer tree i j, SK_PRF, root, SEED⟩

/-- An empty string stands for a failed draw. -/
def rbg (x : Bytes) : Option (RBG n) := if x = [] then some none else some <$> vector? n x

def verify (fits : DecidablePred Fits) (h : Nat) (Sig M PK : Bytes) : Option (List Value) := do
  let ⟨_⟩ ← height h
  result do
    let Sig : Signature h ← vector? _ Sig
    let PK : PublicKey ← vector? _ PK
    if hM : Fits M then some [bool (XMSS_verify Sig M PK hM)] else none

def verifyMT (fits : DecidablePred Fits) (h d : Nat) (Sig M PK : Bytes) : Option (List Value) := result do
  let ⟨_⟩ ← layers h d
  let Sig : SignatureMT h d ← vector? _ Sig
  let PK : PublicKey ← vector? _ PK
  if hM : Fits M then some [bool (XMSSMT_verify Sig M PK hM)] else none

def withSuite (fits : DecidablePred Fits) : List Op := [
  ("len", fun _ => some [.int len_1, .int len_2, .int len]),
  ("F", fun | [.bytes K, .bytes M] => do some [.bytes (F (← vector? n K) (← vector? n M))] | _ => none),
  ("H", fun | [.bytes K, .bytes M] => do some [.bytes (H (← vector? n K) (← vector? _ M))] | _ => none),
  ("PRF", fun | [.bytes K, .bytes M] => do some [.bytes (PRF (← vector? n K) (← vector? _ M))] | _ => none),
  ("H_msg", fun
    | [.bytes K, .bytes M] => do
      let K ← vector? _ K
      if h : Fits M then some [.bytes (H_msg K M h)] else some [.fail]
    | _ => none),
  ("chain", fun
    | [.bytes X, .int (.ofNat i), .int (.ofNat s), .bytes SEED, .bytes A] => do
      result ((chain (← vector? n X) i s (← vector? n SEED) (← vector? 32 A)).map fun x => [.bytes x])
    | _ => none),
  -- Draw `bad` fails.
  ("WOTS_genSK", fun
    | [.bytes S, .int (.ofNat bad)] => do
      let S ← vector? n S
      result ((WOTS_genSK fun j => if j = bad then none else some (draw S 0 0 0 j)).map fun x => [.bytes x.flatten])
    | _ => none),
  ("WOTS_genPK", fun
    | [.bytes sk, .bytes SEED, .bytes A] => do
      some [.bytes (WOTS_genPK (← chains sk) (← vector? n SEED) (← vector? 32 A)).flatten]
    | _ => none),
  ("digits", fun
    | [.bytes M] => do
      let M ← vector? n M
      some (.int (checksum (base_w M w len_1 (len_1_le M))) :: (digits M).toList.map (.int ·.val))
    | _ => none),
  ("WOTS_sign", fun
    | [.bytes sk, .bytes M, .bytes SEED, .bytes A] => do
      some [.bytes (WOTS_sign (← chains sk) (← vector? n M) (← vector? n SEED) (← vector? 32 A)).flatten]
    | _ => none),
  ("WOTS_pkFromSig", fun
    | [.bytes M, .bytes sig, .bytes A, .bytes SEED] => do
      some [.bytes (WOTS_pkFromSig (← vector? n M) (← chains sig) (← vector? 32 A) (← vector? n SEED)).flatten]
    | _ => none),
  ("WOTS_verify", fun
    | [.bytes M, .bytes sig, .bytes pk, .bytes A, .bytes SEED] => do
      some [bool (WOTS_verify (← vector? n M) (← chains sig) (← chains pk) (← vector? 32 A) (← vector? n SEED))]
    | _ => none),
  ("WOTS_expandSK", fun | [.bytes S] => do some [.bytes (WOTS_expandSK (← vector? n S)).flatten] | _ => none),
  ("RAND_HASH", fun
    | [.bytes L, .bytes R, .bytes SEED, .bytes A] => do
      some [.bytes (RAND_HASH (← vector? n L) (← vector? n R) (← vector? n SEED) (← vector? 32 A))]
    | _ => none),
  ("ltree", fun
    | [.bytes pk, .bytes SEED, .bytes A] => do
      some [.bytes (ltree (← chains pk) (← vector? n SEED) (← vector? 32 A))]
    | _ => none),
  ("treeHash", fun
    | [.int (.ofNat h), .bytes S, .bytes SEED, .int (.ofNat s), .int (.ofNat t), .bytes A] => do
      let ⟨_⟩ ← height h
      let S ← vector? n S
      if hs : _ then
        result ((treeHash (key h S 0 0 0 S S (← vector? n SEED)) s t (← vector? 32 A) hs).map fun x => [.bytes x])
      else none
    | _ => none),
  ("getPK", fun
    | [.bytes PK] => do
      let PK : PublicKey ← vector? _ PK
      some [.bytes PK.getOID, .bytes PK.getRoot, .bytes PK.getSEED]
    | _ => none),
  -- Draw `j` for key `i` fails. The result has the last WOTS+ key.
  ("XMSS_keyGen", fun
    | [.int (.ofNat h), .bytes OID, .bytes S, .bytes SK_PRF, .bytes SEED, .int (.ofNat i), .int (.ofNat j)] => do
      let ⟨_⟩ ← height h
      let S ← vector? n S
      result ((XMSS_keyGen h (← vector? 4 OID) (fun x y => if (x, y) = (i, j) then none else some (draw S 0 0 x y))
        (← rbg SK_PRF) (← rbg SEED)).map fun (SK, PK) =>
        [.int SK.idx, .bytes (SK.getWOTS_SK ⟨2 ^ h - 1, by have := Nat.two_pow_pos h; omega⟩).flatten,
          .bytes SK.SK_PRF, .bytes SK.root, .bytes SK.SEED, .bytes PK])
    | _ => none),
  ("XMSS_sign", fun
    | [.int (.ofNat h), .bytes M, .int (.ofNat idx), .bytes S, .bytes SK_PRF, .bytes root, .bytes SEED] => do
      let ⟨_⟩ ← height h
      let SK := key h (← vector? n S) 0 0 idx (← vector? n SK_PRF) (← vector? n root) (← vector? n SEED)
      if hM : _ then let (SK, Sig) := XMSS_sign M SK hM; some [.int SK.idx, .bytes Sig] else some [.fail]
    | _ => none),
  ("XMSS_rootFromSig", fun
    | [.int (.ofNat h), .int (.ofNat idx), .bytes Sig, .bytes M, .bytes SEED, .bytes A] => do
      let ⟨_⟩ ← height h
      let Sig : Reduced h ← vector? _ Sig
      if hi : _ then
        some [.bytes (XMSS_rootFromSig idx Sig.getSig_ots Sig.getAuth (← vector? n M) (← vector? n SEED) (← vector? 32 A) hi)]
      else none
    | _ => none),
  ("XMSS_verify", fun | [.int (.ofNat h), .bytes Sig, .bytes M, .bytes PK] => verify fits h Sig M PK | _ => none),
  ("XMSS_expandSK", fun
    | [.int (.ofNat h), .bytes S, .int (.ofNat i)] => do
      let ⟨_⟩ ← height h
      let S ← vector? n S
      if hi : i < 2 ^ h then some [.bytes (S_ots S ⟨i, hi⟩), .bytes (XMSS_expandSK S ⟨i, hi⟩).flatten] else none
    | _ => none),
  -- Draw `j` for key `i` of tree `x` on layer `y` fails. The result has the first string of every WOTS+ key.
  ("XMSSMT_keyGen", fun
    | [.int (.ofNat h), .int (.ofNat d), .bytes OID, .bytes SK_PRF, .bytes SEED, .bytes S,
        .int (.ofNat y), .int (.ofNat x), .int (.ofNat i), .int (.ofNat j)] => do
      let ⟨_⟩ ← layers h d
      let S ← vector? n S
      result ((XMSSMT_keyGen h d (← vector? 4 OID) (← rbg SK_PRF) (← rbg SEED)
        (fun a b c e => if (a, b, c, e) = (y, x, i, j) then none else some (draw S a b c e))).map fun (SK, PK) =>
        [.int SK.idx_MT, .bytes ((List.range d).flatMap fun y => (List.range (trees h d y)).flatMap fun x =>
            (List.finRange _).flatMap fun i => (SK.getXMSS_SK x y i).toList.headD S),
          .bytes SK.SK_PRF, .bytes SK.root, .bytes SK.SEED, .bytes PK])
    | _ => none),
  ("XMSSMT_sign", fun
    | [.int (.ofNat h), .int (.ofNat d), .bytes M, .int (.ofNat idx), .bytes S, .bytes SK_PRF, .bytes root, .bytes SEED] => do
      let ⟨_⟩ ← layers h d
      let S ← vector? n S
      let SK : PrivateKeyMT h d := ⟨idx, fun x y => (key _ S y x 0 S S S).getWOTS_SK,
        ← vector? n SK_PRF, ← vector? n root, ← vector? n SEED⟩
      if hM : _ then let (SK, Sig) := XMSSMT_sign M SK hM; some [.int SK.idx_MT, .bytes Sig] else some [.fail]
    | _ => none),
  ("XMSSMT_verify", fun
    | [.int (.ofNat h), .int (.ofNat d), .bytes Sig, .bytes M, .bytes PK] => verifyMT fits h d Sig M PK
    | _ => none),
  ("XMSSMT_expandSK", fun
    | [.int (.ofNat h), .int (.ofNat d), .bytes S, .int (.ofNat x), .int (.ofNat y), .int (.ofNat i)] => do
      let ⟨_⟩ ← layers h d
      let S ← vector? n S
      if hi : i < 2 ^ (h / d) ∧ _ then
        some [.bytes (S_XMSS S x y hi.2), .bytes (XMSSMT_expandSK S x y hi.2 ⟨i, hi.1⟩).flatten]
      else none
    | _ => none)]

end

def setter (name : String) (bits : Nat) (f : Address → (x : Nat) → x < 2 ^ bits → Address) : Op :=
  (name, fun
    | [.bytes A, .int (.ofNat x)] => do
      let A ← vector? 32 A
      if h : _ then some [.bytes (f A x h)] else some [.fail]
    | _ => none)

/-- The hash of the empty string, `n`, `w` and `len`. -/
def describe (f : Family) : List Value :=
  letI := f.functions
  [.bytes (f.hash [] (f.within (by simp))), .int n, .int w, .int len]

def oid (PK : Bytes) : Nat := natOfBytesBE (PK.take 4)

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) <|
  (@withSuite (Suite.of .SHA2_256).P (Suite.of .SHA2_256).fits).map (fun (name, _) => (name, fun
    | .int (.ofNat f) :: .int (.ofNat n) :: .int (.ofNat w) :: args =>
      match suite f n w with
      | some ⟨P, fits⟩ => do (← (@withSuite P fits).lookup name) args
      | none => some [.fail]
    | _ => none)) ++ [
  ("toByte", fun
    | [.int (.ofNat x), .int (.ofNat y)] => if h : _ then some [.bytes (toByte x y h)] else some [.fail]
    | _ => none),
  setter "setLayerAddress" 32 @setLayerAddress, setter "setTreeAddress" 64 @setTreeAddress,
  setter "setType" 32 @setType, setter "setOTSAddress" 32 @setOTSAddress,
  setter "setChainAddress" 32 @setChainAddress, setter "setHashAddress" 32 @setHashAddress,
  setter "setLTreeAddress" 32 @setLTreeAddress, setter "setTreeHeight" 32 @setTreeHeight,
  setter "setTreeIndex" 32 @setTreeIndex, setter "setKeyAndMask" 32 @setKeyAndMask,
  ("getTree", fun
    | [.bytes A] => do let A ← vector? 32 A; some [.int (getTreeHeight A), .int (getTreeIndex A)]
    | _ => none),
  ("base_w", fun
    | [.bytes X, .int (.ofNat w), .int (.ofNat l)] =>
      if h : _ then some ((base_w X w l h).toList.map fun x : Fin w => .int x.val) else some [.fail]
    | _ => none),
  ("Within", fun
    | [.int (.ofNat f), .int (.ofNat l)] => do
      let f ← WOTSP.registry.lookup f
      some [bool (@decide _ (within f l))]
    | _ => none),
  ("WOTSP.registry", fun
    | [.int (.ofNat i)] => result (describe <$> WOTSP.registry.lookup i)
    | _ => none),
  ("XMSS.registry", fun
    | [.int (.ofNat i)] => result do let (f, h) ← XMSS.registry.lookup i; some (describe f ++ [.int h])
    | _ => none),
  ("XMSSMT.registry", fun
    | [.int (.ofNat i)] => result do let (f, h, d) ← XMSSMT.registry.lookup i; some (describe f ++ [.int h, .int d])
    | _ => none),
  -- The public key names the parameter set.
  ("XMSS.verify", fun
    | [.bytes Sig, .bytes M, .bytes PK] => result do
      let (f, h) ← XMSS.registry.lookup (oid PK)
      @verify f.functions (Suite.of f).fits h Sig M PK
    | _ => none),
  ("XMSSMT.verify", fun
    | [.bytes Sig, .bytes M, .bytes PK] => result do
      let (f, h, d) ← XMSSMT.registry.lookup (oid PK)
      @verifyMT f.functions (Suite.of f).fits h d Sig M PK
    | _ => none)]

end Run.Rfc8391Second
