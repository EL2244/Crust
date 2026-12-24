import Run.Domain
import Standards.Rfc9382

/-! An operation on a suite has the form `name-ROW …` for a row of Table 1, and `name-small DOMAIN M N MAX …` for a curve
given by its domain parameters, with SHA-256 on fewer than `MAX` bytes and HMAC. In `name-given DOMAIN M N BITS …` the
hash function is SHA-256, SHA-384 or SHA-512. Elements are written as their encodings. -/
namespace Run.Rfc9382
open Standards Standards.Rfc9382 Run.Domain

def scalar (G : Group) : Reader (GF G.p) := do GF.ofNat? G.p (← nat)
def element (G : Group) : Reader G := do G.decode (← bytes)
def rest : Reader (List Bytes) := fun args => do
  pure (← args.mapM fun | .bytes x => some x | _ => none, [])
def text : Reader String := do pure (String.ofList ((← bytes).map fun b => Char.ofNat b.toNat))

/-- The result of a party, and what it sends. -/
def showParty {n : Nat} (party : Party (Vector Byte n)) (arriving : List Bytes) : List Value :=
  let (result, sent) := party.on arriving
  result.elim .fail (.bytes ·.toList) :: sent.map .bytes


def smallHash : Reader Hash := do
  let max ← nat
  if h : 96 < max ∧ max ≤ 2 ^ 61 then pure ⟨64, 32, max, fun M _ => Fips180.SHA256.bytes M (by bound), by omega⟩
  else failure

def sha2 : Reader Hash := do
  [(256, Fips180.SHA256.bytes), (384, Fips180.SHA384.bytes), (512, Fips180.SHA512.bytes)].lookup (← nat)

def family {S : Type 1} (rows : List (String × S)) (small : Points → Hash → Option S) (name : String)
    (f : S → Reader (List Value)) : List Op :=
  let given (kind : String) (hash : Reader Hash) := op (name ++ kind) do
    let ⟨_, D⟩ ← domain
    let G := weierstrass D false
    let (M, N, H) := (← element G, ← element G, ← hash)
    (small ⟨G, M, N⟩ H).elim (pure [.fail]) f
  given "-small" smallHash :: given "-given" sha2 :: rows.map fun (row, S) => op (name ++ "-" ++ row) (f S)

def suites := family [
    ("P256-SHA256-HMAC", P256_SHA256_HKDF_HMAC), ("P256-SHA512-HMAC", P256_SHA512_HKDF_HMAC),
    ("P384-SHA256-HMAC", P384_SHA256_HKDF_HMAC), ("P384-SHA512-HMAC", P384_SHA512_HKDF_HMAC),
    ("P521-SHA512-HMAC", P521_SHA512_HKDF_HMAC), ("edwards25519-SHA256-HMAC", edwards25519_SHA256_HKDF_HMAC),
    ("edwards448-SHA512-HMAC", edwards448_SHA512_HKDF_HMAC),
    ("P256-SHA256-CMAC", P256_SHA256_HKDF_CMAC), ("P256-SHA512-CMAC", P256_SHA512_HKDF_CMAC)]
  fun E H => if h : Fits E H then some (withHMAC E H h) else none

/-- What section 6 prints for a curve, and Appendix A on it. -/
def curveOps (id : String) (G : Group) {n : Nat} (format : Vector Byte n → Vector Byte n) (M N : Vector Byte n)
    (name : String) : List Op := [
  op ("printed-" ++ id) do pure [.bytes M, .bytes (seedM name), .bytes N, .bytes (seedN name)],
  op ("format-" ++ id) do pure [.bytes (format (← vector? n (← bytes)))],
  op ("order-" ++ id) do pure [truth (G.hasOrderP (← element G))],
  op ("generate-" ++ id) do
    let seed ← bytes
    if h : _ then pure [.bytes (← generate G format seed h)] else failure]

def ops : List Op :=
  suites "group" (fun S => do
    pure [.int S.G.p, .int S.G.h, .int S.G.size, .int S.G.scalarSize, .bytes S.G.I, .bytes S.G.P, .bytes S.M, .bytes S.N]) ++
  suites "decode" (fun S => do pure [(S.G.decode (← bytes)).elim .fail (.bytes ·)]) ++
  -- The hash function stands for MHF.
  suites "w" (fun S => do
    let pw ← bytes
    if h : _ then pure [.int (S.w (fun _ => S.Hash pw h) pw).val] else failure) ++
  suites "shares" (fun S => do
    let (w, x, y) := (← scalar S.G, ← scalar S.G, ← scalar S.G)
    pure [.bytes (S.pA w x), .bytes (S.pB w y), .bytes (S.KA w x (S.pB w y)), .bytes (S.KB w y (S.pA w x))]) ++
  suites "TT" (fun S => do
    let (A, B, pA, pB, K, w) := (← bytes, ← bytes, ← element S.G, ← element S.G, ← element S.G, ← scalar S.G)
    pure [if h : _ then .bytes (S.TT A B pA pB K w h) else .fail]) ++
  suites "secrets" (fun S => do
    let TT ← bytes
    pure (if h : _ then [.bytes (S.secrets TT h).1, .bytes (S.secrets TT h).2] else [.fail])) ++
  suites "confirmationKeys" (fun S => do
    let (Ka, AAD) := (← vector? _ (← bytes), ← bytes)
    pure (if h : _ then [.bytes (S.confirmationKeys Ka ⟨AAD, h⟩).1, .bytes (S.confirmationKeys Ka ⟨AAD, h⟩).2]
      else [.fail])) ++
  suites "KDF" (fun S => do
    let (ikm, salt, info, L) := (← bytes, ← bytes, ← bytes, ← nat)
    pure [if h : _ then .bytes (S.KDF ikm salt info L h) else .fail]) ++
  suites "MAC" (fun S => do
    let (key, message) := (← vector? _ (← bytes), ← bytes)
    pure [if h : _ then .bytes (S.MAC key message h) else .fail]) ++
  suites "A" (fun S => do
    let (A, B, AAD, w, x, arriving) := (← bytes, ← bytes, ← bytes, ← scalar S.G, ← scalar S.G, ← rest)
    if h : _ ∧ _ then pure (showParty (S.partyA A B ⟨AAD, h.1⟩ w x h.2) arriving) else failure) ++
  suites "B" (fun S => do
    let (A, B, AAD, w, y, arriving) := (← bytes, ← bytes, ← bytes, ← scalar S.G, ← scalar S.G, ← rest)
    if h : _ ∧ _ then pure (showParty (S.partyB A B ⟨AAD, h.1⟩ w y h.2) arriving) else failure) ++
  suites "PermittedRandom" (fun S args => do
    let values ← args.mapM fun | .int (.ofNat x) => GF.ofNat? S.G.p x | _ => none
    pure ([truth (@decide (S.G.PermittedRandom values) (by unfold Group.PermittedRandom; infer_instance))], [])) ++
  -- A multiple of `P` stands for hash_to_curve.
  suites "perUserSuite" (fun S => do
    let (A, B) := (← bytes, ← bytes)
    pure (if h : _ then
      let T := S.perUser (natOfBytesBE · • S.G.P) A B h
      [.bytes T.M, .bytes T.N] else [.fail])) ++
  suites "symmetricSuite" (fun S => do
    let T := S.symmetric (natOfBytesBE · • S.G.P)
    pure [.bytes T.M, .bytes T.N]) ++
  suites "PermittedVariant" (fun S => do
    let (determined, M, N) := (← flag, ← element S.G, ← element S.G)
    let permitted (T : Ciphersuite) := @decide (T.PermittedVariant (natOfBytesBE · • T.G.P) determined) (by
      unfold Ciphersuite.PermittedVariant
      exact @instDecidableOr _ _ _ (@instDecidableAnd _ _ (T.G.decidable ..) (T.G.decidable ..)))
    pure [truth (permitted { S with M, N })]) ++
  curveOps "P256" (P256 true) formatWeierstrass P256.M P256.N P256.name ++
  curveOps "P384" (P384 true) formatWeierstrass P384.M P384.N P384.name ++
  curveOps "P521" (P521 true) formatWeierstrass P521.M P521.N P521.name ++
  curveOps "edwards25519" edwards25519 id edwards25519.M edwards25519.N edwards25519.name ++
  curveOps "edwards448" edwards448 formatEdwards448 edwards448.M edwards448.N edwards448.name ++ [
  op "len" do
    let S ← bytes
    if h : _ then pure [.bytes (len S h)] else failure,
  op "PermittedIdentities" do
    let (implicit, A, B) := (← flag, ← bytes, ← bytes)
    pure [truth (@decide (Ciphersuite.PermittedIdentities implicit A B)
      (by unfold Ciphersuite.PermittedIdentities; infer_instance))],
  op "blocks" do pure [.bytes (blocks (← vector? 32 (← bytes)) (← nat))],
  -- These give the input of hash_to_curve.
  op "other" do
    let x ← text
    pure [.bytes (otherM id x), .bytes (otherN id x)],
  op "perUser" do
    let (H, A, B) := (← smallHash, ← bytes, ← bytes)
    pure (if h : _ then [.bytes (perUserM id H A B h), .bytes (perUserN id H A B h)] else [.fail]),
  op "symmetric" do
    let H ← smallHash
    if h : _ then pure [.bytes (symmetricM id H h)] else failure]

end Run.Rfc9382
