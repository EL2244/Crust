import Run.Rfc9382
import Standards.Rfc9383

/-! The operations have the forms of `Run.Rfc9382`. A context that is omitted is written `fail`. -/
namespace Run.Rfc9383
open Standards Standards.Rfc9383 Run.Domain Run.Rfc9382

def suites := family [
    ("P256-SHA256-HMAC", P256_SHA256_HKDF_HMAC), ("P256-SHA512-HMAC", P256_SHA512_HKDF_HMAC),
    ("P384-SHA256-HMAC", P384_SHA256_HKDF_HMAC), ("P384-SHA512-HMAC", P384_SHA512_HKDF_HMAC),
    ("P521-SHA512-HMAC", P521_SHA512_HKDF_HMAC), ("edwards25519-SHA256-HMAC", edwards25519_SHA256_HKDF_HMAC),
    ("edwards448-SHA512-HMAC", edwards448_SHA512_HKDF_HMAC),
    ("P256-SHA256-CMAC", P256_SHA256_HKDF_CMAC), ("P256-SHA512-CMAC", P256_SHA512_HKDF_CMAC)]
  fun E H => if h : Fits E H then some (withHMAC E H h) else none

def context : Reader (Option Bytes) := do
  match ← value with
  | .bytes x => pure (some x)
  | .fail => pure none
  | _ => failure

def ops : List Op :=
  suites "points" (fun S => do pure [.bytes S.M, .bytes S.N]) ++
  suites "PermittedPoints" (fun S => do
    pure [truth (@decide S.PermittedPoints (by unfold Ciphersuite.PermittedPoints; infer_instance))]) ++
  -- The PBKDF repeats its input, with a counter added to each byte.
  suites "derive" (fun S => do
    let (n, pw, idProver, idVerifier) := (← nat, ← bytes, ← bytes, ← bytes)
    let PBKDF (s : Bytes) : Vector Byte (2 * n) := .ofFn fun i => s[i.val % s.length]! + .ofNat 8 i
    if h : _ ∧ _ then
      let (w0, w1) := derive S.G PBKDF pw idProver idVerifier h.1 h.2
      pure [.int w0.val, .int w1.val]
    else pure [.fail]) ++
  -- The output of the PBKDF is given.
  suites "register" (fun S => do
    let n ← nat
    let output ← vector? (2 * n) (← bytes)
    if h : _ then
      let (w0, w1) := derive S.G (fun _ => output) [] [] [] (by simp) h
      pure [.int w0.val, .bytes (S.L w1)]
    else pure [.fail]) ++
  suites "L" (fun S => do pure [.bytes (S.L (← scalar S.G))]) ++
  suites "shares" (fun S => do
    let (w0, w1, x, y) := (← scalar S.G, ← scalar S.G, ← scalar S.G, ← scalar S.G)
    let (X, Y) := (S.shareP w0 x, S.shareV w0 y)
    pure ([X, Y, S.proverZ w0 x Y, S.proverV w0 w1 Y, S.verifierZ w0 y X, S.verifierV y (S.L w1)].map (.bytes <| S.G.encode ·))) ++
  suites "TT" (fun S => do
    let (Context, idProver, idVerifier) := (← context, ← bytes, ← bytes)
    let (X, Y, Z, V, w0) := (← element S.G, ← element S.G, ← element S.G, ← element S.G, ← scalar S.G)
    pure [if h : _ then .bytes (S.TT Context idProver idVerifier X Y Z V w0 h) else .fail]) ++
  suites "K_main" (fun S => do
    let (Context, idProver, idVerifier) := (← context, ← bytes, ← bytes)
    let (X, Y, Z, V, w0) := (← element S.G, ← element S.G, ← element S.G, ← element S.G, ← scalar S.G)
    if h : _ then
      let TT := S.TT Context idProver idVerifier X Y Z V w0 h
      if h : _ then pure [.bytes (S.K_main TT h)] else failure
    else failure) ++
  suites "keys" (fun S => do
    let (TT, X, Y) := (← bytes, ← element S.G, ← element S.G)
    if h : _ then
      let K_main := S.K_main TT h
      let (K_confirmP, K_confirmV) := S.K_confirm K_main
      pure [.bytes K_main, .bytes K_confirmP, .bytes K_confirmV, .bytes (S.confirmP K_confirmP Y),
        .bytes (S.confirmV K_confirmV X), .bytes (S.K_shared K_main)]
    else pure [.fail]) ++
  suites "RecommendedLengthHMAC" (fun S => do
    pure [truth (@decide (RecommendedLengthHMAC S.Hash (← nat)) (by unfold RecommendedLengthHMAC; infer_instance))]) ++
  suites "KDF" (fun S => do
    let (salt, IKM, info, L) := (← bytes, ← bytes, ← bytes, ← nat)
    pure [if h : _ then .bytes (S.KDF salt IKM info L h) else .fail]) ++
  suites "MAC" (fun S => do
    let (key, message) := (← vector? _ (← bytes), ← bytes)
    pure [if h : _ then .bytes (S.MAC key message h) else .fail]) ++
  suites "not_in_subgroup" (fun S => do pure [truth (not_in_subgroup (← element S.G))]) ++
  suites "ProverInit" (fun S => do
    let (x, X) := A.ProverInit S (← scalar S.G) (← scalar S.G)
    pure [.int x.val, .bytes X]) ++
  suites "ProverFinish" (fun S => do
    let r := A.ProverFinish S (← scalar S.G) (← scalar S.G) (← scalar S.G) (← element S.G)
    pure (r.elim [.fail] fun (Z, V) => [.bytes Z, .bytes V])) ++
  suites "VerifierFinish" (fun S => do
    let r := A.VerifierFinish S (← scalar S.G) (← element S.G) (← element S.G) (← scalar S.G)
    pure (r.elim [.fail] fun (Y, Z, V) => [.bytes Y, .bytes Z, .bytes V])) ++
  suites "ComputeTranscript" (fun S => do
    let (Context, idProver, idVerifier) := (← bytes, ← bytes, ← bytes)
    let (X, Y, Z, V, w0) := (← element S.G, ← element S.G, ← element S.G, ← element S.G, ← scalar S.G)
    pure [if h : _ then .bytes (A.ComputeTranscript S Context idProver idVerifier X Y Z V w0 h) else .fail]) ++
  suites "ComputeKeySchedule" (fun S => do
    let TT ← bytes
    if h : _ then
      let (K_confirmP, K_confirmV, K_shared) := A.ComputeKeySchedule S TT h
      pure [.bytes K_confirmP, .bytes K_confirmV, .bytes K_shared]
    else pure [.fail]) ++
  suites "Prover" (fun S => do
    let (Context, idProver, idVerifier) := (← bytes, ← bytes, ← bytes)
    let (w0, w1, x, arriving) := (← scalar S.G, ← scalar S.G, ← scalar S.G, ← rest)
    if h : _ then pure (showParty (A.Prover S Context idProver idVerifier w0 w1 x h) arriving) else failure) ++
  suites "Verifier" (fun S => do
    let (Context, idProver, idVerifier) := (← bytes, ← bytes, ← bytes)
    let (w0, L, y, arriving) := (← scalar S.G, ← element S.G, ← scalar S.G, ← rest)
    if h : _ then pure (showParty (A.Verifier S Context idProver idVerifier w0 L y h) arriving) else failure) ++ [
  op "scryptParameters" do
    let (N, r, p) := scryptParameters
    pure [.int N, .int r, .int p],
  op "RecommendedIdentities" do
    let (implicit, idProver, idVerifier) := (← flag, ← bytes, ← bytes)
    pure [truth (@decide (Ciphersuite.RecommendedIdentities implicit idProver idVerifier)
      (by unfold Ciphersuite.RecommendedIdentities; infer_instance))],
  op "PermittedLengthCMAC" do
    let (k, length) := (← nat, ← nat)
    pure [truth (@decide (PermittedLengthCMAC k length) (by unfold PermittedLengthCMAC; infer_instance))],
  op "minimumLength" do pure [.int (minimumLength (← nat) (← nat))]]

end Run.Rfc9383
