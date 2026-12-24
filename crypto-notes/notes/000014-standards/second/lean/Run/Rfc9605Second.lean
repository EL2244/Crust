import Run.Rfc9180
import Run.Rfc9420
import Standards.Rfc9605Second

/-! Suites are given by their values. A refusal is followed by the number of the error, counted from 0, where the
text tells errors apart. -/
namespace Run.Rfc9605Second
open Standards Standards.Rfc9605Second Run.Domain
open Run.Rfc9180 (vector result one)
open Run.Rfc9420 (times)

def number (w : Nat) : Reader (BitVec w) := do
  let n ← nat
  if h : _ then pure (.ofNatLT n h) else failure

instance : DecidablePred Reserved := fun _ => inferInstanceAs (Decidable (_ ∨ _))

def suite : Reader Suite := do registry (← number 16)
def baseKey (S : Suite) : Reader (BaseKey S) := do
  let k ← bytes
  if h : _ then pure ⟨k, h⟩ else failure
def compound : Reader Compound := do
  let Nt ← nat
  if h : _ then pure (AES_128_CTR_HMAC_SHA256 Nt h) else failure
def ratio : Reader Rat := do pure ((← nat) / (← nat))
def showRatio (q : Rat) : List Value := [.int q.num, .int q.den]

/-- One call on a client: 0 and 1 add a key for sending and receiving, 2 encrypts, 3 and 4 decrypt (4 strictly), and
5 adds a key for sending with its next CTR value. -/
def call {S : Suite} (c : Client S) : Reader (Client S × List Value) := do
  match ← nat with
  | 0 => pure (c.addSendKey (← number 64) (← baseKey S), [])
  | 1 => pure (c.addRecvKey (← number 64) (← baseKey S), [])
  | 2 => pure (match c.send (← number 64) (← bytes) (← bytes) with
    | .ok (X, c) => (c, [.bytes X])
    | .error e => (c, [.fail, .int e.ctorIdx]))
  | 5 =>
    let (KID, k, next) := (← number 64, ← baseKey S, ← nat)
    if h : _ then pure (c.set KID (.sending k ⟨next, h⟩), []) else failure
  | strict => pure (c, match c.decrypt (strict = 4) (← bytes) (← bytes) with
    | .ok x => [.bytes x]
    | .error (.noKey KID) => [.fail, .int 0, .int KID.toNat]
    | .error .discard => [.fail, .int 1])

def ops : List Op := [
  op "encode" do pure [.bytes (Header.of (← number 64) (← number 64)).bytes],
  op "split" do
    pure (result (split (← bytes)) fun (H, X) =>
      [.int H.KID.value.toNat, .int H.CTR.value.toNat, .bits [decide H.Minimal], .bytes H.bytes, .bytes X]),
  op "suite" do
    let value ← number 16
    pure (.bits [decide (Reserved value)] ::
      result (registry value) fun S => [S.Hash.L, S.Nk, S.Nn, S.Nt].map fun n : Nat => .int n),
  op "derive" do
    let S ← suite
    let (k, KID, CTR) := (← baseKey S, ← number 64, ← number 64)
    pure ([label S "key" KID, label S "salt" KID, sframe_secret k, sframe_key k KID, sframe_salt k KID,
      nonce (sframe_salt k KID) CTR].map .bytes),
  op "additional" do
    let S ← suite
    pure [.bytes (keyed (fun _ _ aad => aad) (← baseKey S) (.of (← number 64) (← number 64)) (← bytes))],
  op "encrypt" do
    let S ← suite
    pure (result (encrypt (← baseKey S) (← number 64) (← number 64) (← bytes) (← bytes)) fun X => [.bytes X]),
  op "client" do
    let S ← suite
    let (_, out) ← (List.range (← nat)).foldlM (fun (c, out) _ => do
      let (c, x) ← call c
      pure (c, out ++ x)) ((.create : Client S), [])
    pure out,
  op "counterBlock" do
    let (nonce, j) := (← vector 12, ← nat)
    pure [.bytes (counterBlock nonce j), .bytes (counterBlock32 nonce j)],
  op "subkeys" do
    let key ← vector 48
    pure [.bytes ((AES_128_CTR_HMAC_SHA256 0).enc_key key), .bytes ((AES_128_CTR_HMAC_SHA256 0).auth_key key)],
  op "takes" do pure [.bits [decide ((← compound).Takes (← nat) (← nat))]],
  op "Encrypt" do
    let S ← suite
    let (key, nonce, aad, pt) := (← vector _, ← vector _, ← bytes, ← bytes)
    pure (one (S.AEAD.Encrypt key nonce aad pt)),
  op "Decrypt" do
    let S ← suite
    pure (result (S.AEAD.Decrypt (← vector _) (← vector _) (← bytes) (← bytes)) fun x => [.bytes x]),
  op "ratcheted" do
    let S ← suite
    pure [.bytes (ratcheted (← baseKey S) (← nat))],
  op "senderKID" do
    let R ← nat
    if h : _ then pure [.int (senderKID R (← number _) (← nat) h).toNat] else failure,
  Rfc9420.withSuite "mlsBaseKey" fun K => do
    let S ← suite
    pure (one (mlsBaseKey S K.C (← vector _))),
  op "indexBits" do pure [.int (indexBits (← nat))],
  op "mlsKID" do
    let (S, E) := (← nat, ← nat)
    if h : _ then pure [.int (mlsKID S E (← number _) (← number _) (← nat) h).toNat] else failure,
  -- The epochs in the order of their introduction, and a KID.
  op "epochs" do
    let E ← nat
    let t := (← times nat).foldl (fun (t : Epochs E Nat) e => t.introduce e e) fun _ => none
    pure (result (t.find (← number 64)) fun e => [.int e]),
  op "rate" do pure (showRatio (attacker_success_rate (← ratio) (← nat))),
  op "overhead" do pure (showRatio (OverheadKbps (← nat) (← nat) (← nat) (← ratio)))]

end Run.Rfc9605Second
