import Run.Rfc9180
import Standards.Rfc9458Second

/-! Algorithms are given by their identifiers. The random input of a KEM is the ephemeral private key. A refusal is
followed by the number of the error, counted from 0, where the text tells errors apart. -/
namespace Run.Rfc9458Second
open Standards Standards.Rfc9180 Standards.Rfc9458Second Run.Domain Run.Rfc9180

def number (w : Nat) : Reader (BitVec w) := do
  let n ← nat
  if h : _ then pure (.ofNatLT n h) else failure

def known (id : BitVec 16) : Option Nat := (kems.find? (·.D.kem_id = id)).map (·.D.Npk)

def labels : Reader Labels := do pure ⟨← bytes, ← bytes⟩

/-- A suite, with the readers of its private keys and random inputs. -/
def suite (ℓ : Labels) (f : (C : Suite ℓ) → Reader C.KEM.PrivateKey → Reader C.KEM.EncapRandom → Reader (List Value)) :
    Reader (List Value) := do
  let id ← nat
  let some k := kems.find? (·.D.kem_id.toNat = id) | failure
  let D : DHKEM := { k.D with Random := k.D.PrivateKey, GenerateKeyPair sk := (k.D.pk sk).map (sk, ·) }
  let (K, A) := (← kdf, ← aead)
  if h : _ then if h' : _ then f ⟨⟨D.toKEM, K, A, h⟩, h'⟩ k.key k.key else failure else failure

def rows (ℓ : Labels) : Nat → (List (Row ℓ) → Reader (List Value)) → Reader (List Value)
  | 0, f => f []
  | n + 1, f => do
    let key_id ← number 8
    suite ℓ fun C key _ => do
      let skR ← key
      rows ℓ n fun rest => f (⟨key_id, C, skR⟩ :: rest)

def times {α : Type} (r : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => r

def config : Reader (Option KeyConfig) := do
  let (key_id, kem_id, pk, symmetric) := (← number 8, ← number 16, ← bytes, ← times (number 32))
  pure (if h : _ then some ⟨key_id, kem_id, first pk.length pk, first symmetric.length symmetric, h⟩ else none)

def showConfig (c : KeyConfig) : List Value :=
  [.int c.key_id.toNat, .int c.kem_id.toNat, .bytes c.publicKey, .int c.n] ++ c.symmetric.toList.map (.int ·.toNat)

def exchange (name : String) (f : {C : Suite bhttp} → Exchange C → Reader (List Value)) : Op :=
  op name (suite bhttp fun C _ _ => do f (C := C) ⟨← vector _, ← vector _⟩)

def ops : List Op := [
  op "word" do
    let (X, i, w) := (← bytes, ← nat, ← nat)
    pure (if h : _ then [.bytes (slice X i w h), .int (word X i w h).toNat] else [.fail]),
  op "config" do pure (result (← config) fun c => [.bytes c.bytes]),
  op "readConfig" do
    pure (match KeyConfig.read known (← bytes) with | .ok c => showConfig c | .error e => [.fail, .int e.ctorIdx]),
  op "collection" do
    let configs := (← times config).mapM fun c => c.bind fun c => if h : _ then some ⟨c, h⟩ else none
    pure (result (configs.bind fun l => if h : _ then some (collection l h) else none) fun X => [.bytes X]),
  op "frames" do pure (result (frames (← bytes)) (·.map .bytes)),
  op "readCollection" do pure (result (readCollection known (← flag) (← bytes)) (·.flatMap showConfig)),
  op "labels" do
    let ℓ := Labels.of (.ofList ((← bytes).map (.ofNat ·.toNat)))
    pure [.bytes ℓ.request, .bytes ℓ.response],
  op "bhttp" do pure [.bytes bhttp.request, .bytes bhttp.response],
  op "info" (suite bhttp fun C _ _ => do pure [.bytes (info bhttp (hdr (← number 8) C))]),
  -- From an encoded configuration.
  op "encapsulateRequest" do
    suite (← labels) fun C _ random => do
      let (.ok c, request, r) := (KeyConfig.read known (← bytes), ← bytes, ← random) | failure
      pure (result ((c.pkR C).bind (encapsulateRequest C c.key_id · request r)) fun (X, e) =>
        [.bytes X, .bytes e.enc, .bytes e.secret]),
  op "decapsulateRequest" do
    rows (← labels) (← nat) fun gateway => do
      pure (match decapsulateRequest gateway (← bytes) with
        | .ok r => [.bytes r.request, .bytes r.exchange.enc, .bytes r.exchange.secret]
        | .error e => [.fail, .int e.ctorIdx]),
  exchange "keys" fun e => do
    let nonce ← vector _
    pure (.bytes (e.prk nonce) :: e.keyed nonce fun key nonce aad => [.bytes key, .bytes nonce, .bytes aad]),
  exchange "encapsulateResponse" fun e => do
    pure (one (e.encapsulate (← bytes) (← rbg _))),
  exchange "decapsulateResponse" fun e => do
    pure (result (e.decapsulate (← bytes)) fun x => [.bytes x])]

end Run.Rfc9458Second
