import Run.Rfc9846Second
import Standards.Rfc9001Second

/-! A receiver is given the number that it expects, of which it replaces the last bytes. -/
namespace Run.Rfc9001Second
open Standards Standards.Rfc9846Second Standards.Rfc9001Second Rfc9846Second Rfc2104

def id? (x : Bytes) : Option ConnectionID := if h : _ then some ⟨x, h⟩ else none
def recover (expected : Nat) (x : Bytes) : Option Number :=
  below _ (expected / 256 ^ x.length * 256 ^ x.length + value x)
def naturals (args : List Value) : Option (List Nat) := args.mapM fun | .int (.ofNat n) => some n | _ => none
def pairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []
instance {l : List (Nat × Nat)} : Decidable (Monotone l) := by unfold Monotone; infer_instance
def number (x : Option Nat) : Value := x.elim .fail fun n => .int n
def packet (p : Packet) : List Value := [.bytes p.header, .int p.number.val, .bytes p.payload]

def ops : List Op :=
  family "generation" (fun H => fun
    | [.bytes s, .int (.ofNat n)] => do vec (generation H (← vector? _ s) n)
    | _ => none) ++ ([
  ("Table1", fun
    | [] => some ([PacketType.initial, .zeroRTT, .handshake, .retry, .versionNegotiation, .short].flatMap fun t =>
      [number (t.row.1.map (·.ctorIdx)), number (t.row.2.map (·.ctorIdx))])
    | _ => none),
  ("allowsEarly", fun
    | [.fail] => some [(allowsEarly none).elim .fail bit]
    | [.int (.ofNat n)] => some [(allowsEarly n).elim .fail bit]
    | _ => none),
  ("errorCode", fun | [.bytes [a]] => some [.int (errorCode a)] | _ => none),
  ("codes", fun | [] => some [.int KEY_UPDATE_ERROR, .int quic_transport_parameters] | _ => none),
  ("mask", fun
    | [.bytes c, .bytes hp, .bytes s] => (protection (code c)).elim (some [.fail]) fun Q => do
      vec (some (Q.masking.mask (← vector? _ hp) (← vector? _ s)))
    | _ => none),
  ("limits", fun
    | [.bytes c, .int (.ofNat n)] => do let Q ← protection (code c); some [bit (Q.mayEncrypt n), bit (Q.mayFail n)]
    | _ => none),
  ("initial", fun
    | [.bytes id] => some ((id? id).elim [.fail] fun id =>
      vec (initialPRK id) ++ vec (initialSecret id .client) ++ vec (initialSecret id .server))
    | _ => none),
  ("initialKeys", fun
    | [.bytes s] => do
      let (k, hp) ← keysAt initialProtection (← vector? _ s) 0
      some [.bytes k.key, .bytes k.iv, .bytes hp]
    | _ => none),
  ("keysAt", fun
    | [.bytes c, .bytes s, .int (.ofNat n)] => do
      let Q ← protection (code c)
      let (k, hp) ← keysAt Q (← vector? _ s) n
      some [.bytes k.key, .bytes k.iv, .bytes hp, bit (phase n)]
    | _ => none),
  ("mayInitiate", fun
    | [.int (.ofNat a), .fail] => some [bit (mayInitiate a none)]
    | [.int (.ofNat a), .int (.ofNat b)] => some [bit (mayInitiate a b)]
    | _ => none),
  ("monotone", fun args => do some [bit (decide (Monotone (pairs (← naturals args))))]),
  ("choices", fun
    | .bits [every, b] :: .int (.ofNat n) :: .int (.ofNat pn) :: current => do
      some ((choices (if every then .every else .some) n (← naturals current) b pn).map fun c => .int c.ctorIdx)
    | _ => none),
  ("first", fun | [.bytes [b]] => some [bit (isLong b), .int (numberLength b), bit (keyPhase b)] | _ => none),
  ("longMiddle", fun
    | [.bytes v, .bytes d, .bytes s, .bytes length] => do bytes (longMiddle (← vector? _ v) (← id? d) (← id? s) none length)
    | [.bytes v, .bytes d, .bytes s, .bytes n, .bytes token, .bytes length] => do
      bytes (longMiddle (← vector? _ v) (← id? d) (← id? s) (some (n, token)) length)
    | _ => none),
  ("sample", fun | [.bytes X, .int (.ofNat offset)] => vec (sample X offset) | _ => none),
  ("masked", fun
    | [.bytes mask, .bytes (first :: X), .int (.ofNat offset)] => do bytes (masked (← vector? _ mask) first offset (first :: X))
    | _ => none),
  ("protect", fun
    | [.bytes c, .bytes key, .bytes iv, .bytes hp, .bytes (first :: middle), .int (.ofNat pn), .bytes payload] => do
      let Q ← protection (code c)
      bytes (protect Q (← vector? _ hp) (← keys _ key iv) ⟨first, middle, ← below _ pn, payload⟩)
    | _ => none),
  ("unprotect", fun
    | [.bytes c, .bytes key, .bytes iv, .bytes hp, .int (.ofNat offset), .int (.ofNat expected), .bytes X] => do
      let Q ← protection (code c)
      let k ← keys _ key iv
      some ((unprotect Q (← vector? _ hp) (recover expected) (fun _ _ => some k) offset X).elim [.fail] packet)
    | _ => none),
  -- The keys are those of generation `n` or the next, by the Key Phase bit.
  ("unprotect-phase", fun
    | [.bytes c, .bytes s, .int (.ofNat n), .int (.ofNat offset), .int (.ofNat expected), .bytes X] => do
      let Q ← protection (code c)
      let s ← vector? _ s
      let keys (first) (_) := (·.1) <$> keysAt Q s (if keyPhase first = phase n then n else n + 1)
      some ((unprotect Q (← keysAt Q s n).2 (recover expected) keys offset X).elim [.fail] packet)
    | _ => none),
  ("retryKeys", fun | [] => some [.bytes retrySecret, .bytes retryKeys.key, .bytes retryKeys.iv] | _ => none),
  ("retryTag", fun | [.bytes o, .bytes r] => do vec (retryTag (← id? o) r) | _ => none),
  ("retryValid", fun | [.bytes o, .bytes X] => do some [bit (retryValid (← id? o) X)] | _ => none)] : List Op)

end Run.Rfc9001Second
