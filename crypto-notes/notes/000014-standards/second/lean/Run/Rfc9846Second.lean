import Run.Rfc2104
import Standards.Rfc9846Second

/-! An omitted message or secret is given as `fail`, a handshake as its thirteen places, and an abort as `fail` with
the codes of the alerts. A list is given as its number of elements and the elements. -/
namespace Run.Rfc9846Second
open Standards Standards.Rfc9846Second Rfc2104

def flat : (T : Ty) → T.Val → List Value
  | .uint _, x => [.int x]
  | .constant .., _ | .empty, _ => []
  | .block _, X => [.bytes X]
  | .string .., X => [.bytes X]
  | .array _ T, l | .vector _ _ T, l => .int l.length :: l.flatMap (flat T)
  | .followed T U, (a, b) => flat T a ++ flat U b

def several {α : Type} (f : List Value → Option (α × List Value)) : Nat → List Value → Option (List α × List Value)
  | 0, rest => some ([], rest)
  | n + 1, args => do let (a, rest) ← f args; let (l, rest) ← several f n rest; some (a :: l, rest)

def built : (T : Ty) → List Value → Option (T.Val × List Value)
  | .uint _, .int (.ofNat x) :: rest => some (x, rest)
  | .constant .., rest | .empty, rest => some ((), rest)
  | .block n, .bytes X :: rest => do some (← vector? n X, rest)
  | .string .., .bytes X :: rest => some (X, rest)
  | .array _ T, .int (.ofNat n) :: rest | .vector _ _ T, .int (.ofNat n) :: rest => several (built T) n rest
  | .followed T U, args => do let (a, rest) ← built T args; let (b, rest) ← built U rest; some ((a, b), rest)
  | _, _ => none

def types : List (String × Ty) := [
  ("uint8", uint8), ("uint16", uint16), ("uint24", uint24), ("uint32", uint32), ("uint64", uint64), ("Datum", Datum),
  ("Data", Data), ("mandatory", mandatory), ("longer", longer), ("Color", Color), ("Taste", Taste), ("Mood", Mood),
  ("Handshake", Handshake), ("HkdfLabel", HkdfLabel), ("Record", Record), ("Nothing", .vector 0 9 .empty)]

def bytes (x : Option Bytes) : List Value := [x.elim .fail .bytes]
def vec {n : Nat} (x : Option (Vector Byte n)) : List Value := bytes (x.map (·.toList))
def bit (b : Bool) : Value := .bits [b]
def received {α : Type} (f : α → List Value) : Received α → List Value
  | .ok a => f a
  | .error alerts => .fail :: alerts.map fun a => .int a.code
def parsed (T : Option Ty) (X : Bytes) : List Value := (T.bind fun T => flat T <$> T.parse X).getD [.fail]
def written (T : Option Ty) (args : List Value) : Option (List Value) := do
  let T ← T
  let (v, []) ← built T args | none
  bytes (T.write v)

def optional : Value → Option (Option Bytes)
  | .bytes x => some x
  | .fail => some none
  | _ => none

def transcript (args : List Value) : Option Transcript := do
  let l ← args.mapM optional
  if l.length = 13 then some fun p => (l[Place.sequence.idxOf p]?).join else none

def connection : List Value → Option Connection
  | psk :: shared :: rest => do some ⟨← optional psk, ← optional shared, ← transcript rest⟩
  | _ => none

def sender (s : Bool) : Sender := if s then .server else .client

def terms : List Term := [
  earlySecret, binderKey true, binderKey false, Traffic.early.secret, earlyExporterSecret .clientHello₁,
  clientEarlyTrafficSecret .clientHello₂, earlyExporterSecret .clientHello₂, handshakeSecret,
  (Traffic.handshake .client).secret, (Traffic.handshake .server).secret, mainSecret,
  applicationTrafficSecret₀ .client, applicationTrafficSecret₀ .server, exporterSecret, resumptionSecret]

def mode : List Value → Option (Mode × List Value)
  | .int 0 :: rest => some (.server, rest)
  | .int 1 :: rest => some (.client, rest)
  | .int 2 :: .bits [s] :: .bytes request :: .int (.ofNat N) :: rest => some (.postHandshake (sender s) request N, rest)
  | _ => none

def hashed : List Op :=
  -- The bits select terms.
  family "secrets" (fun H => fun
    | .bits chosen :: args => do
      let c ← connection args
      some (((terms.zip chosen).filter (·.2)).flatMap fun (t, _) => vec (c.secret H t))
    | _ => none) ++
  family "generation" (fun H => fun
    | .bits [s] :: .int (.ofNat N) :: args => do vec ((← connection args).secret H (Traffic.application (sender s) N).secret)
    | _ => none) ++
  family "through" (fun H => fun
    | .int (.ofNat i) :: args => do bytes ((← transcript args).through H (← Place.sequence[i]?))
    | _ => none) ++
  family "Extract" (fun H => fun | [.bytes salt, .bytes IKM] => vec (Extract H salt IKM) | _ => none) ++
  family "HMAC" (fun H => fun | [.bytes K, .bytes text] => vec (HMAC H K text) | _ => none) ++
  family "ExpandLabel" (fun H => fun
    | [.bytes s, .bytes l, .bytes c, .int (.ofNat n)] => vec (ExpandLabel H s l c n)
    | _ => none) ++
  family "DeriveSecret" (fun H => fun | [.bytes s, .bytes l, .bytes m] => vec (DeriveSecret H s l m) | _ => none) ++
  family "nextSecret" (fun H => fun | [.bytes s] => vec (nextSecret H s) | _ => none) ++
  family "finishedKey" (fun H => fun | [.bytes s] => vec (finishedKey H s) | _ => none) ++
  family "mac" (fun H => fun | [.bytes s, .bytes m] => vec (mac H H s m) | _ => none) ++
  family "verifyData" (fun H args => do
    let (m, certificate :: verify :: rest) ← mode args | none
    vec (verifyData H (← connection rest) m (← optional certificate) (← optional verify))) ++
  family "signedString" (fun H => fun
    | [.bits [s], .bytes context, .bytes certificate] => bytes (signedString H (sender s) context certificate)
    | _ => none) ++
  family "checkMAC" (fun H => fun
    | [.bytes expected, .bytes got] => do received (fun _ => []) (checkMAC H (← vector? _ expected) got)
    | _ => none) ++
  family "binder" (fun H => fun
    | [.bytes psk, .bits [external], .bytes M] => vec (binder .associated H psk external none M)
    -- After a retry under SHA-256, in both readings.
    | [.bytes psk, .bits [external], .bytes M, .bytes hello, .bytes retry] =>
      let retry := some (Fips180.SHA256.bytes, hello, retry)
      some (vec (binder .associated H psk external retry M) ++ vec (binder .negotiated H psk external retry M))
    | _ => none) ++
  family "ticketPSK" (fun H => fun | [.bytes s, .bytes n] => vec (ticketPSK H s n) | _ => none) ++
  family "Exporter" (fun H => fun
    | [.bytes s, .bytes l, c, .int (.ofNat n)] => do vec (Exporter H s l (← optional c) n)
    | _ => none)

def code (x : Bytes) : CipherSuite.Val := x.map (·.toNat)
def keys (A : Rfc5116.AEAD) (key iv : Bytes) : Option (Keys A) := do some ⟨← vector? _ key, ← vector? _ iv⟩
def below (n x : Nat) : Option (Fin n) := if h : x < n then some ⟨x, h⟩ else none
def content (c : Content) : List Value := [.int c.type.toNat, .bytes c.fragment]

def records : List Op := [
  ("suite", fun
    | [.bytes c] => some ((suite (code c)).elim [.fail] fun S =>
      [S.AEAD.K_LEN, ivLength S.AEAD, S.AEAD.C_LEN 0, S.HASH.L].map fun x : Nat => .int x)
    | _ => none),
  ("trafficKeys", fun
    | [.bytes c, .bytes s] => do
      some ((trafficKeys (← suite (code c)) s).elim [.fail] fun k => [.bytes k.key, .bytes k.iv])
    | _ => none),
  ("plainRecord", fun
    | [.int (.ofNat t), .bytes x, .bits [initial]] => bytes (plainRecord ⟨.ofNat 8 t, x⟩ initial)
    | _ => none),
  ("receivePlain", fun | [.bytes r] => do received content (receivePlain (← Record.parse r)) | _ => none),
  ("nonce", fun | [.bytes iv, .int (.ofNat s)] => do vec (some (nonce (← vector? iv.length iv) s)) | _ => none),
  ("successor", fun
    | [.int (.ofNat s)] => do some [(successor (← below _ s)).elim .fail fun x => .int x.val]
    | _ => none),
  ("additionalData", fun
    | [.int (.ofNat t), .int (.ofNat v), .int (.ofNat n)] => vec (some (additionalData t v n))
    | _ => none),
  ("unpadded", fun | [.bytes x] => some ((unpadded x).elim [.fail] content) | _ => none),
  ("protect", fun
    | [.bytes c, .bytes key, .bytes iv, .int (.ofNat s), .int (.ofNat t), .bytes x, .int (.ofNat padding),
        .int (.ofNat limit)] => do
      bytes (protect (← keys (← suite (code c)).AEAD key iv) (← below _ s) ⟨.ofNat 8 t, x⟩ padding limit)
    | _ => none),
  ("deprotect", fun
    | [.bits [v], .bits [whole], .bytes c, .bytes key, .bytes iv, .int (.ofNat s), .bytes r, .int (.ofNat limit)] => do
      received content (deprotect v (if whole then .plaintext else .content)
        (← keys (← suite (code c)).AEAD key iv) (← below _ s) (← Record.parse r) limit)
    | _ => none),
  ("withinGCM", fun | [.int (.ofNat n)] => some [bit (withinGCM n)] | _ => none)]

def interval (n d : Nat) : Option (Fips186.Interval n) := if h : _ then some ⟨d, h⟩ else none
def curve : Nat → Option NistCurve
  | 0x17 => some .secp256r1
  | 0x18 => some .secp384r1
  | 0x19 => some .secp521r1
  | _ => none

/-- The group of a code point with a secret, which is given as bytes. -/
def withSecret (checked : Bool) (c : Nat) (x : Bytes) : Option ((G : Group) × G.Secret) :=
  match c, curve c with
  | _, some E => (interval _ (value x)).map (⟨E.group, ·⟩)
  | 0x1D, _ => (vector? 32 x).map (⟨montgomery Rfc7748.X25519 9, ·⟩)
  | 0x1E, _ => (vector? 56 x).map (⟨montgomery Rfc7748.X448 5, ·⟩)
  | _, _ => (Rfc7919.named c).elim none fun G =>
    if h : G.p.toNat = 0 then none else
      have : NeZero G.p.toNat := ⟨h⟩; some ⟨finiteField G.p.toNat G.g checked, value x⟩

def positive (x : Bytes) : Option Rfc8017.Positive := if h : _ then some ⟨value x, h⟩ else none

def publicKey : List Value → Option PublicKey
  | [.bits [rsae], .bytes n, .bytes e] => do some (.rsa rsae ⟨← positive n, ← positive e⟩)
  | [.int 25519, .bytes A] => .ed25519 <$> vector? _ A
  | [.int 448, .bytes A] => .ed448 <$> vector? _ A
  | [.int (.ofNat c), .bytes Q] => do let E ← curve c; some (.ec E (← E.point (← vector? _ Q)))
  | _ => none

def signer : List Value → Option Signer
  | [.bits [rsae], .bytes n, .bytes d, .bytes salt] => do
    some (.rsa rsae (.first (← positive n) (← positive d)) (vector? · salt))
  | [.int 25519, .bytes k] => .ed25519 <$> vector? _ k
  | [.int 448, .bytes k] => .ed448 <$> vector? _ k
  | [.int (.ofNat c), .bytes d, .bytes k] => do
    let E ← curve c
    let k ← interval _ (value k)
    some (.ec E (← interval _ (value d)) fun _ => k)
  | _ => none

def digest : Digest → Value := fun d => .int d.function.L

def asymmetric : List Op := [
  ("group", fun
    | [.int (.ofNat c)] => some ((group true c).elim [.fail] fun G => [.int G.shareLength, .int G.secretLength])
    | _ => none),
  ("share", fun
    | [.int (.ofNat c), .bytes x] => (withSecret true c x).elim none fun G => vec (G.1.share G.2)
    | _ => none),
  ("receive", fun
    | [.bits [checked], .int (.ofNat c), .bytes x, .bytes Y] =>
      (withSecret checked c x).elim none fun G => received (vec <| some ·) (G.1.receive G.2 Y)
    | _ => none),
  ("finiteField", fun
    | [.bits [checked], .int (.ofNat (p + 1)), .int (.ofNat x), .bytes Y] =>
      received (vec <| some ·) ((finiteField (p + 1) 2 checked).receive x Y)
    | _ => none),
  ("scheme", fun
    | [.int (.ofNat c)] => some ((scheme c).elim [.fail] fun
      | .pkcs1 d => [.int 1, digest d]
      | .ecdsa E d => [.int 3, .int (E.elim 0 (·.coordinateLength)), digest d]
      | .pss rsae d => [.int 8, bit rsae, digest d]
      | .ed25519 => [.int 25519]
      | .ed448 => [.int 448])
    | _ => none),
  ("certificateVerify", fun
    | .int (.ofNat a) :: .bytes M :: key => do bytes (← certificateVerify a (← signer key) M)
    | _ => none),
  ("checkCertificateVerify", fun
    | .bytes offered :: .bytes M :: .bytes got :: key => do
      let check (e : Rfc8032.Equation) : Option (List Value) := do
        received (fun _ => []) (checkCertificateVerify e (← SignatureSchemeList.parse offered) (← publicKey key) M got)
      some ((← check .multiplied) ++ (← check .plain))
    | _ => none)]

def general : List Op := [
  ("value", fun | [.bytes x] => some [.int (value x)] | _ => none),
  ("digits", fun | [.int (.ofNat n), .int (.ofNat x)] => vec (some (digits n x)) | _ => none),
  ("width", fun | [.int (.ofNat x)] => some [.int (width x)] | _ => none),
  ("parse-variant", fun | [.int (.ofNat t), .bytes x] => parsed (VariantRecord t) x | _ => none),
  ("parse-body", fun | [.int (.ofNat n), .int (.ofNat t), .bytes x] => parsed (body n t) x | _ => none),
  ("write-body", fun | .int (.ofNat n) :: .int (.ofNat t) :: args => written (body n t) args | _ => none),
  ("parse-extension", fun | [.int (.ofNat e), .int (.ofNat t), .bytes x] => parsed (extensionData e t) x | _ => none),
  ("write-extension", fun | .int (.ofNat e) :: .int (.ofNat t) :: args => written (extensionData e t) args | _ => none),
  ("alerts", fun
    | [] => some ([Alert.unexpected_message, .bad_record_mac, .record_overflow, .illegal_parameter, .decode_error,
        .decrypt_error, .internal_error].flatMap (bytes ·.fragment))
    | _ => none),
  ("retryRandom", fun | [] => vec (some retryRandom) | _ => none),
  ("isRetry", fun | [.bytes M] => some [(isRetry M).elim .fail bit] | _ => none),
  ("marked", fun | [.bytes r, .bits [b]] => do vec (some (marked (← vector? _ r) b)) | _ => none),
  ("checkDowngrade", fun | [.bytes r] => do received (fun _ => []) (checkDowngrade (← vector? _ r)) | _ => none),
  ("covered", fun | [.bits [s], .bytes x] => bytes (covered (sender s) x) | _ => none),
  ("Truncate", fun | [.bytes M] => bytes (Truncate M) | _ => none),
  ("obfuscatedAge", fun | [.int (.ofNat a), .int (.ofNat b)] => some [.int (obfuscatedAge a b).val] | _ => none),
  ("recoveredAge", fun | [.int (.ofNat a), .int (.ofNat b)] => some [.int (recoveredAge a b).val] | _ => none),
  ("usable", fun | [.int (.ofNat a), .int (.ofNat b)] => some [bit (usable a b)] | _ => none),
  ("expectedArrivalTime", fun
    | [.int t, .int rtt, .int (.ofNat a), .int (.ofNat b)] => some [.int (expectedArrivalTime t rtt a b)]
    | _ => none),
  ("fresh", fun | [.int e, .int now, .int (.ofNat a), .int (.ofNat b)] => some [bit (fresh e now a b)] | _ => none),
  ("updateRequested", fun | [.int (.ofNat r)] => received ([bit ·]) (updateRequested r) | _ => none),
  ("mayUpdate", fun | [.int (.ofNat e), .int (.ofNat N)] => some [bit (mayUpdate e N)] | _ => none)]

def ops : List Op :=
  general ++ hashed ++ records ++ asymmetric ++ types.flatMap fun (name, T) => [
    ("parse-" ++ name, fun | [.bytes x] => parsed T x | _ => none), ("write-" ++ name, written T)]

end Run.Rfc9846Second
