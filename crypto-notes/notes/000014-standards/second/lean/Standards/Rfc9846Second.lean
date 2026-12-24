import Standards.Fips180.Fast
import Standards.Fips186
import Standards.Rfc5480
import Standards.Rfc5869
import Standards.Rfc7919
import Standards.Rfc8439

/-!
# RFC 9846, The Transport Layer Security (TLS) Protocol Version 1.3 (July 2026), second text

The presentation language is a type of syntax trees with one writer and one reader, and each structure of the text is
a tree. The secrets of Figure 5 are terms, which a handshake and two input secrets evaluate. Functions are partial:
`none` stands where a field or a hash function cannot take a value. A receiver that aborts gives the list of all
alerts that the text can be read to ask for.
-/
namespace Standards.Rfc9846Second
open Rfc5116 (AEAD)
open Rfc8032 (ascii)

/-! ## 3 Presentation language -/

/-- 3.1: the number that a string of bytes forms. -/
def value (byte : Bytes) : Nat := (byte.mapIdx fun i b => b.toNat * 256 ^ (byte.length - 1 - i)).sum

/-- 3.3: the last `n` digits of `x` in base 256. -/
def digits (n x : Nat) : Vector Byte n := .ofFn fun i => .ofNat 8 (x / 256 ^ (n - 1 - i.val))

/-- 3.4, 3.5: as many bytes as it takes to hold `x`. -/
def width (x : Nat) : Nat := x.log2 / 8 + 1

/-- 3.2 to 3.7: the types. `block n` is `opaque[n]`, `string` is `opaque<floor..ceiling>`, and a structure is its first
field followed by the others. -/
inductive Ty
  | uint (n : Nat)
  | constant (n v : Nat)
  | block (n : Nat)
  | string (floor ceiling : Nat)
  | array (n : Nat) (T : Ty)
  | vector (floor ceiling : Nat) (T : Ty)
  | empty
  | followed (T U : Ty)

@[inherit_doc Ty] scoped infixr:60 " ⨾ " => Ty.followed

/-- 3.5: an enumerated with the maximal value `n`. -/
abbrev Ty.enum (n : Nat) : Ty := .uint (width n)

/-- 3.3 to 3.7: the values of a type, before their bounds are checked. -/
@[reducible] def Ty.Val : Ty → Type
  | uint _ => Nat
  | constant .. | empty => Unit
  | block n => Vector Byte n
  | string .. => Bytes
  | array _ T | vector _ _ T => List T.Val
  | followed T U => T.Val × U.Val

/-- 3.4: contents of a legal length, after that length. -/
def prefixed (floor ceiling : Nat) (X : Bytes) : Option Bytes :=
  if floor ≤ X.length ∧ X.length ≤ ceiling then some ((digits (width ceiling) X.length).toList ++ X) else none

/-- 3.3 to 3.7: the representation of a value. -/
def Ty.write : (T : Ty) → T.Val → Option Bytes
  | uint n, x | constant n x, _ => if x < 256 ^ n then some (digits n x) else none
  | block _, X => some X
  | string floor ceiling, X => prefixed floor ceiling X
  | array n T, l => (List.flatten <$> l.mapM T.write).filter (·.length = n)
  | vector floor ceiling T, l => do prefixed floor ceiling (← l.mapM T.write).flatten
  | empty, _ => some []
  | followed T U, (a, b) => do return (← T.write a) ++ (← U.write b)

/-- 3.4: the first `n` bytes of a stream, and the others. -/
def cut (n : Nat) (X : Bytes) : Option (Vector Byte n × Bytes) :=
  if h : n ≤ X.length then some (first n X, X.drop n) else none

/-- 3.4: the contents that a length of the legal range announces, and what follows them. -/
def unprefixed (floor ceiling : Nat) (X : Bytes) : Option (Bytes × Bytes) := do
  let (length, X) ← cut (width ceiling) X
  guard (floor ≤ value length ∧ value length ≤ ceiling)
  let (contents, X) ← cut (value length) X
  return (contents, X)

/-- 3.4: the elements that make up `X` exactly. -/
def elements {α : Type} (read : Bytes → Option (α × Bytes)) (X : Bytes) : Option (List α) :=
  if X = [] then some [] else do
    let (a, rest) ← read X
    if rest.length < X.length then (a :: ·) <$> elements read rest else none
termination_by X.length

/-- 3.3 to 3.7: the value whose representation begins a stream, and what follows it. -/
def Ty.read : (T : Ty) → Bytes → Option (T.Val × Bytes)
  | uint n, X => (cut n X).map fun (x, X) => (value x, X)
  | constant n v, X => ((cut n X).filter fun (x, _) => value x = v).map fun (_, X) => ((), X)
  | block n, X => cut n X
  | string floor ceiling, X => unprefixed floor ceiling X
  | array n T, X => do let (Y, X) ← cut n X; return (← elements T.read Y, X)
  | vector floor ceiling T, X => do let (Y, X) ← unprefixed floor ceiling X; return (← elements T.read Y, X)
  | empty, X => some ((), X)
  | followed T U, X => do let (a, X) ← T.read X; let (b, X) ← U.read X; return ((a, b), X)

/-- 4.3: the value that `X` represents, with no data left over. -/
def Ty.parse (T : Ty) (X : Bytes) : Option T.Val := ((T.read X).filter (·.2 = [])).map (·.1)

/-- 3.3. -/
abbrev uint8 := Ty.uint 1
abbrev uint16 := Ty.uint 2
abbrev uint24 := Ty.uint 3
abbrev uint32 := Ty.uint 4
abbrev uint64 := Ty.uint 8

/-- 3.4. -/
abbrev Datum := Ty.block 3
abbrev Data := Ty.array 9 Datum
abbrev mandatory := Ty.string 300 400
abbrev longer := Ty.vector 0 800 uint16

/-- 3.5. -/
abbrev Color := Ty.enum 7
abbrev Taste := Ty.enum 32000
abbrev Mood := Ty.enum 255

/-- 3.8: a variant is a function from the selector to types. -/
abbrev V1 := uint16 ⨾ .string 0 10
abbrev V2 := uint32 ⨾ .block 10
def VariantRecord : (type : Nat) → Option Ty
  | 0 => some (.constant 1 0 ⨾ V1)
  | 1 => some (.constant 1 1 ⨾ V2)
  | _ => none

/-! ## B.3 Handshake protocol -/

/-- 4.3. -/
abbrev Extension := Ty.enum 65535 ⨾ .string 0 (2 ^ 16 - 1)
abbrev extensions (floor : Nat) := Ty.vector floor (2 ^ 16 - 1) Extension

/-- 4.2.2. -/
abbrev ProtocolVersion := uint16
abbrev Random := Ty.block 32
abbrev CipherSuite := Ty.array 2 uint8
abbrev ClientHello := Ty.constant 2 0x0303 ⨾ Random ⨾ .string 0 32 ⨾ .vector 2 (2 ^ 16 - 2) CipherSuite ⨾
  .string 1 (2 ^ 8 - 1) ⨾ extensions 7

/-- 4.2.3. -/
abbrev ServerHello := Ty.constant 2 0x0303 ⨾ Random ⨾ .string 0 32 ⨾ CipherSuite ⨾ .constant 1 0 ⨾ extensions 6

/-- 4.3.1. -/
abbrev SupportedVersionsClient := Ty.vector 2 254 ProtocolVersion
abbrev SupportedVersionsServer := ProtocolVersion

/-- 4.3.2. -/
abbrev Cookie := Ty.string 1 (2 ^ 16 - 1)

/-- 4.3.3. -/
abbrev SignatureScheme := Ty.enum 0xFFFF
abbrev SignatureSchemeList := Ty.vector 2 (2 ^ 16 - 2) SignatureScheme

/-- 4.3.4. -/
abbrev CertificateAuthoritiesExtension := Ty.vector 3 (2 ^ 16 - 1) (.string 1 (2 ^ 16 - 1))

/-- 4.3.5. -/
abbrev OIDFilterExtension := Ty.vector 0 (2 ^ 16 - 1) (.string 1 (2 ^ 8 - 1) ⨾ .string 0 (2 ^ 16 - 1))

/-- 4.3.7. -/
abbrev NamedGroup := Ty.enum 0xFFFF
abbrev NamedGroupList := Ty.vector 2 (2 ^ 16 - 1) NamedGroup

/-- 4.3.8. -/
abbrev KeyShareEntry := NamedGroup ⨾ .string 1 (2 ^ 16 - 1)
abbrev KeyShareClientHello := Ty.vector 0 (2 ^ 16 - 1) KeyShareEntry
abbrev KeyShareHelloRetryRequest := NamedGroup
abbrev KeyShareServerHello := KeyShareEntry

/-- 4.3.9. -/
abbrev PskKeyExchangeModes := Ty.vector 1 255 (.enum 255)

/-- 4.3.11. -/
abbrev PskIdentity := Ty.string 1 (2 ^ 16 - 1) ⨾ uint32
abbrev PskBinderEntry := Ty.string 32 255
abbrev binders := Ty.vector 33 (2 ^ 16 - 1) PskBinderEntry
abbrev OfferedPsks := Ty.vector 7 (2 ^ 16 - 1) PskIdentity ⨾ binders

/-- 4.4.1. -/
abbrev EncryptedExtensions := extensions 0

/-- 4.4.2. -/
abbrev CertificateRequest := Ty.string 0 (2 ^ 8 - 1) ⨾ extensions 0

/-- 4.5.1. -/
abbrev CertificateEntry := Ty.string 1 (2 ^ 24 - 1) ⨾ extensions 0
abbrev Certificate := Ty.string 0 (2 ^ 8 - 1) ⨾ .vector 0 (2 ^ 24 - 1) CertificateEntry

/-- 4.5.2. -/
abbrev CertificateVerify := SignatureScheme ⨾ .string 0 (2 ^ 16 - 1)

/-- 4.5.3. -/
abbrev Finished (length : Nat) := Ty.block length

/-- 4.7.1. -/
abbrev NewSessionTicket := uint32 ⨾ uint32 ⨾ .string 0 255 ⨾ .string 1 (2 ^ 16 - 1) ⨾ extensions 0

/-- 4.7.3. -/
abbrev KeyUpdate := Ty.enum 255

/-- 4: a message with its body as bytes, and the type of the body. -/
abbrev Handshake := Ty.enum 255 ⨾ .string 0 (2 ^ 24 - 1)

def body (hashLength : Nat) : (msg_type : Nat) → Option Ty
  | 1 => ClientHello
  | 2 => ServerHello
  | 4 => NewSessionTicket
  | 5 => Ty.empty
  | 8 => EncryptedExtensions
  | 11 => Certificate
  | 13 => CertificateRequest
  | 15 => CertificateVerify
  | 20 => Finished hashLength
  | 24 => KeyUpdate
  | _ => none

/-- 4.3.1 to 4.3.11: the type of `extension_data`, where the message type 6 stands for a HelloRetryRequest. -/
def extensionData : (extension_type msg_type : Nat) → Option Ty
  | 10, _ => NamedGroupList
  | 13, _ | 50, _ => SignatureSchemeList
  | 41, 1 => OfferedPsks
  | 41, 2 => uint16
  | 42, 4 => uint32
  | 42, 1 | 42, 8 | 49, _ => Ty.empty
  | 43, 1 => SupportedVersionsClient
  | 43, 2 | 43, 6 => SupportedVersionsServer
  | 44, _ => Cookie
  | 45, _ => PskKeyExchangeModes
  | 47, _ => CertificateAuthoritiesExtension
  | 48, _ => OIDFilterExtension
  | 51, 1 => KeyShareClientHello
  | 51, 2 => KeyShareServerHello
  | 51, 6 => KeyShareHelloRetryRequest
  | _, _ => none

/-- 4: the message of type `msg_type` whose body represents `v`. -/
def message (msg_type : Nat) (T : Ty) (v : T.Val) : Option Bytes := do Handshake.write (msg_type, ← T.write v)

/-- 4: the value in the body of a message of type `msg_type`. -/
def opened (msg_type : Nat) (T : Ty) (M : Bytes) : Option T.Val := do
  T.parse (← (Handshake.parse M).filter (·.1 = msg_type)).2

/-! ## 6 Alert protocol -/

/-- 6: the descriptions with which the computations abort. -/
inductive Alert
  | unexpected_message | bad_record_mac | record_overflow | illegal_parameter | decode_error | decrypt_error
  | internal_error
  deriving DecidableEq

def Alert.code : Alert → Nat
  | unexpected_message => 10
  | bad_record_mac => 20
  | record_overflow => 22
  | illegal_parameter => 47
  | decode_error => 50
  | decrypt_error => 51
  | internal_error => 80

/-- 6: the fragment that carries a fatal alert. -/
abbrev AlertMessage := Ty.enum 255 ⨾ .enum 255
def Alert.fragment (a : Alert) : Option Bytes := AlertMessage.write (2, a.code)

/-- 6: a result, or the alerts among which the receiver has to choose. -/
abbrev Received := Except (List Alert)

/-- 6: goes on if no condition holds, and otherwise gives the alerts of those that do. -/
def forbid (faults : List (Alert × Bool)) : Received Unit :=
  match faults.filter (·.2) with
  | [] => pure ()
  | found => throw (found.map (·.1))

def orAbort {α : Type} (x : Option α) (alerts : List Alert) : Received α := x.elim (throw alerts) pure

/-! ## B.4 Cipher suites -/

/-- B.4: AEAD_AES_128_CCM with a tag of 8 octets. -/
abbrev AEAD_AES_128_CCM_8 : AEAD :=
  have : Sp80038c.Parameters 8 3 := ⟨by decide, by decide⟩
  { Rfc5116.AEAD_AES_128_CCM with
    C_MAX := 2 ^ 24 + 7
    C_LEN p := p + 8
    encrypt K N P A _ := Rfc5116.encryptCCM (Fips197.AES_128 · K) 8 3 N P A
    decrypt K N A C _ := Rfc5116.decryptCCM (Fips197.AES_128 · K) 8 3 N A C
    le_C_LEN := by omega
    le_C_MAX := by bound
    eq_C_MAX := ⟨_, Nat.le_refl _, by decide⟩ }

/-- Table 4. -/
structure Suite where
  AEAD : AEAD
  HASH : Hash

open Rfc5116 Fips180 in
/-- Table 5. -/
def suite : CipherSuite.Val → Option Suite
  | [0x13, 0x01] => some ⟨AEAD_AES_128_GCM, SHA256.bytes⟩
  | [0x13, 0x02] => some ⟨AEAD_AES_256_GCM, SHA384.bytes⟩
  | [0x13, 0x03] => some ⟨Rfc8439.AEAD_CHACHA20_POLY1305, SHA256.bytes⟩
  | [0x13, 0x04] => some ⟨AEAD_AES_128_CCM, SHA256.bytes⟩
  | [0x13, 0x05] => some ⟨AEAD_AES_128_CCM_8, SHA256.bytes⟩
  | _ => none

/-- 5.2, 5.3: what TLS asks of an AEAD algorithm. -/
def Usable (A : AEAD) : Prop := 8 ≤ A.N_MAX ∧ ∀ p, A.C_LEN p ≤ p + 255

/-! ## 7.1 The functions of the key schedule -/

section
variable (H : Hash)

/-- 7.1: the hash function, HMAC and HKDF as partial functions. -/
def hash (M : Bytes) : Option (Vector Byte H.L) := if h : _ then some (H M h) else none

def HMAC (K text : Bytes) : Option (Vector Byte H.L) := if h : _ then some (Rfc2104.HMAC H K text h) else none

def Extract (salt IKM : Bytes) : Option (Vector Byte H.L) :=
  if h : _ then some (Rfc5869.HKDF_Extract H salt IKM h) else none

def Expand (PRK info : Bytes) (L : Nat) : Option (Vector Byte L) :=
  if h : _ ∧ _ then some (Rfc5869.HKDF_Expand H PRK info L h.1 h.2) else none

/-- 7.1. -/
abbrev HkdfLabel := uint16 ⨾ .string 7 255 ⨾ .string 0 255

def ExpandLabel (Secret Label Context : Bytes) (Length : Nat) : Option (Vector Byte Length) := do
  Expand H Secret (← HkdfLabel.write (Length, ascii "tls13 " ++ Label, Context)) Length

/-- 7.1: `Messages` is the string that is hashed. -/
def DeriveSecret (Secret Label Messages : Bytes) : Option (Vector Byte H.L) := do
  ExpandLabel H Secret Label (← hash H Messages) H.L

/-! ## 4.1 The transcript hash -/

/-- 4.1: the places in the sequence of handshake messages. -/
inductive Place
  | clientHello₁ | helloRetryRequest | clientHello₂ | serverHello | encryptedExtensions | certificateRequest
  | serverCertificate | serverCertificateVerify | serverFinished | endOfEarlyData
  | clientCertificate | clientCertificateVerify | clientFinished
  deriving DecidableEq

def Place.sequence : List Place := [
  clientHello₁, helloRetryRequest, clientHello₂, serverHello, encryptedExtensions, certificateRequest,
  serverCertificate, serverCertificateVerify, serverFinished, endOfEarlyData,
  clientCertificate, clientCertificateVerify, clientFinished]

/-- 4.1: the range from the first ClientHello to `last`. -/
def Place.range (last : Place) : List Place := sequence.takeWhile (· ≠ last) ++ [last]

/-- 4.1: the messages of a main handshake, where `none` is one that is omitted. -/
abbrev Transcript := Place → Option Bytes

/-- 4.1: the synthetic message that stands for ClientHello1. -/
def messageHash (ClientHello1 : Bytes) : Option Bytes := do Handshake.write (254, ← hash H ClientHello1)

/-- 4.1: the string that is hashed for a range. -/
def Transcript.through (T : Transcript) (last : Place) : Option Bytes :=
  let retried := .helloRetryRequest ∈ last.range ∧ (T .helloRetryRequest).isSome
  List.flatten <$> (last.range.filterMap fun p =>
    (T p).map fun M => if p = .clientHello₁ ∧ retried then messageHash H M else some M).mapM id

end

/-! ## 4.2.3 Server Hello -/

/-- 4.2.3. -/
def retryRandom : Vector Byte 32 := digits 32 0xCF21AD74E59A6111BE1D8C021E65B891C2A211167ABB8C5E079E09E2C8A8339C

/-- 4.2.3: whether a message of type server_hello is a HelloRetryRequest. -/
def isRetry (M : Bytes) : Option Bool := (opened 2 ServerHello M).map (·.2.1 = retryRandom)

/-- 4.2.3: the last 8 bytes of the random value of a server that negotiates TLS 1.2, or a version below. -/
def sentinel (tls12 : Bool) : Nat := if tls12 then 0x444F574E47524401 else 0x444F574E47524400

def marked (random : Vector Byte 32) (tls12 : Bool) : Vector Byte 32 :=
  digits 32 (value random / 256 ^ 8 * 256 ^ 8 + sentinel tls12)

/-- 4.2.3: the check by a TLS 1.3 client on a ServerHello for TLS 1.2 or below. -/
def checkDowngrade (random : Vector Byte 32) : Received Unit :=
  forbid [(.illegal_parameter, value random % 256 ^ 8 ∈ [sentinel true, sentinel false])]

/-! ## Figure 5 -/

/-- 7.1: the IKM arguments. -/
inductive Input | PSK | shared | zero
  deriving DecidableEq

/-- 7.1, 7.2: the secrets as terms. A range is given by its last place, and `none` is `""`. -/
inductive Term
  | zero
  | extract (salt : Term) (IKM : Input)
  | derive (secret : Term) (label : String) (messages : Option Place)
  | update (secret : Term)
  deriving DecidableEq

inductive Sender | client | server
  deriving DecidableEq

/-- Figure 5: `hello` is the place at which the range "ClientHello" ends. -/
def earlySecret : Term := .extract .zero .PSK
def binderKey (external : Bool) : Term := .derive earlySecret (if external then "ext binder" else "res binder") none
def clientEarlyTrafficSecret (hello : Place) : Term := .derive earlySecret "c e traffic" hello
def earlyExporterSecret (hello : Place) : Term := .derive earlySecret "e exp master" hello
def handshakeSecret : Term := .extract (.derive earlySecret "derived" none) .shared
def handshakeTrafficSecret : Sender → Term
  | .client => .derive handshakeSecret "c hs traffic" Place.serverHello
  | .server => .derive handshakeSecret "s hs traffic" Place.serverHello
def mainSecret : Term := .extract (.derive handshakeSecret "derived" none) .zero
def applicationTrafficSecret₀ : Sender → Term
  | .client => .derive mainSecret "c ap traffic" Place.serverFinished
  | .server => .derive mainSecret "s ap traffic" Place.serverFinished
def exporterSecret : Term := .derive mainSecret "exp master" Place.serverFinished
def resumptionSecret : Term := .derive mainSecret "res master" Place.clientFinished

/-- 7.2: generation `N`. -/
def applicationTrafficSecret (sender : Sender) (N : Nat) : Term :=
  N.repeat .update (applicationTrafficSecret₀ sender)

/-- 7.1: what a connection puts into the schedule, where `none` is a secret that is not available. -/
structure Connection where
  PSK : Option Bytes
  shared : Option Bytes
  transcript : Transcript

section
variable (H : Hash)

/-- 7.1. -/
def Connection.input (c : Connection) (i : Input) : Bytes :=
  (match i with | .PSK => c.PSK | .shared => c.shared | .zero => none).getD (.replicate H.L 0)

/-- 7.2. -/
def nextSecret (secret : Bytes) : Option (Vector Byte H.L) := ExpandLabel H secret (ascii "traffic upd") [] H.L

/-- 7.1: the value of a term. -/
def Connection.secret (c : Connection) : Term → Option (Vector Byte H.L)
  | .zero => some (.replicate H.L 0)
  | .extract salt IKM => do Extract H (← c.secret salt) (c.input H IKM)
  | .derive secret label messages => do
    DeriveSecret H (← c.secret secret) (ascii label) (← messages.elim (some []) (c.transcript.through H))
  | .update secret => do nextSecret H (← c.secret secret)

/-! ## 4.5 Authentication messages -/

/-- Table 2: in the last mode, the CertificateRequest and the generation of the key. -/
inductive Mode
  | server
  | client
  | postHandshake (sender : Sender) (CertificateRequest : Bytes) (N : Nat)

def Mode.context (T : Transcript) : Mode → Option Bytes
  | server => T.through H .certificateRequest
  | client => T.through H .endOfEarlyData
  | postHandshake _ request _ => (· ++ request) <$> T.through H .clientFinished

def Mode.baseKey : Mode → Term
  | server => handshakeTrafficSecret .server
  | client => handshakeTrafficSecret .client
  | postHandshake sender _ N => applicationTrafficSecret sender N

/-- 4.5.2: the string that is signed, for the hash of the context and the Certificate. -/
def covered (sender : Sender) (content : Bytes) : Bytes :=
  .replicate 64 0x20 ++
    ascii (match sender with
      | .server => "TLS 1.3, server CertificateVerify"
      | .client => "TLS 1.3, client CertificateVerify") ++ [0] ++ content

def signedString (sender : Sender) (context Certificate : Bytes) : Option Bytes :=
  (covered sender ·.toList) <$> hash H (context ++ Certificate)

/-- 4.5.3. -/
def finishedKey (BaseKey : Bytes) : Option (Vector Byte H.L) := ExpandLabel H BaseKey (ascii "finished") [] H.L

/-- 4.5.3: the MAC of the hash of `messages`. The hash function of the transcript is `H'`. -/
def mac (H' : Hash) (BaseKey messages : Bytes) : Option (Vector Byte H.L) := do
  HMAC H (← finishedKey H BaseKey) (← hash H' messages)

/-- 4.5.3. -/
def verifyData (c : Connection) (mode : Mode) (Certificate CertificateVerify : Option Bytes) :
    Option (Vector Byte H.L) := do
  mac H H (← c.secret H mode.baseKey)
    ((← mode.context H c.transcript) ++ Certificate.toList.flatten ++ CertificateVerify.toList.flatten)

/-- 4.5.3, 4.3.11: the check of a received value against the one that is computed. -/
def checkMAC (expected : Vector Byte H.L) (received : Bytes) : Received Unit :=
  forbid [(.decode_error, received.length ≠ H.L), (.decrypt_error, received ≠ expected)]

end

/-! ## 4.3.11 Pre-shared key extension -/

/-- 4.3.11.1: times in milliseconds. -/
def obfuscatedAge (age ticket_age_add : Nat) : Fin (2 ^ 32) := (age + ticket_age_add) mod 2 ^ 32

/-- 4.3.10. -/
def recoveredAge (obfuscated_ticket_age ticket_age_add : Nat) : Fin (2 ^ 32) :=
  (obfuscated_ticket_age - ticket_age_add) mod 2 ^ 32

/-- 4.3.11.1, 4.7.1: whether a client may use a ticket. -/
def usable (age ticket_lifetime : Nat) : Bool := age ≤ 1000 * min ticket_lifetime 604800 ∧ ticket_lifetime ≠ 0

/-- 8.3. -/
def expectedArrivalTime (creation_time estimated_RTT : Int) (obfuscated_ticket_age ticket_age_add : Nat) : Int :=
  creation_time + estimated_RTT + (recoveredAge obfuscated_ticket_age ticket_age_add).val

/-- 8.3: the range of permissible mismatch is from `early` before the expected time to `late` after it. -/
def fresh (expected now : Int) (early late : Nat) : Bool := expected - early ≤ now ∧ now ≤ expected + late

/-- 4.3.11: the extension, which is the last one of the ClientHello. -/
def offeredPsks (M : Bytes) : Option OfferedPsks.Val := do
  let (_, _, _, _, _, extensions) ← opened 1 ClientHello M
  OfferedPsks.parse (← extensions.getLast?.filter (·.1 = 41)).2

/-- 4.3.11.2: the message without the representation of the binders at its end. -/
def Truncate (M : Bytes) : Option Bytes := do
  let B ← binders.write (← offeredPsks M).2
  (·.1.toList) <$> cut (M.length - B.length) M

/-- 4.3.11.2: the string under the binder for the ClientHello `M`. After a retry, the negotiated function and
the two earlier messages are given. -/
def binderMessages (retry : Option (Hash × Bytes × Bytes)) (M : Bytes) : Option Bytes := do
  match retry with
  | none => Truncate M
  | some (negotiated, ClientHello1, HelloRetryRequest) =>
    return (← messageHash negotiated ClientHello1) ++ HelloRetryRequest ++ (← Truncate M)

/-- 4.3.11.2: the function that hashes the string after a retry. -/
inductive Outer | associated | negotiated

/-- 4.3.11.2: `H` is the hash function associated with the PSK. -/
def binder (reading : Outer) (H : Hash) (PSK : Bytes) (external : Bool) (retry : Option (Hash × Bytes × Bytes))
    (M : Bytes) : Option (Vector Byte H.L) := do
  let H' := match reading, retry with
    | .negotiated, some (negotiated, _) => negotiated
    | _, _ => H
  mac H H' (← Connection.secret H ⟨PSK, none, fun _ => none⟩ (binderKey external)) (← binderMessages retry M)

/-- 4.7.1. -/
def ticketPSK (H : Hash) (resumption_secret ticket_nonce : Bytes) : Option (Vector Byte H.L) :=
  ExpandLabel H resumption_secret (ascii "resumption") ticket_nonce H.L

/-! ## 4.7.3 Key and initialization vector update -/

/-- 4.7.3: whether the recipient is asked to respond. -/
def updateRequested (request_update : KeyUpdate.Val) : Received Bool := do
  forbid [(.illegal_parameter, request_update > 1)]
  return request_update = 1

/-- 4.7.3: whether a sender at generation `N` may update, if generation 0 has the epoch `epoch₀`. -/
def mayUpdate (epoch₀ N : Nat) : Bool := epoch₀ + (N + 1) ≤ 2 ^ 48 - 1

/-! ## 7.3 Traffic key calculation -/

/-- 5.3. -/
def ivLength (A : AEAD) : Nat := max 8 A.N_MIN

/-- 7.3. -/
structure Keys (A : AEAD) where
  key : Vector Byte A.K_LEN
  iv : Vector Byte (ivLength A)

def trafficKeys (S : Suite) (Secret : Bytes) : Option (Keys S.AEAD) := do
  return ⟨← ExpandLabel S.HASH Secret (ascii "key") [] _, ← ExpandLabel S.HASH Secret (ascii "iv") [] _⟩

/-- Table 3. -/
inductive Traffic
  | early
  | handshake (sender : Sender)
  | application (sender : Sender) (N : Nat)

def Traffic.secret : Traffic → Term
  | early => clientEarlyTrafficSecret .clientHello₁
  | handshake sender => handshakeTrafficSecret sender
  | application sender N => applicationTrafficSecret sender N

/-! ## 7.5 Exporters -/

/-- 7.5. -/
def Exporter (H : Hash) (Secret label : Bytes) (context_value : Option Bytes) (key_length : Nat) :
    Option (Vector Byte key_length) := do
  ExpandLabel H (← DeriveSecret H Secret label []) (ascii "exporter") (← hash H context_value.toList.flatten) key_length

/-! ## 5 Record protocol -/

/-- 5.1, 5.2: the form that both kinds of record have: type, version and counted bytes. -/
abbrev Record := Ty.enum 255 ⨾ ProtocolVersion ⨾ .string 0 (2 ^ 16 - 1)

/-- 5.1: a fragment and its type. -/
structure Content where
  type : Byte
  fragment : Bytes
  deriving DecidableEq

/-- 5.1, 5.4: Handshake and Alert records have content. -/
def Content.void (c : Content) : Bool := c.type ∈ [21, 22] ∧ c.fragment = []

/-- 5.1: a record that is not protected, where `initial` is chosen for an initial ClientHello only. -/
def plainRecord (c : Content) (initial : Bool) : Option Bytes := do
  guard (c.type ∈ [20, 21, 22] ∧ ¬c.void ∧ c.fragment.length ≤ 2 ^ 14)
  Record.write (c.type.toNat, if initial then 0x0301 else 0x0303, c.fragment)

def receivePlain (r : Record.Val) : Received Content := do
  forbid [(.unexpected_message, r.1 ∉ [20, 21, 22] ∨ r.1 = 20 ∧ r.2.2 ≠ [1]), (.record_overflow, r.2.2.length > 2 ^ 14)]
  return ⟨.ofNat 8 r.1, r.2.2⟩

/-- 5.3. -/
def nonce {n : Nat} (iv : Vector Byte n) (sequence : Nat) : Vector Byte n :=
  -- 1., 2.
  digits n (value iv ^^^ sequence)

/-- 5.3: the number after a record, and `none` where it would wrap. -/
def successor (sequence : Fin (2 ^ 64)) : Option (Fin (2 ^ 64)) :=
  if h : sequence.val + 1 < 2 ^ 64 then some ⟨_, h⟩ else none

/-- 5.2. -/
def additionalData (opaque_type legacy_record_version length : Nat) : Vector Byte 5 :=
  digits 5 (opaque_type * 256 ^ 4 + legacy_record_version * 256 ^ 2 + length)

/-- 5.2: TLSInnerPlaintext. -/
def Content.inner (c : Content) (padding : Nat) : Bytes := c.fragment ++ [c.type] ++ .replicate padding 0

/-- 5.4: the content before the last octet that is not zero, and that octet. -/
def unpadded (X : Bytes) : Option Content :=
  let Y := first X.length X
  ((List.finRange X.length).filter (Y[·] ≠ 0)).getLast?.map fun i : Fin _ => ⟨Y[i], first i X⟩

variable {A : AEAD}

/-- 5.2, 5.4: `limit` is the greatest length of TLSInnerPlaintext. -/
def protect (k : Keys A) (sequence : Fin (2 ^ 64)) (c : Content) (padding : Nat) (limit : Nat := 2 ^ 14 + 1) :
    Option Bytes := do
  let P := c.inner padding
  guard (c.type ∈ [21, 22, 23] ∧ ¬c.void ∧ P.length ≤ min limit (2 ^ 14 + 1) ∧ A.C_LEN P.length ≤ 2 ^ 14 + 256)
  let C ← A.tryEncrypt k.key (nonce k.iv sequence) P (additionalData 23 0x0303 (A.C_LEN P.length))
  Record.write (23, 0x0303, C)

/-- 5.4, 6.2: the length that a receiver bounds: of the whole plaintext, or of the content. -/
inductive Bound | plaintext | content
  deriving DecidableEq

/-- 5.2, 5.4: `validated` says whether the version is compared with the constant, which appendix E leaves open. -/
def deprotect (validated : Bool) (bound : Bound) (k : Keys A) (sequence : Fin (2 ^ 64)) (r : Record.Val)
    (limit : Nat := 2 ^ 14 + 1) : Received Content := do
  let (type, legacy, C) := r
  forbid [(.unexpected_message, type ≠ 23), (.decode_error, validated ∧ legacy ≠ 0x0303),
    (.record_overflow, C.length > 2 ^ 14 + 256)]
  let header := additionalData type legacy C.length
  let P ← orAbort (A.tryDecrypt k.key (nonce k.iv sequence) header C) [.bad_record_mac]
  let c := unpadded P
  let length := if bound = .plaintext then P.length else c.elim 0 (·.fragment.length + 1)
  forbid [(.unexpected_message, c.all fun c => c.type ∉ [21, 22, 23] ∨ c.void),
    (.record_overflow, length > min limit (2 ^ 14 + 1))]
  orAbort c [.unexpected_message]

/-- 5.5: `records ≤ 2 ^ 24.5`. -/
def withinGCM (records : Nat) : Bool := records ^ 2 ≤ 2 ^ 49

/-! ## 4.3.8, 7.4 Key shares and shared secrets -/

/-- 4.3.8, 7.4: a group whose two sides do the same. -/
structure Group where
  Secret : Type
  (shareLength secretLength : Nat)
  share : Secret → Option (Vector Byte shareLength)
  agree : Secret → Vector Byte shareLength → Option (Vector Byte secretLength)

/-- 4.3.8: the shared secret from a key_exchange field of any length. -/
def Group.receive (G : Group) (x : G.Secret) (key_exchange : Bytes) : Received (Vector Byte G.secretLength) :=
  if h : key_exchange.length = G.shareLength then orAbort (G.agree x (first _ key_exchange)) [.illegal_parameter]
  else throw [.decode_error, .illegal_parameter]

/-- 4.3.8.1, 7.4.1: `checked` adds the test on Z in the primitive of SP 800-56A. -/
def finiteField (p g : Nat) [NeZero p] (checked : Bool) : Group where
  Secret := Nat
  shareLength := width p
  secretLength := width p
  share X := some (digits _ (powMod g X p))
  agree X Y := do
    guard (1 < value Y ∧ value Y + 1 < p)
    let Z := powMod (value Y) X p
    guard (checked → 1 < Z ∧ Z + 1 < p)
    return digits _ Z

/-- 4.3.8.2. -/
inductive NistCurve | secp256r1 | secp384r1 | secp521r1
  deriving DecidableEq

namespace NistCurve
open Sp800186

def field : NistCurve → Fq
  | secp256r1 => .prime P256.p
  | secp384r1 => .prime P384.p
  | secp521r1 => .prime P521.p

def domain : (E : NistCurve) → Domain E.field
  | secp256r1 => P256
  | secp384r1 => P384
  | secp521r1 => P521

def coordinateLength : NistCurve → Nat
  | secp256r1 => 32
  | secp384r1 => 48
  | secp521r1 => 66

variable (E : NistCurve)

/-- 4.3.8.2: byte 4, then X and Y, as the digits of one number. -/
def represent (Q : E.field × E.field) : Vector Byte (1 + 2 * E.coordinateLength) :=
  let b := 256 ^ E.coordinateLength
  digits _ ((4 * b + Fq.val Q.1) * b + Fq.val Q.2)

/-- 4.3.8.2: the valid point that a share represents. -/
def point (share : Vector Byte (1 + 2 * E.coordinateLength)) : Option (E.field × E.field) := do
  let b := 256 ^ E.coordinateLength
  guard (value share / b / b = 4)
  let Q := (← E.field.ofNat? (value share / b % b), ← E.field.ofNat? (value share % b))
  guard (E.domain.OnCurve (some Q))
  Q

/-- 4.3.8.2, 7.4.2. -/
def group : Group where
  Secret := Fips186.Interval E.domain.n
  shareLength := 1 + 2 * E.coordinateLength
  secretLength := E.coordinateLength
  share d := E.represent <$> E.domain.mul d E.domain.G
  agree d share := do
    let P ← E.domain.mul (E.domain.h * d) (← E.point share)
    return digits _ (Fq.val P.1)

end NistCurve

/-- 4.3.8.2, 7.4.2: `X` is the scalar multiplication function on little-endian strings, and `u` the base point. -/
def montgomery {n : Nat} (X : Vector Byte n → Vector Byte n → Vector Byte n) (u : Nat) : Group where
  Secret := Vector Byte n
  shareLength := n
  secretLength := n
  share k := X k (digits n u).reverse
  agree k K := (some (X k K)).filter (value · ≠ 0)

/-- 4.3.7. -/
def group (checked : Bool) : NamedGroup.Val → Option Group
  | 0x0017 => NistCurve.secp256r1.group
  | 0x0018 => NistCurve.secp384r1.group
  | 0x0019 => NistCurve.secp521r1.group
  | 0x001D => montgomery Rfc7748.X25519 9
  | 0x001E => montgomery Rfc7748.X448 5
  | code => (Rfc7919.named code).elim none fun G =>
    if h : G.p.toNat = 0 then none else have : NeZero G.p.toNat := ⟨h⟩; finiteField G.p.toNat G.g checked

/-! ## 4.3.3, 4.5.2 Signature algorithms -/

/-- 4.3.3: the hash functions in the names of the code points. -/
inductive Digest | sha1 | sha256 | sha384 | sha512
  deriving DecidableEq

def Digest.function : Digest → Fips186.HashFunction
  | sha1 => { B := 64, L := 20, Hash := @Fips180.SHA1 }
  | sha256 => Fips186.SHA256
  | sha384 => Fips186.SHA384
  | sha512 => Fips186.SHA512

/-- 4.3.3: the groups of code points. `rsae` tells the two kinds of RSASSA-PSS apart. -/
inductive Scheme
  | pkcs1 (d : Digest)
  | ecdsa (E : Option NistCurve) (d : Digest)
  | pss (rsae : Bool) (d : Digest)
  | ed25519
  | ed448
  deriving DecidableEq

def scheme : SignatureScheme.Val → Option Scheme
  | 0x0401 => Scheme.pkcs1 .sha256
  | 0x0501 => Scheme.pkcs1 .sha384
  | 0x0601 => Scheme.pkcs1 .sha512
  | 0x0403 => Scheme.ecdsa (some .secp256r1) .sha256
  | 0x0503 => Scheme.ecdsa (some .secp384r1) .sha384
  | 0x0603 => Scheme.ecdsa (some .secp521r1) .sha512
  | 0x0804 => Scheme.pss true .sha256
  | 0x0805 => Scheme.pss true .sha384
  | 0x0806 => Scheme.pss true .sha512
  | 0x0807 => Scheme.ed25519
  | 0x0808 => Scheme.ed448
  | 0x0809 => Scheme.pss false .sha256
  | 0x080a => Scheme.pss false .sha384
  | 0x080b => Scheme.pss false .sha512
  | 0x0201 => Scheme.pkcs1 .sha1
  | 0x0203 => Scheme.ecdsa none .sha1
  | _ => none

/-- 4.5.2: the key in an end-entity certificate. -/
inductive PublicKey
  | rsa (rsaEncryption : Bool) (P : Rfc8017.PublicKey)
  | ec (E : NistCurve) (Q : E.field × E.field)
  | ed25519 (A : Vector Byte 32)
  | ed448 (A : Vector Byte 57)

/-- 4.5.2: a signing key with the random values for one signature. -/
inductive Signer
  | rsa (rsaEncryption : Bool) (K : Rfc8017.PrivateKey) (salt : (n : Nat) → RBG n)
  | ec (E : NistCurve) (d : Fips186.Interval E.domain.n) (k : Nat → Fips186.Interval E.domain.n)
  | ed25519 (k : Vector Byte 32)
  | ed448 (k : Vector Byte 57)

open Rfc8017 Rfc8032 in
/-- 4.5.2: whether `σ` is a signature on `M`, and `none` if the scheme is not one for CertificateVerify with this
key. -/
def verifies (e : Equation) (s : Scheme) (key : PublicKey) (M σ : Bytes) : Option Bool :=
  match s, key with
  | .pss rsae d, .rsa rsaEncryption P =>
    let H := d.function.bytes
    if h : rsae = rsaEncryption ∧ d ≠ .sha1 ∧ 8 + H.L + H.L < H.max then
      RSASSA_PSS_VERIFY H (MGF1 H) H.L P M σ h.2.2 else none
  | .ecdsa E' d, .ec E Q =>
    if h : E' = E ∧ d ≠ .sha1 ∧ (bitsOfBytesMsb M).length < 2 ^ d.function.B then
      (X690.decode (α := Rfc5480.ECDSA_Sig_Value) σ).any fun S =>
        Fips186.ECDSA.verify E.domain d.function (bitsOfBytesMsb M) S.r S.s Q h.2.2
    else none
  | .ed25519, .ed25519 A =>
    if h : Ed25519.Short M then
      if h' : σ.length = 64 then Ed25519.verify e .Ed25519 A M (first 64 σ) h else false
    else none
  | .ed448, .ed448 A => if h : σ.length = 114 then Ed448.verify e (.Ed448 ⟨[], by decide⟩) A M (first 114 σ) else false
  | _, _ => none

open Rfc8017 Rfc8032 in
/-- 4.5.2. -/
def sign (s : Scheme) (key : Signer) (M : Bytes) : IfEnds (Option Bytes) :=
  match s, key with
  | .pss rsae d, .rsa rsaEncryption K salt =>
    let H := d.function.bytes
    some <| if h : rsae = rsaEncryption ∧ d ≠ .sha1 ∧ 8 + H.L + H.L < H.max then
      (·.toList) <$> RSASSA_PSS_SIGN H (MGF1 H) H.L K M (salt H.L) h.2.2 else none
  | .ecdsa E' d, .ec E x k =>
    if h : E' = E ∧ d ≠ .sha1 ∧ (bitsOfBytesMsb M).length < 2 ^ d.function.B then
      (Fips186.ECDSA.sign E.domain d.function (bitsOfBytesMsb M) x k h.2.2).map
        (·.bind fun (r, s) => X690.encode (Rfc5480.DSA_Sig_Value.mk r s))
    else some none
  | .ed25519, .ed25519 k => some <| if h : Ed25519.Short M then (Ed25519.sign .Ed25519 k M h).toList else none
  | .ed448, .ed448 k => some (Ed448.sign (.Ed448 ⟨[], by decide⟩) k M).toList
  | _, _ => some none

/-- 4.5.2: the message for the signed string `M`. -/
def certificateVerify (algorithm : SignatureScheme.Val) (key : Signer) (M : Bytes) : IfEnds (Option Bytes) :=
  match scheme algorithm with
  | none => some none
  | some s => (sign s key M).map (·.bind fun σ => message 15 CertificateVerify (algorithm, σ))

/-- 4.5.2: the check by the receiver, which has offered the algorithms `offered`. -/
def checkCertificateVerify (e : Rfc8032.Equation) (offered : SignatureSchemeList.Val) (key : PublicKey)
    (M received : Bytes) : Received Unit := do
  let (algorithm, σ) ← orAbort (opened 15 CertificateVerify received) [.decode_error]
  let verdict := (scheme algorithm).bind (verifies e · key M σ)
  forbid [(.illegal_parameter, algorithm ∉ offered ∨ verdict = none), (.decrypt_error, verdict ≠ some true)]

end Standards.Rfc9846Second
