import Standards.Rfc8017

/-!
# RFC 9474, RSA Blind Signatures (October 2023), second text

This text computes in the ring of residues modulo `n`. The encoded message and the blinding factor are units of that
ring, each function is one formula, and the errors have the names that section 4 gives them.
-/
namespace Standards.Rfc9474Second
open Rfc8017 (PublicKey PrivateKey MGF MGF1 RSASP1 EMSA_PSS_ENCODE RSASSA_PSS_VERIFY)

/-! ## 3 Notation -/

/-- 3: the number of digits of `n` in base `β`. `bit_len(n)` is `size 2 n`, and `modulus_len` is `size 256 n`. -/
def size (β n : Nat) (h : 1 < β := by decide) : Nat :=
  if n = 0 then 0 else size β (n / β) h + 1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) h

private theorem lt_pow_size (β n : Nat) (h) : n < β ^ size β n h := by
  fun_induction size β n h with
  | case1 => simp
  | case2 n _ ih => exact (Nat.div_lt_iff_lt_mul (by omega)).1 ih

/-- 3: `bytes_to_int`, followed by reduction modulo `n`. -/
def residue (n : Nat) [NeZero n] (X : Bytes) : GF n := .ofNat n (natOfBytesBE X)

/-- 3: `int_to_bytes(x, modulus_len)`. -/
def octets {n : Nat} (x : GF n) : Vector Byte (size 256 n) :=
  bytesBE (.ofNatLT x.val (by rw [Nat.pow_mul]; exact Nat.lt_trans x.isLt (lt_pow_size 256 n _)))

/-- 3: the values of `random_integer_uniform(M, N)`. -/
abbrev Range (M N : Nat) := {R : Nat // M ≤ R ∧ R < N}

/-- 3: integers `s` and `t` with `s x + t y = gcd(x, y)`. -/
def bezout (x y : Nat) : Int × Int :=
  if x = 0 then (0, 1) else
    let (s, t) := bezout (y % x) x
    (t - s * (y / x : Nat), s)
termination_by x
decreasing_by exact Nat.mod_lt _ (by omega)

/-- 3: a residue with its inverse. -/
structure UnitMod (n : Nat) [NeZero n] where
  (val inv : GF n)
  val_inv : val * inv = 1

/-- 3: `inverse_mod(x, n)`. It succeeds if and only if `is_coprime(x, n)`. -/
def unit? {n : Nat} [NeZero n] (x : GF n) : Option (UnitMod n) :=
  let y : GF n := (bezout x.val n).1 mod n
  if h : x * y = 1 then some ⟨x, y, h⟩ else none

/-- 3: the bytes of `x` whose offsets lie between `i` and `j`, both included. -/
def slice (x : Bytes) (i j : Nat) : Bytes :=
  x.zipIdx.filterMap fun (b, offset) => if i ≤ offset ∧ offset ≤ j then some b else none

/-! ## 4 Blind signature protocol -/

/-- 4: the errors of 4.2 to 4.4, and the failure of the generator. -/
inductive Error
  | messageTooLong | encodingError | blindingError | invalidInput
  | signingFailure | outOfRange
  | invalidSignature | unexpectedInputSize
  | noRandomness
  deriving DecidableEq

def orError {α : Type} (e : Error) : Option α → Except Error α
  | some x => .ok x
  | none => .error e

/-- 4.1. -/
inductive Preparation | identity | randomize

/-- 4.1: the number of random bytes in front of the message. -/
abbrev Preparation.prefixLen : Preparation → Nat
  | identity => 0
  | randomize => 32

/-- 4.1: the prefix, for which only PrepareRandomize calls the generator. -/
def Preparation.draw (random : RBG 32) : (p : Preparation) → RBG p.prefixLen
  | identity => some #v[]
  | randomize => random

def Preparation.prepare (p : Preparation) (msg : Bytes) (msgPrefix : Vector Byte p.prefixLen) :
    Vector Byte (p.prefixLen + msg.length) :=
  msgPrefix ++ first msg.length msg

/-- 4.2: the parameters other than `modulus_len`. -/
structure Options where
  Hash : Hash
  MGF : MGF
  saltLen : Nat
  fits : 8 + Hash.L + saltLen < Hash.max

namespace Options
variable (O : Options)

/-- 4.2: EMSA-PSS-ENCODE with the names of its errors. -/
def encode (emBits : Nat) (msg : Bytes) (salt : RBG O.saltLen) : Except Error (Vector Byte (ceilDiv emBits 8)) :=
  orError
    (if O.Hash.max ≤ msg.length then .messageTooLong
     else if salt = none ∧ O.Hash.L + O.saltLen + 2 ≤ ceilDiv emBits 8 then .noRandomness
     else .encodingError)
    (EMSA_PSS_ENCODE O.Hash O.MGF O.saltLen msg emBits salt O.fits)

/-- 4.2: `blinded_msg = m r^e` and `inv = 1 / r`. -/
def blind (pk : PublicKey) (msg : Bytes) (salt : RBG O.saltLen) (r : Option (Range 1 pk.n)) :
    Except Error (Vector Byte (size 256 pk.n) × GF pk.n) := do
  let m ← orError .invalidInput (unit? (residue pk.n (← O.encode (size 2 pk.n - 1) msg salt)))
  let r ← orError .blindingError (unit? (.ofNat pk.n (← orError .noRandomness r)))
  return (octets (m.val * r.val ^ pk.e.val), r.inv)

end Options

/-- 4.3: what the server holds. -/
structure Server where
  sk : PrivateKey
  pk : PublicKey

/-- 4.3: the output of RSASP1, if it is a residue whose `e`-th power is the blinded message. -/
def Server.blindSign (S : Server) (blindedMsg : Bytes) : Except Error (Vector Byte (size 256 S.pk.n)) := do
  let m := natOfBytesBE blindedMsg
  let s ← orError .signingFailure (GF.ofNat? S.pk.n (← orError .outOfRange (RSASP1 S.sk m)))
  if (s ^ S.pk.e.val).val = m then return octets s else throw .signingFailure

/-- 4.5. -/
def Options.verify (O : Options) (pk : PublicKey) (inputMsg sig : Bytes) : Bool :=
  RSASSA_PSS_VERIFY O.Hash O.MGF O.saltLen pk inputMsg sig O.fits

/-- 4.4: `sig = blind_sig · inv`, if it is valid. -/
def Options.finalize (O : Options) (pk : PublicKey) (msg blindSig : Bytes) (inv : GF pk.n) :
    Except Error (Vector Byte (size 256 pk.n)) :=
  let sig := octets (residue pk.n blindSig * inv)
  if blindSig.length ≠ size 256 pk.n then throw .unexpectedInputSize
  else if O.verify pk msg sig then pure sig
  else throw .invalidSignature

/-- 4.5: the message of which `inputMsg` is a preparation, if there is one. -/
def Preparation.message (p : Preparation) (inputMsg : Bytes) : Option Bytes :=
  if p.prefixLen ≤ inputMsg.length then some (slice inputMsg p.prefixLen inputMsg.length) else none

/-! ## 5 RSABSSA variants -/

/-- 5: the two salt lengths. -/
inductive Salt | PSS | PSSZERO

abbrev Salt.length : Salt → Nat
  | PSS => 48
  | PSSZERO => 0

/-- 5: the four variants are the pairs. -/
structure Variant where
  salt : Salt
  preparation : Preparation

namespace Variant
variable (v : Variant)

def name : String :=
  "RSABSSA-SHA384-" ++ (match v.salt with | .PSS => "PSS" | .PSSZERO => "PSSZERO") ++ "-" ++
    match v.preparation with | .randomize => "Randomized" | .identity => "Deterministic"

abbrev options : Options where
  Hash := Fips180.SHA384.bytes
  MGF := MGF1 Fips180.SHA384.bytes
  saltLen := v.salt.length
  fits := by cases v.salt <;> decide +kernel

/-- 4: the random values of the client, in the order in which it draws them. -/
structure Coins (pk : PublicKey) where
  msgPrefix : RBG 32
  salt : RBG v.salt.length
  r : Option (Range 1 pk.n)

/-- 4: what the client keeps between its two moves. -/
structure Pending (pk : PublicKey) where
  inputMsg : Bytes
  inv : GF pk.n

/-- 4: the client's first move. -/
def request (pk : PublicKey) (msg : Bytes) (coins : v.Coins pk) : Except Error (Pending pk × Bytes) := do
  let inputMsg := v.preparation.prepare msg (← orError .noRandomness (v.preparation.draw coins.msgPrefix))
  let (blindedMsg, inv) ← v.options.blind pk inputMsg coins.salt coins.r
  return (⟨inputMsg, inv⟩, blindedMsg)

/-- 4: the client's second move, with the output of the protocol. -/
def conclude {pk : PublicKey} (state : Pending pk) (blindSig : Bytes) : Except Error (Bytes × Bytes) := do
  return (state.inputMsg, ← v.options.finalize pk state.inputMsg blindSig state.inv)

/-- 4: the protocol. -/
def protocol (S : Server) (msg : Bytes) (coins : v.Coins S.pk) : Except Error (Bytes × Bytes) := do
  let (state, blindedMsg) ← v.request S.pk msg coins
  v.conclude state (← S.blindSign blindedMsg)

/-- 4.5: the message that an application consumes, if the signature is valid. -/
def accept (pk : PublicKey) (inputMsg sig : Bytes) : Option Bytes :=
  if v.options.verify pk inputMsg sig then v.preparation.message inputMsg else none

end Variant

/-- 6.2: the object identifier of the key in a certificate. -/
def keyAlgorithm : X690.OID := Rfc8017.id_RSASSA_PSS

end Standards.Rfc9474Second
