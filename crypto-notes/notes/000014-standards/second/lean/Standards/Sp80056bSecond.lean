import Standards.Field
import Standards.Sp80056c
import Standards.X690

/-!
# SP 800-56B Revision 2, Pair-Wise Key Establishment Using Integer Factorization Cryptography (March 2019), second text

This text states what each clause computes, in closed form or as a condition on the result, and joins the methods
that differ in one step only. A bound such as `2^(nBits/2)` is squared, so that it needs no root and no division.
-/
namespace Standards.Sp80056bSecond
open Sp80056c (ApprovedHash bits regroup regrouped)
set_option exponentiation.threshold 2040

/-! ## 3.2 Symbols, and Appendix B -/

/-- 3.2: the indications of an error that the methods output. -/
inductive Indication
  | strengthNotAcceptable | modulusNotAdequate | exponentOutOfRange | consistencyFailure | invalidKeyPair
  | invalidRequest | primesNotGenerated | outOfRange | randomBitsFailure | decryptionError | erroneousInput
  | keyingMaterialTooLong | maskError | notAvailable | derivationError | macError | confirmationFailure
  deriving DecidableEq

/-- 3.2: the result of a method with a loop that the text does not bound. -/
abbrev Outcome := ExceptT Indication IfEnds

/-- 3.2: "if not `p`, output this indication and exit". -/
def require (p : Prop) [Decidable p] (otherwise : Indication) : Except Indication Unit :=
  if p then .ok () else .error otherwise

/-- 3.2: a value, or this indication if there is none. -/
def orElse {α : Type} (x : Option α) (otherwise : Indication) : Except Indication α := x.elim (.error otherwise) .ok

/-- 3.2: the result of the first attempt from `i` on that is not discarded, which `none` denotes. -/
def firstKept {α : Type} (attempt : Nat → Outcome (Option α)) (i : Nat := 0) : IfEnds (Except Indication α) := do
  match ← (attempt i).run with
  | .error e => some (.error e)
  | .ok (some a) => some (.ok a)
  | .ok none => firstKept attempt (i + 1)
partial_fixpoint

/-- 3.2: the number of digits of `x` in base 2 and in base 256. -/
def len (x : Nat) : Nat := x.log2 + 1

def nLen (n : Nat) : Nat := n.log2 / 8 + 1

/-- 3.2. -/
theorem lt_pow_nLen (n : Nat) : n < 256 ^ nLen n :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (by
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by unfold nLen; omega))

/-- 3.2: `T_MacTagBits`. -/
def T (MacTagBits : Nat) (X : Bits) : Vector Bool (min MacTagBits X.length) := first _ X

/-- 3.2: `x^k mod n`. -/
def power (x k : Nat) : (n : Nat) → Nat
  | 0 => x ^ k
  | n + 1 => powMod x k (n + 1)

/-- 3.2: `x⁻¹ mod n`, where it is defined. If `n y ≡ 1 (mod x)`, then `x` divides `1 + n (x - y)`, and the quotient is the
inverse of `x` modulo `n`. -/
def inverse (x n : Nat) : Option Nat :=
  if n ≤ 1 then none
  else if x % n = 1 then some 1
  else (inverse n (x % n)).map fun y => (1 + n * (x % n - y)) / (x % n)
termination_by n
decreasing_by exact Nat.mod_lt _ (by omega)

/-- 3.2: `λ(p q)`. -/
def lambda (p q : Nat) : Nat := (p - 1).lcm (q - 1)

/-- B.1: the `n` digits of `X` in base 256, the most significant first. -/
def I2BS (n : Nat) (X : Fin (256 ^ n)) : Vector Byte n := .ofFn fun i => .ofFin ((X.val / 256 ^ i.rev.val : Nat) mod 2 ^ 8)

/-- B.2: the number with these digits. -/
def BS2I (S : Bytes) : Nat := ((List.finRange S.length).map fun i => S[i].toNat * 256 ^ i.rev.val).sum

/-! ## Appendix D Security strengths -/

/-- D: the least `nBits` with `ES(nBits) ≥ s`, for `s` = 112, 120, …, 256. -/
def thresholds : List Nat :=
  [1962, 2300, 2670, 3074, 3513, 3989, 4501, 5052, 5642, 6272, 6944, 7657, 8414, 9215, 10060, 10952, 11890, 12876, 13911]

/-- D: `ES(nBits)` brought into the range from 104 to 256, which decides `s > ES(nBits)` for every acceptable `s`. -/
def strength (nBits : Nat) : Nat := 104 + 8 * thresholds.countP (· ≤ nBits)

/-- D: a modulus length that supports `s`, and one that may be used at all. -/
abbrev Adequate (s nBits : Nat) : Prop := s ≤ strength nBits

abbrev ApprovedLength (nBits : Nat) : Prop := nBits % 2 = 0 ∧ 2048 ≤ nBits

/-! ## 6.2 Key pairs -/

/-- 6.2.1, item 2. -/
abbrev Exponent (e : Nat) : Prop := e % 2 = 1 ∧ 65537 ≤ e ∧ e < 2 ^ 256

/-- 6.2.1, items 3a and 3b. -/
abbrev Sized (nBits p : Nat) : Prop := 2 ^ nBits < 2 * p ^ 2 ∧ p ^ 2 < 2 ^ nBits

/-- 6.2.1, item 3. -/
abbrev Factors (nBits e p q : Nat) : Prop :=
  Sized nBits p ∧ Sized nBits q ∧ 2 ^ nBits < (2 ^ 100 * (p - q : Int)) ^ 2 ∧ e.gcd (lambda p q) = 1

/-- 6.2.1, item 4. -/
abbrev Exponents (nBits e d p q : Nat) : Prop := 2 ^ nBits < d ^ 2 ∧ d < lambda p q ∧ d * e % lambda p q = 1

/-- 6.2.1. -/
def Valid (n e d p q : Nat) : Prop :=
  IsPrime p ∧ IsPrime q ∧ p ≠ q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ n = p * q ∧ len n % 2 = 0 ∧
    Exponent e ∧ Factors (len n) e p q ∧ Exponents (len n) e d p q

/-- 6.2.2. -/
structure PublicKey where
  (n e : Nat)

inductive PrivateKey
  | basic (n d : Nat) | primeFactor (p q d : Nat) | crt (n e d p q dP dQ qInv : Nat)

inductive Format
  | basic | primeFactor | crt

def PrivateKey.n : PrivateKey → Nat
  | basic n _ | crt n .. => n
  | primeFactor p q _ => p * q

def PrivateKey.d : PrivateKey → Nat
  | basic _ d | primeFactor _ _ d | crt _ _ d .. => d

/-- 6.2.2: the private key in a format, if `qInv` exists where it is needed. -/
def Format.key (e d p q : Nat) : Format → Option PrivateKey
  | basic => some (.basic (p * q) d)
  | primeFactor => some (.primeFactor p q d)
  | crt => (inverse q p).map (.crt (p * q) e d p q (d % (p - 1)) (d % (q - 1)))

/-! ## Appendix C Prime-factor recovery -/

/-- C.1: with `m = 2^t r` and `r` odd, the square root of 1 other than `±1` among `g^r, g^(2r), …, g^(m/2)`. -/
def root (n m g : Nat) : Option Nat :=
  let twos := m.gcd (2 ^ len m)
  ((List.range twos.log2).map fun j => power g (2 ^ j * (m / twos)) n).find? fun y =>
    y ≠ 1 ∧ y + 1 ≠ n ∧ y * y % n = 1

/-- C.1. -/
def probabilistic (n e d : Nat) (g : Fin 100 → Fin n) : Option (Nat × Nat) :=
  ((List.finRange 100).findSome? fun i => root n (d * e - 1) (g i)).map fun y => ((y - 1).gcd n, n / (y - 1).gcd n)

/-- C.2: `a` is `m + 1` times `(p - 1) (q - 1) = n + 1 - b`, and `p` and `q` are the roots of `X² - b X + n`. -/
def deterministic (n e d : Nat) : Option (Nat × Nat) :=
  let a : Int := (d * e - 1) * Int.gcd (n - 1) (d * e - 1)
  let multiple := a / n + 1
  let b := n + 1 - a / multiple
  let discriminant := b ^ 2 - 4 * n
  let Υ : Int := discriminant.toNat.sqrt
  if multiple ∣ a ∧ 0 < discriminant ∧ Υ ^ 2 = discriminant then some (((b + Υ) / 2).toNat, ((b - Υ) / 2).toNat)
  else none

/-- C: the method, for the modulus `n`. -/
inductive Recovery (n : Nat)
  | probabilistic (g : Fin 100 → Fin n) | deterministic

def Recovery.factors {n : Nat} (e d : Nat) : Recovery n → Option (Nat × Nat)
  | probabilistic g => Sp80056bSecond.probabilistic n e d g
  | deterministic => Sp80056bSecond.deterministic n e d

/-! ## 6.3, 6.4 Generation and validation -/

/-- 7.1.1: the integers that RSA acts on. -/
abbrev Inner (n m : Nat) : Prop := 1 < m ∧ m + 1 < n

/-- 6.4.1.1: the pair-wise consistency test on `m`. -/
abbrev Consistent (n e d m : Nat) : Prop := Inner n m ∧ power (power m e n) d n = m

/-- 6.4.1.2: what is known of the public exponent in RSAKPV1, in RSAKPV2 and in 6.4.1.4. -/
inductive Intended
  | value (e : Nat) | length (eBits : Nat) | unknown

/-- 6.4.1.2.1, step 1c. -/
def Intended.InRange (epub : Nat) : Intended → Bool
  | value e => Exponent e
  | length eBits => 17 ≤ eBits ∧ eBits ≤ 256
  | unknown => Exponent epub

/-- 6.4.1.2.1, step 1. -/
def sizes (s nBits : Nat) (inRange : Bool) : Except Indication Unit := do
  require (112 ≤ s ∧ s ≤ 256) .strengthNotAcceptable
  require (Adequate s nBits) .modulusNotAdequate
  require inRange .exponentOutOfRange

/-- 6.3.2.1: the exponents of step 2. -/
abbrev OddOfLength (eBits : Nat) := {e : Nat // e % 2 = 1 ∧ 2 ^ eBits < 2 * e ∧ e < 2 ^ eBits}

/-- 6.3.1.1: the public exponent of each attempt in RSAKPG1 and RSAKPG2, where `none` is a failure of the RBG. -/
inductive Source
  | fixed (e : Nat) | random (eBits : Nat) (draw : Nat → Option (OddOfLength eBits))

def Source.exponent : Source → Nat → Option Nat
  | fixed e, _ => some e
  | random _ draw, i => (draw i).map (·.val)

def Source.InRange : Source → Bool
  | fixed e => Exponent e
  | random eBits _ => 17 ≤ eBits ∧ eBits ≤ 256

/-- 6.3.1.1: `primes i e` is run `i` of a method of FIPS 186. -/
abbrev Primes := (i e : Nat) → IfEnds (Option (Nat × Nat))

/-- 6.3.1.1: `e, d, p, q` of attempt `i`, unless they are discarded. -/
def attempt (nBits : Nat) (source : Source) (primes : Primes) (i : Nat) : Outcome (Option (Nat × Nat × Nat × Nat)) := do
  let e ← orElse (source.exponent i) .randomBitsFailure
  let (p, q) ← orElse (← primes i e) .primesNotGenerated
  return ((inverse e (lambda p q)).filter (2 ^ nBits < · ^ 2)).map (e, ·, p, q)

/-- 6.3.1.1: the six generators. `m n` is the integer of the consistency test. -/
def generate (s nBits : Nat) (source : Source) (format : Format) (primes : Primes) (m : Nat → Nat) :
    Outcome (PublicKey × PrivateKey) := do
  sizes s nBits source.InRange
  let (e, d, p, q) ← ExceptT.mk (firstKept (attempt nBits source primes))
  let key ← orElse (format.key e d p q) .primesNotGenerated
  require (Consistent (p * q) e d (m (p * q))) .consistencyFailure
  return (⟨p * q, e⟩, key)

/-- 6.4.1.2.1, step 2. -/
def Intended.Met (epub : Nat) (K : PrivateKey) : Intended → Bool :=
  let same : Bool := match K with | .crt _ epriv .. => epub = epriv | _ => true
  fun
  | value e => epub = e ∧ same
  | length eBits => epub % 2 = 1 ∧ len epub = eBits ∧ same
  | unknown => true

/-- 6.4.1.2.1, step 3a: what the private key says of the modulus. -/
def PrivateKey.moduli : PrivateKey → List Nat
  | basic n _ => [n]
  | primeFactor p q _ => [p * q]
  | crt n _ _ p q .. => [n, p * q]

/-- 6.4.1.2.1, step 4. -/
def PrivateKey.factors (P : PublicKey) (recovery : Recovery P.n) : PrivateKey → Option (Nat × Nat)
  | basic _ d => (recovery.factors P.e d).filter fun (p, q) => P.n = p * q
  | primeFactor p q _ | crt _ _ _ p q .. => some (p, q)

/-- 6.4.1.2.3, step 7: `y` is the inverse of `x` modulo `n`, and not 1. -/
abbrev ProperInverse (x n y : Nat) : Prop := 1 < y ∧ y < n ∧ y * x % n = 1

def PrivateKey.Components (epub : Nat) : PrivateKey → Bool
  | crt _ _ _ p q dP dQ qInv => ProperInverse epub (p - 1) dP ∧ ProperInverse epub (q - 1) dQ ∧ ProperInverse q p qInv
  | _ => true

/-- 6.4.1.2.1: the nine validation methods. `prime` is the primality test, and `()` says that the pair is valid. -/
def validate (s nBits : Nat) (intended : Intended) (P : PublicKey) (K : PrivateKey) (prime : Nat → IfEnds Bool)
    (recovery : Recovery P.n := .deterministic) : Outcome Unit := do
  sizes s nBits (intended.InRange P.e)
  require (intended.Met P.e K ∧ (∀ n ∈ K.moduli, n = P.n) ∧ len P.n = nBits ∧ nBits % 2 = 0) .invalidKeyPair
  let (p, q) ← orElse (K.factors P recovery) .invalidRequest
  require (Factors nBits P.e p q) .invalidKeyPair
  require (← prime p) .invalidKeyPair
  require (← prime q) .invalidKeyPair
  require (Exponents nBits P.e K.d p q ∧ K.Components P.e) .invalidKeyPair

/-- 6.4.1.1: revalidation by the owner. -/
def revalidate (s nBits : Nat) (intended : Intended) (P : PublicKey) (K : PrivateKey) (prime : Nat → IfEnds Bool)
    (m : Nat) (recovery : Recovery P.n := .deterministic) : Outcome Unit := do
  require (Consistent P.n P.e K.d m) .consistencyFailure
  validate s nBits intended P K prime recovery

/-! ## 7 Primitives and operations -/

/-- 7.1.1. -/
def RSAEP (P : PublicKey) (m : Nat) : Except Indication (Fin P.n) :=
  if h : Inner P.n m then have : NeZero P.n := ⟨by omega⟩; .ok (GF.ofNat P.n m ^ P.e) else .error .outOfRange

/-- 7.1.2. -/
def RSADP (K : PrivateKey) (c : Nat) : Except Indication (Fin K.n) :=
  if h : Inner K.n c then
    have : NeZero K.n := ⟨by omega⟩
    .ok <| match K with
      | .crt _ _ _ p q dP dQ qInv => (power c dQ q + q * ((power c dP p - power c dQ q : Int) * qInv % p)) mod _
      | K => GF.ofNat K.n c ^ K.d
  else .error .outOfRange

/-- 7.2.1.2: a primitive between BS2I and I2BS. -/
def onStrings {n : Nat} (primitive : Nat → Except Indication (Fin n)) (X : Bytes) :
    Except Indication (Vector Byte (nLen n)) :=
  (primitive (BS2I X)).map fun y : Fin n => I2BS _ ⟨y, Nat.lt_trans y.isLt (lt_pow_nLen n)⟩

/-- 7.2.1.2: the first output `Z` of the RBG that RSAEP takes, with its image `C`. -/
def RSASVE.GENERATE (P : PublicKey) (RBG : Nat → RBG (nLen P.n)) :
    Outcome (Vector Byte (nLen P.n) × Vector Byte (nLen P.n)) :=
  ExceptT.mk <| firstKept fun i => do
    let Z ← orElse (RBG i) .randomBitsFailure
    return (onStrings (RSAEP P) Z).toOption.map (Z, ·)

/-- 7.2.1.3. -/
def RSASVE.RECOVER (K : PrivateKey) (C : Bytes) : Except Indication (Vector Byte (nLen K.n)) :=
  if C.length = nLen K.n then (onStrings (RSADP K) C).mapError fun _ => .decryptionError else .error .decryptionError

/-- 7.2.2.2: the auxiliary function and its parameters. -/
structure Masking where
  hash : Hash
  max_hash_inputLen : Nat
  permitted : max_hash_inputLen < hash.max

/-- 7.2.2.2: byte `i` of the mask is byte `i mod hashLen` of the hash value for the counter `⌊i / hashLen⌋`. -/
def MGF (G : Masking) (mgfSeed : Bytes) (maskLen : Nat) : Except Indication (Vector Byte maskLen) :=
  have := G.hash.sizes.1
  have := G.permitted
  if h : maskLen ≤ 256 ^ 4 * G.hash.L ∧ mgfSeed.length ≤ G.max_hash_inputLen ∧
      (0 < maskLen → mgfSeed.length + 4 ≤ G.max_hash_inputLen) then
    have : NeZero G.hash.L := ⟨by omega⟩
    let values := Vector.ofFn fun counter : Fin (ceilDiv maskLen G.hash.L) =>
      have : ceilDiv maskLen G.hash.L ≤ 256 ^ 4 := ceilDiv_le h.1
      have : 0 < maskLen := Nat.pos_of_ne_zero fun e =>
        absurd (ceilDiv_le (n := G.hash.L) (k := 0) (Nat.le_of_eq (by omega))) (Nat.not_le.2 counter.pos)
      G.hash.hash (mgfSeed ++ (I2BS 4 ⟨counter, by omega⟩).toList)
    .ok <| .ofFn fun i =>
      have : i.val / G.hash.L < ceilDiv maskLen G.hash.L :=
        (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.lt_of_lt_of_le i.isLt (le_ceilDiv_mul ..))
      values[i.val / G.hash.L][i.val % G.hash.L]'(Nat.mod_lt _ (by omega))
  else .error .maskError

/-- Figure 4: `X` masked under `seed`. Encoding and decoding are two such rounds, in opposite orders. -/
def masked (G : Masking) (seed : Bytes) {k : Nat} (X : Vector Byte k) : Except Indication (Vector Byte k) :=
  (MGF G seed k).map (X ^^^ ·)

/-- 7.2.2.3: `HA || PS || 01 || K`, filled up to `size` bytes. -/
def dataBlock (size : Nat) (HA K : Bytes) : Bytes := HA ++ .replicate (size - (HA.length + 1 + K.length)) 0 ++ 1 :: K

/-- 7.2.2.3. -/
def OAEP.ENCRYPT (H : Hash) (G : Masking) (P : PublicKey) (K A : Bytes) (RBG : RBG H.L)
    (h : A.length < H.max := by bound) : Except Indication (Vector Byte (nLen P.n)) :=
  if _ : K.length + 2 * H.L + 2 ≤ nLen P.n then do
    let size := nLen P.n - (H.L + 1)
    let mgfSeed ← orElse RBG .randomBitsFailure
    let maskedDB ← masked G mgfSeed (first size (dataBlock size (H.hash A) K) (by simp +zetaDelta [dataBlock]; omega))
    let maskedMGFSeed ← masked G maskedDB mgfSeed
    onStrings (RSAEP P) (0 :: maskedMGFSeed.toList ++ maskedDB.toList)
  else .error .keyingMaterialTooLong

/-- 7.2.2.4: the end `K` of `DB` whose data block is `DB`. -/
def carried (HA DB : Bytes) : Option Bytes :=
  ((List.range DB.length).map fun j => DB.drop (j + 1)).find? fun K => DB = dataBlock DB.length HA K

/-- 7.2.2.4. -/
def OAEP.DECRYPT (H : Hash) (G : Masking) (key : PrivateKey) (C A : Bytes)
    (h : A.length < H.max ∧ H.L < nLen key.n := by bound) : Except Indication Bytes := do
  require (C.length = nLen key.n) .erroneousInput
  let EM ← (onStrings (RSADP key) C).mapError fun _ => .erroneousInput
  let maskedDB := first (nLen key.n - (H.L + 1)) (EM.toList.drop (H.L + 1))
  let mgfSeed ← masked G maskedDB (first H.L EM.toList.tail)
  let DB ← masked G mgfSeed maskedDB
  orElse ((carried (H.hash A h.1) DB).filter fun _ => EM[0] = 0) .decryptionError

/-! ## 5 Cryptographic elements -/

/-- Table 1: the algorithms. `S` is the customization string of KMAC. -/
inductive Algorithm
  | HMAC (hash : ApprovedHash) | KMAC (v : Sp800108.Variant) (MacOutputBits : Nat) (S : Bits)
  | AES_128_CMAC | AES_192_CMAC | AES_256_CMAC

abbrev Algorithm.MacOutputBits : Algorithm → Nat
  | HMAC hash => 8 * hash.L
  | KMAC _ L _ => L
  | AES_128_CMAC | AES_192_CMAC | AES_256_CMAC => 128

/-- Table 1: the greatest security strength supported. -/
def Algorithm.greatest : Algorithm → Nat
  | KMAC .KMAC128 .. | AES_128_CMAC => 128
  | AES_192_CMAC => 192
  | HMAC _ | KMAC .KMAC256 .. | AES_256_CMAC => 256

/-- Table 1: a key of `μ` bits is permissible. -/
def Algorithm.Permits (s μ : Nat) : Algorithm → Bool
  | HMAC _ | KMAC .. => s ≤ μ ∧ μ ≤ 512
  | A => μ = A.greatest

/-- 5.6.3. -/
def Algorithm.Approved (A : Algorithm) (s MacKeyBits MacTagBits : Nat) : Bool :=
  112 ≤ s ∧ s ≤ A.greatest ∧ A.Permits s MacKeyBits ∧ 64 ≤ MacTagBits ∧ MacTagBits ≤ A.MacOutputBits ∧
    A.MacOutputBits < 2 ^ 2040

/-- 5.2: CMAC with a key of `k` bytes. -/
def CMAC {k : Nat} (AES : Fips197.Block → Vector Byte k → Fips197.Block) (MacKey : Bytes) (MacData : Bits) :
    Option (Vector Bool 128) :=
  if _ : MacKey.length = k then some (Sp80038b.CMAC (b := 128) (onBits (n := 16) (AES · (first k MacKey))) MacData 128)
  else none

/-- 5.2: `MAC(MacKey, MacData)`, where the algorithm takes these lengths. -/
def Algorithm.MAC (MacKey : Bytes) (MacData : Bits) : (A : Algorithm) → Option (Vector Bool A.MacOutputBits)
  | HMAC hash =>
    if h : 8 * MacKey.length < 2 ^ hash.B ∧ MacData.length < 2 ^ hash.B - 8 * hash.B then
      some ((Sp80056c.HMAC_hash hash).PRF ⟨bits MacKey, by bound⟩ MacData h.2)
    else none
  | KMAC v L S =>
    if _ : 8 * MacKey.length < 2 ^ 2040 ∧ L < 2 ^ 2040 ∧ S.length < 2 ^ 2040 then
      some (regrouped (v.KMAC (regroup (bits MacKey)) · L (regroup S)) MacData)
    else none
  | AES_128_CMAC => CMAC Fips197.AES_128 MacKey MacData
  | AES_192_CMAC => CMAC Fips197.AES_192 MacKey MacData
  | AES_256_CMAC => CMAC Fips197.AES_256 MacKey MacData

/-- 5.2.1. -/
def macTag (A : Algorithm) (MacTagBits : Nat) (MacKey : Bytes) (MacData : Bits)
    (_h : MacTagBits ≤ A.MacOutputBits := by bound) : Option Bits :=
  (A.MAC MacKey MacData).map (T MacTagBits ·)

/-- 5.5.1: a method of SP 800-56C with its `OtherInput`. -/
inductive Derivation
  | oneStep {L : Nat} (H : Sp80056c.Auxiliary L) (FixedInfo : Bits)
  | twoStep (E : Sp80056c.Extraction) (o : Sp800108.Order) {mode : Sp80056c.Mode} (e : Sp80056c.Expansion mode)
      (salt : E.Salt)

def KDM (Z : Bytes) : Derivation → Option Bits
  | .oneStep H FixedInfo => (Sp80056c.OneStep.KDM H Z FixedInfo).map (·.toList)
  | .twoStep E o e salt => (Sp80056c.TwoStep.KDM E o Z e salt).map (·.toList)

/-- 5.5.2.1.1: an item `Datalen || Data` with a counter of `w` bits. -/
structure Counted where
  w : Nat
  Data : Bytes
  fits : Data.length < 2 ^ w

def Counted.string (x : Counted) : Bits := bitsMsb (.ofNatLT x.Data.length x.fits) ++ bits x.Data

/-- 5.5.2.1.1: the items of a required subfield. -/
abbrev Item := Bits ⊕ Counted

def subfield (items : List Item) : Bits := items.flatMap (Sum.elim id Counted.string)

abbrev Required := {items : List Item // subfield items ≠ []}

/-- 5.5.2.1.1. -/
def concatenation (AlgorithmID PartyUInfo PartyVInfo : Required) (SuppPubInfo SuppPrivInfo : List Counted := []) : Bits :=
  subfield (AlgorithmID.val ++ PartyUInfo.val ++ PartyVInfo.val ++ (SuppPubInfo ++ SuppPrivInfo).map .inr)

/-- 5.5.2.1.2. -/
def asn1 (AlgorithmID PartyUInfo PartyVInfo : X690.Value) (SuppPubInfo SuppPrivInfo : Option X690.Value := none) :
    Option Bits :=
  (X690.Value.sequence ([AlgorithmID, PartyUInfo, PartyVInfo] ++ SuppPubInfo.toList ++ SuppPrivInfo.toList)).encode.map bits

/-- 5.6.1. -/
inductive Party
  | U | V
  deriving DecidableEq

def Party.other : Party → Party
  | U => V
  | V => U

/-- 5.6.1: a value for each party, of which `P` has `mine`. -/
def Party.assign {α : Type} (P : Party) (mine theirs : α) (Q : Party) : α := if Q = P then mine else theirs

/-- 5.6.1: who provides key confirmation. -/
inductive Direction
  | unilateral (P : Party) | bilateral

def Direction.Provides : Direction → Party → Bool
  | unilateral P, Q => Q = P
  | bilateral, _ => true

/-- 5.6.1: `message_string_P` in ASCII. -/
def Direction.message (D : Direction) (P : Party) : Vector Byte 6 :=
  #v['K', 'C', '_', match D with | unilateral _ => '1' | bilateral => '2', '_', match P with | .U => 'U' | .V => 'V'].map
    fun c => .ofNat 8 c.toNat

/-- 5.6.1: what the parties have agreed on. -/
structure Confirmation where
  direction : Direction
  algorithm : Algorithm
  (MacKeyLen MacTagLen : Nat)
  (ID Text : Party → Bits)
  named : ∀ P, direction.Provides P → ID P ≠ []
  short : 8 * MacTagLen ≤ algorithm.MacOutputBits

/-- 5.6.1: what a party holds after a basic scheme. -/
structure Established where
  KeyingMaterial : Bits
  EphemData : Party → Bytes

variable (C : Confirmation) (E : Established)

/-- 5.6.1, step 1. -/
def Confirmation.MacData (P : Party) : Bits :=
  bits (C.direction.message P) ++ [P, P.other].flatMap C.ID ++ bits ([P, P.other].flatMap E.EphemData) ++ C.Text P

/-- 5.6.1, step 2: `MacKey` and `KeyData`. -/
def Confirmation.parts : Except Indication (Vector Byte C.MacKeyLen × Bits) :=
  if _ : 8 * C.MacKeyLen ≤ E.KeyingMaterial.length then
    .ok (bytesOfBitsMsb (first (8 * C.MacKeyLen) E.KeyingMaterial), E.KeyingMaterial.drop (8 * C.MacKeyLen))
  else .error .macError

/-- 5.6.1, step 3. -/
def Confirmation.MacTag (P : Party) : Except Indication Bits := do
  orElse (macTag C.algorithm _ (← C.parts E).1 (C.MacData E P) C.short) .macError

/-- 5.6.1: the tag that `P` sends, if it is a provider. -/
def Confirmation.sent (P : Party) : Except Indication (Option Bits) :=
  if C.direction.Provides P then (C.MacTag E P).map some else .ok none

/-- 5.6.1, step 4: `KeyData`, once `R` has received the tag that the other party is to send. -/
def Confirmation.KeyData (R : Party) (received : Option Bits) : Except Indication Bits := do
  require (received = (← C.sent E R.other)) .confirmationFailure
  return (← C.parts E).2

/-! ## 8, 9 Schemes -/

/-- 8: the families, and the parties whose key pairs they use. Only these can provide key confirmation. -/
inductive Family
  | KAS1 | KAS2 | KTS_OAEP

def Family.Owner : Family → Party → Bool
  | KAS2, _ | _, .V => true
  | _, .U => false

def Family.Allows (F : Family) (D : Direction) : Bool := [Party.U, .V].all fun P => D.Provides P → F.Owner P

/-- 8.2.2: what a party contributes to key agreement. A nonce adds nothing to `Z`. -/
structure Share where
  (secret message : Bytes)

def Share.encapsulated (P : PublicKey) (RBG : Nat → RBG (nLen P.n)) : Outcome Share := do
  let (Z, C) ← RSASVE.GENERATE P RBG
  return ⟨Z, C⟩

def Share.recovered (K : PrivateKey) (C : Bytes) : Except Indication Share := (RSASVE.RECOVER K C).map (⟨·, C⟩)

def Share.nonce (N : Bytes) : Share := ⟨[], N⟩

/-- 8.2.2: `OtherInput` is assembled from the two messages, and `Z` from the two secrets. -/
abbrev Assembly := (Party → Bytes) → Derivation

def derive (assemble : Assembly) (U V : Share) : Except Indication Established :=
  let messages := Party.U.assign U.message V.message
  (orElse (KDM (U.secret ++ V.secret) (assemble messages)) .derivationError).map (⟨·, messages⟩)

/-- 8.2.2. -/
def KAS1.U (assemble : Assembly) (PubKeyV : PublicKey) (RBG : Nat → RBG (nLen PubKeyV.n)) (NV : Option Bytes) :
    Outcome Established := do
  derive assemble (← Share.encapsulated PubKeyV RBG) (.nonce (← orElse NV .notAvailable))

def KAS1.V (assemble : Assembly) (PrivKeyV : PrivateKey) (C NV : Bytes) : Except Indication Established := do
  derive assemble (← Share.recovered PrivKeyV C) (.nonce NV)

/-- 8.3.2. -/
def KAS2.U (assemble : Assembly) (PrivKeyU : PrivateKey) (PubKeyV : PublicKey) (RBG : Nat → RBG (nLen PubKeyV.n))
    (CV : Option Bytes) : Outcome Established := do
  derive assemble (← Share.encapsulated PubKeyV RBG) (← Share.recovered PrivKeyU (← orElse CV .notAvailable))

def KAS2.V (assemble : Assembly) (PrivKeyV : PrivateKey) (PubKeyU : PublicKey) (RBG : Nat → RBG (nLen PubKeyU.n))
    (CU : Bytes) : Outcome Established := do
  derive assemble (← Share.recovered PrivKeyV CU) (← Share.encapsulated PubKeyU RBG)

/-- 9.2.3. -/
def KTS_OAEP.U (H : Hash) (G : Masking) (PubKeyV : PublicKey) (K A : Bytes) (RBG : RBG H.L)
    (h : A.length < H.max := by bound) : Except Indication Established :=
  (OAEP.ENCRYPT H G PubKeyV K A RBG).map fun C => ⟨bits K, Party.U.assign C []⟩

def KTS_OAEP.V (H : Hash) (G : Masking) (PrivKeyV : PrivateKey) (C A : Bytes)
    (h : A.length < H.max ∧ H.L < nLen PrivKeyV.n := by bound) : Except Indication Established :=
  (OAEP.DECRYPT H G PrivKeyV C A).map fun K => ⟨bits K, Party.U.assign C []⟩

end Standards.Sp80056bSecond
