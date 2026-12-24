import Standards.Fips205.Fast
import Standards.Rfc9881Second

/-!
# RFC 9909, Algorithm Identifiers for SLH-DSA (December 2025), second text

An identifier is a combination of four choices, and its number and parameters are computed from these.
-/
namespace Standards.Rfc9909Second
open X690Second Rfc5480Second Rfc8410Second Fips205

/-! ## 1, 3 Identifiers -/

/-- 1: the security level is 128, 192 or 256 bits. -/
structure Algorithm where
  (prehash shake : Bool)
  level : Fin 3
  fast : Bool
  deriving DecidableEq

def Algorithm.all : List Algorithm :=
  [false, true].flatMap fun prehash => [false, true].flatMap fun shake =>
    (List.finRange 3).flatMap fun level => [false, true].map fun fast => ⟨prehash, shake, level, fast⟩

/-- 3: Pure SLH-DSA has the numbers from 20 to 31, and HashSLH-DSA those from 35 to 46. -/
def Algorithm.id (a : Algorithm) : Oid :=
  Rfc9881Second.sigAlgs.child (20 + 15 * a.prehash.toNat + 6 * a.shake.toNat + 2 * a.level.val + a.fast.toNat)

def Algorithm.type : Ty Algorithm := bare (named all id fun ⟨a, b, c, d⟩ => by revert a b c d; decide)

/-- 1: the parameter set of FIPS 205. -/
@[reducible] def Algorithm.parameters (a : Algorithm) : ParameterSet :=
  match a.shake, a.level, a.fast with
  | false, 0, false => SLH_DSA_SHA2_128s | false, 0, true => SLH_DSA_SHA2_128f
  | false, 1, false => SLH_DSA_SHA2_192s | false, 1, true => SLH_DSA_SHA2_192f
  | false, 2, false => SLH_DSA_SHA2_256s | false, 2, true => SLH_DSA_SHA2_256f
  | true, 0, false => SLH_DSA_SHAKE_128s | true, 0, true => SLH_DSA_SHAKE_128f
  | true, 1, false => SLH_DSA_SHAKE_192s | true, 1, true => SLH_DSA_SHAKE_192f
  | true, 2, false => SLH_DSA_SHAKE_256s | true, 2, true => SLH_DSA_SHAKE_256f

/-- Table 1: the category. -/
def Algorithm.category (a : Algorithm) : Nat := 2 * a.level.val + 1

abbrev Algorithm.n (a : Algorithm) : Nat := a.parameters.n
abbrev Algorithm.Public (a : Algorithm) := @Fips205.PublicKey a.parameters
abbrev Algorithm.Private (a : Algorithm) := @Fips205.PrivateKey a.parameters
abbrev Algorithm.Signature (a : Algorithm) := @Fips205.Signature a.parameters

/-! ## 4 Signatures -/

/-- 4: the function after `-with-`, which belongs to the family of the parameter set. -/
def Algorithm.hash (a : Algorithm) : PreHash :=
  if a.level = 0 then (if a.shake then .SHAKE128 else .SHA_256) else if a.shake then .SHAKE256 else .SHA_512

instance (PH : PreHash) (ℓ : Nat) : Decidable (PH.takes ℓ) := by cases PH <;> unfold PreHash.takes <;> infer_instance

/-- 4: Algorithm 22 or 23 with the empty context. The hash functions limit the length of the message. -/
def sign (a : Algorithm) (SK : a.Private) (M : Bytes) (v : Variant a.n) : Option a.Signature :=
  letI := a.parameters
  if a.prehash then
    if t : _ then if h : _ then hash_slh_sign M [] a.hash SK v t h else none else none
  else if h : _ then slh_sign M [] SK v h else none

/-- 4: Algorithm 24 or 25 with the empty context. -/
def verify (a : Algorithm) (PK : a.Public) (M : Bytes) (σ : a.Signature) : Bool :=
  letI := a.parameters
  if a.prehash then
    if t : _ then if h : _ then hash_slh_verify M σ [] a.hash PK t h else false else false
  else if h : _ then slh_verify M σ [] PK h else false

/-- 4. -/
def SlhDsaCertificate : Ty (Signed Algorithm Algorithm.Signature) :=
  Certificate Algorithm.type fun _ => octetsInBits.sized _

def issue (a : Algorithm) (SK : a.Private) (tbs : Encoding) (v : Variant a.n) : Option Bytes :=
  (tbs.octets.bind (sign a SK · v)).bind fun σ => SlhDsaCertificate.encode ⟨tbs, a, σ⟩

/-- 8: `x` carries a signature under `PK`, and it has the identifier of this key. -/
def issuedBy (PK : (a : Algorithm) × a.Public) (x : Bytes) : Bool :=
  ((SlhDsaCertificate.decode x).bind (·.parts PK.1)).any fun (M, σ) => verify PK.1 PK.2 M σ

/-! ## 5 to 7 Keys -/

/-- 1.1: strings of `T` that are the concatenation of `m` elements of `n` octets. -/
def elements (T : Ty Bytes) (m n : Nat) : Ty (Vector (Vector Byte n) m) :=
  (T.sized (m * n)).as (·.flatten) strings fun v => by
    ext i hi j hj
    have : 0 < n := by omega
    simp [strings, slice, Vector.getElem_flatten, Nat.mul_comm i, Nat.mul_add_div this, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj]

/-- 5: `PK.seed || PK.root`. -/
def rawPublic (T : Ty Bytes) (a : Algorithm) : Ty a.Public :=
  letI := a.parameters
  (elements T 2 a.n).as (fun PK => #v[PK.seed, PK.root]) fun v => ⟨v[0], v[1]⟩

/-- 7: `SK.seed || SK.prf || PK.seed || PK.root`. -/
def rawPrivate (a : Algorithm) : Ty a.Private :=
  letI := a.parameters
  (elements .octetString 4 a.n).as (fun SK => #v[SK.seed, SK.prf, SK.PK.seed, SK.PK.root])
    fun v => ⟨v[0], v[1], v[2], v[3]⟩

/-- 5. -/
def PublicKeyInfo : Ty ((a : Algorithm) × a.Public) := SubjectPublicKeyInfo Algorithm.type (rawPublic octetsInBits)

/-- 6: the rule is that of RFC 9881. -/
abbrev Permitted := Rfc9881Second.Permitted

/-- 7. -/
def PrivateKeyInfo : Ty (Package Algorithm Algorithm.Private Algorithm.Public) :=
  OneAsymmetricKey Algorithm.type rawPrivate (rawPublic octetsInBits)

/-- 10. -/
def module : Oid := idMod.child 120

end Standards.Rfc9909Second
