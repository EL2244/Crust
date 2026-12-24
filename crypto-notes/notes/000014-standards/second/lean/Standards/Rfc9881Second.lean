import Standards.Fips204.Fast
import Standards.Rfc8410Second

/-!
# RFC 9881, Algorithm Identifiers for ML-DSA (October 2025), second text
-/
namespace Standards.Rfc9881Second
open X690Second Fips204
open Rfc5480Second hiding PublicKey
open Rfc8410Second hiding PublicKey PrivateKey Signature

/-! ## 2 to 5 Identifiers, signatures, public keys and key usage -/

/-- 2. -/
inductive Level
  | mlDsa44 | mlDsa65 | mlDsa87
  deriving DecidableEq

def Level.all : List Level := [mlDsa44, mlDsa65, mlDsa87]

/-- A. -/
def sigAlgs : Oid := nistAlgorithm.child 3

/-- 2: the identifiers are numbered from 17. -/
def Level.id (l : Level) : Oid := sigAlgs.child (17 + all.idxOf l)

def Level.type : Ty Level := bare (named all id)

@[reducible] def Level.parameters : Level → ParameterSet
  | mlDsa44 => ML_DSA_44
  | mlDsa65 => ML_DSA_65
  | mlDsa87 => ML_DSA_87

/-- Table 2: the strings of FIPS 204. -/
abbrev Level.Public (l : Level) := @Fips204.PublicKey l.parameters
abbrev Level.Expanded (l : Level) := @Fips204.PrivateKey l.parameters
abbrev Level.Signature (l : Level) := @Fips204.Signature l.parameters

/-- Table 2: the security category. -/
def Level.category : Level → Nat
  | mlDsa44 => 2
  | mlDsa65 => 3
  | mlDsa87 => 5

/-- 3. -/
def MlDsaCertificate : Ty (Signed Level Level.Signature) := Certificate Level.type fun _ => octetsInBits.sized _

/-- 3: why there is no signature. -/
inductive Failure
  | length | randomness
  deriving DecidableEq

/-- 3: the certificate or list for `tbs`, signed with the empty context. -/
def issue (l : Level) (sk : l.Expanded) (tbs : Encoding) (rnd : RBG 32) : IfEnds (Except Failure Bytes) :=
  match tbs.octets with
  | none => some (.error .length)
  | some M => (@ML_DSA.Sign l.parameters _ sk (BytesToBits M) [] rnd).map fun
    | none => .error .randomness
    | some σ => match MlDsaCertificate.encode ⟨tbs, l, σ⟩ with
      | none => .error .length
      | some x => .ok x

/-- 3: `x` carries a signature under `pk`, and it names the parameter set of this key. -/
def issuedBy (pk : (l : Level) × l.Public) (x : Bytes) : IfEnds Bool :=
  ((MlDsaCertificate.decode x).bind (·.parts pk.1)).elim (some false) fun (M, σ) =>
    @ML_DSA.Verify pk.1.parameters _ pk.2 (BytesToBits M) σ []

/-- 4. -/
def PublicKeyInfo : Ty ((l : Level) × l.Public) := SubjectPublicKeyInfo Level.type fun _ => octetsInBits.sized _

/-- 4: `ML-DSA-*-PublicKey`. -/
def Level.publicKey (l : Level) : Ty l.Public := Ty.octetString.sized _

/-- 4: `CERT-KEY-USAGE`. -/
def signing : Nat := digitalSignature ||| nonRepudiation ||| keyCertSign ||| cRLSign

/-- 5. -/
def Permitted (ca : Bool) (u : Nat) : Prop :=
  Meets u signing ∧ ¬Meets u (keyEncipherment ||| dataEncipherment ||| keyAgreement ||| encipherOnly ||| decipherOnly) ∧
    General ca u

instance (ca u) : Decidable (Permitted ca u) := by unfold Permitted; infer_instance

/-! ## 6 Private key format -/

/-- 6: a seed of `s` octets, an expanded key of `n` octets, or both. -/
inductive Stored (s n : Nat)
  | seed (ξ : Vector Byte s)
  | expandedKey (sk : Vector Byte n)
  | both (ξ : Vector Byte s) (sk : Vector Byte n)

def Stored.type (s n : Nat) : Ty (Stored s n) :=
  (Ty.choice (.implicit (context 0) (Ty.octetString.sized s)) (.choice (Ty.octetString.sized n)
    (.pair (Ty.octetString.sized s) (Ty.octetString.sized n)))).as
    (fun | seed ξ => .inl ξ | expandedKey sk => .inr (.inl sk) | both ξ sk => .inr (.inr (ξ, sk)))
    (fun | .inl ξ => seed ξ | .inr (.inl sk) => expandedKey sk | .inr (.inr (ξ, sk)) => both ξ sk)
    (by intro k; cases k <;> rfl)

/-- 6: the sizes of the expanded keys. -/
abbrev Level.expandedSize (l : Level) : Nat :=
  letI := l.parameters
  32 + 32 + 64 + 32 * ((ℓ + k) * bitlen (2 * η) + d * k)

abbrev Level.Private (l : Level) := Stored 32 l.expandedSize

def PrivateKeyInfo : Ty (Package Level Level.Private Level.Public) :=
  OneAsymmetricKey Level.type (fun _ => .containing true (Stored.type ..)) fun _ => octetsInBits.sized _

/-- 6: the key pair for a seed. -/
def expand (l : Level) (ξ : Vector Byte 32) : IfEnds (l.Public × l.Expanded) := @ML_DSA.KeyGen_internal l.parameters _ ξ

/-- 8.1: key generation that also returns the seed. -/
def generate (l : Level) (ξ : RBG 32) : IfEnds (Option (Vector Byte 32 × l.Public × l.Expanded)) :=
  match ξ with
  | none => some none
  | some ξ => (expand l ξ).map fun keys => some (ξ, keys)

/-- C.4: the vector `t = A s₁ + s₂` that an expanded key implies, as the public key and the low bits `t₀`. -/
def implied [ParameterSet] (sk : PrivateKey) : IfEnds (PublicKey × Vector R k) :=
  let (ρ, _, _, s₁, s₂, _) := skDecode sk
  (ExpandA ρ).map fun Â =>
    let t := Power2Round.vec ((MatrixVectorNTT Â ((cast s₁).map NTT)).map NTTinv + cast s₂)
    (pkEncode ρ t.1 fun i j => by
      simp only [t, Power2Round.vec, Fin.getElem_fin, Vector.getElem_ofFn]; exact (Power2Round_range _).1, t.2)

/-- 8.2, C.4: what can be wrong with a private key. -/
inductive Refusal
  | encoding | seed | tr | t₀ | publicKey
  deriving DecidableEq

/-- C.4: the public key for an expanded key, if `tr` and `t₀` belong to it. -/
def publicOf [ParameterSet] (sk : PrivateKey) : IfEnds (Except Refusal PublicKey) :=
  let (_, _, tr, _, _, t₀) := skDecode sk
  (implied sk).map fun (pk, low) => if H pk 64 ≠ tr then .error .tr else if low ≠ t₀ then .error .t₀ else .ok pk

/-- 6, 8.2: the key pair for a stored key. A recipient that does not `check` the seed uses the expanded key. -/
def pairOf (check : Bool) (l : Level) : l.Private → IfEnds (Except Refusal (l.Public × l.Expanded))
  | .seed ξ => (expand l ξ).map .ok
  | .expandedKey sk => (@publicOf l.parameters sk).map (·.map (·, sk))
  | .both ξ sk =>
    if check then (expand l ξ).map fun keys => if keys.2 = sk then .ok keys else .error .seed
    else (@publicOf l.parameters sk).map (·.map (·, sk))

/-- 6: import. -/
def accept (check : Bool) (x : Bytes) : IfEnds (Except Refusal ((l : Level) × (l.Public × l.Expanded))) :=
  match PrivateKeyInfo.decode x with
  | none => some (.error .encoding)
  | some k => (pairOf check k.algorithm k.privateKey).map (·.bind fun keys =>
      if k.publicKey.all (· = keys.1) then .ok ⟨k.algorithm, keys⟩ else .error .publicKey)

/-- 7. -/
def module : Oid := idMod.child 119

/-! ## D External μ -/

variable [ParameterSet]

/-- Figure 1: a context has a length that fits in one octet. -/
def Computeμ (pk : PublicKey) (M : Bits) (ctx : {c : Bytes // c.length ≤ 255} := ⟨[], by simp⟩) : 𝔹 64 :=
  H.bits (bitsOfBytesLsb ((H pk 64).toList ++ [0, .ofNatLT ctx.val.length (by omega)] ++ ctx.val) ++ M) 64

/-- Figure 2: the argument `M'` with the flag that says what it is. -/
inductive Input
  | message (M' : Bits)
  | external (μ : 𝔹 64)

/-- Figure 2: line 6. -/
def Input.μ (sk : PrivateKey) : Input → 𝔹 64
  | message M' => H.bits (bitsOfBytesLsb (skDecode sk).2.2.1 ++ M') 64
  | external μ => μ

def Signμ_internal (sk : PrivateKey) (M' : Input) (rnd : 𝔹 32) : IfEnds Signature := ML_DSA.Sign_μ sk (M'.μ sk) rnd

def Signμ (sk : PrivateKey) (μ : Bytes) (rnd : RBG 32) : IfEnds (Except Failure Signature) :=
  if h : μ.length = 64 then
    match rnd with
    | none => some (.error .randomness)
    | some rnd => (Signμ_internal sk (.external (first 64 μ)) rnd).map .ok
  else some (.error .length)

end Standards.Rfc9881Second
