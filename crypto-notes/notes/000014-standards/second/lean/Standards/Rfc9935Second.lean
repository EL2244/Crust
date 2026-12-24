import Standards.Fips203.Fast
import Standards.Rfc9881Second

/-!
# RFC 9935, Algorithm Identifiers for ML-KEM, second text
-/
namespace Standards.Rfc9935Second
open X690Second Rfc5480Second Rfc8410Second Fips203
open Rfc9881Second (Stored)

/-! ## 3 to 5 Identifiers, public keys and key usage -/

/-- 3. -/
inductive Level
  | mlKem512 | mlKem768 | mlKem1024
  deriving DecidableEq

def Level.all : List Level := [mlKem512, mlKem768, mlKem1024]

def kems : Oid := nistAlgorithm.child 4

/-- 3: the identifiers are numbered from 1. -/
def Level.id (l : Level) : Oid := kems.child (1 + all.idxOf l)

def Level.type : Ty Level := bare (named all id)

@[reducible] def Level.parameters : Level → ParameterSet
  | mlKem512 => ML_KEM_512
  | mlKem768 => ML_KEM_768
  | mlKem1024 => ML_KEM_1024

/-- Table 1: the strings of FIPS 203, and the security level. -/
abbrev Level.Public (l : Level) := 𝔹 (384 * l.parameters.k + 32)
abbrev Level.Expanded (l : Level) := 𝔹 (768 * l.parameters.k + 96)
def Level.category (l : Level) : Nat := 2 * all.idxOf l + 1

/-- 4. -/
def PublicKeyInfo : Ty ((l : Level) × l.Public) := SubjectPublicKeyInfo Level.type fun _ => octetsInBits.sized _

/-- 4: `ML-KEM-*-PublicKey`. -/
def Level.publicKey (l : Level) : Ty l.Public := Ty.octetString.sized _

/-- 5. -/
abbrev Permitted (u : Nat) : Prop := u = keyEncipherment

/-! ## 6 to 8 Private keys -/

/-- 6. -/
abbrev Level.Private (l : Level) := Stored 64 (768 * l.parameters.k + 96)

def PrivateKeyInfo : Ty (Package Level Level.Private Level.Public) :=
  OneAsymmetricKey Level.type (fun _ => .containing true (Stored.type ..)) fun _ => octetsInBits.sized _

/-- 6: the key pair for the seed `d || z`. -/
def expand (l : Level) (seed : 𝔹 64) : IfEnds (l.Public × l.Expanded) :=
  @ML_KEM.KeyGen_internal l.parameters _ (.ofFn fun i => seed[i]) (.ofFn fun i => seed[32 + i.val])

/-- 6: the encapsulation key follows the `384 k` octets of the decryption key. -/
def extract (l : Level) (dk : l.Expanded) : l.Public := .ofFn fun i => dk[384 * l.parameters.k + i.val]

/-- 7: Algorithm 19b. -/
def generate (l : Level) (d z : RBG 32) : IfEnds (Option (l.Public × l.Expanded × 𝔹 32 × 𝔹 32)) :=
  match d, z with
  | some d, some z => (expand l (d ++ z)).map fun (ek, dk) => some (ek, dk, d, z)
  | _, _ => some none

/-- 8: the hash check. -/
def Hashed (l : Level) (dk : l.Expanded) : Prop :=
  ∀ i : Fin 32, dk[768 * l.parameters.k + 32 + i.val] = (H (extract l dk))[i]

instance (l dk) : Decidable (Hashed l dk) := by unfold Hashed; infer_instance

/-- 8, C.4.1: what can be wrong with a private key. -/
inductive Refusal
  | encoding | seed | hash | publicKey | pairwise
  deriving DecidableEq

/-- 8: the key pair for an expanded key. -/
def hashCheck (l : Level) (dk : l.Expanded) : Except Refusal (l.Public × l.Expanded) :=
  if Hashed l dk then .ok (extract l dk, dk) else .error .hash

/-- 6, 8: the key pair for a stored key. A recipient that does not `check` the seed uses the expanded key. -/
def pairOf (check : Bool) (l : Level) : l.Private → IfEnds (Except Refusal (l.Public × l.Expanded))
  | .seed seed => (expand l seed).map .ok
  | .expandedKey dk => some (hashCheck l dk)
  | .both seed dk =>
    if check then (expand l seed).map fun keys => if keys.2 = dk then .ok keys else .error .seed
    else some (hashCheck l dk)

/-- C.4.1: decapsulation gives the secret that was encapsulated with the randomness `m`. -/
def pairwise (l : Level) (keys : l.Public × l.Expanded) (m : 𝔹 32) : IfEnds Bool :=
  letI := l.parameters
  (ML_KEM.Encaps_internal keys.1 m).bind fun (K, c) => (ML_KEM.Decaps_internal keys.2 c).map (· = K)

/-- 6, 8: import. The pairwise check is made if `m` is given. -/
def accept (check : Bool) (x : Bytes) (m : Option (𝔹 32)) :
    IfEnds (Except Refusal ((l : Level) × (l.Public × l.Expanded))) :=
  match PrivateKeyInfo.decode x with
  | none => some (.error .encoding)
  | some key => (pairOf check key.algorithm key.privateKey).bind fun
    | .error e => some (.error e)
    | .ok keys =>
      if key.publicKey.all (· = keys.1) then
        (m.elim (some true) (pairwise key.algorithm keys)).map fun ok =>
          if ok then .ok ⟨key.algorithm, keys⟩ else .error .pairwise
      else some (.error .publicKey)

end Standards.Rfc9935Second
