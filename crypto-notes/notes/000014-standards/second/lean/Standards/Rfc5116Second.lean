import Standards.Fips197.Fast
import Standards.Sp80038cSecond
import Standards.Sp80038d.Fast

/-!
# RFC 5116, an interface and algorithms for authenticated encryption (January 2008), second text
-/
namespace Standards.Rfc5116Second
open Sp80038d Sp80038cSecond

/-! ## 2 AEAD interface, 4 requirements on AEAD algorithm specifications -/

/-- 4: the lengths that a specification states, in octets. `C_LEN` gives the length of the ciphertext from that of
the plaintext. -/
structure Lengths where
  K_LEN : Nat
  P_MAX : Nat
  A_MAX : Nat
  N_MIN : Nat
  N_MAX : Nat
  C_MAX : Nat
  C_LEN : Nat → Nat
  key : 1 ≤ K_LEN ∧ K_LEN ≤ 255
  positive : 0 < P_MAX ∧ 0 < A_MAX
  nonce : N_MIN ≤ N_MAX
  expands : ∀ p, p ≤ C_LEN p
  largest : (∀ p ≤ P_MAX, C_LEN p ≤ C_MAX) ∧ ∃ p ≤ P_MAX, C_LEN p = C_MAX

/-- 4: the admissible lengths of the inputs. -/
abbrev Lengths.N (L : Lengths) (N : Bytes) : Prop := L.N_MIN ≤ N.length ∧ N.length ≤ L.N_MAX
abbrev Lengths.P (L : Lengths) (P : Bytes) : Prop := P.length ≤ L.P_MAX
abbrev Lengths.A (L : Lengths) (A : Bytes) : Prop := A.length ≤ L.A_MAX
abbrev Lengths.C (L : Lengths) (C : Bytes) : Prop := C.length ≤ L.C_MAX

/-- 4: an algorithm, by its lengths and by what it computes on inputs of admissible lengths. -/
structure AEAD extends Lengths where
  enc : Vector Byte K_LEN → (N P A : Bytes) → toLengths.N N ∧ toLengths.P P ∧ toLengths.A A →
    Vector Byte (C_LEN P.length)
  dec : Vector Byte K_LEN → (N A C : Bytes) → toLengths.N N ∧ toLengths.A A ∧ toLengths.C C → Option Bytes

/-- 2.1. The indication that the operation could not be performed is `none`. -/
def AEAD.encrypt (E : AEAD) (K : Vector Byte E.K_LEN) (N P A : Bytes) : Option (Vector Byte (E.C_LEN P.length)) :=
  if h : E.N N ∧ E.P P ∧ E.A A then some (E.enc K N P A h) else none

/-- 2.2. FAIL is `none`. -/
def AEAD.decrypt (E : AEAD) (K : Vector Byte E.K_LEN) (N A C : Bytes) : Option Bytes :=
  if h : E.N N ∧ E.A A ∧ E.C C then E.dec K N A C h else none

/-- 2.2. -/
def AEAD.Authentic (E : AEAD) (K : Vector Byte E.K_LEN) (N A C : Bytes) : Prop :=
  ∃ P, (E.encrypt K N P A).map (·.toList) = some C

/-! ## 3 Guidance on the use of AEAD algorithms -/

/-- Figure 1: the nonce with a Counter field of `C` octets. -/
def nonce {F : Nat} (Fixed : Vector Byte F) (C Counter : Nat) (h : Counter < 2 ^ (8 * C) := by bound) :
    Vector Byte (F + C) :=
  Fixed ++ bytesBE (BitVec.ofNatLT Counter h)

/-- Figure 2: the explicit part of a nonce, and the nonce rebuilt from its two parts. -/
def explicitPart {D : Nat} (FixedDistinct : Vector Byte D) (C Counter : Nat)
    (h : Counter < 2 ^ (8 * C) := by bound) : Vector Byte (D + C) :=
  FixedDistinct ++ bytesBE (BitVec.ofNatLT Counter h)

def reconstruct {I E : Nat} (FixedCommon : Vector Byte I) (explicit : Vector Byte E) : Vector Byte (I + E) :=
  FixedCommon ++ explicit

/-! ## 5 AEAD algorithms -/

/-- 5: an octet string as the bit string that the modes take. -/
def bits (X : Bytes) : Vector Bool (8 * X.length) := first _ (bitsOfBytesMsb X)

/-- 5: AES with a key, on blocks of bits. -/
def CIPH {k : Nat} (AES : Fips197.Block → Vector Byte k → Fips197.Block) (K : Vector Byte k)
    (X : Vector Bool 128) : Vector Bool 128 :=
  (bits (AES (bytesOfBitsMsb (n := 16) X) K)).cast (by simp)

/-- 5.1: every length that SP 800-38D permits. -/
def permitted : Supported where
  P len := @decide (PermittedP len) (inferInstanceAs (Decidable (_ ∧ _)))
  A len := @decide (PermittedA len) (inferInstanceAs (Decidable (_ ∧ _)))
  IV len := @decide (PermittedIV len) (inferInstanceAs (Decidable (_ ∧ _ ∧ _)))
  permittedP _ := @of_decide_eq_true _ (_)
  permittedA _ := @of_decide_eq_true _ (_)
  permittedIV _ := @of_decide_eq_true _ (_)

instance : TagLength 128 := ⟨by decide⟩

/-- 5.1, for either key length. -/
def GCM (K_LEN : Nat) (AES : Fips197.Block → Vector Byte K_LEN → Fips197.Block)
    (h : 1 ≤ K_LEN ∧ K_LEN ≤ 255 := by decide) : AEAD where
  K_LEN := K_LEN
  P_MAX := 2 ^ 36 - 32
  A_MAX := 2 ^ 61 - 1
  N_MIN := 12
  N_MAX := 12
  C_MAX := 2 ^ 36 - 16
  C_LEN p := p + 16
  key := h
  positive := by omega
  nonce := by omega
  expands := by omega
  largest := ⟨by omega, _, Nat.le_refl _, by omega⟩
  enc K N P A h :=
    let (C, T) := GCM_AE (CIPH AES K) permitted 128 (bits N) (bits P) (bits A)
      (by simp only [permitted, decide_eq_true_eq]; simp [PermittedP, PermittedA, PermittedIV, Lengths.N] at *; omega)
    bytesOfBitsMsb (C.cast (by simp)) ++ bytesOfBitsMsb (n := 16) T
  dec K N A C _ :=
    if _ : C.length < 16 then none else
    let C' := first (C.length - 16) C
    let T := first 16 (C.drop (C.length - 16))
    (GCM_AD (CIPH AES K) permitted 128 (bits N) (bits C') (bits A) (bits T)).map
      fun P => bytesOfBitsMsb (n := C.length - 16) (P.cast (by simp))

/-- 5.1. -/
def AEAD_AES_128_GCM : AEAD := GCM 16 Fips197.AES_128

/-- 5.2. -/
def AEAD_AES_256_GCM : AEAD := GCM 32 Fips197.AES_256

instance : A.Lengths 16 3 12 := ⟨by decide, by decide, by decide, by decide⟩

/-- 5.3: Appendix A of SP 800-38C with `t = 16`, `q = 3` and `n = 12`. -/
def appendixA : Functions (8 * 16) := A.functions 16 3 12

/-- 5.3, for either key length. -/
def CCM (K_LEN : Nat) (AES : Fips197.Block → Vector Byte K_LEN → Fips197.Block)
    (h : 1 ≤ K_LEN ∧ K_LEN ≤ 255 := by decide) : AEAD where
  K_LEN := K_LEN
  P_MAX := 2 ^ 24 - 1
  A_MAX := 2 ^ 64 - 1
  N_MIN := 12
  N_MAX := 12
  C_MAX := 2 ^ 24 + 15
  C_LEN p := p + 16
  key := h
  positive := by omega
  nonce := by omega
  expands := by omega
  largest := ⟨by omega, _, Nat.le_refl _, by omega⟩
  enc K N P A h :=
    let C := generationEncryption (CIPH AES K) appendixA (bits N) (bits P) (bits A)
      (by simp [appendixA, Sp80038cSecond.A.functions, Sp80038cSecond.A.ValidN, Sp80038cSecond.A.ValidA,
        Sp80038cSecond.A.ValidP, Sp80038cSecond.A.octets, Lengths.N] at *; omega)
    bytesOfBitsMsb (C.cast (by omega))
  dec K N A C _ :=
    (decryptionVerification (CIPH AES K) appendixA (bits N) (bits A) (bits C)).map
      fun P => bytesOfBitsMsb (n := C.length - 16) (P.cast (by omega))

/-- 5.3. -/
def AEAD_AES_128_CCM : AEAD := CCM 16 Fips197.AES_128

/-- 5.4. -/
def AEAD_AES_256_CCM : AEAD := CCM 32 Fips197.AES_256

/-! ## 6 IANA considerations -/

/-- 6: the algorithms by their numeric identifiers. -/
def registry : Nat → Option AEAD
  | 1 => some AEAD_AES_128_GCM
  | 2 => some AEAD_AES_256_GCM
  | 3 => some AEAD_AES_128_CCM
  | 4 => some AEAD_AES_256_CCM
  | _ => none

end Standards.Rfc5116Second
