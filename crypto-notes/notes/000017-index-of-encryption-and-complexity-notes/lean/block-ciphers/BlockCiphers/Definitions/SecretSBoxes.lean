import BlockCiphers.Definitions.LargeSBoxes
import ThreeXors.Definitions.Parities

/-! # Three ciphers and an authentication code with large secret S-boxes

Words have w bits, and the key is a list of tables with N = 2^w entries. The number K of words in a column or branch and
the number of rounds are constant, so the whole codebook has size polynomial in N. Round keys are merged into the
S-boxes. -/

namespace BlockCiphers.SecretSBoxes
open ThreeXors
open LargeSBoxes (Word IsPermutation)

/-! ## Layers -/

abbrev Row (K w : Nat) : Type := Fin K → Word w
/-- A block has a columns or branches of K words. -/
abbrev Block (a K w : Nat) : Type := Fin a → Row K w
abbrev SBoxLayer (K w : Nat) : Type := Fin K → Word w → Word w
abbrev Key (r s K w : Nat) : Type := Fin r → Fin s → SBoxLayer K w
/-- A K × K matrix whose entries are binary w × w matrices. -/
abbrev LinearLayer (K w : Nat) : Type := Fin K → Fin w → Fin K → Fin w → Fin 2
abbrev Position (a K w : Nat) : Type := Fin a × Fin K × Fin w
variable {a K w : Nat}
/-- The list of all blocks. -/
def blocks (a K w : Nat) : List (Block a K w) := tuples (tuples (bits w) K) a
def flat (x : Block a K w) : Bits (Position a K w) := fun (r, i, t) => x r i t
def add (x y : Row K w) : Row K w := fun i t => x i t + y i t
def substitute (S : SBoxLayer K w) (x : Row K w) : Row K w := fun i => S i (x i)
def mix (M : LinearLayer K w) (x : Row K w) : Row K w := fun i t => sum K fun j => sum w fun s => M i t j s * x j s

def AllPermutations (S : SBoxLayer K w) : Prop := ∀ i, IsPermutation (S i)
def IsInvertible (M : LinearLayer K w) : Prop := ∀ x y, mix M x = mix M y → x = y
def OneNonzeroWord (x : Row K w) : Prop := ∃ j, ∀ i, (x i = fun _ => 0) ↔ i ≠ j
def NoZeroWord (x : Row K w) : Prop := ∀ i, x i ≠ fun _ => 0
/-- M and all its entries are invertible. -/
def EntrywiseInvertible (M : LinearLayer K w) : Prop := IsInvertible M ∧ ∀ x, OneNonzeroWord x → NoZeroWord (mix M x)
/-- M and its inverse are entrywise invertible, as is the case for an MDS matrix. -/
def EntrywiseInvertibleBothWays (M : LinearLayer K w) : Prop :=
  EntrywiseInvertible M ∧ ∀ x, OneNonzeroWord (mix M x) → NoZeroWord x

/-! ## The four constructions -/

/-- A round on K columns of K words applies S-boxes, shifts row i by i places and mixes each column. -/
def aesLikeRound (S : Fin K → SBoxLayer K w) (M : Fin K → LinearLayer K w) (x : Block K K w) : Block K K w :=
  fun c => mix (M c) fun i => substitute (S (c + i)) (x (c + i)) i
/-- The AES-like cipher has two such rounds and a third layer of S-boxes. -/
def aesLike (S : Fin 3 → Fin K → SBoxLayer K w) (M : Fin 2 → Fin K → LinearLayer K w) (x : Block K K w) : Block K K w :=
  fun c => substitute (S 2 c) (aesLikeRound (S 1) (M 1) (aesLikeRound (S 0) (M 0) x) c)
/-- The Feistel network has three rounds. A round function applies S-boxes, a linear layer, and S-boxes again. -/
def feistel (S T : Fin 3 → SBoxLayer K w) (M : Fin 3 → LinearLayer K w) (x : Block 2 K w) : Block 2 K w :=
  Fin.foldl 3 (fun x r b => if b = 0 then x 1 else add (x 0) (substitute (T r) (mix (M r) (substitute (S r) (x 1))))) x
/-- The type-2 Feistel network has four branches and five rounds. A round maps (x₀, x₁, x₂, x₃) to
(x₁ + F x₀, x₂, x₃ + F' x₂, x₀), where F and F' apply S-boxes and then a linear layer. -/
def fourBranchFeistel (M : Fin 5 → Fin 2 → LinearLayer K w) (S : Fin 5 → Fin 2 → SBoxLayer K w) (x : Block 4 K w) :
    Block 4 K w :=
  Fin.foldl 5 (fun x r b => if b = 0 then add (x 1) (mix (M r 0) (substitute (S r 0) (x 0))) else if b = 1 then x 2
    else if b = 2 then add (x 3) (mix (M r 1) (substitute (S r 1) (x 2))) else x 0) x
/-- The authentication code of PMAC type has the tag g(x₀ + S₁(x₁) + ⋯ + S_K(x_K)), for arbitrary tables. -/
def pmac (S : SBoxLayer K w) (g : Word w → Word w) (x : Block 1 (K + 1) w) : Block 1 1 w :=
  fun _ _ => g fun t => x 0 0 t + sum K fun i => S i (x 0 i.succ) t

/-! ## Recovery of the codebook -/

def IsAesLike (K w : Nat) (E : Block K K w → Block K K w) : Prop :=
  ∃ S M, (∀ r c, AllPermutations (S r c)) ∧ (∀ r c, EntrywiseInvertibleBothWays (M r c)) ∧ E = aesLike S M
def IsFeistel (K w : Nat) (E : Block 2 K w → Block 2 K w) : Prop :=
  ∃ S T M, (∀ r, AllPermutations (S r) ∧ AllPermutations (T r) ∧ EntrywiseInvertible (M r)) ∧ E = feistel S T M
def IsPmac (K w : Nat) (E : Block 1 (K + 1) w → Block 1 1 w) : Prop := ∃ S g, E = pmac S g

/-- The plaintexts x with their ciphertexts. -/
def knownPairs {a' K' m : Nat} (E : Block a K w → Block a' K' w) (x : Fin m → Block a K w) :
    Bits (Fin m × (Position a K w ⊕ Position a' K' w)) :=
  fun (i, o) => Sum.elim (flat (x i)) (flat (E (x i))) o
/-- For all large w, each circuit of an allowed size fails for some E in the class C: given N^ρ random pairs, it
computes E correctly on all blocks with probability below 1/2. The linear layers are part of the secret. -/
def CodebookRecoveryIsHard {a' K' : Nat} (C : (w : Nat) → (Block a K w → Block a' K' w) → Prop) (ρ : Nat)
    (allowed : Nat → Nat → Prop) : Prop := ∃ w₀, ∀ w ≥ w₀, ∀ j, allowed w j →
  ∀ A : Bits (Fin (2 ^ (ρ * w)) × (Position a K w ⊕ Position a' K' w) ⊕ Position a K w) → Bits (Position a' K' w),
    HasCircuit A (2 ^ j) → ∃ E, C w E ∧ prob (tuples (blocks a K w) (2 ^ (ρ * w)))
      (fun x => ∀ y, A (Sum.elim (knownPairs E x) (flat y)) = flat (E y)) < 1 / 2

/-! ## Recovery of an equivalent key

A design maps keys to ciphers, for one choice of the linear layers. -/

def AesLikeDesign (K w : Nat) (enc : Key 3 K K w → Block K K w → Block K K w) : Prop :=
  ∃ M, (∀ r c, EntrywiseInvertibleBothWays (M r c)) ∧ enc = fun S => aesLike S M
def FeistelDesign (K w : Nat) (enc : Key 3 2 K w → Block 2 K w → Block 2 K w) : Prop :=
  ∃ M, (∀ r, EntrywiseInvertible (M r)) ∧ enc = fun S => feistel (fun r => S r 0) (fun r => S r 1) M
def FourBranchDesign (K w : Nat) (enc : Key 5 2 K w → Block 4 K w → Block 4 K w) : Prop :=
  ∃ M, (∀ r s, IsInvertible (M r s)) ∧ enc = fourBranchFeistel M

/-- For all large w and each allowed size there are public linear layers for which each circuit of this size fails for
some key: given N^ρ random pairs, it outputs a key with the same codebook with probability below 1/2. -/
def KeyRecoveryIsHard {r s : Nat} (C : (w : Nat) → (Key r s K w → Block a K w → Block a K w) → Prop) (ρ : Nat)
    (allowed : Nat → Nat → Prop) : Prop := ∃ w₀, ∀ w ≥ w₀, ∀ j, allowed w j → ∃ enc, C w enc ∧
  ∀ A : Bits (Fin (2 ^ (ρ * w)) × (Position a K w ⊕ Position a K w)) → Bits (Fin r × Fin s × Fin K × Word w × Fin w),
    HasCircuit A (2 ^ j) → ∃ S, (∀ p q, AllPermutations (S p q)) ∧ prob (tuples (blocks a K w) (2 ^ (ρ * w))) (fun x =>
      let guess : Key r s K w := fun p q i v t => A (knownPairs (enc S) x) (p, q, i, v, t)
      (∀ p q, AllPermutations (guess p q)) ∧ enc guess = enc S) < 1 / 2

/-- The two conclusions, as for CBC-MAC. Hardness for every size N^c gives public-key encryption that is secure against
chosen-ciphertext attacks of every polynomial size. Hardness for size 2^(N^(1/s)) gives indistinguishability
obfuscators, with and without a public random string, and such encryption, all secure against size 2^t. -/
def GivesEncryption (hard : (Nat → Nat → Prop) → Prop) : Prop :=
  ((∀ c, hard (polynomialSize c)) → EncryptionExists fun c t => t ^ c) ∧
  ∀ s, 0 < s → hard (subexponentialSize s) →
    ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t

end BlockCiphers.SecretSBoxes
