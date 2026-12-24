import EitherKEM.Definitions.Scheme
import EitherKEM.Hashing.Streams
/-!
# The six new domains of the hash function

Each domain holds one random function. This file writes the algorithms in terms of these functions, so that the later
proofs need not look at bytes.
-/
noncomputable section
namespace EitherKEM.Level
open Classical Function Sum ShannonKEM.KEM
open Complexity (bin bin_injOn num)
open ShannonKEM (Bits bitAt)
open OneInstance (ℓB)

/-- One of the three parameter sets. -/
class Listed (L : Level) : Prop where
  mem : L ∈ levels

variable (L : Level)

theorem cases [listed : L.Listed] : L = level1 ∨ L = level3 ∨ L = level5 := by
  simpa only [levels, List.mem_cons, List.not_mem_nil, or_false] using listed.mem

/-! ## The pieces of a stream -/

/-- The positions of the random bits for `ℓ` secret vectors. -/
abbrev SamplePosition (ℓ : ℕ) : Type := Fin ℓ × Fin (L.n + L.n) × Fin 32

def vectorsOf {ℓ : ℕ} (r : Bits (L.SamplePosition ℓ)) (i : Fin ℓ) : L.SecretVector := L.sample fun p b => r (i, p, b)

/-- Where these bits lie in a stream. -/
def samplePlace {ℓ : ℕ} (start : ℕ) (p : L.SamplePosition ℓ) : ℕ := start + 32 * (p.2.1 + (L.n + L.n) * p.1) + p.2.2

theorem samplePlace_injective {ℓ : ℕ} (start : ℕ) : Injective (L.samplePlace (ℓ := ℓ) start) := by
  rintro ⟨i, p, b⟩ ⟨i', p', b'⟩ same
  simp only [samplePlace] at same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj <| finProdFinEquiv.injective (a₁ := (i, p)) (a₂ := (i', p')) <|
    Fin.ext (show p.val + (L.n + L.n) * i = p'.val + (L.n + L.n) * i' by omega)
  rw [show b = b' by omega]

/-- The positions of the sender's randomness: the pre-key, the tag and the bits for its vectors. -/
abbrev CoinPosition : Type := Fin 320 ⊕ Fin 1856 ⊕ L.SamplePosition ℓB

/-- The positions in the blocks for one column of the matrix. -/
abbrev ColumnPosition : Type := Fin L.blocks × Fin 1088

/-- Where the bits of the numbers of a column lie. -/
def numberPosition (p : Fin (68 * L.blocks) × Fin 13) : L.ColumnPosition :=
  (⟨p.1 / 68, by omega⟩, ⟨16 * (p.1 % 68) + p.2, by omega⟩)

theorem numberPosition_injective : Injective L.numberPosition := by
  rintro ⟨p, b⟩ ⟨p', b'⟩ same
  simp only [numberPosition, Prod.mk.injEq, Fin.mk.injEq] at same
  exact Prod.ext (Fin.ext (show p.val = p'.val by omega)) (Fin.ext (show b.val = b'.val by omega))

/-- The matrix, given the blocks of its columns. -/
def matrixOf (T : Fin L.n → Bits L.ColumnPosition) : L.SquareMatrix := .of fun i j =>
  column L.n (.ofFn fun p => num fun b => T j (L.numberPosition (p, b))) i

/-- The core ciphertext, given the matrix and the sender's randomness. -/
def coreOf (A : L.SquareMatrix) (pk : Bits L.KeyPosition₂) (x : L.Point) (r : Bits L.CoinPosition) :
    Bits L.CiphertextPosition₂ :=
  x ∘ inl ⧺ r ∘ inr ∘ inl ⧺ pack (L.body A (unpack (pk ∘ inr)) (L.vectorsOf (r ∘ inr ∘ inr)) (x ∘ inr))

/-- What Derive hashes besides the pre-key. -/
def Implementation.label {L : Level} (X : L.Implementation) (pk : Bits L.KeyPosition₂)
    (core : Bits L.CiphertextPosition₂) : Bits (Fin 256) × Bits (Fin 448) :=
  (slice (bitAt (core ∘ inl)) 0, X.digest.eval (X.pkh.eval pk ⧺ core))

theorem Implementation.relabel_relabel {L : Level} (X : L.Implementation) (pk ct) :
    X.relabel pk (X.relabel pk ct) = ct :=
  funext fun _ => CharTwo.add_cancel_right _ _

theorem Implementation.encaps_eq {L : Level} (X : L.Implementation) (H pk x) : X.lweKEM.encaps H pk x =
    (X.relabel pk (L.encrypt H pk x).2, X.derive H pk (L.encrypt H pk x).1 (L.encrypt H pk x).2) := by
  simp only [lweKEM]

theorem Implementation.decaps_eq {L : Level} (X : L.Implementation) (H σ ct) : X.lweKEM.decaps H σ ct =
    let pk := L.publicKey H (L.expand H σ)
    let core := X.relabel pk ct
    let again := L.encrypt H pk (L.decrypt (L.expand H σ) core)
    if again.2 = core then (1, X.derive H pk again.1 core) else (0, X.derive H pk (L.expand H σ).ζ core) := by
  simp only [lweKEM]

/-! ## The regions -/

variable [L.Listed]

theorem sizes : (144 ≤ L.code.m ∧ L.code.m ≤ 264) ∧ (256 ≤ L.κ ∧ L.κ ≤ 384) ∧ L.n ≤ 5120 ∧ L.ℓA ≤ 25 ∧
    L.blocks ≤ 77 ∧ 16 * L.ℓA ≤ 136 + L.code.m ∧ 2 ^ 39 ≤ L.d ∧ L.d ≤ 2 ^ 41 := by
  rcases L.cases with rfl | rfl | rfl <;> decide

theorem lwe_listed : L.lwe ∈ OneInstance.sets := by
  rcases L.cases with rfl | rfl | rfl <;> simp [OneInstance.sets, level1, level3, level5]

theorem samplePlace_mem {ℓ : ℕ} (few : ℓ ≤ 25) (start : ℕ) (p : L.SamplePosition ℓ) :
    start ≤ L.samplePlace start p ∧ L.samplePlace start p < start + 2 ^ 24 := by
  have := L.sizes
  have : (L.n + L.n) * p.1 ≤ 10240 * 25 := Nat.mul_le_mul (by omega) (by omega)
  unfold samplePlace
  omega

/-- Domain 53 maps the seed to the key seed and ζ. -/
def masterRegion : Region L.code MasterSeed (Fin 640 ⊕ Fin 320) :=
  streamRegion 53 id ((0 + ·) ⧺ (640 + ·)) 0 injective_id
    (by rintro (_ | _) (_ | _) <;> simp [Fin.ext_iff] <;> omega) (by have := L.sizes; omega)
    (by rintro (_ | _) <;> simp <;> omega)

/-- Domain 48 maps the key seed to the matrix seed and the bits for the recipient's vectors. -/
def keyRegion : Region L.code (Bits (Fin 640)) (Fin 320 ⊕ L.SamplePosition L.ℓA) :=
  have inside := L.samplePlace_mem L.sizes.2.2.2.1 1088
  streamRegion 48 id ((0 + ·) ⧺ L.samplePlace 1088) 20 injective_id
    (Injective.sumElim (fun _ _ _ => by omega) (L.samplePlace_injective _) fun _ p => by have := inside p; omega)
    (by have := L.sizes; omega)
    (by rintro (_ | p); exacts [by simp; omega, by have := inside p; simp; omega])

/-- Domain 58 maps the matrix seed and the number of a column to its blocks. -/
def matrixRegion : Region L.code (Seed × Fin L.n) L.ColumnPosition :=
  streamRegion 58 (fun a => a.1 ∥ bin 32 a.2) (fun p => 1088 * p.1 + p.2) 20
    (fun a a' same => by
      have := L.sizes
      obtain ⟨seed, digits⟩ := append_inj.1 same
      exact Prod.ext seed (Fin.ext (bin_injOn (by omega) (by omega) digits)))
    (fun p p' same => by dsimp only at same; exact Prod.ext (by omega) (by omega))
    (by have := L.sizes; omega) fun _ => by have := L.sizes; omega

/-- Domain 49 maps the matrix seed, a salt and a message to the sender's randomness. -/
def coinsRegion : Region L.code (Seed × L.Point) L.CoinPosition :=
  have inside := L.samplePlace_mem (ℓ := ℓB) (by decide) 2176
  streamRegion 49 (fun a => a.1 ∥ a.2 ∘ inl ∥ a.2 ∘ inr ∘ finProdFinEquiv.symm)
    ((0 + ·) ⧺ (320 + ·) ⧺ L.samplePlace 2176) 20
    (fun a a' same => by
      simp only [append_inj] at same
      exact Prod.ext same.1.1 <| funext fun
        | inl i => congrFun same.1.2 i
        | inr i => by simpa only [comp_apply, Equiv.symm_apply_apply] using congrFun same.2 (finProdFinEquiv i))
    (Injective.sumElim (fun _ _ _ => by omega)
      (Injective.sumElim (fun _ _ _ => by omega) (L.samplePlace_injective _) fun _ p => by have := inside p; omega)
      (by rintro _ (_ | p); exacts [by simp; omega, by have := inside p; simp; omega]))
    (by have := L.sizes; simp only [ℓB]; omega)
    (by rintro (_ | _ | p); exacts [by simp; omega, by simp; omega, by have := inside p; simp; omega])

/-- Domain 52 maps a pre-key and a label to the component key. -/
def deriveRegion : Region L.code (Seed × Bits (Fin 256) × Bits (Fin 448)) (Fin L.κ) :=
  streamRegion 52 (fun a => a.1 ∥ a.2.1 ∥ a.2.2) (0 + ·) 0
    (fun _ _ same => by simpa only [append_inj, Prod.ext_iff, and_assoc] using same)
    (fun _ _ same => by dsimp only at same; omega) (by have := L.sizes; omega) fun _ => by have := L.sizes; omega

/-- Domain 27 maps the two component keys and `aux` to the shared key. -/
def finalRegion : Region L.code (Key L.code × Key L.code × Bits (Fin (1024 - 2 * L.κ))) (Fin L.κ) :=
  streamRegion 27 (fun a => a.1 ∥ a.2.1 ∥ a.2.2) (0 + ·) 0
    (fun _ _ same => by simpa only [append_inj, Prod.ext_iff, and_assoc] using same)
    (fun _ _ same => by dsimp only at same; omega)
    (by have := L.sizes; simp only [κ] at this ⊢; omega) fun _ => by have := L.sizes; omega

/-! ## The algorithms in these terms -/

variable (H : L.Hash)

/-- The expanded key, given what the key seed is hashed to. -/
def keyOf (r : Bits (Fin 320 ⊕ L.SamplePosition L.ℓA)) (ζ : Seed) : L.ExpandedKey :=
  ⟨r ∘ inl, L.vectorsOf (r ∘ inr), ζ⟩

theorem expand_eq (σ : MasterSeed) : L.expand H σ =
    L.keyOf (L.keyRegion.read H (L.masterRegion.read H σ ∘ inl)) (L.masterRegion.read H σ ∘ inr) := by
  rw [show L.masterRegion.read H σ = _ from read_streamRegion ..]
  simp only [keyRegion, read_streamRegion]
  rfl

theorem matrix_eq (seed : Seed) : L.matrix H seed = L.matrixOf fun j => L.matrixRegion.read H (seed, j) := by
  have place (p b : ℕ) : 1088 * (p / 68) + (16 * (p % 68) + b) = 16 * p + b := by omega
  have read (j) : L.matrixRegion.read H (seed, j) = _ := read_streamRegion ..
  simp only [read, matrixOf, numberPosition, comp_apply, place]
  rfl

theorem encrypt_eq (pk : Bits L.KeyPosition₂) (x : L.Point) : L.encrypt H pk x =
    (L.coinsRegion.read H (pk ∘ inl, x) ∘ inl,
      L.coreOf (L.matrix H (pk ∘ inl)) pk x (L.coinsRegion.read H (pk ∘ inl, x))) := by
  dsimp only [coinsRegion]
  erw [read_streamRegion]
  rfl

variable {L} (X : L.Implementation)

theorem Implementation.derive_eq (pk preKey core) :
    X.derive H pk preKey core = L.deriveRegion.read H (preKey, X.label pk core) := by
  rw [show L.deriveRegion.read H _ = _ from read_streamRegion ..]
  rfl

theorem Implementation.combine_eq (pk ct K₁ K₂) :
    X.combine H pk ct K₁ K₂ = L.finalRegion.read H (K₁, K₂, X.aux.eval (pk ⧺ ct)) := by
  rw [show L.finalRegion.read H _ = _ from read_streamRegion ..]
  rfl

@[simp] theorem masterRegion_domain : L.masterRegion.domain = 53 := rfl
@[simp] theorem keyRegion_domain : L.keyRegion.domain = 48 := rfl
@[simp] theorem matrixRegion_domain : L.matrixRegion.domain = 58 := rfl
@[simp] theorem coinsRegion_domain : L.coinsRegion.domain = 49 := rfl
@[simp] theorem deriveRegion_domain : L.deriveRegion.domain = 52 := rfl
@[simp] theorem finalRegion_domain : L.finalRegion.domain = 27 := rfl

/-! ## Each algorithm ignores the other domains -/

omit [L.Listed]
variable {α κ : Type} (R : Region L.code α κ) (F : α → Bits κ)

theorem expand_write (other : R.domain ≠ 53 ∧ R.domain ≠ 48) : L.expand (R.write H F) = L.expand H := by
  unfold expand
  rw [stream_congr (R.agree_write H F other.1.symm), stream_congr (R.agree_write H F other.2.symm)]

theorem matrix_write (other : R.domain ≠ 58) : L.matrix (R.write H F) = L.matrix H := by
  unfold matrix
  rw [stream_congr (R.agree_write H F other.symm)]

theorem publicKey_write (other : R.domain ≠ 58) : L.publicKey (R.write H F) = L.publicKey H := by
  unfold publicKey
  rw [matrix_write H R F other]

theorem encrypt_write (other : R.domain ≠ 58 ∧ R.domain ≠ 49) : L.encrypt (R.write H F) = L.encrypt H := by
  unfold encrypt coins
  rw [matrix_write H R F other.1, stream_congr (R.agree_write H F other.2.symm)]

theorem Implementation.derive_write (other : R.domain ≠ 52) : X.derive (R.write H F) = X.derive H := by
  unfold Implementation.derive
  rw [stream_congr (R.agree_write H F other.symm)]

end EitherKEM.Level
