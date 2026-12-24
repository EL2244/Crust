import ConstantDepthEncryption.Background.Parity
import ConstantDepthEncryption.SparseKeys.Correctness
import ConstantDepthEncryption.SparseKeys.Formulas

/-!
# A larger circuit can try every key (Section 11)

The block scheme has only `M ^ w` secret keys. Eve asks whether one of them lies in the kernel of the public key and decrypts the
ciphertext to 1. Each of the sums that this takes has only `w` terms, and fits in a lookup table.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Matrix

variable {w W : ℕ} {P : Type} [Fintype P] [DecidableEq P]

/-- Some secret key that fits the public key `A` decrypts `c` to 1. -/
def SomeKeySaysOne (A : Matrix (Fin w × P) (Fin w × P) F2) (c : Fin w × P → F2) : Prop :=
  ∃ π : Fin w → P, A *ᵥ regularVector π = 0 ∧ regularVector π ⬝ᵥ c = 1

/-- An encryption of 0 is a sum of rows, so every key that fits decrypts it to 0. -/
theorem not_someKeySaysOne [Nonempty P] {A c} (encrypts : c ∈ ((blockScheme w P).enc A false).support) :
    ¬SomeKeySaysOne A c := by
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 encrypts
  rintro ⟨π, kernel, one⟩
  rw [dotProduct_add, dotProduct_vecMul_of_kernel kernel, regularVector_dotProduct] at one
  simp at one

open Classical in
/-- The search never errs. For an encryption of 1, that is because Alice's key is among those that it tries. -/
theorem search_correct [Nonempty P] [NeZero w] (b : Bool) :
    guessingError (blockScheme w P) (fun view => SomeKeySaysOne view.1 view.2) b = 0 := by
  refine le_antisymm ((blockScheme w P).gen.ex_le_const_support fun keys generated => ?_) (Law.pr_nonneg ..)
  refine le_of_le_of_eq (((blockScheme w P).enc keys.1 b).pr_mono_support fun c encrypts wrong => ?_)
    (blockScheme_error generated b)
  cases b
  · exact absurd (decide_eq_false (not_someKeySaysOne encrypts)) wrong
  · exact fun alice => wrong (decide_eq_true ⟨keys.2, blockScheme_kernel generated, of_decide_eq_true (Option.some.inj alice)⟩)

variable (w P) in
/-- Eve sees a public key and a ciphertext. -/
abbrev KeyAndCiphertext : Type := Matrix (Fin w × P) (Fin w × P) F2 × (Fin w × P → F2)

/-- The search has depth 5, if one gate may read as many inputs as there are keys. -/
theorem search_shallow (keys : Fintype.card P ^ w ≤ W) (two : 2 ≤ Fintype.card P) :
    Shallow W 5 fun view : KeyAndCiphertext w P => SomeKeySaysOne view.1 view.2 := by
  have table : 2 ^ w ≤ W := (Nat.pow_le_pow_left two w).trans keys
  have rows : w * Fintype.card P ≤ W := (mul_comm _ w ▸ Nat.mul_le_pow (by omega) w).trans keys
  have product (π : Fin w → P) {y : KeyAndCiphertext w P → Fin w × P → F2} (given : ∀ i, ShallowMap W 0 (y · i)) :
      ShallowMap W 2 fun view => ∑ v, y view (v, π v) := .sum (d := 0) (h := 1) table (by simp) fun v _ => given _
  have matrix : ShallowMap W 0 fun view : KeyAndCiphertext w P => view.1 := .wiring
  have syndrome (π : Fin w → P) : ShallowMap W 2 fun view : KeyAndCiphertext w P => view.1 *ᵥ regularVector π :=
    .pi fun row => (product π (matrix.entry row)).congr fun _ => mulVec_regularVector ..
  have plaintext (π : Fin w → P) : ShallowMap W 2 fun view : KeyAndCiphertext w P => regularVector π ⬝ᵥ view.2 :=
    (product π (y := Prod.snd) fun _ => .wiring).congr fun _ => regularVector_dotProduct ..
  exact .any (by simpa using keys) fun π =>
    ((syndrome π).eq_const (by simpa using rows) 0).and (shallowMap_F2.1 (plaintext π)).deeper

/-- **The block scheme falls to a circuit of depth 5 and size `M ^ (12 w)`.** -/
theorem block_scheme_searched : Statements.BlockSchemeBrokenBySearch := by
  classical
  refine ⟨24, 5, fun t pos => ⟨fun view => SomeKeySaysOne view.1 view.2, ?_, fun b => ?_⟩⟩
  · have two : 2 ≤ 2 ^ (8 * t) := Nat.le_self_pow (by omega) 2
    have formula := search_shallow (w := 2 * t) (P := Str (8 * t)) (W := (2 ^ (8 * t)) ^ (2 * t)) (by simp) (by simpa using two)
    exact (formula.decide.inAC0_pow (a := 0) two (by simp)).hasCircuit.mono (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl
  · have : NeZero (2 * t) := ⟨by omega⟩
    exact search_correct b

end ConstantDepthEncryption
