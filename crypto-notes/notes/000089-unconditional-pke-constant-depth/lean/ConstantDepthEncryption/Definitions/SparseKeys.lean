import Shared.Cryptography.Definitions.Encryption

/-!
# The two schemes with sparse keys

In both, the public key is a random matrix over `F2` with a sparse vector in its kernel, and that vector is the secret key.
`A *ᵥ k` is the sum of the columns of `A` that `k` selects, and `z ᵥ* A` is the sum of the rows that `z` selects.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Matrix

/-- The probability that `eve`, given the public key and an encryption of `b`, outputs the other bit. -/
def guessingError {PK SK CT : Type} (E : Encryption PK SK Bool CT) (eve : PK × CT → Bool) (b : Bool) : ℝ :=
  (E.view fun _ => b).pr (eve · ≠ b)

/-! ## One secret column in each block -/

/-- The vector with a single 1 in each block `v`, at the position `π v`. -/
def regularVector {V P : Type} [DecidableEq P] (π : V → P) : V × P → F2 := fun i => if i.2 = π i.1 then 1 else 0

/-- **Construction 12.1**, with `w` blocks of the positions `P`. Alice plants one column in each block so that these columns sum
to zero. Bob sums one row from each block, and flips the first block of the sum if his bit is 1. Alice sums the entries of the
ciphertext in her columns. -/
def blockScheme (w : ℕ) (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] :
    Encryption (Matrix (Fin w × P) (Fin w × P) F2) (Fin w → P) Bool (Fin w × P → F2) where
  gen := (unif _).cond fun keys => keys.1 *ᵥ regularVector keys.2 = 0
  enc A b := law fun ρ : Fin w → P => regularVector ρ ᵥ* A + fun i => if b ∧ i.1.val = 0 then 1 else 0
  dec π c := some (regularVector π ⬝ᵥ c = 1)

/-- The family of Theorem 12.2. It has `2 t` blocks of `M = 2 ^ (8 t)` positions, and a position is a string of `8 t` bits. -/
abbrev blockFamily (t : ℕ) := blockScheme (2 * t) (Str (8 * t))

/-- A row or a column of its public key is named by a block and a position. -/
abbrev Coordinate (t : ℕ) : Type := Fin (2 * t) × Str (8 * t)

/-! ## The candidate of Degwekar, Vaikuntanathan and Vasudevan -/

/-- `κ` is `log² n`, rounded up or down. -/
def IsLogSquared (κ n : ℕ) : Prop := |κ - Real.logb 2 n ^ 2| < 1

/-- The sampler SRSamp. It draws `κ` lists of `κ` indices below the least power of two that is at least `ℓ`, and takes the
first list without a repeated entry. It outputs the indicator vector of the entries below `ℓ`, or zero if there is no such
list. -/
def sparseVector (ℓ κ : ℕ) : Law (Str ℓ) :=
  law fun lists : Fin κ → Fin κ → Fin (2 ^ Nat.clog 2 ℓ) =>
    match (List.ofFn lists).find? fun list => Function.Injective list with
    | some list => fun i => if ∃ j, (list j).val = i.val then 1 else 0
    | none => 0

/-- The law of `(A, A k)`, for a uniform matrix `A` with `n` rows and `ℓ` columns and a sparse vector `k`. -/
def sparseProduct (n ℓ κ : ℕ) : Law (Matrix (Fin n) (Fin ℓ) F2 × Str n) := do
  let A ← unif (Matrix (Fin n) (Fin ℓ) F2)
  let k ← sparseVector ℓ κ
  return (A, A *ᵥ k)

/-- **Construction 13.4**, with the security parameter `λ = ℓ + 1` and `R` repetitions. The public key is the matrix `(A, A k)`,
and the secret key is the vector `(k, 1)`. A 0 is encrypted as sparse sums of rows, and a 1 as uniform vectors. -/
def candidate (ℓ κ R : ℕ) :
    Encryption (Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F2) (Str (ℓ + 1)) Bool (Fin R → Str (ℓ + 1)) where
  gen := do
    let A ← unif (Matrix (Fin (ℓ + 1)) (Fin ℓ) F2)
    let k ← sparseVector ℓ κ
    return (Matrix.of fun i => Fin.snoc (A i) ((A *ᵥ k) i), Fin.snoc k 1)
  enc B b := (if b then unif (Str (ℓ + 1)) else (sparseVector (ℓ + 1) κ).map (· ᵥ* B)).iid (Fin R)
  dec sk y := some (∃ i, sk ⬝ᵥ y i = 1)

end ConstantDepthEncryption
