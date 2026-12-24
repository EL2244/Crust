import ShallowCiphers.Definitions

/-! # Other hypotheses that can replace the hint problem

Two more kinds of circular security (Definition 9.3), and one more hard problem (Definition 9.2(c)). -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-! ## Hinting generators -/

/-- G takes public coins w and a seed x to one block and to a label for each bit of the seed. It is hinting against size Z
if the coins, the block, and an instance of the hint problem with these labels look uniform together. -/
def IsHinting {p m : ℕ} (G : Str p × Str m → Str m × (Fin m → Str m)) (Z : ℕ) : Prop :=
  Pseudorandom ((unif (Str p × Str m)).bind fun (w, x) => (planted (G (w, x)).2 x).map fun Y => (w, (G (w, x)).1, Y))
    Z (1 / Z)

/-- Some generator of polynomial size, and of any depth, is hinting against size 2^((log m)^γ) (Definition 9.3(a)). -/
def HintingGeneratorExists (γ : ℝ) : Prop := ∃ c : ℕ, ∀ᶠ m : ℕ in atTop, ∃ p ≤ m ^ c,
  ∃ G : Str p × Str m → Str m × (Fin m → Str m), HasCirc G (m ^ c) ∧ IsHinting G (expSize γ m.log2)

/-! ## One key-dependent message -/

/-- A secret-key encryption scheme with keys of m bits and messages of m + 1 blocks of m bits. Its ciphertexts and its
decryption have size T. -/
structure BlockScheme (m T : ℕ) where
  (coins ciphertextLength : ℕ)
  enc : Str m → (Fin (m + 1) → Str m) → Str coins → Str ciphertextLength
  dec : Str m × Str ciphertextLength → Fin (m + 1) → Str m
  correct : ∀ k message r, dec (k, enc k message r) = message
  small : ciphertextLength ≤ T ∧ HasCirc dec T

/-- One-time projection-KDM security against size Z. If each bit of a message is a function of one bit of the key, then its
encryption under a uniform key looks like an encryption of 0. -/
def BlockScheme.ProjectionKDM {m T : ℕ} (S : BlockScheme m T) (Z : ℕ) : Prop :=
  ∀ (position : Fin (m + 1) → Fin m → Fin m) (f : Fin (m + 1) → Fin m → F2 → F2),
    (law fun ((k, r) : Str m × Str S.coins) => S.enc k (fun i j => f i j (k (position i j))) r)
      ≈[Z, 1 / Z] law fun ((k, r) : Str m × Str S.coins) => S.enc k 0 r

/-- Some scheme of polynomial size has this security against size 2^((log m)^γ) (Definition 9.3(b)). -/
def ProjectionKDMExists (γ : ℝ) : Prop := ∃ c : ℕ, ∀ᶠ m : ℕ in atTop,
  ∃ S : BlockScheme m (m ^ c), S.ProjectionKDM (expSize γ m.log2)

/-! ## ⊕SAT -/

/-- A De Morgan formula on v variables, as a complete binary tree of the given depth. A leaf is the constant c, or a variable
plus c. The gate θ outputs 1 if at least θ of its children do, so the four gates are 1, OR, AND and 0. -/
inductive DeMorgan (v : ℕ) : ℕ → Type
  | leaf (var : Option (Fin v)) (c : F2) : DeMorgan v 0
  | gate {e : ℕ} (θ : Fin 4) (left right : DeMorgan v e) : DeMorgan v (e + 1)

namespace DeMorgan
variable {v : ℕ}

/-- The value of a formula at the assignment x. -/
def val (x : Str v) : {e : ℕ} → DeMorgan v e → F2
  | _, leaf var c => var.elim 0 x + c
  | _, gate θ left right => if θ.val ≤ (left.val x).val + (right.val x).val then 1 else 0

/-- The length of the binary representation. -/
def length (v : ℕ) : ℕ → ℕ
  | 0 => v + 1
  | e + 1 => 4 + (length v e + length v e)

/-- The binary representation. A leaf is written as the coefficients of an affine function, and a gate as a unit vector
followed by its children. -/
def code : {e : ℕ} → DeMorgan v e → Str (length v e)
  | _, leaf var c => Fin.cons c fun i : Fin v => if var = some i then 1 else 0
  | _, gate θ left right => Fin.append (fun i : Fin 4 => if θ = i then 1 else 0) (Fin.append left.code right.code)

end DeMorgan

/-- ⊕SAT is hard at the exponent σ. No circuit of size 2^(v^σ) counts the satisfying assignments of every formula of depth
O(log v) modulo 2. -/
def ParitySatIsHard (σ : ℝ) : Prop := ∃ d : ℕ, ∀ᶠ v : ℕ in atTop,
  ¬∃ A : Str (DeMorgan.length v (d * v.log2)) → F2,
    HasCirc A (expSize σ v) ∧ ∀ φ : DeMorgan v (d * v.log2), A φ.code = ∑ x, φ.val x

end ShallowCiphers
