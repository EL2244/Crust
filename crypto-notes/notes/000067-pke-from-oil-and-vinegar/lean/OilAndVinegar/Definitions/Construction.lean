import OilAndVinegar.Definitions.Assumptions
import OilAndVinegar.Definitions.Encryption

/-!
# The objects of the proof: the decision problem, operators, mosaics and the scheme

The main results do not mention these. They occur in the statements of the steps.

A matrix may be indexed by any finite types, so that a side `s` is a type `S` with `s` elements. The side of a tile, the
paper's λ, is written `ℓ`. From the shared library, `examples k f` is a list of `k` pairs `(x, f x)` with independent
uniform `x`.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Matrix

variable {F S T P G Color : Type} [Field F]

/-! ## The decision problem (Section 6.1) -/

/-- The sign σ of a type of form. -/
def FormType.sign : FormType → F
  | .alternating => -1
  | .symmetric => 1

/-- The form `L + σ Lᵀ`, which the paper writes with a bar. -/
def bar (σ : F) (L : Matrix S S F) : Matrix S S F := L + σ • Lᵀ

/-- An input `(L_w, Γ_w, H)` of format `(s, t)`. The index `w` is a bit. -/
abbrev Input (F S T : Type) : Type := (Bool → Matrix S S F) × (Bool → Matrix S T F) × Matrix T S F

/-- A key `(A_w, B)` of format `(s, t)`. -/
abbrev Key (F S T : Type) : Type := (Bool → Matrix T S F) × Matrix S T F

/-- The keyed linear map of the decision problem. An oil-and-vinegar key lists inputs and outputs of the map
`(L, Γ, H) ↦ A L B + A Γ + H B` on forms `L`, and this is the sum of two copies of that map, which share `B`. -/
def Φ [Fintype S] (σ : F) : Key F S T → Input F S T → Matrix T T F
  | (A, B), (L, Γ, H) => ∑ w, (A w * bar σ (L w) * B + A w * Γ w) + H * B

/-- The distribution 𝒟(s, t, k): `k` uniform inputs with their values under one uniform key. -/
def decisionProblem [Fintype F] (σ : F) (s t k : ℕ) :
    Law (Fin k → Input F (Fin s) (Fin t) × Matrix (Fin t) (Fin t) F) := do
  let κ ← unif (Key F (Fin s) (Fin t))
  examples k (Φ σ κ)

/-- 𝒟(s, t, k) is pseudorandom against circuits of size polynomial in `s`, for all `t ≤ s ^ a` and `k ≤ s ^ b`. -/
def DecisionIsHard [Fintype F] [Bits F] (σ : F) (a b : ℝ) : Prop :=
  Polynomially fun s size ε =>
    ∀ t k : ℕ, t ≤ (s : ℝ) ^ a → k ≤ (s : ℝ) ^ b → Pseudorandom (decisionProblem σ s t k) size ε

/-! ## Operators (Section 2.1) -/

/-- An operator, given by its key: six pairs of matrices `(A_i, B_i)`. -/
abbrev Operator (F S T : Type) : Type := Fin 6 → Matrix T S F × Matrix S T F

/-- `f(X) = A₁ X B₁ + ⋯ + A₆ X B₆`. -/
def Operator.apply [Fintype S] (f : Operator F S T) (X : Matrix S S F) : Matrix T T F := ∑ i, (f i).1 * X * (f i).2

/-- For each side `s` of the input, a side `t s` of the output and a distribution of operators. -/
structure Operators (F : Type) where
  t : ℕ → ℕ
  t_le : ∀ s, t s ≤ s
  keys : ∀ s, Law (Operator F (Fin s) (Fin (t s)))

/-- The operators can be drawn in polynomial time, they shrink their inputs only a little (`6 s / t ≤ s ^ c₀`), and they
look random on `s ^ γ` random inputs. -/
structure Operators.Suitable [Fintype F] [Coded F] [Bits F] (ops : Operators F) (γ c₀ : ℝ) : Prop where
  computable : PolyTime ops.t
  samplable : SamplableOver F ops.keys
  shrink_little : ∀ᶠ s : ℕ in atTop, 6 * (s : ℝ) ^ (1 - c₀) ≤ ops.t s
  look_random : LooksRandom fun s => do
    let f ← ops.keys s
    examples ⌊(s : ℝ) ^ γ⌋₊ f.apply

/-! ## Inside the tiles and across them (Section 2.2) -/

/-- A grid of tiles. A row or column is a pair: a position `P` inside a tile, and a place `G` in the grid. -/
abbrev Tiled (F P G : Type) : Type := Matrix (P × G) (P × G) F

/-- Alice's use of an operator: she applies it to every tile. -/
def insideTiles [Fintype S] (f : Operator F S T) (U : Tiled F S G) : Tiled F T G :=
  of fun (i, a) (j, b) => f.apply (U.submatrix (·, a) (·, b)) i j

/-- Bob's use of an operator: he applies it to the grid, once for each position inside a tile. -/
def acrossTiles [Fintype S] (f : Operator F S T) (U : Tiled F P S) : Tiled F P T :=
  of fun (i, a) (j, b) => f.apply (U.submatrix (i, ·) (j, ·)) a b

/-- Every tile is cut down to its upper left corner. -/
def crop {s t : ℕ} (h : t ≤ s) (U : Tiled F (Fin s) G) : Tiled F (Fin t) G :=
  of fun (i, a) (j, b) => U (i.castLE h, a) (j.castLE h, b)

/-! ## Mosaics with noise (Section 2.3) -/

/-- The mosaic that has the tile `Y c` wherever the pattern has the color `c`. -/
def mosaic (pattern : G → G → Color) (Y : Color → Matrix P P F) : Tiled F P G :=
  of fun (i, a) (j, b) => Y (pattern a b) i j

/-- For each side `ℓ` of the tiles, a colored grid and a distribution of noise. -/
structure Mosaics (F : Type) where
  /-- The side of the grid, the paper's `m`. -/
  grid : ℕ → ℕ
  /-- The number of colors, the paper's `K'`. -/
  colors : ℕ → ℕ
  pattern : ∀ ℓ, Fin (grid ℓ) → Fin (grid ℓ) → Fin (colors ℓ)
  noise : ∀ ℓ, Law (Tiled F (Fin ℓ) (Fin (grid ℓ)))

/-- The pattern and the noise can be made in polynomial time, the grid is large enough for Bob, the colors are few
enough for Alice, the noise has low rank, and a random mosaic plus independent noise looks like a uniform matrix. -/
structure Mosaics.Suitable [Fintype F] [Coded F] [Bits F] (M : Mosaics F) (γ c₀ : ℝ) : Prop where
  computable : PolyTime M.grid ∧ PolyTime M.colors ∧ PolyTime M.pattern
  samplable : SamplableOver F M.noise
  large_grid : ∀ᶠ ℓ : ℕ in atTop, 2 * (ℓ : ℝ) ^ 2 ≤ (M.grid ℓ : ℝ) ^ γ ∧ M.grid ℓ ≤ (ℓ : ℝ) ^ (3 / γ)
  few_colors : ∀ᶠ ℓ : ℕ in atTop, M.colors ℓ ≤ (ℓ : ℝ) ^ γ
  low_rank : ∀ᶠ ℓ : ℕ in atTop, ∀ E ∈ (M.noise ℓ).support, 4 * E.rank < (ℓ * M.grid ℓ : ℝ) ^ (1 - c₀)
  look_random : LooksRandom fun ℓ => do
    let Y ← unif (Fin (M.colors ℓ) → Matrix (Fin ℓ) (Fin ℓ) F)
    let E ← M.noise ℓ
    return mosaic (M.pattern ℓ) Y + E

/-! ## The scheme (Sections 2.3 and 6.4) -/

/-- A public key or a ciphertext: two grids of side `m`, the first with tiles of side `ℓ` and the second with tiles of
side `t`. -/
abbrev TwoGrids (F : Type) (ℓ t m : ℕ) : Type := Tiled F (Fin ℓ) (Fin m) × Tiled F (Fin t) (Fin m)

/-- The encryption scheme, for tiles of side `ℓ`. Alice publishes a mosaic and its image under her secret operator, each
with noise. Bob applies a fresh operator to both, and adds the identity matrix `1` to the second result if his bit is 1.
Alice applies her operator to the first result and subtracts it from the second. She reads 0 if the rank of the
difference is below half its side. -/
def scheme [Fintype F] (ops : Operators F) (M : Mosaics F) (ℓ : ℕ) :
    Encryption (TwoGrids F ℓ (ops.t ℓ) (M.grid ℓ)) (Operator F (Fin ℓ) (Fin (ops.t ℓ))) F2
      (TwoGrids F ℓ (ops.t ℓ) (ops.t (M.grid ℓ))) where
  gen := do
    let fA ← ops.keys ℓ
    let Y ← unif (Fin (M.colors ℓ) → Matrix (Fin ℓ) (Fin ℓ) F)
    let E ← M.noise ℓ
    let E' ← M.noise ℓ
    let T := mosaic (M.pattern ℓ) Y
    return ((T + E, insideTiles fA T + crop (ops.t_le ℓ) E'), fA)
  enc := fun (U, V) b => do
    let fB ← ops.keys (M.grid ℓ)
    return (acrossTiles fB U, acrossTiles fB V + if b = 0 then 0 else 1)
  dec := fun fA (U, V) =>
    some (if 2 * (V - insideTiles fA U).rank < ops.t ℓ * ops.t (M.grid ℓ) then 0 else 1)

/-- The scheme is uniform, it always decrypts correctly once the tiles are large, and for either bit its public key and
ciphertext together are pseudorandom. -/
structure SchemeWorks [Fintype F] [Coded F] [Bits F] (ops : Operators F) (M : Mosaics F) : Prop where
  uniform : IsUniform F (scheme ops M)
  correct : ∀ᶠ ℓ in atTop, PerfectlyCorrect (scheme ops M ℓ)
  secure : ∀ b, LooksRandom fun ℓ => (scheme ops M ℓ).view fun _ => b

/-- There are operators that look random on `s ^ γ` inputs and keep more than `s ^ 0.99` rows, there is a noise of low
rank that hides a mosaic, and with these the scheme works. -/
def ConstructionWorks (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] (γ : ℝ) : Prop :=
  ∃ (ops : Operators F) (M : Mosaics F) (c₀ : ℝ),
    0 < c₀ ∧ c₀ ≤ 1 / 100 ∧ ops.Suitable γ c₀ ∧ M.Suitable γ c₀ ∧ SchemeWorks ops M

end OilAndVinegar
