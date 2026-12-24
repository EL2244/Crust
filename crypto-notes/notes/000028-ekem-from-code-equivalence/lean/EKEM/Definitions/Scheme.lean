import EKEM.Definitions.Codes

/-! # The linear algebra of eKEM (Sections 7.1 to 7.3)

This file has the scheme without its hashing and its encodings. A subspace is written as the span of the set of its
elements. -/

noncomputable section
namespace EKEM
open Matrix Module Finset

open Classical in
/-- The solution of `P`, or `none` if there is none. It is used only where there is at most one. -/
def solution {α : Type} (P : α → Prop) : Option α := if h : ∃ a, P a then some h.choose else none

/-! ## Parameters and words -/

/-- Half the size of a block. -/
irreducible_def w : ℕ := 1600
/-- Half the number of positions, which is `h` in the paper. -/
irreducible_def half : ℕ := 6314
/-- The number of symbols in a message. -/
irreducible_def κ : ℕ := 99
/-- The size of a block. -/
abbrev G : ℕ := w + w
/-- The number of positions. -/
abbrev n : ℕ := half + half
/-- The dimension of the public codes. -/
abbrev R : ℕ := half + w + w

/-- An element `(x, z)` of a block. -/
abbrev Block : Type := (Fin w → F) × (Fin w → F)

/-- The bilinear form of a block. -/
def blockDot (y y' : Block) : F := y.1 ⬝ᵥ y'.2 + y.2 ⬝ᵥ y'.1

/-- A word has `n` positions, a first block and a second block. -/
abbrev Word : Type := (Fin n → F) × Block × Block

abbrev positions (c : Word) : Fin n → F := c.1
abbrev block₁ (c : Word) : Block := c.2.1
abbrev block₂ (c : Word) : Block := c.2.2

/-- A code with a pad: the pairs `(c, t)` of a codeword and its pad. -/
abbrev Padded : Type := Submodule F (Word × F)

/-- The coordinates `(x, z)` of a word, in which the form is `x ⬝ z' + z ⬝ x'`. Note that `6² = -1`. -/
def xPart (c : Word) : Fin R → F :=
  Fin.append (Fin.append (fun i => (positions c ⟨2 * i, by grind⟩ - 6 * positions c ⟨2 * i + 1, by grind⟩) / 2)
    (block₁ c).1) (block₂ c).1

@[inherit_doc xPart] def zPart (c : Word) : Fin R → F :=
  Fin.append (Fin.append (fun i => positions c ⟨2 * i, by grind⟩ + 6 * positions c ⟨2 * i + 1, by grind⟩)
    (block₁ c).2) (block₂ c).2

/-- The code of the words `(x, x T)`, with the pad `x ⬝ t`. It is self-dual if `T` is skew-symmetric. -/
def graph (T : Matrix (Fin R) (Fin R) F) (t : Fin R → F) : Padded :=
  .span F {c | zPart c.1 = xPart c.1 ᵥ* T ∧ c.2 = xPart c.1 ⬝ᵥ t}

/-- Applies `g` to the positions of a padded code, and `a₁` and `a₂` to its blocks. -/
def move (g : Mask n) (a₁ a₂ : Block → Block) : Padded → Padded :=
  image fun c => ((g.apply (positions c.1), a₁ (block₁ c.1), a₂ (block₂ c.1)), c.2)

/-! ## Alice makes a key -/

/-- The seed of the first code, and the second code `graph T t` with the pivots `P` of its normal form. -/
@[ext] structure PublicKey where
  seed : List Bool
  P : Finset (Fin R)
  T : Matrix (Fin R) (Fin R) F
  t : Fin R → F

/-- The normal form under isometries of the second block. -/
structure PublicKey.Valid (pk : PublicKey) : Prop where
  length_seed : pk.seed.length = 512
  skew : pk.Tᵀ = -pk.T
  /-- `P` comes from the codewords that vanish on the second block. -/
  pivots_eq : pivots (.span F {xPart c.1 | (c ∈ graph pk.T pk.t) (_ : block₂ c.1 = 0)}) = pk.P
  card_pivots : #pk.P = half
  /-- The rows and columns outside `P` form the matrix `(0, -1; 1, 0)`. -/
  outside : ∀ i ∉ pk.P, ∀ j ∉ pk.P, j < i → pk.T i j = if #{l ∈ pk.Pᶜ | j ≤ l ∧ l < i} = w then 1 else 0

/-- The secret key adds the map `a` that scrambles the second block. -/
@[ext] structure SecretKey where
  pk : PublicKey
  a : Block →ₗ[F] Block

structure SecretKey.Valid (sk : SecretKey) : Prop where
  pk : sk.pk.Valid
  isometry : ∀ y y', blockDot (sk.a y) (sk.a y') = blockDot y y'

/-- Alice masks the code `C₀` with `g`, and solves for the isometry of the second block that puts it in normal form. -/
def makeKey (seed : List Bool) (C₀ : Padded) (g : Mask n) : Option SecretKey :=
  solution fun sk => sk.Valid ∧ sk.pk.seed = seed ∧ graph sk.pk.T sk.pk.t = move g id sk.a C₀

/-! ## Bob starts the attack -/

/-- The pairs of codewords that vanish outside the halves `A` and `A'` and agree on the first block. -/
def pairs (C : Padded) (A : Finset (Fin n)) (C' : Padded) (A' : Finset (Fin n)) :
    Submodule F ((Word × F) × Word × F) :=
  .span F {p | p.1 ∈ C ∧ p.2 ∈ C' ∧ (∀ i ∉ A, positions p.1.1 i = 0) ∧ (∀ i ∉ A', positions p.2.1 i = 0) ∧
    block₁ p.1.1 = block₁ p.2.1}

/-- A space of pairs of second blocks, each with a number. -/
abbrev Relation : Type := Submodule F ((Block × Block) × F)

/-- What Bob shows of the pairs: their second blocks and the difference of their pads (Definition 7.1). -/
def join (C : Padded) (A : Finset (Fin n)) (C' : Padded) (A' : Finset (Fin n)) : Relation :=
  image (fun p => ((block₂ p.1.1, block₂ p.2.1), p.1.2 - p.2.2)) (pairs C A C' A')

/-- The typical case: there are `G` dimensions of pairs, and the second blocks determine the pair. -/
def Regular (C : Padded) (A : Finset (Fin n)) (C' : Padded) (A' : Finset (Fin n)) : Prop :=
  finrank F (pairs C A C' A') = G ∧ ∀ p ∈ pairs C A C' A', block₂ p.1.1 = 0 → block₂ p.2.1 = 0 → p = 0

abbrev Message : Type := Fin κ → F

/-- The vector `e_K` of a block that stands for the message `K`. -/
def messageVector (K : Message) : Block := (0, fun i => if h : i < κ then K ⟨i, h⟩ else 0)

/-- Subtracts a linear function of the message from the pad. -/
def withMessage (K : Message) : Padded → Padded := image fun c => (c.1, c.2 - blockDot (block₂ c.1) (messageVector K))

/-- A ciphertext without its tag: `(𝒱, τ)`, `(𝒱^⊥, τ̄)` and `(Γ, s)`. -/
@[ext] structure Spaces where
  (V Vperp Γ : Relation)

open Classical in
/-- The spaces that Bob sends for the message `K`, if he keeps the half `J` of `C₁` and the half `I` of `C₀`. -/
def makeSpaces (C₀ C₁ : Padded) (J I : Finset (Fin n)) (K : Message) : Option Spaces :=
  if Regular C₁ J C₀ I ∧ Regular C₁ J C₁ Jᶜ then
    some ⟨join C₁ J (withMessage K C₀) I, join C₁ Jᶜ (withMessage K C₀) Iᶜ, join C₁ J C₁ Jᶜ⟩
  else none

/-! ## Alice finishes it -/

/-- The message `K` solves the equations from one of the four quarters. These are (7.1), numbered from 0. -/
def Spaces.Solves (S : Spaces) (a : Block → Block) (K : Message) : Fin 4 → Prop
  | 0 => ∀ y τ, ((a y, y), τ) ∈ S.V → τ = blockDot y (messageVector K)
  | 1 => ∀ y y' τ s, ((y, y'), τ) ∈ S.V → ((y, a y'), s) ∈ S.Γ → τ - s = blockDot y' (messageVector K)
  | 2 => ∀ y τ, ((a y, y), τ) ∈ S.Vperp → τ = blockDot y (messageVector K)
  | 3 => ∀ y y' τ s, ((y, y'), τ) ∈ S.Vperp → ((a y', y), s) ∈ S.Γ → τ + s = blockDot y' (messageVector K)

/-- For each of the 15 nonempty sets of quarters, the solution of their equations, if there is exactly one. -/
def Spaces.candidates (S : Spaces) (a : Block → Block) : List Message :=
  (List.range' 1 15).filterMap fun X : ℕ =>
    solution fun K => ∀ K', (∀ j : Fin 4, X.testBit j → S.Solves a K' j) ↔ K' = K

end EKEM
