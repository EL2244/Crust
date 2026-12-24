import ThreeXors.Compression.Encoding.NoiseSystemRequirements

/-! # Guess and check

The definitions of Section 13.3. A straight-line program of degree two is encoded by guessing the value of each of its
steps, here called wires, checking the guesses, and adding two noise tables (`NoiseSystem.text`). The file ends with the
coin maps of Definition 13.3(iv). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

/-- A straight-line program of degree two with the wires `ι`. The value of a wire is its input table plus a quadratic
form in the wires of lower rank. -/
structure Shape (ι : Type) : Type where
  /-- The rank of each wire, which orders the steps. -/
  rk : ι → ℕ
  /-- For each wire, the coefficients of its quadratic form. -/
  coef : ι → ι → ι → F2
  /-- The wire that carries the output. -/
  out : ι
  /-- A form reads only wires of lower rank. -/
  lower : ∀ w i j, coef w i j ≠ 0 → rk i < rk w ∧ rk j < rk w

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]

namespace Shape
variable (P : Shape ι)

/-- The quadratic form q_w of the wire `w`, evaluated at `z`. It is used both for bits and for tables. -/
def gate {R : Type} [CommRing R] [Algebra F2 R] (z : ι → R) (w : ι) : R := ∑ i, ∑ j, P.coef w i j • (z i * z j)

/-- The tables `t` are the solution for the input `v`. -/
def Runs (v t : ι → Table X) : Prop := ∀ w, t w = v w + P.gate t w

/-- The table T(v; μ, φ): the guess of the output, plus the check of each guess `μ w` times its multiplier `φ w`. -/
def body (v μ φ : ι → Table X) : Table X := μ P.out + ∑ w, φ w * (μ w + v w + P.gate μ w)

end Shape

namespace NoiseSystem
variable (B : NoiseSystem X)

/-- The randomness of an encoding: the guesses and multipliers, and the argument σ_j and the coins of each noise. -/
abbrev TextCoins (ι : Type) : Type :=
  ((ι → B.guess) × (ι → B.guess)) × (B.mark × B.Coins 0) × (B.mark × B.Coins 1)

/-- The encoding of the input `v`, which is T(v; μ, φ) + E₁(σ₁) + E₂(σ₂). -/
def text (P : Shape ι) (v : ι → Table X) (ω : B.TextCoins ι) : Table X :=
  P.body v (fun w => ω.1.1 w) (fun w => ω.1.2 w) + B.blk 0 ω.2.1.1 ω.2.1.2 + B.blk 1 ω.2.2.1 ω.2.2.2

end NoiseSystem

/-- The coin maps ψ of Definition 13.3(iv) with the condition (Inputs), for the input space `word`, the rows `W` and the
columns `I`. Each map expands a short string in `Ω` to a function of the column, at `ω` gates for each entry. -/
structure CoinWords (word : Submodule F2 (Table X)) (W I Ω : Type) [Bits Ω] [Zero Ω] (ω : ℕ) : Type 1 where
  /-- A point as the pair of its row and its column. -/
  e : (X → F2) ≃ W × I
  /-- The indices π of the products in the coins. -/
  Pr : Type
  [fintype : Fintype Pr]
  /-- The map ψ₀, with the index `none`, and the maps ψ_{π,0} and ψ_{π,1}. -/
  part : Option (Pr × Fin 2) → Ω → I → F2
  zero : ∀ a, part a 0 = 0
  circ : ∀ a i, HasCirc (fun o => part a o i) ω
  /-- If each row has its own string, the values of a coin map form an input table. -/
  mem : ∀ a (s : W → Ω), (fun x => part a (s (e x).1) (e x).2) ∈ word
  /-- The functions of the row are input tables. -/
  row_mem : ∀ f : W → F2, (fun x => f (e x).1) ∈ word
  /-- So are the functions of the column. -/
  col_mem : ∀ f : I → F2, (fun x => f (e x).2) ∈ word

attribute [instance] CoinWords.fintype

/-- The coins of one row, ψ₀ + ∑ ψ_{π,0} ψ_{π,1}, expanded from the short string `o`. -/
def CoinWords.coin {word : Submodule F2 (Table X)} {W I Ω : Type} [Bits Ω] [Zero Ω] {ω : ℕ}
    (Γ : CoinWords word W I Ω ω) (o : Ω) : I → F2 :=
  Γ.part none o + ∑ π, Γ.part (some (π, 0)) o * Γ.part (some (π, 1)) o

end Pke.Keys.W
