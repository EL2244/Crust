import Mathlib
import ThreeXors.Compression.Decoding.TableOfCellProgram

/-! # Encodings as full tables

The proof of Theorem 13.8 is divided in two, and `SeededTables` is what lies between the halves: encodings of cell
programs that are thin, biased and hiding on a public set, but are still written out in full. A noise system gives such
encodings (`BlockChart.tables`), and they give a compression scheme (`SeededTables.texts`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

/-- Encodings of the cell programs with the rows `W` and the columns `I`, with their randomness in `R`. A public seed in
`K` determines the public set, and one in `K'` selects the columns on which the coins are pseudorandom. -/
structure SeededTables (W I Ω K K' A R : Type) (d : ℕ) : Type where
  /-- The coins of one row, expanded from a short string. -/
  coin : K' → Ω → I → F2
  /-- The indicator of the selected columns. -/
  columns : K' → I → F2
  /-- The indicator of the public set. -/
  ind : K → W × I → F2
  /-- The entries of the `d` spanning tables at a point. -/
  span : K → W × I → V d
  /-- The string that is computed once from the two seeds. -/
  aux : K × K' → A
  /-- The encoding of a cell program, from this string and the randomness. -/
  table : A × Cellwise W I Ω → R → W × I → F2

namespace SeededTables
variable {W I Ω K K' A R : Type} {d : ℕ} [Finite W] [Finite I] [Finite Ω] [Zero Ω] [Finite K] [Nonempty K] [Finite K']
  [Nonempty K'] [Finite R] [Nonempty R] [Nonempty W] [Nonempty I] (X : SeededTables W I Ω K K' A R d)

/-- On the public set, an encoding is a linear combination of the `d` spanning tables, and agrees with the table of the
program with probability at least `1 / 2 + η`. The public set has mean density at least `2 / D`, and each column is
selected with probability at least `1 / D`. -/
structure Correct (D : ℕ) (η : ℝ) : Prop where
  zero : ∀ k', X.coin k' 0 = 0
  /-- The encodings are thin. -/
  range : ∀ k k' P ρ, ∃ c : V d, ∀ x, X.ind k x = 1 → X.table (X.aux (k, k'), P) ρ x = ∑ i, c i * X.span k x i
  /-- They are biased toward the table of the program. -/
  bias : ∀ k k' P x, X.ind k x = 1 →
    1 / 2 + η ≤ (unif R).pr fun ρ => X.table (X.aux (k, k'), P) ρ x = P.table (X.coin k') x
  dense : 2 / D ≤ (unif (K × W × I)).pr fun p => X.ind p.1 p.2 = 1
  columns : ∀ i, 1 / D ≤ (unif K').pr fun k => X.columns k i = 1

variable [Bits W] [Bits I] [Bits Ω] [Bits K] [Bits K'] [Bits A] [Bits R]

/-- The coins look uniform on the selected columns, and programs with the same table have encodings that are
indistinguishable on the public set. -/
structure Secure (S : ℕ) (ε : ℝ) : Prop where
  coin : (law fun p : K' × Ω => (p.1, X.columns p.1 * X.coin p.1 p.2)) ≈[S, ε]
    law fun p : K' × (I → F2) => (p.1, X.columns p.1 * p.2)
  table : ∀ (k' : K') (P P' : Cellwise W I Ω), P.table (X.coin k') = P'.table (X.coin k') →
    (law fun p : K × R => (p.1, X.ind p.1 * X.table (X.aux (p.1, k'), P) p.2)) ≈[S, ε]
      law fun p : K × R => (p.1, X.ind p.1 * X.table (X.aux (p.1, k'), P') p.2)

/-- The seeds and the work on them have size `Z`, and one entry of an encoding costs `σ` gates. The lengths of a program
and of the randomness, together with the dimension `d`, add up to at most `c`. -/
structure Sized (Z σ c : ℕ) : Prop where
  aux : HasCirc X.aux Z
  columns : HasCirc X.columns Z
  coin : ∀ o, HasCirc (X.coin · o) Z
  ind : HasCirc X.ind Z
  span : HasCirc X.span Z
  seeds : len K + len K' + len A ≤ Z
  table : ∀ x, HasCirc (fun p : (A × Cellwise W I Ω) × R => X.table p.1 p.2 x) σ
  lens : len (Cellwise W I Ω) + len R + d ≤ c

end SeededTables

end Pke.IndependentFactors
