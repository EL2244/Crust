import ThreeXors.Compression.Decoding.TableOfCellProgram

/-! # Compression schemes

Definition 13.2, with one difference: there is a second public seed, which selects some of the columns, and the coins
have to be pseudorandom only on these. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- A compression scheme for the cell programs with the rows `W` and the columns `I`. It has public seeds in `K` and
`K'`, precomputed strings in `A`, randomness in `R` and compressed encodings in `T`. -/
structure SeededTexts (W I Ω K K' A R T : Type) : Type where
  /-- The coins of one row, expanded from a short string. -/
  coin : K' → Ω → I → F2
  /-- The indicator of the selected columns. -/
  columns : K' → I → F2
  /-- The string that is computed once from the two seeds. -/
  aux : K × K' → A
  /-- The compressed encoding of a cell program, from this string and the randomness. -/
  make : A × Cellwise W I Ω → R → T
  /-- Whether a point can be decoded, given the first seed. -/
  good : K × W × I → F2
  /-- The decoded entry at a point, from the first seed and a compressed encoding. -/
  read : (K × T) × W × I → F2

namespace SeededTexts
variable {W I Ω K K' A R T : Type} [Finite W] [Finite I] [Finite Ω] [Zero Ω] [Finite K] [Nonempty K] [Finite K']
  [Nonempty K'] [Finite R] [Nonempty R] [Nonempty W] [Nonempty I] (X : SeededTexts W I Ω K K' A R T)

/-- The scheme is (D, ν)-correct: on average at least a fraction `1 / D` of the points is good, and a good point is read
with error at most `ν`. Each column is selected with probability at least `1 / D`. -/
structure Correct (D : ℕ) (ν : ℝ) : Prop where
  zero : ∀ k', X.coin k' 0 = 0
  read : ∀ k k' P x, X.good (k, x) = 1 →
    ((unif R).pr fun ρ => X.read ((k, X.make (X.aux (k, k'), P) ρ), x) ≠ P.table (X.coin k') x) ≤ ν
  good : 1 / D ≤ (unif (K × W × I)).pr fun p => X.good p = 1
  columns : ∀ i, 1 / D ≤ (unif K').pr fun k => X.columns k i = 1

variable [Bits W] [Bits I] [Bits Ω] [Bits K] [Bits K'] [Bits A] [Bits R] [Bits T]

/-- The scheme is (S, ε)-secure: the coins look uniform on the selected columns, and programs with the same table have
indistinguishable compressed encodings. -/
structure Secure (S : ℕ) (ε : ℝ) : Prop where
  coin : (law fun p : K' × Ω => (p.1, X.columns p.1 * X.coin p.1 p.2)) ≈[S, ε]
    law fun p : K' × (I → F2) => (p.1, X.columns p.1 * p.2)
  make : ∀ (k' : K') (P P' : Cellwise W I Ω), P.table (X.coin k') = P'.table (X.coin k') →
    (law fun p : K × R => (p.1, X.make (X.aux (p.1, k'), P) p.2)) ≈[S, ε]
      law fun p : K × R => (p.1, X.make (X.aux (p.1, k'), P') p.2)

/-- The scheme has the sizes `Z₀` for the work on the seeds, `Z₁` for making a compressed encoding, and `Z₂` for
decoding. -/
structure Sized (Z₀ Z₁ Z₂ : ℕ) : Prop where
  aux : HasCirc X.aux Z₀
  columns : HasCirc X.columns Z₀
  coin : ∀ o, HasCirc (X.coin · o) Z₀
  seeds : len K + len K' + len A ≤ Z₀
  make : HasCirc (fun p : (A × Cellwise W I Ω) × R => X.make p.1 p.2) Z₁
  lens : len (Cellwise W I Ω) + len R + len T ≤ Z₁
  good : HasCirc X.good Z₂
  read : HasCirc X.read Z₂

end SeededTexts

end Pke.Keys
