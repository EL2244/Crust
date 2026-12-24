import EarlyWarning.Definitions.Tests

/-!
# The decoding problem (Section 5.1), and the iterations of Prange and Stern
-/

noncomputable section
namespace EarlyWarning
open Matrix

/-- The size of the field. -/
irreducible_def q : ℕ := 65521

/-- Half the length of the code. -/
irreducible_def k : ℕ := 2 ^ 15

instance : Fact q.Prime := ⟨by rw [q_def]; norm_num⟩
instance : NeZero q := ⟨by rw [q_def]; norm_num⟩
instance : NeZero k := ⟨by rw [k_def]; norm_num⟩

abbrev 𝔽 := ZMod q

/-- The `n = 2 k` positions of a word, in two halves. -/
abbrev Position := Fin k ⊕ Fin k

/-- The `r = k + 24` rows of a parity-check matrix. -/
abbrev Row := Fin k ⊕ Fin 24

abbrev ErrorVector := Position → 𝔽
abbrev Syndrome := Row → 𝔽
abbrev ParityCheck := Matrix Row Position 𝔽

/-- **Definition 5.1.** An error is a position and a value. -/
abbrev Error := Position × 𝔽

/-- `e(x)`: each entry is the sum of the values of the errors at its position. -/
def errorVector (x : List Error) : ErrorVector := (x.map fun error => Pi.single error.1 error.2).sum

/-- The distribution of a sum of `v` independent uniform errors. -/
def χ (v : ℕ) : Law ErrorVector := (randomList Error v).map errorVector

/-- The matrix `H` of **Definition 5.2**, which is in partial systematic form. -/
def parityCheck (X : Matrix Row (Fin k) 𝔽) : ParityCheck := fromCols X (fromRows 1 0)

/-- The distribution of `H`, for a uniform `X`. -/
def randomCode : Law ParityCheck := law parityCheck

/-- A decoder, as a test sees it, is a function of the matrix, the syndrome and its coins. It may give up. It is not told the
number of errors. -/
abbrev Decoder (Coins : Type) := ParityCheck × Syndrome × Coins → Option ErrorVector

/-- Syndrome decoding, for decoders whose coins have the distribution `coins`. -/
def decoding {Coins : Type} (coins : Law Coins) :
    Problem Error (ParityCheck × Coins) (ParityCheck × Syndrome × Coins) (Option ErrorVector) where
  setup := randomCode.prod coins
  input := fun (H, c) x => (H, H *ᵥ errorVector x, c)
  solution _ x := some (errorVector x)

/-- The vector with the syndrome `y` that vanishes outside the chosen columns, if these are linearly independent. -/
def solveOn {ι : Type} (H : Matrix Row ι 𝔽) (chosen : Row ↪ ι) (y : Syndrome) : ι → 𝔽 :=
  Function.extend chosen ((H.submatrix id chosen)⁻¹ *ᵥ y) 0

open Classical in
/-- Prange's iteration. Its coins choose `r` positions, and it hopes that they include all the errors. -/
def prange : Decoder (Row ↪ Position) := fun (H, y, chosen) =>
  if IsUnit (H.submatrix id chosen) then some (solveOn H chosen y) else none

/-- The choices of an iteration of Stern's algorithm: `r` positions, one half of the others, and a window. -/
structure Split where
  chosen : Row ↪ Position
  half : Finset Position
  window : Finset Position

/-- The two halves of the information set. -/
def Split.part (s : Split) (left : Bool) : Set Position := {i | i ∉ Set.range s.chosen ∧ (i ∈ s.half ↔ left)}

/-- The same choices, after the positions are permuted. -/
def Split.permute (s : Split) (π : Equiv.Perm Position) : Split :=
  ⟨s.chosen.trans π.toEmbedding, s.half.map π.toEmbedding, s.window.map π.toEmbedding⟩

/-- The base list of one half has the vectors with at most `p` nonzero entries, all in that half. -/
def Split.base (s : Split) (p : ℕ) (left : Bool) : Set ErrorVector := {u | hammingNorm u ≤ p ∧ ∀ i ∉ s.part left, u i = 0}

open Classical in
/-- Stern's iteration completes a sum from the two base lists to a vector with the right syndrome, and accepts it if it vanishes on
the window and has weight at most `t`. With an empty half and an empty window it is the iteration of Lee and Brickell. -/
def stern (p : ℕ) : Decoder Split := fun (H, y, s) =>
  if h : IsUnit (H.submatrix id s.chosen) ∧ ∃ e, ∃ a ∈ s.base p true, ∃ b ∈ s.base p false,
      e = a + b + solveOn H s.chosen (y - H *ᵥ (a + b)) ∧ (∀ i ∈ s.window, e i = 0) ∧ hammingNorm e ≤ t
    then some h.2.choose else none

open Classical in
/-- The lists of errors that it hopes for: at most `p` in each half, and none in the window. -/
def Split.pattern (s : Split) (p : ℕ) : Set (List Error) :=
  {x | x.length ≤ t ∧ (∀ left, x.countP (·.1 ∈ s.part left) ≤ p) ∧ ∀ a ∈ x, a.1 ∉ s.window}

end EarlyWarning
