import OneHardCode.Blocks.Decoding
import OneHardCode.Degree.Monomials
import OneHardCode.Rules.Opening

/-!
# The problems that one round passes through

In block decoding, the error of a group is a block times a unit vector. A round replaces the unit vector by the monomials of a
point, then by a tensor product of short vectors, and then by a sparse vector again, for a matrix that is no longer uniform.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Filter

/-- The values at `v` of the monomials of degree at most `k`. -/
def monomialsOf (ι : Type) (k : ℕ) (v : ι → F2) (S : Small ι k) : F2 := ∏ x ∈ S.1, v x

/-- The tensor product of the `d` vectors `(1, s j)`. -/
def tensorOf (d : ℕ) (κ : Type) (s : Fin d → κ → F2) (x : Fin d → Option κ) : F2 := ∏ j, (x j).elim 1 (s j)

/-- Block decoding is polynomially hard when the table of each group is a polynomial with `t ^ e` coefficients, in `n log t`
variables. As in `BlockDecoding`, `t = 2 ^ s`, there are about `t ^ a` block rows, and `c` is small. -/
def PolynomialDecoding (a n e c : ℕ) : Prop :=
  ∀ᶠ l in atTop, Negligibly fun s ε => ∃ k, card (Small (Fin (n * s)) k) ≤ (2 ^ s) ^ e ∧
    HardSums (Fin ((2 ^ s) ^ (a + l))) (Fin ((2 ^ s) ^ (2 * c + 1))) (Fin ((2 ^ s) ^ (l + 2 * c + 1))) (Fin ((2 ^ s) ^ (l + c)))
      (monomialsOf (Fin (n * s)) k) ε

/-- Block decoding is hard for some random matrix that comes with a list of errors, each with at most `h` active blocks. The
list, which is indexed by `Y`, stands for the sampler of Definition 17.5. -/
def StructuredDecoding (Y M J B Q : Type) [Fintype Y] [Fintype M] [Fintype J] [Fintype B] [Fintype Q] (h : ℕ) (ε : ℝ) : Prop :=
  ∃ μ : Law ((J → Matrix M B F2) × (Y → J → Matrix B Q F2)),
    (∀ p ∈ μ.support, ∀ y, BlockSparse h (p.2 y)) ∧ SurvivesOpening ε μ dot

/-- Block decoding is polynomially hard for a structured matrix with `t ^ j` blocks, and any polynomial number of errors. -/
def StructuredBlocks (a j c : ℕ) : Prop :=
  ∀ m : ℕ, ∀ᶠ l in atTop, Negligibly fun s ε => ∀ (Y : Type) [Fintype Y], card Y ≤ (2 ^ s) ^ m →
    ∃ (J : Type) (_ : Fintype J), card J ≤ (2 ^ s) ^ j ∧
      StructuredDecoding Y (Fin ((2 ^ s) ^ (a + l))) J (Fin ((2 ^ s) ^ (l + 2 * c + 1))) (Fin ((2 ^ s) ^ (l + c)))
        ((2 ^ s) ^ (2 * c + 5)) ε

theorem StructuredDecoding.mono {Y M J B Q : Type} [Fintype Y] [Fintype M] [Fintype J] [Fintype B] [Fintype Q] {u u' : ℕ}
    {ε ε' : ℝ} (h : StructuredDecoding Y M J B Q u ε) (active : u ≤ u') (le : ε ≤ ε') : StructuredDecoding Y M J B Q u' ε' :=
  let ⟨μ, sparse, h⟩ := h
  ⟨μ, fun p hp y => (sparse p hp y).imp_right (.imp fun _ h => ⟨h.1.trans active, h.2⟩), h.mono le⟩

/-- An error is sparse if it is sparse in each group. -/
theorem BlockSparse.of_groups {Γ I B Q : Type} [Fintype Γ] [Fintype I] [Fintype B] [Fintype Q] {u : ℕ} {W : Γ → I → Matrix B Q F2}
    (sparse : ∀ i, BlockSparse u (W i)) : BlockSparse (card Γ * u) fun x : Γ × I => W x.1 x.2 := by
  classical
  choose clean A few zero using sparse
  exact ⟨fun x => clean _ _, Finset.univ.biUnion fun i => (A i).image (i, ·),
    Finset.card_biUnion_le_card_mul _ _ _ fun i _ => Finset.card_image_le.trans (few i),
    fun ⟨i, j⟩ h => zero i j (by simpa using h)⟩

end OneHardCode
