import Shared.Algebra.Codes.Basic
import WorstCaseCodes.Decoder

/-!
# A generator matrix with `n / 2` rows

The solver has `⌊n / 2⌋` unknowns, and a self-orthogonal code has at most that dimension (Section 3.1). Gaussian elimination
turns any generator matrix into one with exactly `⌊n / 2⌋` rows, some of which may be redundant. The paper extends the
coefficients of a sum by uniform bits for the unknowns that are left over. Here they are supplied by the projection
`padding` onto a complement of the column space.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography LinearCode Matrix

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) F2)

/-- If the rank allows it, one can find `n / 2` vectors whose span contains all columns of a matrix. -/
theorem exists_spanning_half :
    ∃ X : ∀ G : Σ n, Matrix (Fin n) (Fin n) F2, Matrix (Fin G.1) (Fin (G.1 / 2)) F2,
      PTime enc X ∧ ∀ G, G.2.rank ≤ G.1 / 2 → ∃ Y : Matrix (Fin (G.1 / 2)) (Fin G.1) F2, X G * Y = G.2 := by
  obtain ⟨X, Y, hX, -, product⟩ := PTime.exists_factorization (e := enc)
    (A := fun G : Σ n, Matrix (Fin n) (Fin n) F2 => if G.2.rank ≤ G.1 / 2 then G.2 else 0) (μ := fun G => Fin (G.1 / 2))
    (by polytime) (by polytime) (by polytime) (by polytime) fun G => by split_ifs <;> simp [*]
  exact ⟨X, hX, fun G low => ⟨Y G, (product G).trans (ite_eq_left low)⟩⟩

/-- A generator matrix of the same code, with `n / 2` rows. -/
def basis : Matrix (Fin (n / 2)) (Fin n) F2 := genInverse (exists_spanning_half.choose ⟨n, G⟩) * G

/-- The projection onto a complement of the span of the columns of `basis G`. -/
def padding : Matrix (Fin (n / 2)) (Fin (n / 2)) F2 := 1 - basis G * genInverse (basis G)

variable {G}

/-- `G Gᵀ = 0` implies `k₀ ≤ k`. -/
theorem SelfOrthogonal.rank_le_half (self : SelfOrthogonal (ofGenerator G)) : G.rank ≤ n / 2 := by
  have zero : G * Gᵀ = 0 := Matrix.ext fun i j => self _ (row_mem_ofGenerator G i) _ (row_mem_ofGenerator G j)
  have sylvester := rank_add_rank_le_card_of_mul_eq_zero zero
  rw [rank_transpose, Fintype.card_fin] at sylvester
  omega

theorem presents_basis (self : SelfOrthogonal (ofGenerator G)) : Presents (basis G) (padding G) (ofGenerator G) := by
  have pad (s) : s ᵥ* padding G = s - s ᵥ* basis G ᵥ* genInverse (basis G) := by
    rw [padding, vecMul_sub, vecMul_one, vecMul_vecMul]
  refine ⟨fun s => mem_ofGenerator.2 ⟨_, vecMul_vecMul ..⟩, fun c mem => ?_, fun s zero => by simp [pad, zero]⟩
  obtain ⟨t, rfl⟩ := mem_ofGenerator.1 mem
  have spans : _ * basis G = G := mul_genInverse _ (exists_spanning_half.choose_spec.2 ⟨n, G⟩ self.rank_le_half)
  have message := vecMul_genInverse (basis G) (b := t ᵥ* G) ⟨_, (vecMul_vecMul ..).trans (congrArg _ spans)⟩
  exact ⟨_, message, by rw [pad, message, sub_self]⟩

section Time
variable {α : Type} {e : α → Tree} {n : α → ℕ} {G : ∀ a, Matrix (Fin (n a)) (Fin (n a)) F2}

@[ptime] theorem ptime_basis (hn : PTime e n) (hG : PTime e G) : PTime e fun a => basis (G a) := by
  have hX := exists_spanning_half.choose_spec.1.pull (fun a => ⟨n a, G a⟩) (PTree.node hn hG)
  unfold basis
  polytime

@[ptime] theorem ptime_padding (hn : PTime e n) (hG : PTime e G) : PTime e fun a => padding (G a) := by
  unfold padding
  polytime

end Time
end WorstCaseCodes
