import RigidMatrices.RankCode.Code

/-!
# Laying out many matrices for the two tests

To show that many matrices of order `N` are zero, we make them the blocks of a few banded matrices. The membership test
and the norm test together then inspect fewer blocks than we started with.
-/

noncomputable section

namespace RigidMatrices.RankCode.Grid

variable {N : ℕ} {L : Type} [Field L] (G : Grid)

/-- The slots for matrices: a codeword, a block row, and a block diagonal. -/
abbrev Slot : Type := Fin (2 ^ G.depth) × Fin (G.rows - G.band) × Fin (G.band - 1)

/-- The `t`-th banded matrix, when the slots hold the matrices `y`. -/
def layout (y : G.Slot → Square N L) (t : ℕ) : Matrix ℕ ℕ L := ofBlocks fun a b =>
  if h : t < 2 ^ G.depth ∧ a < G.rows - G.band ∧ a < b ∧ b < a + G.band
  then y (⟨t, h.1⟩, ⟨a, h.2.1⟩, ⟨b - a - 1, by omega⟩) else 0

theorem layout_zero : (G.layout fun _ => (0 : Square N L)) = fun _ => 0 := by
  funext t
  simp only [layout, dite_eq_ite, ite_self, ofBlocks_zero]

/-- The number of blocks that the membership tests inspect, plus twice the number that the norm test inspects. -/
def inspected : ℕ := 2 ^ G.depth * ((G.rows - 3 * G.band) * G.band) + 16 * G.band * (16 * G.band * 2)

/-- **The tests can inspect fewer blocks than there are slots.** With `β²` block rows and a band of `β` blocks, the
membership test saves about `β²` blocks for each codeword. The norm test counts for `512 β²`, so `2 ^ 10` codewords are
enough. -/
theorem exists_saving : ∃ G : Grid, G.inspected < Fintype.card G.Slot := by
  obtain ⟨β, large⟩ : ∃ β : ℕ, 40 * 2 ^ 20 ≤ β := ⟨_, le_rfl⟩
  have square := Nat.mul_le_mul_right β large
  refine ⟨⟨10, β, β * β, by omega, by omega⟩, ?_⟩
  simp only [inspected, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨d, hd⟩ : ∃ d, β * β = 3 * β + d := ⟨β * β - 3 * β, by omega⟩
  have : (β * β - β) * β = d * β + 2 * (β * β) := by rw [show β * β - β = d + 2 * β by omega]; ring
  rw [Nat.mul_sub_one, this, show β * β - 3 * β = d by omega, show 16 * β * (16 * β * 2) = 512 * (β * β) by ring]
  omega

end RigidMatrices.RankCode.Grid
