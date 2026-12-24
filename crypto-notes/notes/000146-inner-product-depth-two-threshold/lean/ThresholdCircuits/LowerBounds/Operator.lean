import ThresholdCircuits.Polynomial.Statement
import ThresholdCircuits.LowerBounds.LowRank
import Shared.LinearAlgebra.OperatorNormBounds
import Shared.LinearAlgebra.RankBlocks

/-!
# The operator of a matrix

A matrix `M` becomes an operator on two wires, which passes `(x, y)` through and applies the block `M x y`. If `M` has
low rank, this operator has low Schmidt rank. If `M` is sparse, or has blocks of small rank, the operator has small
rank.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Matrix Kronecker

section
variable {ι α β : Type} [DecidableEq β] (e : ι ≃ α × β) (M M' : β → Matrix α α ℂ)

/-- Split the index into two parts by `e`, keep the second part `b`, and apply `M b` to the first. -/
def fibrewise : Matrix ι ι ℂ := (blockDiagonal M).submatrix e e

theorem fibrewise_apply (i j : ι) :
    fibrewise e M i j = if (e i).2 = (e j).2 then M (e i).2 (e i).1 (e j).1 else 0 := blockDiagonal_apply _ _ _

variable [Fintype ι] [Fintype α] [Fintype β]

theorem fibrewise_mul : fibrewise e M * fibrewise e M' = fibrewise e fun b => M b * M' b := by
  simp only [fibrewise, submatrix_mul_equiv, blockDiagonal_mul]

theorem opNorm_fibrewise_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ b, (M b).opNorm ≤ c) : (fibrewise e M).opNorm ≤ c :=
  (opNorm_submatrix_equiv _ e e).trans_le (opNorm_blockDiagonal_le hc h)

theorem rank_fibrewise_sub : (fibrewise e M - fibrewise e M').rank = ∑ b, (M b - M' b).rank := by
  rw [← rank_blockDiagonal, ← rank_submatrix _ e e, ← Pi.sub_def, blockDiagonal_sub]
  rfl

end

/-- Schmidt ranks multiply when operators are composed. -/
theorem schmidt_mul {α β : Type} [Fintype α] [Fintype β] {S S' : Matrix (α × β) (α × β) ℂ} {r r' : ℕ} :
    SchmidtRankAtMost S r → SchmidtRankAtMost S' r' → SchmidtRankAtMost (S * S') (r * r') := by
  rintro ⟨a, b, eq⟩ ⟨a', b', eq'⟩
  have e : Fin r × Fin r' ≃ Fin (r * r') := finProdFinEquiv
  obtain rfl : S = ∑ s, a s ⊗ₖ b s := by ext i j; simp [eq, Matrix.sum_apply]
  obtain rfl : S' = ∑ s, a' s ⊗ₖ b' s := by ext i j; simp [eq', Matrix.sum_apply]
  refine ⟨fun s => a (e.symm s).1 * a' (e.symm s).2, fun s => b (e.symm s).1 * b' (e.symm s).2, fun i j => ?_⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  simp only [← mul_kronecker_mul, Matrix.sum_apply, kroneckerMap_apply, Equiv.symm_apply_apply]

variable {n k : ℕ}

/-- A matrix whose entries are blocks of size `2 ^ k`. -/
abbrev Blocks (n k : ℕ) : Type := Bits n → Bits n → Matrix (Bits k) (Bits k) ℂ

/-- An operator on the two wires. -/
abbrev Operator (n k : ℕ) : Type := Matrix (TwoWires n k) (TwoWires n k) ℂ

/-- The index within a block, and the rest. -/
def blockPart (n k : ℕ) : TwoWires n k ≃ Bits k × (Bits n × Bits n) :=
  ⟨fun i => (i.1.2, i.1.1, i.2), fun p => ((p.2.1, p.1), p.2.2), fun _ => rfl, fun _ => rfl⟩

/-- The string on the upper wire, and the rest. -/
def upperPart (n k : ℕ) : TwoWires n k ≃ Bits n × (Bits n × Bits k) :=
  ⟨fun i => (i.1.1, i.2, i.1.2), fun p => ((p.1, p.2.2), p.2.1), fun _ => rfl, fun _ => rfl⟩

/-- The string on the lower wire, and the rest. -/
def lowerPart (n k : ℕ) : TwoWires n k ≃ Bits n × (Bits n × Bits k) := .prodComm _ _

/-- The operator of the matrix `M`. -/
def operator (M : Blocks n k) : Operator n k := fibrewise (blockPart n k) fun p => M p.1 p.2

/-- A change of basis on the upper wire. -/
def onUpper (k : ℕ) (K : Matrix (Bits n) (Bits n) ℂ) : Operator n k := fibrewise (upperPart n k) fun _ => K

/-- A change of basis on the lower wire. -/
def onLower (k : ℕ) (K : Matrix (Bits n) (Bits n) ℂ) : Operator n k := fibrewise (lowerPart n k) fun _ => K

/-- Low rank keeps the wires apart. -/
theorem schmidt_operator {M : Blocks n k} {R : ℕ} (h : LowRank ℂ M R) : SchmidtRankAtMost (operator M) R := by
  obtain ⟨a, b, eq⟩ := h.exists_fin
  refine ⟨fun s => .of fun p q => if p.1 = q.1 then a s p.1 p.2 q.2 else 0, fun s => diagonal (b s), fun i j => ?_⟩
  by_cases h : i.1.1 = j.1.1 <;> by_cases h' : i.2 = j.2 <;>
    simp [operator, fibrewise_apply, blockPart, eq, Matrix.sum_apply, h, h', mul_comm]

theorem schmidt_onUpper (K : Matrix (Bits n) (Bits n) ℂ) : SchmidtRankAtMost (onUpper k K) 1 := by
  refine ⟨fun _ => .of fun p q => if p.2 = q.2 then K p.1 q.1 else 0, fun _ => .of fun p q => if p = q then 1 else 0,
    fun i j => ?_⟩
  by_cases h : i.1.2 = j.1.2 <;> by_cases h' : i.2 = j.2 <;> simp [onUpper, fibrewise_apply, upperPart, h, h']

theorem schmidt_onLower (K : Matrix (Bits n) (Bits n) ℂ) : SchmidtRankAtMost (onLower k K) 1 := by
  refine ⟨fun _ => .of fun p q => if p = q then 1 else 0, fun _ => K, fun i j => ?_⟩
  by_cases h : i.1 = j.1 <;> simp [onLower, fibrewise_apply, lowerPart, h]

end ThresholdCircuits.LowerBounds
