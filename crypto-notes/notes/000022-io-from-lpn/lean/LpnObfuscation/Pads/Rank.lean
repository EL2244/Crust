import Shared.LinearAlgebra.RankBlocks
import Shared.Complexity.Math.F2

/-! # Two bounds on rank -/

noncomputable section
namespace LpnObfuscation
open Complexity Finset Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k : ℕ}

/-- The number of ones is an upper bound on the rank. -/
theorem rank_le_card_ones (N : Matrix ι κ F2) : N.rank ≤ #{p : ι × κ | N p.1 p.2 = 1} := by
  classical
  refine (rank_le_card_of_row_eq_zero (image Prod.fst {p : ι × κ | N p.1 p.2 = 1}) fun i hi => ?_).trans card_image_le
  exact funext fun j => F2.ne_one_iff.1 fun one => hi (mem_image.2 ⟨(i, j), by simpa using one, rfl⟩)

/-- Any function of `h` matrices, applied entry by entry, is a multilinear polynomial in them. -/
theorem rank_entrywise_le {h : ℕ} {M : Fin h → Matrix ι κ F2} (rank : ∀ t, (M t).rank ≤ k) (φ : (Fin h → F2) → F2) :
    (of fun i j => φ (M · i j)).rank ≤ (k + 1) ^ h := by
  induction h with
  | zero =>
    exact rank_le_one_iff.2 ⟨fun _ => φ 0, 1, funext₂ fun i j =>
      (congrArg φ (Subsingleton.elim ..)).trans (mul_one _).symm⟩
  | succ h ih =>
    let low (v : Fin h → F2) := φ (Fin.cons 0 v)
    let slope (v : Fin h → F2) := φ (Fin.cons 0 v) + φ (Fin.cons 1 v)
    have expand : (of fun i j => φ (M · i j)) =
        (of fun i j => low (M ·.succ i j)) + (of fun i j => slope (M ·.succ i j)) ⊙ M 0 := Matrix.ext fun i j =>
      (congrArg φ (Fin.cons_self_tail _).symm).trans (F2.apply_eq (fun b => φ (Fin.cons b (M ·.succ i j))) (M 0 i j))
    have earlier := ih fun t => rank t.succ
    rw [expand, pow_succ, mul_add_one, add_comm (_ * k)]
    grw [rank_add_le, rank_hadamard_le, earlier low, earlier slope, rank 0]

end LpnObfuscation
