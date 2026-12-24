import PartitionRank.Halving.Family
import PartitionRank.Taylor.Derivatives
import Shared.Algebra.MvPolynomial.Derivative
import Shared.LinearAlgebra.RankBlocks

/-!
# The enlarged system (Lemma 6.3)

To `F = 0` we add the equations that were solved during the construction. Differentiating the larger system still
recovers `F`, and its Jacobian is block triangular.
-/

noncomputable section

namespace PartitionRank

open Function Finset Matrix MvPolynomial

variable {K : Type} [Field K] {d : ℕ} {σ : Type} [Fintype σ]

theorem sum_rank_le_of_blockTriangular (J : Matrix (Fin d × σ) (Fin d × σ) K) (h : J.BlockTriangular Prod.fst) :
    ∑ i, (J.submatrix (i, ·) (i, ·)).rank ≤ J.rank := by
  induction d with
  | zero => simp
  | succ d ih =>
    let first (a : σ) : Fin (d + 1) × σ := (0, a)
    let rest (x : Fin d × σ) : Fin (d + 1) × σ := (x.1.succ, x.2)
    have blocks : J.submatrix (Sum.elim first rest) (Sum.elim first rest) =
        fromBlocks (J.submatrix first first) (J.submatrix first rest) 0 (J.submatrix rest rest) := by
      ext (x | x) (y | y)
      exacts [rfl, rfl, h x.1.succ_pos, rfl]
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ (blocks ▸ J.rank_submatrix_le (Sum.elim first rest) (Sum.elim first rest))
    exact (Nat.add_le_add_left (ih (J.submatrix rest rest) fun _ _ lt => h (Fin.succ_lt_succ_iff.2 lt)) _).trans
      (rank_add_rank_le_rank_fromBlocks_zero₂₁ ..)

namespace Tensor

variable [DecidableEq σ] (F : Tensor K d σ) (u p : Fin d → σ → K)

/-- The polynomial map `G_u(x) = (F(u_{<i}, x_{≥i}))_i`. -/
def enlarged (c : Fin d × σ) : MvPolynomial (Fin d × σ) K := F.eval (splice c.1 u fun j a => X (j, a)) c.2

theorem aeval_enlarged {A : Type} [CommRing A] [Algebra K A] (z : Fin d × σ → A) (c : Fin d × σ) :
    aeval z (F.enlarged u c) = F.eval (splice c.1 u (curry z)) c.2 := by
  simp only [enlarged, map_eval, map_splice, aeval_X]
  rfl

/-- **Lemma 6.3(a).** `F` is a restriction of the `d`-th derivative of the enlarged system, at any point. -/
theorem isRestriction_derivative [NeZero d] : Map.IsRestriction F (derivative (Fin d) (F.enlarged u) (uncurry p)) := by
  let embed (j : Fin d) : (σ → K) →ₗ[K] Fin d × σ → K := .pi fun c => if c.1 = j then .proj c.2 else 0
  refine ⟨.pi fun w => .proj (0, w), embed, MultilinearMap.ext fun y => _root_.funext fun w => ?_⟩
  have moves (j a) : motion (fun i => embed i (y i)) (j, a) = y j a • Jet.e j := by
    rw [motion, Fintype.sum_eq_single j fun i hi => by simp [embed, hi.symm]]
    simp [embed]
  show _ = Jet.coeff univ (aeval _ (F.enlarged u (0, w)))
  rw [← eval_eq_apply]
  simp [aeval_enlarged, eval, splice, moves, add_comm (algebraMap K _ _), Jet.coeff_prod_linear]

theorem pderiv_eval {τ : Type} (t : τ) (x : Fin d → σ → MvPolynomial τ K) (w : σ) :
    pderiv t (F.eval x w) = ∑ l, (F.slice l x *ᵥ fun b => pderiv t (x l b)) w := by
  simp only [slice_mulVec, eval_update]
  rw [sum_comm]
  simp only [eval, map_sum, Derivation.map_smul, pderiv_prod, smul_sum, smul_mul_assoc]

theorem jacobian_enlarged (i j : Fin d) (w a : σ) :
    jacobian (F.enlarged u) (uncurry p) (i, w) (j, a) = if j < i then 0 else F.slice j (splice i u p) w a := by
  have entry (l b) : pderiv (j, a) (splice i u (fun j a => (X (j, a) : MvPolynomial _ K)) l b) =
      if l = j then if b = a then if j < i then 0 else 1 else 0 else 0 := by
    by_cases h : l < i <;> simp [splice, h, pderiv_X_eq_ite, MvPolynomial.algebraMap_eq] <;> grind
  have value := congrFun₂ (F.slice_map (aeval (uncurry p)) j (splice i u fun j a => X (j, a))) w a
  simp only [map_splice, aeval_X] at value
  show MvPolynomial.eval _ (pderiv (j, a) (F.eval _ w)) = _
  simp only [pderiv_eval, entry, mulVec, dotProduct]
  by_cases h : j < i
  · simp [h]
  · simpa [h, aeval_eq_eval] using value

/-- **Lemma 6.3(b).** The rank of the Jacobian is at least the total rank of the linear systems. -/
theorem sum_rank_system_le : ∑ i, (F.system i u p).rank ≤ (jacobian (F.enlarged u) (uncurry p)).rank := by
  refine le_of_eq_of_le (sum_congr rfl fun i _ => congrArg rank ?_)
    (sum_rank_le_of_blockTriangular _ fun _ _ h => (F.jacobian_enlarged ..).trans (ite_eq_left h))
  ext w a
  exact ((F.jacobian_enlarged ..).trans (ite_eq_right (lt_irrefl i))).symm

end Tensor

end PartitionRank
