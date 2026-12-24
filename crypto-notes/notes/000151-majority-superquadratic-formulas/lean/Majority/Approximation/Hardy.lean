import Majority.Approximation.Networks
import Shared.LinearAlgebra.OperatorNorm

/-!
# The matrix of absolute values has bounded norm

We write |M| for `M.map abs`, the matrix of the absolute values of the entries.

This takes the place of Lemma 9.1 and Step 6 of the proof of Theorem 3.2. The paper bounds the norm of |Λ| for a whole
path by a weighted Hardy inequality. We prove such an inequality one edge at a time. What is carried along is that the
bound ‖|R|‖ ≤ 9 holds with a margin in the direction of the flow. A single edge has the margin 8, and connecting it to a
network with the margin 2 leaves the margin 2. This would fail for two large networks, which is why the formula is cut
into paths.
-/

namespace Majority.Approximation.Network
open Finset Matrix

variable {V W : Type} [Fintype V] [Fintype W] {N : Network V} {M : Network W} {κ κ' : ℝ}

/-- Whatever the network is connected to, |R| has norm at most 9, with `κ` to spare in the direction of the flow. -/
def HasMargin (N : Network V) (κ : ℝ) : Prop :=
  ∀ τ, |τ| ≤ 1 → ∀ x, 0 ≤ x → x ⬝ᵥ (N.load τ).map abs *ᵥ x + κ * (N.flow ⬝ᵥ x) ^ 2 ≤ 9 * (x ⬝ᵥ x)

theorem HasMargin.mono (h : N.HasMargin κ) (hκ : κ' ≤ κ) : N.HasMargin κ' :=
  fun τ hτ x hx => le_trans (by gcongr) (h τ hτ x hx)

theorem edge_hasMargin : edge.HasMargin 8 := by
  intro τ hτ x _
  have h := mul_le_mul_of_nonneg_right hτ (mul_self_nonneg (x ()))
  simp [dotProduct, mulVec, load_apply, edge]
  linarith

/-- Each of two connected networks sees a mixture of the load and the sign of the connection. The block between them has
rank one. -/
theorem absForm_connect (θ : Angle) (b : Bool) (τ : ℝ) (x : V → ℝ) (y : W → ℝ) :
    Sum.elim x y ⬝ᵥ ((N.connect M θ b).load τ).map abs *ᵥ Sum.elim x y =
      x ⬝ᵥ (N.load (θ.c ^ 2 * τ + θ.s ^ 2 * sign b)).map abs *ᵥ x +
      y ⬝ᵥ (M.load (θ.s ^ 2 * τ + θ.c ^ 2 * sign b)).map abs *ᵥ y +
      2 * |τ - sign b| * (θ.c * θ.s * (N.flow ⬝ᵥ x) * (M.flow ⬝ᵥ y)) := by
  have across (i : V) (j : W) {r : ℝ} (h : r = (τ - sign b) * (θ.c * θ.s * (N.flow i * M.flow j))) :
      |r| = |τ - sign b| * (θ.c * θ.s) * (N.flow i * M.flow j) := by
    rw [h, abs_mul, abs_of_nonneg (mul_nonneg (mul_pos θ.c_pos θ.s_pos).le (mul_nonneg (N.flow_nonneg i) (M.flow_nonneg j)))]
    ring
  have blocks : ((N.connect M θ b).load τ).map abs = fromBlocks
      ((N.load (θ.c ^ 2 * τ + θ.s ^ 2 * sign b)).map abs) ((|τ - sign b| * (θ.c * θ.s)) • vecMulVec N.flow M.flow)
      ((|τ - sign b| * (θ.c * θ.s)) • vecMulVec M.flow N.flow) ((M.load (θ.s ^ 2 * τ + θ.c ^ 2 * sign b)).map abs) := by
    ext (i | i) (j | j)
    · exact congrArg abs (by simp [load_apply, connect, connectMatrix, vecMulVec_apply]; ring)
    · exact across i j (by simp [load_apply, connect, connectMatrix, vecMulVec_apply]; ring)
    · exact (across j i (by simp [load_apply, connect, connectMatrix, vecMulVec_apply]; ring)).trans
        (congrArg _ (mul_comm _ _))
    · exact congrArg abs (by simp [load_apply, connect, connectMatrix, vecMulVec_apply]; ring)
  simp only [blocks, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, dotProduct_add,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x N.flow,
    dotProduct_comm y M.flow]
  ring

/-- The step of the Hardy inequality. It comes down to completing one square. -/
theorem HasMargin.connect (hN : N.HasMargin 2) (hM : M.HasMargin 8) (θ : Angle) (b : Bool) : (N.connect M θ b).HasMargin 2 := by
  intro τ hτ v hv
  obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = v := ⟨_, _, Sum.elim_comp_inl_inr v⟩
  have hx : 0 ≤ x := fun i => hv (.inl i)
  have hy : 0 ≤ y := fun i => hv (.inr i)
  have unit : |sign b| = 1 := by cases b <;> simp
  have mixture {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : |c ^ 2 * τ + s ^ 2 * sign b| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, unit, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sq_nonneg s)]
    linarith [mul_le_mul_of_nonneg_left hτ (sq_nonneg c)]
  have left := hN _ (mixture θ.unit) x hx
  have right := hM _ (mixture ((add_comm _ _).trans θ.unit)) y hy
  have across := mul_le_mul_of_nonneg_right (show |τ - sign b| ≤ 2 by linarith [abs_sub τ (sign b)])
    (mul_nonneg (mul_nonneg (mul_pos θ.c_pos θ.s_pos).le (dotProduct_nonneg_of_nonneg N.flow_nonneg hx))
      (dotProduct_nonneg_of_nonneg M.flow_nonneg hy))
  have square (A B : ℝ) : 4 * (θ.c * θ.s * A * B) + 2 * (θ.c * A + θ.s * B) ^ 2 ≤ 2 * A ^ 2 + 8 * B ^ 2 := by
    linarith [sq_nonneg (θ.s * A - 2 * θ.c * B), sq_nonneg (θ.s * B), congrArg (· * (2 * A ^ 2 + 8 * B ^ 2)) θ.unit]
  rw [absForm_connect]
  simp only [Network.connect, sumElim_dotProduct_sumElim, smul_dotProduct, smul_eq_mul]
  linarith [square (N.flow ⬝ᵥ x) (M.flow ⬝ᵥ y)]

/-- Closing the network with one more edge keeps the bound on the quadratic form. -/
theorem HasMargin.loop (h : N.HasMargin 2) (θ : Angle) (x : V ⊕ Unit → ℝ) (hx : 0 ≤ x) :
    x ⬝ᵥ (N.loop θ).map abs *ᵥ x ≤ 9 * (x ⬝ᵥ x) :=
  le_trans (le_add_of_nonneg_right (by positivity)) (h.connect edge_hasMargin θ false 1 abs_one.le x hx)

/-- **Step 6.** For the reflection of a closed network, the matrix of absolute values has norm at most 9. This matrix is
symmetric, and its quadratic form is largest on non-negative vectors. -/
theorem HasMargin.opNorm_loop_le (h : N.HasMargin 2) (θ : Angle) : ((N.loop θ).map abs).opNorm ≤ 9 := by
  have symm : ((N.loop θ).map abs).IsHermitian := isHermitian_iff_isSymm.2 ((isSymm_load _ 1).map abs)
  refine (symm.opNorm_le_iff_abs_re_le (by norm_num)).2 fun x => ?_
  rw [← l2Norm_norm, ← dotProduct_self_eq_l2Norm_sq]
  refine le_trans ?_ (h.loop θ _ fun i => norm_nonneg (x i))
  simp only [RCLike.re_to_real, star_trivial, dotProduct, mulVec, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans_eq ?_)
  simp only [map_apply, abs_mul, abs_abs, Real.norm_eq_abs]

/-- A detached network is as good as a single edge. -/
theorem HasMargin.detach (h : N.HasMargin 2) (θ : Angle) : (N.detach θ).HasMargin 8 := by
  intro τ hτ v hv
  obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = v := ⟨_, _, Sum.elim_comp_inl_inr v⟩
  have blocks : ((N.detach θ).load τ).map abs = fromBlocks ((N.loop θ).map abs) 0 0 ((edge.load τ).map abs) := by
    ext (i | i) (j | j) <;> simp [load_apply, Network.detach, edge]
  have flow : (N.detach θ).flow = Sum.elim (0 : V ⊕ Unit → ℝ) edge.flow := rfl
  simp only [blocks, flow, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, zero_mulVec,
    add_zero, zero_add, zero_dotProduct]
  linarith [h.loop θ x fun i => hv (.inl i), edge_hasMargin τ hτ y fun i => hv (.inr i)]

end Majority.Approximation.Network
