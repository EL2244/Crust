import ThreeQueryLCC.Guess.Balance
import ThreeQueryLCC.Guess.Measurement
import ThreeQueryLCC.Quadratic.Basic

/-!
# The count (Step 4 of Lemma 9.2)

Let `G` use a register `U` to apply `κ x`. At a stall, `U` is of no help in the least-squares problem. In particular,
the cutoff cannot be improved by adding a small multiple of `G` applied to a band of scales. The descending transitions
are what that would gain, so they are bounded by the penalty that it would incur.

In the penalty, the state of `U` meets `G` from the left. Because the blocks of `G` are symmetric, it applies `κ x` all
the same, and the penalty is the mean of `‖κ x ψ y‖²` over the guess `y`. No other step uses the symmetry.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset Real

variable {A U E X : Type} [Fintype A] [Fintype U] {κ : X → Matrix A A ℝ} (G : Realization κ U) {η : ℝ}

/-- The block matrix `G`, as an operator on the registers `A` and `U`. -/
def operator : Matrix (A × U) (A × U) ℝ := of fun p q => G.block p.1 q.1 p.2 q.2

theorem operator_mulVec (x : X) (v : A → ℝ) (p) : (operator G *ᵥ tensor v (G.state x)) p = G.image x v p.1 p.2 := by
  simp [operator, tensor, Realization.image, mulVec, dotProduct, Fintype.sum_prod_type, mul_sum, mul_left_comm]

theorem operator_applies (x : X) (v v' : A → ℝ) :
    tensor v (G.state x) ⬝ᵥ operator G *ᵥ tensor v' (G.state x) = v ⬝ᵥ κ x *ᵥ v' := by
  have mean (a) : G.state x ⬝ᵥ G.image x v' a = (κ x *ᵥ v') a := by
    simp only [Realization.image, dotProduct_sum, dotProduct_smul, G.entry]
    exact dotProduct_comm _ _
  simp only [dotProduct, operator_mulVec, ← mean, Fintype.sum_prod_type, tensor, mul_sum, mul_assoc]

variable [Fintype E] [Fintype X] {ψ : X → A → ℝ} {Φ : Matrix E X ℝ} (noise : ∀ x v, G.noise x v ≤ η ^ 2 * (v ⬝ᵥ v))
  (hκ : ∀ x v, κ x *ᵥ v ⬝ᵥ κ x *ᵥ v ≤ v ⬝ᵥ v) (hη : η ^ 2 ≤ 1)

include noise hκ hη in
/-- `G` is bounded when the state of `U` meets it from the right. -/
theorem frob_act_le (M : Matrix (A × E) X ℝ) : ‖act (operator G) (interpose G.state M)‖² ≤ 2 * ‖M‖² := by
  rw [frob, frob, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_first_two, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun e _ => ?_
  let v (a : A) := M (a, e) x
  have entry (q : A × U) : act (operator G) (interpose G.state M) (q.1, q.2, e) x = G.image x v q.1 q.2 :=
    operator_mulVec G x v q
  simp only [entry]
  rw [Fintype.sum_prod_type]
  show ∑ a, G.image x v a ⬝ᵥ G.image x v a ≤ 2 * (v ⬝ᵥ v)
  linarith [sub_le_iff_le_add.1 (noise x v), hκ x v, mul_le_of_le_one_left (dotProduct_self_nonneg v) hη]

variable (κ Φ) in
/-- The penalty of `Y`, with `κ x` applied to the register `A` whenever `E` is in state `x`. -/
def quality (Y : Matrix (A × E) (A × E) ℝ) : ℝ := ∑ x, ∑ a, ∑ h, (tensor (κ x a) (Φᵀ x) ᵥ* Y) h ^ 2

variable [DecidableEq A] [DecidableEq U]

include noise in
/-- Since its blocks are symmetric, `G` applies `κ x` also when the state of `U` meets it from the left. -/
theorem penalty_act_le (Y : Matrix (A × E) (A × E) ℝ) :
    ‖onRight A (adjoin G.state Φ)ᵀ * act (operator G) (lift U Y)‖² ≤ quality κ Φ Y + η ^ 2 * ‖onRight A Φᵀ * Y‖² := by
  let v (x : X) (h : A × E) (a : A) := (onRight A Φᵀ * Y) (a, x) h
  have entry (a x q) : (onRight A (adjoin G.state Φ)ᵀ * act (operator G) (lift U Y)) (a, x) q =
      G.image x (v x (q.1, q.2.2)) a q.2.1 := by
    have transposed (p : U × E) :
        act (operator G) (lift U Y) (a, p) q = ∑ a', G.block a a' q.2.1 p.1 * Y (a', p.2) (q.1, q.2.2) := by
      simp [act_apply, operator, lift, Fintype.sum_prod_type, (G.symm a _).apply q.2.1 p.1]
    simp only [onRight_mul_apply, transposed, mul_sum, Realization.image, Finset.sum_apply]
    refine sum_comm.trans (sum_congr rfl fun a' _ => ?_)
    simp only [v, onRight_mul_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, sum_mul_sum,
      Fintype.sum_prod_type_right, transpose_apply, adjoin_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have applied (x a h) : (tensor (κ x a) (Φᵀ x) ᵥ* Y) h = (κ x *ᵥ v x h) a := by
    simp only [v, onRight_mul_apply, vecMul, mulVec, dotProduct, tensor, Fintype.sum_prod_type, mul_sum, mul_assoc]
  calc _ = ∑ h, ∑ x, ∑ a, G.image x (v x h) a ⬝ᵥ G.image x (v x h) a := by
        rw [frob, sum_middle]
        refine sum_congr rfl fun h _ => sum_comm.trans ?_
        simp only [Fintype.sum_prod_type_right, entry, dotProduct]
    _ ≤ ∑ h, ∑ x, (κ x *ᵥ v x h ⬝ᵥ κ x *ᵥ v x h + η ^ 2 * (v x h ⬝ᵥ v x h)) :=
        sum_le_sum fun h _ => sum_le_sum fun x _ => sub_le_iff_le_add'.1 (noise x _)
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum]
        congr 1
        · simp only [quality, applied, sq]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
        · exact congrArg _ (sum_congr rfl fun h _ =>
            (Fintype.sum_prod_type_right fun p : A × X => v p.2 h p.1 * v p.2 h p.1).symm)

variable [DecidableEq E]

variable (κ ψ Φ) in
/-- The mean of `‖κ x ψ y‖²`, where `y` is the outcome of measuring the register `E` in state `x`. -/
def guessQuality : ℝ := ∑ x, ∑ y, κ x *ᵥ ψ y ⬝ᵥ κ x *ᵥ ψ y * outcome Φ (Φᵀ x) y

theorem hasIntegral_quality : HasIntegral (fun s => quality κ Φ (cutoff ψ Φ s) / s) (guessQuality κ ψ Φ) :=
  (HasIntegral.sum fun x => .sum fun a => hasIntegral_cutoff Φ ψ (κ x a) (Φᵀ x)).congr
    (fun s _ => by simp only [quality, sum_div])
    (sum_congr rfl fun x _ => sum_comm.trans (by simp only [← sum_mul, sq]; rfl))

include noise hκ hη

/-- The cutoff at the scale `s'` is not much improved by adding `η G (cutoff (2 s) - cutoff s)`. -/
theorem descent_le {s s' : ℝ} (hs : 0 < s) (hs' : s ≤ s') :
    let penalty (s : ℝ) := quality κ Φ (cutoff ψ Φ s) / s + 2 * η ^ 2 * saving ψ Φ s
    2 * η * descent ψ κ Φ s s' ≤
      gain ψ G.state Φ s' + 2 * η ^ 2 * (saving ψ Φ s + saving ψ Φ s') + (8 * penalty (2 * s) + 4 * penalty s) := by
  intro penalty
  have pos := hs.trans_le hs'
  let P := onRight A (adjoin G.state Φ)ᵀ
  let Y := lift U (cutoff ψ Φ s')
  let Z (s : ℝ) := act (operator G) (lift U (cutoff ψ Φ s))
  let δ := act (operator G) (interpose G.state (path ψ Φ (2 * s) - path ψ Φ s))
  have expand : cost ψ (adjoin G.state Φ) s' (Y + η • (Z (2 * s) - Z s)) =
      minCost ψ Φ s' - 2 * η * descent ψ κ Φ s s' + η ^ 2 * ‖δ‖² +
        (2 * η * ⟪P * Y, P * (Z (2 * s) - Z s)⟫ + η ^ 2 * ‖P * (Z (2 * s) - Z s)‖²) / s' := by
    have moved : (Z (2 * s) - Z s) * interpose G.state (adjoin ψ Φ) = δ := by
      simp only [Z, δ, Matrix.sub_mul, act_mul, lift_mul_interpose, map_sub, path]
    rw [cost, adjoin_adjoin, Matrix.add_mul, Matrix.smul_mul, moved, lift_mul_interpose, ← sub_sub,
      ← map_sub (interpose G.state), frob_sub_smul_self, frob_interpose G.unit, frob_interpose_act (operator_applies G),
      Matrix.mul_add, Matrix.mul_smul, frob_add_smul_self, penalty_lift G.unit, minCost, cost, descent]
    simp only [path, P]
    ring
  have hZ {s : ℝ} (hs : 0 < s) : ‖P * Z s‖² / s ≤ penalty s := by
    refine (div_le_div_of_nonneg_right (penalty_act_le G noise _) hs.le).trans ?_
    rw [add_div, mul_div_assoc]
    simp only [penalty]
    linarith [mul_le_mul_of_nonneg_left (le_saving ψ Φ hs).2 (sq_nonneg η)]
  have hY : ‖P * Y‖² / s' ≤ 2 * saving ψ Φ s' := by
    rw [penalty_lift G.unit]
    exact (le_saving ψ Φ pos).2
  have hδ : ‖δ‖² ≤ 2 * saving ψ Φ s := (frob_act_le G noise hκ hη _).trans (by linarith [(le_saving ψ Φ hs).1])
  have band : ‖P * (Z (2 * s) - Z s)‖² / s' ≤ 4 * (‖P * Z (2 * s)‖² / (2 * s)) + 2 * (‖P * Z s‖² / s) := by
    refine (div_le_div_of_nonneg_left (frob_self_nonneg _) hs hs').trans ?_
    rw [Matrix.mul_sub]
    exact (div_le_div_of_nonneg_right (frob_sub_self_le _ _) hs.le).trans_eq (by ring)
  have cross : (2 * η * ⟪P * Y, P * (Z (2 * s) - Z s)⟫ + η ^ 2 * ‖P * (Z (2 * s) - Z s)‖²) / s' ≤
      η ^ 2 * (‖P * Y‖² / s') + 2 * (‖P * (Z (2 * s) - Z s)‖² / s') := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ pos.le
    linarith [two_mul_frob_le (P * Y) (P * (Z (2 * s) - Z s)) η,
      mul_le_of_le_one_left (frob_self_nonneg (P * (Z (2 * s) - Z s))) hη]
  have optimal := (le_add_of_nonneg_right (frob_self_nonneg _)).trans ((minCost_add_le ψ _ pos _).trans expand.le)
  rw [gain]
  linarith [hZ hs, hZ (mul_pos two_pos hs), mul_le_mul_of_nonneg_left hY (sq_nonneg η),
    mul_le_mul_of_nonneg_left hδ (sq_nonneg η)]

/-- **The count.** At a stall, the descending transitions are bounded by the quality of the guess. -/
theorem count (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (hΦ : ‖Φ‖² = 1) (stall : condMutualInfo ψ G.state Φ ≤ η ^ 2) :
    ∃ bound I, HasIntegral bound I ∧ (∀ s > 0, 2 * η * (descent ψ κ Φ s s + descent ψ κ Φ s (2 * s)) ≤ bound s) ∧
      I ≤ 24 * guessQuality κ ψ Φ + 56 * η ^ 2 * log 2 + 2 * η ^ 2 := by
  have gains := hasIntegral_gain hψ G.unit hΦ
  have savings := hasIntegral_saving hψ hΦ
  have penalty := (hasIntegral_quality (κ := κ) (ψ := ψ) (Φ := Φ)).add (savings.const_mul (2 * η ^ 2))
  have each {c : ℝ} (hc : 0 < c) :=
    ((gains.rescale hc).add ((savings.add (savings.rescale hc)).const_mul (2 * η ^ 2))).add
    (((penalty.rescale two_pos).const_mul 8).add (penalty.const_mul 4))
  refine ⟨_, _, (each one_pos).add (each two_pos), fun s hs => ?_, by linarith⟩
  rw [mul_add, one_mul]
  exact add_le_add (descent_le G noise hκ hη hs le_rfl) (descent_le G noise hκ hη hs (by linarith))

end ThreeQueryLCC.Guess
