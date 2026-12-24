import ThreeQueryLCC.Guess.Spectrum
import ThreeQueryLCC.Quadratic.Tensor

/-!
# Registers

Bookkeeping for tensor products. An ensemble on a register `E` is a matrix `Φ` whose columns are indexed by `x`. Beside
it we put a register `A` that holds `ψ x`, and later a register `W` between the two.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset
open scoped Kronecker

variable {A W E E' E'' K X : Type}

/-! ## Two registers -/

/-- The ensemble `ψ x ⊗ Φ x`. -/
def adjoin (ψ : X → A → ℝ) : Matrix E X ℝ →ₗ[ℝ] Matrix (A × E) X ℝ where
  toFun Φ := of fun p x => ψ x p.1 * Φ p.2 x
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem adjoin_apply (ψ : X → A → ℝ) (Φ : Matrix E X ℝ) (p : A × E) (x : X) : adjoin ψ Φ p x = ψ x p.1 * Φ p.2 x := rfl

theorem frob_adjoin [Fintype A] [Fintype E] [Fintype X] {ψ : X → A → ℝ} (hψ : ∀ x, ψ x ⬝ᵥ ψ x = 1) (Φ : Matrix E X ℝ) :
    ‖adjoin ψ Φ‖² = ‖Φ‖² :=
  sum_congr rfl fun x _ => (tensor_dotProduct (ψ x) (ψ x) (Φᵀ x) (Φᵀ x)).trans (by rw [hψ, one_mul]; rfl)

variable (A) in
/-- The operator `Id ⊗ P`. -/
def onRight [DecidableEq A] : Matrix E' E ℝ →ₗ[ℝ] Matrix (A × E') (A × E) ℝ := kroneckerBilinear (1 : Matrix A A ℝ)

section

variable [DecidableEq A]

theorem onRight_eq (P : Matrix E' E ℝ) : onRight A P = (1 : Matrix A A ℝ) ⊗ₖ P := rfl

theorem onRight_apply (P : Matrix E' E ℝ) (p q) : onRight A P p q = if p.1 = q.1 then P p.2 q.2 else 0 := by
  simp [onRight_eq, Matrix.one_apply]

theorem onRight_transpose (P : Matrix E' E ℝ) : (onRight A P)ᵀ = onRight A Pᵀ := by
  simp only [onRight_eq, ← kroneckerMap_transpose, transpose_one]

variable [Fintype A] [Fintype E]

theorem onRight_mul_apply (P : Matrix E' E ℝ) (M : Matrix (A × E) K ℝ) (p k) :
    (onRight A P * M) p k = ∑ e, P p.2 e * M (p.1, e) k := by
  simp [Matrix.mul_apply, onRight_apply, Fintype.sum_prod_type_right]

theorem onRight_mul_onRight (P : Matrix E' E ℝ) (Q : Matrix E E'' ℝ) :
    onRight A P * onRight A Q = onRight A (P * Q) := by
  simp only [onRight_eq, ← mul_kronecker_mul, Matrix.one_mul]

theorem onRight_mul_adjoin (P : Matrix E' E ℝ) (ψ : X → A → ℝ) (Φ : Matrix E X ℝ) :
    onRight A P * adjoin ψ Φ = adjoin ψ (P * Φ) := by
  ext
  rw [onRight_mul_apply]
  simp only [adjoin_apply, Matrix.mul_apply, mul_sum, mul_left_comm]

end

/-- The form `∑ x, ⟨M x, (κ x ⊗ Id) N x⟩` on ensembles of two registers. -/
def effect [Fintype A] [Fintype E] [Fintype X] (κ : X → Matrix A A ℝ) (M N : Matrix (A × E) X ℝ) : ℝ :=
  ∑ x, ∑ e, (fun a => M (a, e) x) ⬝ᵥ κ x *ᵥ fun a => N (a, e) x

/-- An operator on `E` commutes with `κ x`. -/
theorem effect_onRight [Fintype A] [DecidableEq A] [Fintype E] [Fintype X] (κ : X → Matrix A A ℝ) (P : Matrix E E ℝ)
    (M N : Matrix (A × E) X ℝ) : effect κ (onRight A P * M) N = effect κ M (onRight A Pᵀ * N) := by
  have slice (P : Matrix E E ℝ) (M : Matrix (A × E) X ℝ) (e x) :
      (fun a => (onRight A P * M) (a, e) x) = ∑ e', P e e' • fun a => M (a, e') x := by
    ext
    simp [onRight_mul_apply]
  simp only [effect, slice, sum_dotProduct, smul_dotProduct, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul]
  exact sum_congr rfl fun _ _ => sum_comm

/-! ## A third register in the middle -/

/-- Insert `w x` between the two registers of each state. -/
def interpose (w : X → W → ℝ) : Matrix (A × E) X ℝ →ₗ[ℝ] Matrix (A × W × E) X ℝ where
  toFun M := of fun p x => M (p.1, p.2.2) x * w x p.2.1
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]

theorem interpose_apply (w : X → W → ℝ) (M : Matrix (A × E) X ℝ) (p x) :
    interpose w M p x = M (p.1, p.2.2) x * w x p.2.1 := rfl

theorem adjoin_adjoin (ψ : X → A → ℝ) (w : X → W → ℝ) (Φ : Matrix E X ℝ) :
    adjoin ψ (adjoin w Φ) = interpose w (adjoin ψ Φ) := by
  ext
  simp only [adjoin_apply, interpose_apply]
  ring

variable (W) in
/-- An operator on the outer two registers, extended by the identity on the middle one. -/
def lift [DecidableEq W] (Y : Matrix (A × E) (A × E) ℝ) : Matrix (A × W × E) (A × W × E) ℝ :=
  of fun p q => if p.2.1 = q.2.1 then Y (p.1, p.2.2) (q.1, q.2.2) else 0

variable [Fintype A] [Fintype W]

/-- Apply `G` to the first two registers. -/
def act (G : Matrix (A × W) (A × W) ℝ) : Matrix (A × W × E) K ℝ →ₗ[ℝ] Matrix (A × W × E) K ℝ where
  toFun M := of fun p k => ∑ q, G (p.1, p.2.1) q * M (q.1, q.2, p.2.2) k
  map_add' _ _ := by ext; simp [mul_add, sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum, mul_left_comm]

theorem act_apply (G : Matrix (A × W) (A × W) ℝ) (M : Matrix (A × W × E) K ℝ) (p k) :
    act G M p k = ∑ q, G (p.1, p.2.1) q * M (q.1, q.2, p.2.2) k := rfl

theorem act_mul [Fintype K] (G : Matrix (A × W) (A × W) ℝ) (M : Matrix (A × W × E) K ℝ) (N : Matrix K X ℝ) :
    act G M * N = act G (M * N) := by
  ext
  simp only [act_apply, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

variable [Fintype E]

/-- Sum over the middle register first. -/
theorem sum_middle (f : A × W × E → ℝ) : ∑ p, f p = ∑ q : A × E, ∑ b, f (q.1, b, q.2) := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Sum over the first two registers first. -/
theorem sum_first_two (f : A × W × E → ℝ) : ∑ p, f p = ∑ e, ∑ q : A × W, f (q.1, q.2, e) := by
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]

theorem lift_mul_interpose [DecidableEq W] (Y : Matrix (A × E) (A × E) ℝ) (w : X → W → ℝ) (M : Matrix (A × E) X ℝ) :
    lift W Y * interpose w M = interpose w (Y * M) := by
  ext
  simp [Matrix.mul_apply, sum_middle, lift, interpose_apply, sum_mul, mul_assoc]

variable [Fintype X] {w : X → W → ℝ}

theorem frob_interpose (hw : ∀ x, w x ⬝ᵥ w x = 1) (M : Matrix (A × E) X ℝ) : ‖interpose w M‖² = ‖M‖² := by
  have hw' (x) : ∑ b, w x b * w x b = 1 := hw x
  simp only [frob, sum_middle, interpose_apply, mul_mul_mul_comm _ (w _ _), ← mul_sum, hw', mul_one]

/-- If `G` uses `w x` to apply `κ x`, then it does so in the presence of a further register. -/
theorem frob_interpose_act {G : Matrix (A × W) (A × W) ℝ} {κ : X → Matrix A A ℝ}
    (hG : ∀ x v v', tensor v (w x) ⬝ᵥ G *ᵥ tensor v' (w x) = v ⬝ᵥ κ x *ᵥ v') (M N : Matrix (A × E) X ℝ) :
    ⟪interpose w M, act G (interpose w N)⟫ = effect κ M N := by
  simp only [frob, effect, sum_first_two, ← hG]
  rfl

end ThreeQueryLCC.Guess
