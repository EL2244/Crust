import RealLDC.Walk.Step
import Shared.LinearAlgebra.Estimates

/-!
# The walk spreads out (Lemma 6.3)

The walk steps alternately to a random edge in the same block of `P'` and to one in the same block of `P`. Each step
shrinks the logarithm of its concentration by a fixed factor, until that reaches a floor. The paper's walk of about `2ℓ`
steps consists of two walks of `ℓ` steps that meet in the middle, and Lemma 6.1 will use it in that form.
-/

noncomputable section

namespace RealLDC

open Finset Real

variable {E M : Type} [Fintype E] [AddCommGroup M] [Module ℚ≥0 M] {P P' Q : Setoid E} {κ N : ℝ} {ℓ : ℕ}

/-- Average `t` times, alternately over the blocks of `P'` and of `P`. -/
def walk (P P' : Setoid E) : ℕ → (E → M) → E → M
  | 0, f => f
  | t + 1, f => walk P' P t (avg P' f)

/-- With `N` edges and expansion `κ`, a walk of `ℓ` steps is long enough. Compare (4.1). -/
structure LongEnough (κ N : ℝ) (ℓ : ℕ) : Prop where
  pos : 0 < κ
  small : κ ≤ 1 / 320
  four_le : 4 ≤ N
  le : 10 / κ * logb 2 (logb 2 N / κ) ≤ ℓ

theorem two_le_logb {x : ℝ} (h : 4 ≤ x) : 2 ≤ logb 2 x := by
  simpa using (le_logb_iff_pow_le (k := 2) one_lt_two (by linarith : 0 < x)).2 (by linarith)

/-- The length `ℓ` exceeds both the time that it takes to reach the floor and the height of the floor. -/
theorem LongEnough.time_and_floor (h : LongEnough κ N ℓ) :
    (1 - κ / 2) ^ ℓ * logb 2 N ≤ 1 ∧ 0 ≤ 10 / κ * logb 2 κ⁻¹ ∧ 1 + 10 / κ * logb 2 κ⁻¹ ≤ ℓ := by
  obtain ⟨pos, small, hN, le⟩ := h
  have logN := two_le_logb hN
  have loglog := one_le_logb one_lt_two logN
  have factor : 1 ≤ 10 / κ := (one_le_div pos).2 (by linarith)
  have floor : 0 ≤ 10 / κ * logb 2 κ⁻¹ :=
    mul_nonneg (by positivity) (logb_nonneg one_lt_two ((one_le_inv₀ pos).2 (by linarith)))
  rw [div_eq_mul_inv (logb 2 N), logb_mul (by linarith) (by positivity), mul_add] at le
  refine ⟨?_, floor, by linarith [one_le_mul_of_one_le_of_one_le factor loglog]⟩
  have time : 10 * logb 2 (logb 2 N) ≤ ℓ * κ := by rw [← div_le_iff₀ pos, mul_div_right_comm]; linarith
  calc _ ≤ exp (-(ℓ * (κ / 2))) * exp (log (logb 2 N)) := by
        rw [exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right (one_sub_pow_le_exp_neg_mul (by linarith) ℓ) (by linarith)
    _ ≤ exp 0 := by rw [← exp_add, exp_le_exp]; linarith [log_le_logb_two (x := logb 2 N) (by linarith)]
    _ = 1 := exp_zero

theorem LongEnough.ne_zero (h : LongEnough κ N ℓ) : ℓ ≠ 0 := by
  obtain ⟨-, floor, le⟩ := h.time_and_floor
  exact Nat.cast_ne_zero.1 (show (ℓ : ℝ) ≠ 0 by linarith)

/-- The distance to the floor shrinks geometrically. -/
theorem Expands.logb_concentration_walk_le (h : Expands κ P P' Q) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 320) {σ : E} {f : E → ℝ}
    (hf : IsDensity (blockLaw Q σ) f) (cf : ConstOnBlocks P f) (t : ℕ) :
    logb 2 (concentration (blockLaw Q σ) (walk P P' t f)) - 10 / κ * logb 2 κ⁻¹ ≤
      (1 - κ / 2) ^ t * (logb 2 (concentration (blockLaw Q σ) f) - 10 / κ * logb 2 κ⁻¹) := by
  induction t generalizing P P' f with
  | zero => simp [walk]
  | succ t ih =>
    rw [pow_succ, mul_assoc]
    refine (ih h.symm (hf.avg h.le_right) (constOnBlocks_avg P' f)).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) t))
    have : κ / 2 * (10 / κ * logb 2 κ⁻¹) = 5 * logb 2 κ⁻¹ := by generalize logb 2 κ⁻¹ = x; field_simp; ring
    linarith [h.logb_concentration_avg_le hκ hκ' hf cf]

open Classical in
/-- The density, in its block of `Q`, of the walk that starts at `σ`, moves within `P`, and takes `t` more steps. -/
def kernel (P P' Q : Setoid E) (t : ℕ) (σ : E) : E → ℝ :=
  walk P P' t (avg P fun τ => if τ = σ then (#(block Q σ) : ℝ) else 0)

theorem Expands.concentration_kernel_le (h : Expands κ P P' Q) (long : LongEnough κ (Fintype.card E) ℓ) (σ : E) :
    concentration (blockLaw Q σ) (kernel P P' Q ℓ σ) ≤ 2 ^ ℓ := by
  classical
  have point : IsDensity (blockLaw Q σ) fun τ => if τ = σ then (#(block Q σ) : ℝ) else 0 :=
    ⟨fun τ => by split_ifs <;> simp, by
      rw [blockLaw, ex_unifOn, sum_ite_eq', ite_eq_left (self_mem_block Q σ), div_self (card_block_pos Q σ).ne']⟩
  have hf := point.avg h.le_left
  have bounded (x) : avg P (fun τ => if τ = σ then (#(block Q σ) : ℝ) else 0) x ≤ Fintype.card E := by
    rw [avg_eq_ex]
    exact Law.ex_le_const _ fun τ => by split_ifs; exacts [card_block_le Q σ, Nat.cast_nonneg _]
  have steps := h.logb_concentration_walk_le long.pos long.small hf (constOnBlocks_avg _ _) ℓ
  rw [← kernel] at steps
  generalize avg P (fun τ => if τ = σ then (#(block Q σ) : ℝ) else 0) = f at hf bounded steps
  have start : concentration (blockLaw Q σ) f ≤ Fintype.card E := by
    refine (Law.ex_mono _ fun x => (sq (f x)).trans_le (mul_le_mul_of_nonneg_right (bounded x) (hf.nonneg x))).trans ?_
    rw [Law.ex_const_mul, hf.ex_eq, mul_one]
  obtain ⟨time, floor, height⟩ := long.time_and_floor
  have decay := mul_le_mul_of_nonneg_left ((sub_le_self _ floor).trans (logb_two_le_logb_two hf.concentration_pos start))
    (pow_nonneg (show 0 ≤ 1 - κ / 2 by linarith [long.small]) ℓ)
  rw [← rpow_natCast]
  exact le_rpow_of_logb_le one_lt_two (by linarith)

/-- Two walks that start in one block meet at most `2^ℓ` times as often as two uniform edges of it. -/
theorem Expands.ex_kernel_mul_le (h : Expands κ P P' Q) (long : LongEnough κ (Fintype.card E) ℓ) {σ τ σ₀ : E}
    (hσ : Q σ σ₀) (hτ : Q τ σ₀) :
    ((blockLaw Q σ₀).ex fun x => kernel P P' Q ℓ σ x * kernel P P' Q ℓ τ x) ≤ 2 ^ ℓ := by
  have bound {σ} (hσ : Q σ σ₀) := blockLaw_congr hσ ▸ h.concentration_kernel_le long σ
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_mul_sq_le _ _ _).trans ?_)
  rw [sq ((2 : ℝ) ^ ℓ)]
  exact mul_le_mul (bound hσ) (bound hτ) (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (by positivity)

/-! ## Two walks that meet make one long walk -/

private theorem ex_avg_mul (h : P ≤ Q) (σ : E) (f g : E → ℝ) :
    ((blockLaw Q σ).ex fun x => avg P f x * g x) = (blockLaw Q σ).ex fun x => f x * avg P g x := by
  rw [← (constOnBlocks_avg P f).ex_mul_avg h]
  simpa only [mul_comm] using (constOnBlocks_avg P g).ex_mul_avg h σ f

private theorem ex_walk_mul_walk (h : P ≤ Q) (h' : P' ≤ Q) (σ : E) (f g : E → ℝ) (t : ℕ) :
    ((blockLaw Q σ).ex fun x => walk P P' t (avg P f) x * walk P P' t (avg P g) x) =
      (blockLaw Q σ).ex fun x => f x * (avg P ∘ avg P')^[t] (avg P g) x := by
  induction t generalizing P P' f g with
  | zero => simp only [walk, ex_avg_mul h, (constOnBlocks_avg P g).avg_eq, Function.iterate_zero_apply]
  | succ t ih =>
    have shift : Function.Semiconj (avg (M := ℝ) P) (avg P' ∘ avg P) (avg P ∘ avg P') := fun _ => rfl
    rw [walk, walk, ih h' h, ex_avg_mul h, shift.iterate_right t]
    rfl

open Classical in
/-- **Lemma 6.3.** The left side is `ψ(σ, τ)`, the kernel of the `ℓ`th power of the paper's operator `E_I E_J E_I`. -/
theorem Expands.iterate_avg_le (h : Expands κ P P' Q) (long : LongEnough κ (Fintype.card E) ℓ) {σ τ : E} (same : Q τ σ) :
    (avg P ∘ avg P' ∘ avg P)^[ℓ] (fun x => if x = τ then (#(block Q τ) : ℝ) else 0) σ ≤ 2 ^ ℓ := by
  have merge (t) (g : E → ℝ) : (avg P ∘ avg P' ∘ avg P)^[t + 1] g = (avg P ∘ avg P')^[t + 1] (avg P g) := by
    induction t generalizing g with
    | zero => rfl
    | succ t ih => exact (ih _).trans (congrArg _ (constOnBlocks_avg P _).avg_eq)
  have meet := h.ex_kernel_mul_le long (Q.refl' σ) same
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero long.ne_zero
  rw [kernel, kernel, ex_walk_mul_walk h.le_left h.le_right, ← merge, blockLaw, ex_unifOn] at meet
  simpa only [ite_mul, zero_mul, sum_ite_eq', ite_eq_left (self_mem_block Q σ), mul_div_cancel_left₀ _ (card_block_pos Q σ).ne']
    using meet

/-! ## The walk is given by its kernel -/

variable [Module ℝ M]

private theorem avg_mixture (h : P ≤ Q) (c : E → E → ℝ) (F : E → M) :
    (avg P fun x => avg Q (fun σ => c σ x • F σ) x) = fun x => avg Q (fun σ => avg P (c σ) x • F σ) x := by
  funext x
  rw [avg_congr (g := fun y => avg Q (fun σ => c σ y • F σ) x) fun y hy => constOnBlocks_avg Q _ (h hy)]
  simp only [avg_eq_smul_sum, smul_sum, sum_smul, smul_smul, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_left_comm]

private theorem walk_mixture (h : P ≤ Q) (h' : P' ≤ Q) (c : E → E → ℝ) (F : E → M) (t : ℕ) :
    (walk P P' t fun x => avg Q (fun σ => c σ x • F σ) x) = fun x => avg Q (fun σ => walk P P' t (c σ) x • F σ) x := by
  induction t generalizing P P' c with
  | zero => rfl
  | succ t ih => rw [walk, avg_mixture h']; exact ih h' h _

theorem walk_eq_avg_kernel (h : P ≤ Q) (h' : P' ≤ Q) {F : E → M} (cF : ConstOnBlocks P F) (t : ℕ) :
    walk P P' t F = fun x => avg Q (fun σ => kernel P P' Q t σ x • F σ) x := by
  classical
  have points : (fun x => avg Q (fun σ => (if x = σ then (#(block Q σ) : ℝ) else 0) • F σ) x) = F := by
    funext x
    simp only [avg_eq_smul_sum, ite_smul, zero_smul, sum_ite_eq, ite_eq_left (self_mem_block Q x), smul_smul,
      inv_mul_cancel₀ (card_block_pos Q x).ne', one_smul]
  unfold kernel
  rw [← walk_mixture h h', ← avg_mixture h, points, cF.avg_eq]

end RealLDC
