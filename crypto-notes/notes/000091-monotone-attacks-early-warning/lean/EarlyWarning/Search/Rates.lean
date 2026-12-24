import EarlyWarning.Search.Decoder
import EarlyWarning.Search.Variance

/-!
# Step 2: the acceptance rate of an interval

The runs for an interval all come from one instance. Even so, they are very probably accepted at nearly the rate `α₁(e)` if the
interval has no errors, and at nearly the rate `α₀` otherwise.
-/

noncomputable section
namespace EarlyWarning.Search
open Matrix

variable (D : TopRows → Law Bool) (e : ErrorVector)

/-- A matrix as its top rows `X` and its last rows `Y`. -/
def splitMatrix : Matrix Row (Fin k) 𝔽 ≃ Matrix TopRow (Fin k) 𝔽 × Matrix (Fin 9) (Fin k) 𝔽 where
  toFun Z := (Z.submatrix (fun i => rows (.inl i)) id, Z.submatrix (fun i => rows (.inr i)) id)
  invFun p := (fromRows p.1 p.2).submatrix rows.symm id
  left_inv Z := by
    ext i j
    obtain ⟨i | i, rfl⟩ := rows.surjective i <;> simp
  right_inv p := by ext <;> simp

theorem rows_mulVec_add {R ι ι' κ : Type} [Ring R] [Fintype κ] (Z : Matrix ι κ R) (s : κ → R) (noise : ι → R) (f : ι' → ι) :
    (fun i => (Z *ᵥ s + noise) (f i)) = Z.submatrix f id *ᵥ s + fun i => noise (f i) := rfl

/-- The syndrome consists of `y = X s + (s', 0)` and `Y s`. -/
theorem splitRows_eq (Z : Matrix Row (Fin k) 𝔽) : splitRows (parityCheck Z, parityCheck Z *ᵥ e) =
    (((splitMatrix Z).1, topSyndrome (splitMatrix Z).1 e), ((splitMatrix Z).2, (splitMatrix Z).2 *ᵥ (e ∘ .inl))) := by
  have split (y : Syndrome) : splitRows (parityCheck Z, y) =
    (((splitMatrix Z).1, fun i => y (rows (.inl i))), ((splitMatrix Z).2, fun i => y (rows (.inr i)))) := rfl
  have top : (fun i => Sum.elim (e ∘ .inr) 0 (rows (.inl i))) = Sum.elim (e ∘ .inr) 0 := funext fun | .inl _ | .inr _ => rfl
  have last : (fun i => Sum.elim (e ∘ .inr) 0 (rows (.inr i))) = 0 := rfl
  have X : (splitMatrix Z).1 = Z.submatrix (fun i => rows (.inl i)) id := rfl
  have Y : (splitMatrix Z).2 = Z.submatrix (fun i => rows (.inr i)) id := rfl
  rw [split, parityCheck_mulVec, rows_mulVec_add, rows_mulVec_add, top, last, add_zero, topSyndrome, X, Y]

/-- The disturbed rows are wrong by `σ = (B | B') e`. -/
theorem disturb_eq (B : Disturbance) (X : Matrix TopRow (Fin k) 𝔽) (Y : Matrix (Fin 9) (Fin k) 𝔽) :
    disturb B (X, topSyndrome X e) (Y, Y *ᵥ (e ∘ .inl)) =
      let Y' := Y + (B.toCols₂ * X.toRows₁ - B.toCols₁)
      (Y', Y' *ᵥ (e ∘ .inl) + B *ᵥ e) := by
  have halves : B *ᵥ e = B.toCols₁ *ᵥ (e ∘ .inl) + B.toCols₂ *ᵥ (e ∘ .inr) :=
    funext fun i => Fintype.sum_sum_type fun p => B i p * e p
  have first : topSyndrome X e ∘ Sum.inl = X.toRows₁ *ᵥ (e ∘ .inl) + e ∘ .inr := rfl
  refine Prod.ext rfl ?_
  simp only [disturb, first, halves, add_mulVec, sub_mulVec, mulVec_add, mulVec_mulVec]
  abel

/-- `φ(X', u)`, the probability that `D` accepts the syndrome of `e` under `X'`, plus `u`. -/
def acceptsShifted (x : TopRows) : ℝ := (D (x.1, topSyndrome x.1 e + x.2)).pr (· = true)

theorem pr_rerandomize (X : Matrix TopRow (Fin k) 𝔽) (Y : Matrix (Fin 9) (Fin k) 𝔽) (σ : Fin 9 → 𝔽) :
    (rerandomize D (X, topSyndrome X e) (Y, Y *ᵥ (e ∘ .inl) + σ)).pr (· = true) =
      (unif (Matrix TopRow (Fin 9) 𝔽)).ex fun R => acceptsShifted D e (X + R * Y, R *ᵥ σ) := by
  rw [rerandomize, Law.pr_bind]
  refine Law.ex_congr _ fun R => congrArg (fun y => (D (X + R * Y, y)).pr (· = true)) ?_
  simp only [topSyndrome, add_mulVec, mulVec_add, mulVec_mulVec]
  abel

theorem ex_acceptsShifted : (unif TopRows).ex (acceptsShifted D e) = acceptsUniform D := by
  rw [acceptsUniform, ex_unif_pair, ex_unif_pair]
  exact Law.ex_congr _ fun X => ex_unif_comp (law_add_left (topSyndrome X e)) fun u => (D (X, u)).pr (· = true)

theorem ex_acceptsShifted_zero : ((unif TopRows).ex fun x => acceptsShifted D e (x.1, 0)) = acceptsSyndrome D e := by
  simp only [ex_unif_pair, acceptsShifted, add_zero, Law.ex_const, acceptsSyndrome]

/-- For a fixed disturbance, `X` and `Ỹ` are uniform, and the rate is `ρ = E_R φ(X + R Ỹ, R σ)`. -/
theorem law_rate (I : Interval) (B : Disturbance) : (randomCode.map fun H => (trial D (H, H *ᵥ e) I B).pr (· = true)) =
    rerandomizedMean (acceptsShifted D e) (B *ᵥ keep (fun p => interval p = I) e) := by
  refine Law.ext' fun f => ?_
  rw [Law.ex_map, randomCode, ex_law, ← ex_unif_equiv splitMatrix.symm, ex_unif_pair, ← keepColumns_mulVec]
  simp only [trial, splitRows_eq, Equiv.apply_symm_apply, disturb_eq, pr_rerandomize, rerandomizedMean, Law.ex_bind, ex_law]
  generalize keepColumns _ B = B
  refine Eq.trans (Law.ex_congr _ fun X => ?_) (Law.ex_comm _ _ _)
  exact ex_unif_comp (law_add_right _) fun Y : Matrix (Fin 9) (Fin k) 𝔽 =>
    f ((unif (Matrix TopRow (Fin 9) 𝔽)).ex fun R => acceptsShifted D e (X + R * Y, R *ᵥ (B *ᵥ e)))

open Classical in
/-- The square root of the rate of `run` is within `δ` of what it should be for the interval `I`. -/
def Accurate (δ : ℝ) (I : Interval) (run : Law Bool) : Prop :=
  |√(run.pr (· = true)) - √(if Clean e I then acceptsSyndrome D e else acceptsUniform D)| ≤ δ

theorem clean_iff (I : Interval) : Clean e I ↔ keep (fun p => interval p = I) e = 0 := by
  simp only [Clean, funext_iff, decide_eq_true_eq, Pi.zero_apply, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq]

/-- **Step 2.** The term 1 is for an interval with errors whose `σ` happens to be zero. -/
theorem pr_not_accurate_le {δ : ℝ} (hδ : 0 < δ) (I : Interval) :
    ((unif Disturbance).ex fun B => randomCode.pr fun H => ¬Accurate D e δ I (trial D (H, H *ᵥ e) I B)) ≤
      (1 / δ ^ 2 + 1) / q ^ 9 := by
  have rate (B α) := congrArg (·.pr fun ρ => δ < |√ρ - √α|) (law_rate D e I B)
  simp only [Law.pr_map] at rate
  simp only [Accurate, not_le, rate]
  have small : (0 : ℝ) ≤ 1 / q ^ 9 := by positivity
  have far {φ : TopRows → ℝ} (nonneg) (le_one) {σ : Fin 9 → 𝔽} (hσ : σ ≠ 0) :=
    pr_rerandomizedMean_far_le (φ := φ) nonneg le_one hσ hδ
  rw [card_field, Fintype.card_fin] at far
  rw [show (1 / δ ^ 2 + 1) / q ^ 9 = 1 / q ^ 9 / δ ^ 2 + 1 / q ^ 9 by ring]
  by_cases clean : Clean e I
  · refine Law.ex_le_const _ fun B => le_add_of_le_of_nonneg ?_ small
    rw [ite_eq_left clean, (clean_iff e I).1 clean, mulVec_zero, rerandomizedMean_zero _ (1 : Fin 9 → 𝔽), ← ex_acceptsShifted_zero]
    exact far (fun _ => Law.pr_nonneg _ _) (fun _ => Law.pr_le_one _ _) fun h => one_ne_zero (congrFun h 0)
  · have vanishes := pr_eq_of_unif (law_mulVec (m := Fin 9) (mt (clean_iff e I).2 clean)) 0
    rw [Fintype.card_fun, card_field, Fintype.card_fin, Nat.cast_pow] at vanishes
    refine (Law.ex_le_add_pr _ (div_nonneg small (sq_nonneg δ)) (fun _ => Law.pr_le_one _ _) fun B hσ => ?_).trans_eq
      (congrArg _ vanishes)
    rw [ite_eq_right clean, ← ex_acceptsShifted D e]
    exact far (fun _ => Law.pr_nonneg _ _) (fun _ => Law.pr_le_one _ _) hσ

end EarlyWarning.Search
