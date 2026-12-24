import DenseCNF.Criterion.Batches
/-!
# Only what is remembered counts (Section 8.4, Steps 4 to 6)

The excess of a stretch is the weight that it adds through the targets that gain significantly. We bound it per answer
that survives the stretch. The two halves of a stretch share the surviving answers, so this rate does not double from
one scale to the next.

The remembered space `P` need not contain the starting space here. So where the paper has `(P + W) ∩ W₁` and `P + W₁`
for the two halves, we have simply `P ∩ W₁` and `P`.
-/
noncomputable section
namespace DenseCNF.Criterion
open ProofSystems Finset
variable {V : Type} [DecidableEq V] {𝓛 : Sublattice (Space (Form V))} {Φ : List (LinearClause V)} {L β μ : ℝ}
  {c : Parameters L β μ} (prover : Interrogation 𝓛 Φ c.r) (p : LinearClause V → ℝ)
  (pieces : Finset (Piece V)) (σ : Point (Form V))

/-- The excess of a stretch that starts with answers to `U` and ends with the answers `σ`, if `P` is remembered. -/
def excess (P U : Space (Form V)) : ℝ := ∑ B ∈ prover.targets, p B * c.φ (gain pieces σ B P U)

/-- **(8.4)** Whichever part of `W` is remembered, the excess is at most `η |p|` for each answer that survives. -/
def ExcessRate (U W : Space (Form V)) (η : ℝ) : Prop :=
  ∀ P ≤ W, excess prover p pieces σ P U ≤ η * totalWeight prover p * dimOver P U

variable (c) in
/-- The weights after a stretch that leads from `U` to `W`. -/
def reweighted (U W : Space (Form V)) (B : LinearClause V) : ℝ := p B * c.factor ^ gain pieces σ B W U

variable {prover p pieces σ} {pieces₁ : Finset (Piece V)} {σ₁ : Point (Form V)} {P U W W' W₁ : Space (Form V)} {j : ℕ}

theorem ExcessRate.mono {η : ℝ} (rate : ExcessRate prover p pieces σ U W η) (h : W' ≤ W) :
    ExcessRate prover p pieces σ U W' η := fun P hP => rate P (hP.trans h)

/-- Answers that no target has guessed cause no excess. -/
theorem excessRate_zero (unguessed : ∀ B, gain pieces σ B W U ≤ c.δ) : ExcessRate prover p pieces σ U W (c.η 0) := by
  intro P hP
  have none (B) : c.φ (gain pieces σ B P U) = 0 := c.φ_eq_zero (((gain_mono hP).trans (unguessed B)).trans (by omega))
  simp [excess, none]

variable (nonneg : ∀ B, 0 ≤ p B)
include nonneg

theorem reweighted_nonneg (B : LinearClause V) : 0 ≤ reweighted c p pieces σ U W B :=
  mul_nonneg (nonneg B) (pow_nonneg (zero_le_one.trans c.one_le_factor) _)

/-- **(8.5)** A stretch hardly changes the total weight. -/
theorem totalWeight_reweighted_le (rate : ExcessRate prover p pieces σ U W (c.η j)) (hj : j ≤ c.h)
    (short : dimOver W U ≤ c.R) :
    totalWeight prover (reweighted c p pieces σ U W) ≤ c.u ^ 3 * totalWeight prover p := by
  have := totalWeight_nonneg prover nonneg; have := c.η_nonneg j
  calc totalWeight prover (reweighted c p pieces σ U W)
      ≤ ∑ B ∈ prover.targets, p B * (c.u ^ 2 + c.φ (gain pieces σ B W U)) :=
        sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (c.factor_pow_le _) (nonneg B)
    _ ≤ (c.u ^ 2 + c.η j * dimOver W U) * totalWeight prover p := by
        have := rate W le_rfl
        simp only [mul_add, sum_add_distrib, ← sum_mul, excess, totalWeight] at this ⊢
        linarith
    _ ≤ (c.u ^ 2 + c.η j * c.R) * totalWeight prover p := by gcongr
    _ ≤ c.u ^ 3 * totalWeight prover p := by gcongr; linarith [c.η_mul_R_le hj, c.u_sq_add_le]

variable [Finite V]

/-- **(8.8)** The targets that gain significantly have little weight, because the batch `W` took what was popular. -/
theorem weight_gaining_le (batch : ∀ B, gain pieces σ B P U ≤ c.δ + gain pieces σ B P W)
    (few : approached prover p W W' ≤ c.ν * totalWeight prover p) (hP : P ≤ W') :
    ∑ B ∈ prover.targets with 2 * c.δ < gain pieces σ B P U, p B ≤
      dimOver P U / (6 * c.h * c.R) * totalWeight prover p := by
  have := totalWeight_nonneg prover nonneg; have := c.R_pos
  obtain little | much := le_or_gt (dimOver P U) (2 * c.δ)
  · rw [filter_false_of_mem fun B _ =>
      not_lt.2 (gain_le_dimOver.trans ((dimOver_mono inf_le_right le_rfl).trans little)), sum_empty]
    positivity
  calc _ ≤ approached prover p W W' := by
        refine sum_le_sum_of_subset_of_nonneg (fun B => ?_) fun B _ _ => nonneg B
        have : gain pieces σ B P W ≤ dimOver (span B ⊓ W') W :=
          gain_le_dimOver.trans (dimOver_mono (inf_le_inf_left _ hP) le_rfl)
        have := batch B
        rw [mem_filter, mem_filter]
        exact And.imp_right (by omega)
    _ ≤ 2 * c.δ / (6 * c.h * c.R) * totalWeight prover p := few.trans_eq (by rw [Parameters.ν]; ring)
    _ ≤ _ := by gcongr; exact_mod_cast much.le

/-- **From two halves to a stretch.** The stretch starts at `U` with the batch `W`, is at `W₁` half way through, and
ends inside `W'`. -/
theorem excessRate_succ (hj : j ≤ c.h) (hUW : U ≤ W) (hW₁ : W ≤ W₁)
    (batch : ∀ P B, gain pieces σ B P U ≤ c.δ + gain pieces σ B P W)
    (few : approached prover p W W' ≤ c.ν * totalWeight prover p) (short : dimOver W₁ W ≤ c.R)
    (hcut : cut pieces W₁ ⊆ pieces₁) (agree : Agree W₁ σ₁ σ)
    (first : ExcessRate prover p pieces₁ σ₁ W W₁ (c.η j))
    (second : ExcessRate prover (reweighted c p pieces₁ σ₁ W W₁) pieces σ W₁ W' (c.η j)) :
    ExcessRate prover p pieces σ U W' (c.η (j + 1)) := by
  intro P hP
  have := totalWeight_nonneg prover nonneg; have := c.η_nonneg j; have hu := c.one_le_u
  have : 0 ≤ c.u ^ 4 - 1 := sub_nonneg.2 (one_le_pow₀ hu)
  set p' := reweighted c p pieces₁ σ₁ W W₁
  have each_target (B) : p B * c.φ (gain pieces σ B P U) ≤
      (c.u ^ 4 - 1) * (if 2 * c.δ < gain pieces σ B P U then p B else 0) +
        c.u ^ 3 * (p B * c.φ (gain pieces₁ σ₁ B (P ⊓ W₁) W)) + c.u * (p' B * c.φ (gain pieces σ B P W₁)) := by
    have := nonneg B; have : 0 ≤ p' B := reweighted_nonneg nonneg B
    have := c.φ_nonneg (gain pieces₁ σ₁ B (P ⊓ W₁) W); have := c.φ_nonneg (gain pieces σ B P W₁)
    split_ifs with significant
    · -- (8.7): the gain comes from the batch, the first half and the second half.
      have chain : gain pieces σ B P U ≤ c.δ + gain pieces₁ σ₁ B (P ⊓ W₁) W + gain pieces σ B P W₁ :=
        (batch P B).trans (by rw [add_assoc]; gcongr; exact gain_split hcut agree)
      have suspected : p B * c.factor ^ gain pieces₁ σ₁ B (P ⊓ W₁) W ≤ p' B :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.one_le_factor (gain_mono inf_le_right)) (nonneg B)
      linear_combination p B * c.φ_le chain + c.u * c.φ (gain pieces σ B P W₁) * suspected
    · rw [c.φ_eq_zero (not_lt.1 significant), mul_zero]; positivity
  have share : (dimOver (P ⊓ W₁) W + dimOver P W₁ : ℝ) ≤ dimOver P U :=
    mod_cast (halves_share_dimension hW₁ P).trans_le (dimOver_mono le_rfl hUW)
  set total := totalWeight prover p
  calc excess prover p pieces σ P U
      ≤ (c.u ^ 4 - 1) * ∑ B ∈ prover.targets with 2 * c.δ < gain pieces σ B P U, p B +
          c.u ^ 3 * excess prover p pieces₁ σ₁ (P ⊓ W₁) W + c.u * excess prover p' pieces σ P W₁ := by
        simp only [excess, sum_filter, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun B _ => each_target B
    _ ≤ (c.u ^ 4 - 1) * (dimOver P U / (6 * c.h * c.R) * total) + c.u ^ 4 * (c.η j * total * dimOver (P ⊓ W₁) W) +
          c.u * (c.η j * (c.u ^ 3 * total) * dimOver P W₁) := by
        gcongr _ * ?_ + ?_ + _ * ?_
        · exact weight_gaining_le nonneg (batch P) few hP
        · exact (mul_le_mul_of_nonneg_left (first _ inf_le_right) (by positivity)).trans (by gcongr; norm_num)
        · exact (second P hP).trans (by gcongr; exact totalWeight_reweighted_le nonneg first hj short)
    _ ≤ c.η (j + 1) * total * dimOver P U := by
        rw [c.η_succ]; linear_combination c.u ^ 4 * c.η j * total * share

end DenseCNF.Criterion
