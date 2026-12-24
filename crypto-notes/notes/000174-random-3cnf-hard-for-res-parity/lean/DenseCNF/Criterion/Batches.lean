import DenseCNF.Criterion.Adversary
import DenseCNF.Criterion.Interrogation
import DenseCNF.Criterion.Parameters
import DenseCNF.Criterion.Gains
/-!
# The answers given in advance (Section 8.3)

At the start of a stretch, the adversary answers a batch of forms. It takes the forms that are popular among the targets
(Lemma 8.6), and gives them values that no target has guessed (Lemma 8.5).
-/
noncomputable section
namespace DenseCNF.Criterion
open ProofSystems Finset
variable {V : Type} [DecidableEq V] [Finite V] {𝓛 : Sublattice (Space (Form V))} {Φ : List (LinearClause V)}
  {L β μ : ℝ} (adv : Adversary 𝓛 Φ L β μ) (c : Parameters L β μ) {X Y : Space (Form V)}

/-! ## The values of a batch -/

/-- **Lemma 8.5.** However large a batch is, it has good answers that give no target a gain above `δ`. -/
theorem exists_unguessed_answers {ρ : Point (Form V)} {pieces : Finset (Piece V)} (hX : Fits 𝓛 L X)
    (hY : Fits 𝓛 L Y) (hXY : adv.cl X ≤ adv.cl Y) (good : adv.Good (adv.cl X) ρ) (allowed : ∀ q ∈ pieces, q.2 ∈ 𝓛)
    (few : #pieces ≤ 2 ^ ((c.h + 1) * c.w)) :
    ∃ σ, Agree (adv.cl X) ρ σ ∧ adv.Good (adv.cl Y) σ ∧ ∀ B, gain pieces σ B (adv.cl Y) (adv.cl X) ≤ c.δ := by
  obtain ⟨answers, all_good, spread⟩ := adv.extension X Y ρ hX hY hXY good
  let Lucky (q : Piece V) (σ : Point (Form V)) :=
    (q.2 ≤ adv.cl Y ∧ c.δ < dimOver q.2 (adv.cl X)) ∧ Agree q.2 (negation q.1) σ
  have unlikely (q : Piece V) (hq : q ∈ pieces) : answers.pr (Lucky q) ≤ 4 * 2 ^ (-μ * (c.δ + 1)) := by
    by_cases large : q.2 ≤ adv.cl Y ∧ c.δ < dimOver q.2 (adv.cl X)
    · refine (answers.pr_mono fun _ h => h.2).trans ((spread q.2 (allowed q hq) large.1 _).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonpos_left (mod_cast large.2) (neg_nonpos.2 c.μ_pos.le))) (by norm_num)
    · rw [answers.pr_eq_zero fun _ h => large h.1]; positivity
  obtain ⟨σ, hσ, none_lucky⟩ := answers.exists_not_of_pr_lt_one <|
    (answers.pr_exists_mem_le_card_mul pieces unlikely).trans_lt <|
      c.guesses_fail.trans_le' (by gcongr; exact_mod_cast few)
  exact ⟨σ, (all_good σ hσ).1, (all_good σ hσ).2, fun B => gain_le fun Q piece inside matched =>
    not_lt.1 fun large => none_lucky ⟨_, piece, ⟨inside, large⟩, matched.2⟩⟩

/-! ## The cost of a space -/

/-- The adversary can hold `X`, at a cost of at most `k` lines. A line that enlarges the closure by much is free, since
this cannot happen often. -/
structure CostAtMost (X : Space (Form V)) (k : ℝ) : Prop where
  fits : Fits 𝓛 L X
  cost_le : dim X / c.r - dim (adv.cl X) / c.R ≤ k

section
variable {adv c} {k k' : ℝ}

omit [Finite V] in
theorem CostAtMost.mono (cost : CostAtMost adv c X k) (hk : k ≤ k') : CostAtMost adv c X k' :=
  ⟨cost.fits, cost.cost_le.trans hk⟩

/-- **(8.3)** Within the budget of `h` batches there is always room for one more narrow line. -/
theorem CostAtMost.sup_sub (cost : CostAtMost adv c X k) (budget : k ≤ c.h * (c.K + 1)) (hY : Y ∈ 𝓛)
    (narrow : dim Y ≤ c.r) :
    CostAtMost adv c (X ⊔ Y) (k + 1 - dimOver (adv.cl (X ⊔ Y)) (adv.cl X) / c.R) := by
  have hr := c.r_pos; have := c.one_le_β
  have grows : (dim (X ⊔ Y) : ℝ) / c.r ≤ dim X / c.r + 1 := by
    rw [div_add_one hr.ne']; gcongr; exact_mod_cast (dim_sup_le X Y).trans (Nat.add_le_add_left narrow _)
  have half : dim (adv.cl X) / c.R ≤ (dim X : ℝ) / c.r / 2 :=
    (div_le_div_of_nonneg_right (adv.dim_cl_le X cost.fits) c.R_pos.le).trans_eq (by rw [Parameters.R]; field_simp)
  have fits : Fits 𝓛 L (X ⊔ Y) :=
    ⟨𝓛.sup_mem cost.fits.mem hY, c.room.trans' ((div_le_iff₀' hr).1 (by linarith [cost.cost_le]))⟩
  refine ⟨fits, ?_⟩
  rw [cast_dimOver, sup_eq_right.2 (adv.cl_mono cost.fits le_sup_left fits), sub_div]
  linarith [cost.cost_le]

theorem CostAtMost.sup (cost : CostAtMost adv c X k) (budget : k ≤ c.h * (c.K + 1)) (hY : Y ∈ 𝓛)
    (narrow : dim Y ≤ c.r) :
    CostAtMost adv c (X ⊔ Y) (k + 1) :=
  (cost.sup_sub budget hY narrow).mono (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) c.R_pos.le))

end

/-! ## The forms of a batch -/

variable {c} (prover : Interrogation 𝓛 Φ c.r) (p : LinearClause V → ℝ)

/-- The paper's `|p|`. -/
def totalWeight : ℝ := ∑ B ∈ prover.targets, p B

/-- The weight of the targets to which `W'` is significantly closer than `W` is. -/
def approached (W W' : Space (Form V)) : ℝ := ∑ B ∈ prover.targets with c.δ ≤ dimOver (span B ⊓ W') W, p B

/-- How much of the targets lies in `W`, by weight. -/
def covered (W : Space (Form V)) : ℝ := ∑ B ∈ prover.targets, dim (span B ⊓ W) * p B

variable {p} (nonneg : ∀ B, 0 ≤ p B)
include nonneg

omit [Finite V] in
theorem totalWeight_nonneg : 0 ≤ totalWeight prover p := sum_nonneg fun B _ => nonneg B

theorem covered_le (W : Space (Form V)) : covered prover p W ≤ c.r * totalWeight prover p := by
  rw [totalWeight, mul_sum]
  exact sum_le_sum fun B hB =>
    mul_le_mul_of_nonneg_right (mod_cast (dim_mono inf_le_left).trans_eq (mem_filter.1 hB).2) (nonneg B)

theorem covered_add_approached_le {W W' : Space (Form V)} (h : W ≤ W') :
    covered prover p W + c.δ * approached prover p W W' ≤ covered prover p W' := by
  rw [covered, approached, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  have := nonneg B
  rw [← dimOver_add_dim_inf (span B ⊓ W') W, inf_assoc, inf_eq_right.2 h, Nat.cast_add, add_mul, add_comm]
  split_ifs <;> gcongr; positivity

/-- **Lemma 8.6.** At a cost of `K` lines there is a batch after which any narrow line approaches only a fraction `ν` of
the targets, and adds at most `R` to the closure. -/
theorem exists_popular_batch {k : ℝ} (cost : CostAtMost adv c X k) (budget : k + c.K ≤ c.h * (c.K + 1)) :
    ∃ Y, X ≤ Y ∧ CostAtMost adv c Y (k + c.K) ∧ ∀ C ∈ prover.narrow,
      approached prover p (adv.cl Y) (adv.cl (Y ⊔ span C)) ≤ c.ν * totalWeight prover p ∧
      dimOver (adv.cl (Y ⊔ span C)) (adv.cl Y) ≤ c.R := by
  have total := totalWeight_nonneg prover nonneg; have hν := c.ν_pos; have hδ := c.δ_pos; have hR := c.R_pos
  -- A batch earns one line for each `price` that it covers. Take the largest batch that pays for itself.
  let price := c.δ * (c.ν * totalWeight prover p)
  let Pays (Y : Space (Form V)) := X ≤ Y ∧ CostAtMost adv c Y (k + covered prover p (adv.cl Y) / price)
  have start : Pays X := ⟨le_rfl, cost.mono <| le_add_of_nonneg_right <|
    div_nonneg (sum_nonneg fun B _ => mul_nonneg (Nat.cast_nonneg _) (nonneg B)) (by positivity)⟩
  obtain ⟨Y, ⟨hXY, pays⟩, largest⟩ :=
    Set.exists_max_image {Y | Pays Y} (fun Y => dim (adv.cl Y)) (Set.toFinite _) ⟨X, start⟩
  have earnings : covered prover p (adv.cl Y) / price ≤ c.K :=
    div_le_of_le_mul₀ (by positivity) c.K_nonneg ((covered_le prover nonneg _).trans_eq (by rw [c.r_eq]; ring))
  refine ⟨Y, hXY, pays.mono (by linarith), fun C hC => ?_⟩
  have larger := pays.sup_sub (by linarith) (prover.span_mem C hC) (prover.dim_le C hC)
  have grows : adv.cl Y ≤ adv.cl (Y ⊔ span C) := adv.cl_mono pays.fits le_sup_left larger.fits
  have covers := covered_add_approached_le prover nonneg grows
  by_contra violates
  -- A line that violates either condition would pay for itself too.
  have still_pays : Pays (Y ⊔ span C) := by
    refine ⟨le_sup_of_le_left hXY, larger.mono ?_⟩
    obtain popular | forces_much := (not_and_or.1 violates).imp not_le.1 not_le.1
    · have : 0 < totalWeight prover p := ((mul_nonneg hν.le total).trans_lt popular).trans_le
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun B _ _ => nonneg B)
      have : covered prover p (adv.cl Y) / price + 1 ≤ covered prover p (adv.cl (Y ⊔ span C)) / price := by
        rw [div_add_one (by positivity)]; gcongr; exact covers.trans' (by unfold price; gcongr)
      linarith [div_nonneg (Nat.cast_nonneg (dimOver (adv.cl (Y ⊔ span C)) (adv.cl Y))) hR.le]
    · have : covered prover p (adv.cl Y) / price ≤ covered prover p (adv.cl (Y ⊔ span C)) / price := by
        gcongr
        exact covers.trans' (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun B _ => nonneg B)))
      linarith [(one_le_div hR).2 forces_much.le]
  -- So it adds nothing to the closure, and then it violates neither.
  rw [← eq_of_le_of_dim_le grows (largest _ still_pays)] at violates
  exact violates (by simpa [approached, dimOver_of_le, hδ.ne', hR.le] using mul_nonneg hν.le total)

end DenseCNF.Criterion
