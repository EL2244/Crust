import OptimalRounds.Sparse.Trails.Chain
import OptimalRounds.Sparse.Trails.OneColumn

/-!
# A round has wide trails

The columns of a uniform state are independent. So the differential probabilities and the linear potentials of a round
are products over its columns, and what is known for one column makes both chains wide.
-/

noncomputable section
namespace OptimalRounds.Sparse.Design
open Equiv Finset

variable {m a b : ℕ} (σ : Design m a b)

/-- The words of the output column `c`. -/
def outputColumn (y : State (Fin m × Fin a) b) (c : Fin m) : State (Fin a) b := fun j => y (σ.shuffle (c, j))

theorem outputColumn_round (x : State (Fin m × Fin a) b) (c : Fin m) :
    σ.outputColumn (σ.round x) c = columnMap σ.sbox (σ.mix c) fun j => x (c, j) :=
  funext (σ.round_shuffle x c)

theorem eq_iff_outputColumn {y y' : State (Fin m × Fin a) b} :
    y = y' ↔ ∀ c, σ.outputColumn y c = σ.outputColumn y' c :=
  ⟨by rintro rfl c; rfl, fun same => funext (σ.shuffle.surjective.forall.2 fun i => congrFun (same i.1) i.2)⟩

theorem differenceMatrix_round (δ δ' : State (Fin m × Fin a) b) : differenceMatrix σ.round δ δ' =
    ∏ c, differenceMatrix (columnMap σ.sbox (σ.mix c)) (fun j => δ (c, j)) (σ.outputColumn δ' c) := by
  simp only [differenceMatrix_apply]
  rw [← Law.pr_pi_forall, ← unif_pi, ← pr_unif_equiv (Equiv.curry (Fin m) (Fin a) (Word b))]
  refine Law.pr_congr _ fun x => σ.eq_iff_outputColumn.trans (forall_congr' fun c => ?_)
  change σ.outputColumn (σ.round x) c + σ.outputColumn (σ.round (x + δ)) c = _ ↔ _
  rw [outputColumn_round, outputColumn_round]
  rfl

theorem potentialMatrix_round (α β : State (Fin m × Fin a) b) : potentialMatrix σ.round α β =
    ∏ c, potentialMatrix (columnMap σ.sbox (σ.mix c)) (fun j => α (c, j)) (σ.outputColumn β c) := by
  have by_input (α x : State (Fin m × Fin a) b) :
      character α x = ∏ c, character (fun j => α (c, j)) fun j => x (c, j) := by
    rw [character, Fintype.sum_prod_type, bitSign_sum]
    rfl
  have by_output (y) : character β y = ∏ c, character (σ.outputColumn β c) (σ.outputColumn y c) :=
    (congrArg bitSign (Equiv.sum_comp σ.shuffle fun i => β i ⬝ᵥ y i)).symm.trans
      (by_input (β ∘ σ.shuffle) (y ∘ σ.shuffle))
  simp only [potentialMatrix_apply, correlation]
  rw [prod_pow, ← ex_unif_prod, ← ex_unif_equiv (Equiv.curry (Fin m) (Fin a) (Word b))]
  refine congrArg (· ^ 2) (Law.ex_congr _ fun x => ?_)
  simp only [by_input α, by_output, outputColumn_round, prod_mul_distrib]
  rfl

theorem card_active_input (x : State (Fin m × Fin a) b) (c : Fin m) :
    #{i ∈ ({i | x i ≠ 0} : Finset _) | σ.graph.input i = c} = hammingNorm fun j => x (c, j) := by
  refine Eq.trans (congrArg card ?_) (card_image_of_injective {j | x (c, j) ≠ 0} (Prod.mk_right_injective c))
  ext ⟨c', j⟩
  by_cases same : c' = c <;> simp [same, eq_comm (a := c)]

theorem card_active_output (y : State (Fin m × Fin a) b) (c : Fin m) :
    #{i ∈ ({i | y i ≠ 0} : Finset _) | σ.graph.output i = c} = hammingNorm (σ.outputColumn y c) :=
  Eq.trans (card_equiv σ.shuffle.symm (by simp)) (σ.card_active_input (y ∘ σ.shuffle) c)

/-- A doubly stochastic product of steps on the columns has wide trails. -/
theorem wideTrail_of_columns (pos : 0 ≤ passBound a b)
    {Q : Matrix (State (Fin m × Fin a) b) (State (Fin m × Fin a) b) ℝ}
    {q : Fin m → State (Fin a) b → State (Fin a) b → ℝ} (step : ∀ c, ColumnStep (q c))
    (product : ∀ x y, Q x y = ∏ c, q c (fun j => x (c, j)) (σ.outputColumn y c))
    (stochastic : Q ∈ doublyStochastic ℝ _) : WideTrail σ.graph (fun x => {i | x i ≠ 0}) (passBound a b) Q where
  p_nonneg := pos
  p_le_one := passBound_lt_one.le
  stochastic := stochastic
  branches x y possible c := by
    rw [card_active_input, card_active_output]
    exact (step c).branch _ _ fun zero => possible ((product x y).trans (prod_eq_zero (mem_univ c) zero))
  le_pow x y :=
    calc Q x y ≤ ∏ c, if c ∈ image σ.graph.input {i | x i ≠ 0} then passBound a b else 1 := by
          refine (product x y).trans_le (prod_le_prod₀ (fun c _ => (step c).nonneg _ _) fun c _ => ?_)
          split_ifs with active
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 active
            exact (step _).uncertain _ _ fun zero => (mem_filter.1 hi).2 (congrFun zero i.2)
          · exact (step c).le_one _ _
      _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

variable (ha : a ≠ 0) (hb : 2 ≤ b)
include ha hb

theorem wideTrail_difference :
    WideTrail σ.graph (fun δ => {i | δ i ≠ 0}) (passBound a b) (differenceMatrix σ.round) :=
  σ.wideTrail_of_columns (passBound_pos ha (by omega)).le (fun c => columnStep_difference hb σ.generation (σ.mds c))
    σ.differenceMatrix_round (differenceMatrix_mem_doublyStochastic _)

theorem wideTrail_potential : WideTrail σ.graph (fun α => {i | α i ≠ 0}) (passBound a b) (potentialMatrix σ.round) :=
  σ.wideTrail_of_columns (passBound_pos ha (by omega)).le (fun c => columnStep_potential hb σ.generation (σ.mds c))
    σ.potentialMatrix_round (potentialMatrix_mem_doublyStochastic _)

end OptimalRounds.Sparse.Design
