import QuantumMerkle.Tree.Planted
import QuantumMerkle.Tree.Potential
import QuantumMerkle.Quantum.PotentialOperator

/-! # The operator of one puzzle (Lemma 5.5)

The potential of the tree, as an operator `W` on the table. It starts near `1`, moves by at most `η = 34 / m` in a query
to the table, and nearly vanishes when a solution is known. After this file, nothing refers to the shape of the tree. -/

noncomputable section
namespace QuantumMerkle.Setup
open Matrix Shared.Quantum
variable {ℓ : ℕ} (S : Setup ℓ) (s : Targets S.Label (depth ℓ))

/-- The operator `W` for the target vector `s`. -/
def puzzleOperator : Op (S.Table (depth ℓ)) := operatorOf (S.potential s)

/-- The table `F` has the entries of `C` at its positions. These tables span the range of the paper's `Π_D`. -/
def OccursIn (C : S.Candidate (depth ℓ)) (F : S.Table (depth ℓ)) : Prop := ∀ j, F (j, (C j).1) = (C j).2

theorem isEffect_puzzleOperator : IsEffect (S.puzzleOperator s) :=
  isEffect_operatorOf (S.potential_nonneg s) (S.potential_le_one s)

/-- **Lemma 5.5(a).** -/
theorem le_meanIn_puzzleOperator (large : 12 ≤ ℓ) :
    1 - leaves ℓ / 2 ^ ℓ ≤ meanIn (lawKet (S.planted s)) (S.puzzleOperator s) :=
  (sub_le_sub_left (S.chiSq_planted_le large s) 1).trans
    (le_meanIn_operatorOf (S.isEffect_puzzleOperator s) (S.potential_empty s) _)

/-- **Lemma 5.5(b).** -/
theorem movesAtMost_puzzleOperator (p : S.Position (depth ℓ)) :
    MovesAtMost (fun F => F p) (S.puzzleOperator s) (34 / 2 ^ ℓ) :=
  (movesAtMost_operatorOf p (by positivity) fun D => S.ex_potential_drop_sq_le s D).mono (le_of_eq (by ring))

/-- **Lemma 5.5(c).** (If `C` is not a solution, the projector is `0`.) -/
theorem opNorm_puzzleOperator_mul_proj_le (large : 12 ≤ ℓ) (C : S.Candidate (depth ℓ)) :
    (S.puzzleOperator s * proj fun F => S.targetsOf C = s ∧ S.OccursIn C F).opNorm ≤ 1 / (2 ^ ℓ) ^ 2 := by
  classical
  by_cases solution : S.targetsOf C = s
  swap
  · refine (opNorm_eq_zero.2 (ext fun F F' => ?_)).trans_le (by positivity)
    rw [mul_proj_apply, ite_eq_right fun h => solution h.1, Matrix.zero_apply]
  let T : Finset (S.Position (depth ℓ)) := Finset.univ.image fun j => (j, (C j).1)
  have all {Q : S.Position (depth ℓ) → Prop} : (∀ p ∈ T, Q p) ↔ ∀ j, Q (j, (C j).1) := by
    simp only [T, Finset.forall_mem_image, Finset.mem_univ, true_imp_iff]
  have square := opNorm_operatorOf_mul_proj_sq_le (S.potential_nonneg s) (S.potential_le_one s) T (fun p => (C p.1).2)
    fun D knows => S.potential_eq_zero s D (all.1 knows) solution
  have few : 2 * T.card ≤ 2 ^ ℓ :=
    calc 2 * T.card ≤ leaves ℓ * leaves ℓ :=
          Nat.mul_le_mul (le_trans (by norm_num) (le_leaves large)) (Finset.card_image_le.trans (by simp))
      _ ≤ 2 ^ ℓ := sq (leaves ℓ) ▸ leaves_sq_le large
  have many : 2 * T.card * ((2 ^ ℓ) ^ 2) ^ 2 ≤ Fintype.card (Entry ℓ) :=
    ((Nat.mul_le_mul_right _ few).trans_eq (by ring)).trans (pow_le_card_entry large (e := 5) (by norm_num))
  simp only [all] at square
  simp only [solution, true_and]
  refine le_of_sq_le_sq (square.trans ?_) (by positivity)
  rw [div_pow, one_pow, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
  exact_mod_cast many

end QuantumMerkle.Setup
