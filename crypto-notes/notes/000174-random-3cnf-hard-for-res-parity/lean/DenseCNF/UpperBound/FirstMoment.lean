import DenseCNF.UpperBound.AlmostBinary
import Shared.LinearAlgebra.Estimates
import Shared.ProofSystems.RandomCNF.OneClause
/-!
# The almost binary clauses of a random formula are unsatisfiable

This is the first moment method. If we expect an assignment to falsify `n` of these clauses, then it satisfies them all
with probability at most `e⁻ⁿ`, and there are only `2ⁿ` assignments.
-/
namespace DenseCNF.Easy
open ProofSystems RandomCNF Finset
variable {n k m j : ℕ}

/-- One more random literal is false at `x` with probability `1 / 2`. -/
theorem clauseProb_cons (hk : k < n) (x : Fin n → Bool) {A B : Clause (Fin n) → Prop}
    (extend : ∀ C v, A C → B ((v, !x v) :: C)) : clauseProb n k A / 2 ≤ clauseProb n (k + 1) B := by
  classical
  let unused (c : ProperClause n k) : Finset (Fin n) := (univ.image fun i => (c.1 i).1)ᶜ
  have count : #{c : ProperClause n k | A (List.ofFn c.1)} * (n - k) ≤
      #{c : ProperClause n (k + 1) | B (List.ofFn c.1)} := by
    have choices (c) : #(unused c) = n - k := by simp [unused, card_compl, card_image_of_injective _ c.2]
    rw [← sum_const_nat fun c _ => choices c, ← card_sigma]
    refine card_le_card_of_surjOn (fun c => ⟨⟨Fin.tail c.1, c.2.comp (Fin.succ_injective k)⟩, (c.1 0).1⟩) ?_
    intro ⟨c, v⟩ h
    obtain ⟨hc, hv⟩ : A (List.ofFn c.1) ∧ ∀ i, (c.1 i).1 ≠ v := by simpa [unused] using h
    refine ⟨⟨Fin.cons (v, !x v) c.1, ?_⟩, by simpa using extend _ v hc, rfl⟩
    show Function.Injective (Prod.fst ∘ _)
    rw [Fin.comp_cons, Fin.cons_injective_iff]
    exact ⟨by simpa using hv, c.2⟩
  have pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  have total : Fintype.card (ProperClause n (k + 1)) = Fintype.card (ProperClause n k) * 2 * (n - k) := by
    rw [card_properClause, card_properClause, Nat.descFactorial_succ]; ring
  rw [clauseProb, clauseProb, total, div_div, ← mul_div_mul_right _ _ pos.ne', Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
  exact div_le_div_of_nonneg_right (mod_cast count) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zero_le_two) pos.le)

/-- The probability that a random clause of width `k + 2` is false at a given point, and has its last `k` literals on
the first `j` variables. -/
noncomputable def chance (n k j : ℕ) : ℝ := j.descFactorial k / n.descFactorial k / 2 ^ (k + 2)

theorem chance_le (hk : k + 2 ≤ n) (hj : j ≤ n) (x : Fin n → Bool) :
    chance n k j ≤ clauseProb n (k + 2) fun C => AlmostBinary j C ∧ ¬C.Holds x :=
  calc chance n k j = clauseProb n k (fun C => (∀ l ∈ C, l.1 < j) ∧ ¬C.Holds x) / 2 / 2 := by
        rw [clauseProb_eq (fun v => {!x v}) 1 {v | v < j} (fun _ _ => card_singleton _), Fin.card_filter_val_lt,
          min_eq_right hj, chance, Nat.cast_one]
        · simp only [pow_succ, inv_pow, div_eq_mul_inv, one_mul, mul_inv, mul_assoc]
        · simp only [Clause.Holds, List.mem_ofFn, mem_filter, mem_univ, mem_singleton]
          grind
    _ ≤ clauseProb n (k + 1) (fun C => (∃ l₂, ∀ l ∈ C, l.1 < j ∨ l = l₂) ∧ ¬C.Holds x) / 2 := by
        gcongr
        exact clauseProb_cons (by omega) x fun C v h => ⟨⟨(v, !x v), by grind⟩, by simpa using h.2⟩
    _ ≤ _ := clauseProb_cons hk x fun C v ⟨⟨l₂, _⟩, h⟩ => ⟨⟨(v, !x v), l₂, by grind⟩, by simpa using h⟩

/-- **The first moment bound.** -/
theorem prob_no_contradiction_le (hk : k + 2 ≤ n) (hj : j ≤ n) (many : n ≤ m * chance n k j) :
    prob n (k + 2) m (fun Φ => ¬AlmostBinaryContradiction j Φ) ≤ (2 / Real.exp 1) ^ n := by
  have survives (x) : prob n (k + 2) m (fun Φ => ∀ C ∈ Φ, ¬(AlmostBinary j C ∧ ¬C.Holds x)) ≤ Real.exp (-n) := by
    have complement := clauseProb_not hk fun C => AlmostBinary j C ∧ ¬C.Holds x
    rw [prob_forall_mem, complement]
    refine (Real.one_sub_pow_le_exp_neg_mul (sub_nonneg.1 (complement ▸ clauseProb_nonneg)) m).trans ?_
    exact Real.exp_le_exp.2 (neg_le_neg (many.trans (mul_le_mul_of_nonneg_left (chance_le hk hj x) m.cast_nonneg)))
  calc _ ≤ ∑ x : Fin n → Bool, prob n (k + 2) m fun Φ => ∀ C ∈ Φ, ¬(AlmostBinary j C ∧ ¬C.Holds x) :=
        prob_le_sum _ _ fun ω h => by simpa [AlmostBinaryContradiction] using h
    _ ≤ ∑ _x : Fin n → Bool, Real.exp (-n) := sum_le_sum fun x _ => survives x
    _ = _ := by rw [div_pow, Real.exp_one_pow]; simp [Real.exp_neg, div_eq_mul_inv]

end DenseCNF.Easy
