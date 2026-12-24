import Shared.ProofSystems.Algebraic
import Shared.ProofSystems.Resolution.Basic
import Shared.Algebra.MvPolynomial.Basic
/-!
# The algebraic systems are sound, and sum-of-squares is complete
-/
noncomputable section
namespace ProofSystems
open MvPolynomial Classical
variable {V K : Type} [DecidableEq V] [Field K] {Φ : CNF V} {x : V → Bool}

/-- An assignment, as the values of the twin variables. -/
abbrev twinPoint (x : V → Bool) : Literal V → K := fun l => if x l.1 = l.2 then 1 else 0

theorem Clause.prod_false (A : Clause V) :
    ∏ l ∈ A.toFinset, (if x l.1 = l.2 then 0 else 1 : K) = if A.Holds x then 0 else 1 := by
  by_cases h : A.Holds x
  · rw [ite_eq_left h]
    obtain ⟨l, hl, h⟩ := h
    exact Finset.prod_eq_zero (List.mem_toFinset.2 hl) (ite_eq_left h)
  · rw [ite_eq_right h]
    exact Finset.prod_eq_one fun l hl => ite_eq_right fun e => h ⟨l, List.mem_toFinset.1 hl, e⟩

theorem Clause.eval_polynomial (A : Clause V) : eval (cubePoint x) (A.polynomial K) = if A.Holds x then 0 else 1 := by
  rw [polynomial, map_prod, ← A.prod_false]
  exact Finset.prod_congr rfl fun ⟨v, b⟩ _ => by cases b <;> cases h : x v <;> simp [cubePoint, h]

theorem Clause.eval_twinMonomial (A : Clause V) : eval (twinPoint x) (A.twinMonomial K) = if A.Holds x then 0 else 1 := by
  rw [twinMonomial, map_prod, ← A.prod_false]
  exact Finset.prod_congr rfl fun ⟨v, b⟩ _ => by cases b <;> cases h : x v <;> simp [twinPoint, h]

theorem CNF.equations.eval_eq_zero {p : MvPolynomial V K} (h : Φ.equations K p) (hx : Φ.Holds x) :
    eval (cubePoint x) p = 0 := by
  cases h with
  | clause h => rw [Clause.eval_polynomial, ite_eq_left (hx _ h)]
  | boolean v => cases h : x v <;> simp [cubePoint, h]

theorem CNF.twinEquations.eval_eq_zero {p : MvPolynomial (Literal V) K} (h : Φ.twinEquations K p) (hx : Φ.Holds x) :
    eval (twinPoint x) p = 0 := by
  cases h with
  | clause h => rw [Clause.eval_twinMonomial, ite_eq_left (hx _ h)]
  | boolean v => cases h : x v <;> simp [twinPoint, h]
  | twin v => cases h : x v <;> simp [twinPoint, h]

variable {Axiom : MvPolynomial V K → Prop}

omit [DecidableEq V] in
/-- **Soundness of polynomial calculus.** Refuted axioms have no common zero. -/
theorem PolynomialCalculus.Refutation.sound {lines : List (MvPolynomial V K)} (h : Refutation Axiom lines) :
    ¬∃ y, ∀ p, Axiom p → eval y p = 0 := by
  rintro ⟨y, hy⟩
  have := h.1.forall_mem (P := fun p => eval y p = 0) (fun ps p hr hps => by
    cases hr with
    | given h => exact hy _ h
    | combine a b p q => simp [hps p (by simp), hps q (by simp)]
    | multiply v p => simp [hps p (by simp)]) _ h.2
  simp at this

theorem PolynomialCalculus.Refutation.unsatisfiable {lines : List (MvPolynomial V K)}
    (h : Refutation (Φ.equations K) lines) : ¬Φ.Satisfiable :=
  fun ⟨_, hx⟩ => h.sound ⟨_, fun _ hp => hp.eval_eq_zero hx⟩

theorem PolynomialCalculus.Refutation.unsatisfiable_of_twins {lines : List (MvPolynomial (Literal V) K)}
    (h : Refutation (Φ.twinEquations K) lines) : ¬Φ.Satisfiable :=
  fun ⟨_, hx⟩ => h.sound ⟨_, fun _ hp => hp.eval_eq_zero hx⟩

omit [DecidableEq V] in
/-- **Soundness of Nullstellensatz.** -/
theorem Nullstellensatz.RefutableInDegree.sound {d : ℕ} (h : RefutableInDegree Axiom d) :
    ¬∃ y, ∀ p, Axiom p → eval y p = 0 := by
  rintro ⟨y, hy⟩
  obtain ⟨terms, hterms, hsum⟩ := h
  have := congrArg (eval y) hsum
  rw [map_list_sum, map_one, List.sum_eq_zero] at this
  · exact zero_ne_one this
  · exact List.forall_mem_map.2 (List.forall_mem_map.2 fun t ht => by simp [hy _ (hterms t ht).1])

/-- **Soundness of sum-of-squares.** -/
theorem SumOfSquares.sound (R : SumOfSquares Φ) : ¬Φ.Satisfiable := by
  rintro ⟨x, hx⟩
  have identity : eval (twinPoint x) _ = (-1 : ℝ) := R.identity x
  rw [map_add, map_sum, Finset.sum_eq_zero fun j _ => by
    rw [map_mul, Clause.eval_twinMonomial, ite_eq_left (hx _ (List.get_mem ..)), mul_zero]] at identity
  have : 0 ≤ eval (twinPoint x) (R.squared.map (· ^ 2)).sum := by
    rw [map_list_sum]
    exact List.sum_nonneg (List.forall_mem_map.2 (List.forall_mem_map.2 fun Q _ => by rw [map_pow]; exact sq_nonneg _))
  linarith

/-- Multiply each clause by the indicator that the earlier clauses hold. The sum then indicates that some clause fails. -/
private theorem exists_multipliers (Φ : CNF V) : ∃ P : Fin Φ.length → MvPolynomial (Literal V) ℝ, ∀ x, ¬Φ.Holds x →
    eval (twinPoint x) (∑ j, P j * Clause.twinMonomial ℝ (Φ.get j)) = -1 := by
  induction Φ with
  | nil => exact ⟨0, fun x h => (h (by simp [CNF.Holds])).elim⟩
  | cons A Φ ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Fin.cons (α := fun _ => MvPolynomial (Literal V) ℝ) (-1) fun j => (1 - A.twinMonomial ℝ) * P j, fun x hx => ?_⟩
    refine (congrArg _ (Fin.sum_univ_succ _)).trans ?_
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, List.get_cons_succ', List.get_cons_zero]
    rw [map_add, map_mul, map_mul, map_sub, Clause.eval_twinMonomial]
    by_cases hA : A.Holds x
    · rw [hP x fun h => hx (List.forall_mem_cons.2 ⟨hA, h⟩)]; simp [hA]
    · simp [hA]

theorem SumOfSquares.refutable_iff : Nonempty (SumOfSquares Φ) ↔ ¬Φ.Satisfiable := by
  refine ⟨fun ⟨R⟩ => R.sound, fun h => ?_⟩
  obtain ⟨P, hP⟩ := exists_multipliers Φ
  exact ⟨[], P, fun x => by rw [List.map_nil, List.sum_nil, zero_add]; exact hP x fun hx => h ⟨x, hx⟩⟩

end ProofSystems
