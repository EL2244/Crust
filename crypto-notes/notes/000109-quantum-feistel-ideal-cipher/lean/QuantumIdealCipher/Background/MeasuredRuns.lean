import QuantumIdealCipher.Background.Blocks
import Shared.Probability.Uniform

/-! # Runs of a distinguisher who measures her interfaces

Her measurements lose no probability, and she cannot tell an oracle from the same oracle with a larger memory.
The last section describes the rest of a run from any state, which is the form in which distinguishers are built. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {Q R W W' : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W'] {S : StatefulOracle Q} {O : Op R}

/-! ## One query -/

variable (S O) in
/-- The part of the state in which the query goes to `S` (if `b` is true) or to `O`, after that query. There have been
`j` calls to `S` before it. -/
def answerTo (j : ℕ) (b : Bool) (ψ : Ket (((Q ⊕ R) × W) × S.Memory)) : Ket (((Q ⊕ R) × W) × S.Memory) :=
  onOuter ((S.beside O).call j) *ᵥ proj (fun z => z.1.1.isLeft = b) *ᵥ ψ

theorem answerTo_inl (j b) (ψ : Ket (((Q ⊕ R) × W) × S.Memory)) (x w m) :
    answerTo S O j b ψ ((.inl x, w), m) = if b then (S.call j *ᵥ fun p => ψ ((.inl p.1, w), p.2)) (x, m) else 0 := by
  rw [answerTo, beside_inl]
  simp only [proj_mulVec]
  cases b <;> simp [mulVec, dotProduct]

theorem answerTo_inr (j b) (ψ : Ket (((Q ⊕ R) × W) × S.Memory)) (x w m) :
    answerTo S O j b ψ ((.inr x, w), m) = if b then 0 else (O *ᵥ fun y => ψ ((.inr y, w), m)) x := by
  rw [answerTo, beside_inr]
  simp only [proj_mulVec]
  cases b <;> simp [mulVec, dotProduct]

theorem sum_normSq_answerTo (valid : S.IsValid) (unitary : IsUnitary O) (j) (ψ : Ket (((Q ⊕ R) × W) × S.Memory)) :
    ∑ b, normSq (answerTo S O j b ψ) = normSq ψ := by
  simp only [answerTo, ((valid.beside unitary).call_isUnitary j).onOuter.normSq_mulVec, ← outcomeProb_eq_normSq,
    Fintype.sum_bool, ← Bool.not_eq_true, outcomeProb_add_not]

/-! ## A whole run -/

section
variable (D : QueryAlgorithm (Q ⊕ R) Bool)

theorem measuredState_cons (b : Bool) (l : List Bool) : measuredState D S O (b :: l) =
    D.step l.length ⊗ₖ (1 : Op S.Memory) *ᵥ answerTo S O (l.count true) b (measuredState D S O l) := rfl

/-- A sum over the outcomes of `t + 1` measurements, with the last one set apart. -/
theorem sum_outcomes_succ (t : ℕ) (f : List Bool → ℝ) :
    ∑ o : Fin (t + 1) → Bool, f (List.ofFn o) = ∑ o : Fin t → Bool, ∑ b, f (b :: List.ofFn o) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun b _ => congrArg f List.ofFn_succ

theorem sum_normSq_measuredState (valid : S.IsValid) (unitary : IsUnitary O) (t : ℕ) :
    ∑ o : Fin t → Bool, normSq (measuredState D S O (List.ofFn o)) = 1 := by
  induction t with
  | zero => simpa [measuredState, IsState] using D.start_isState.tensor valid.start_isState
  | succ t ih =>
    rw [sum_outcomes_succ t fun l => normSq (measuredState D S O l), ← ih]
    simp only [measuredState_cons,
      fun t => ((D.step_isUnitary t).kronecker (isUnitary_one (ι := S.Memory))).normSq_mulVec,
      sum_normSq_answerTo valid unitary]

theorem measuredAcceptance_mem (valid : S.IsValid) (unitary : IsUnitary O) :
    measuredAcceptance D S O ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => outcomeProb_nonneg .., ?_⟩
  rw [← sum_normSq_measuredState D valid unitary D.queries]
  exact Finset.sum_le_sum fun _ _ => (outcomeProb_mono _ fun _ _ => trivial).trans (outcomeProb_true _).le

/-- Her chance of accepting, on average over the oracles, is a probability. -/
theorem ex_measuredAcceptance_mem {α : Type} (μ : Law α) {S : α → StatefulOracle Q} {O : α → Op R}
    (valid : ∀ a, (S a).IsValid) (unitary : ∀ a, IsUnitary (O a)) :
    (μ.ex fun a => measuredAcceptance D (S a) (O a)) ∈ Set.Icc 0 1 :=
  have each (a) := measuredAcceptance_mem D (valid a) (unitary a)
  ⟨μ.ex_nonneg _ fun a => (each a).1, (μ.ex_mono fun a => (each a).2).trans (μ.ex_const 1).le⟩

/-- Embedding the memory of an oracle in a larger one makes no difference. -/
theorem measuredAcceptance_of_actsOn {S' : StatefulOracle Q} (valid : S.IsValid) (valid' : S'.IsValid)
    (unitary : IsUnitary O) {ι : S.Memory → S'.Memory} (injective : ι.Injective)
    (start : ∀ m, S'.start (ι m) = S.start m) (call : ∀ j < D.queries, ActsOn (S'.call j) (Prod.map id ι) (S.call j)) :
    measuredAcceptance D S' O = measuredAcceptance D S O := by
  have same (l : List Bool) (short : l.length ≤ D.queries) (x m) :
      measuredState D S' O l (x, ι m) = measuredState D S O l (x, m) := by
    induction l generalizing x m with
    | nil => exact congrArg (D.start x * ·) (start m)
    | cons b l ih =>
      simp only [measuredState_cons, kronecker_one_mulVec]
      refine congrFun (congrArg _ (funext ?_)) x
      rintro ⟨y | y, w⟩ <;> simp only [answerTo_inl, answerTo_inr, ← ih (Nat.le_of_succ_le short)]
      split_ifs
      exacts [call _ (List.count_le_length.trans_lt short) _ (y, m), rfl]
  -- So no event is less likely with the larger memory. Both totals are 1.
  have le (E : (Q ⊕ R) × D.Work → Prop) :
      ∑ o : Fin D.queries → Bool, outcomeProb (measuredState D S O (List.ofFn o)) (E ·.1) ≤
        ∑ o : Fin D.queries → Bool, outcomeProb (measuredState D S' O (List.ofFn o)) (E ·.1) := by
    refine Finset.sum_le_sum fun o _ =>
      le_of_eq_of_le ?_ (outcomeProb_comp_le (Function.injective_id.prodMap injective) _ _)
    exact congrArg (outcomeProb · _) (funext fun p => (same _ (by simp) p.1 p.2).symm)
  have total {Z : StatefulOracle Q} (valid : Z.IsValid) : measuredAcceptance D Z O +
      ∑ o : Fin D.queries → Bool, outcomeProb (measuredState D Z O (List.ofFn o)) (¬ D.output ·.1 = true) = 1 := by
    simp only [measuredAcceptance, ← Finset.sum_add_distrib, outcomeProb_add_not,
      sum_normSq_measuredState D valid unitary]
  exact le_antisymm (by linarith [le (¬ D.output · = true), total valid, total valid']) (le (D.output · = true))

end

/-! ## The rest of a run -/

variable (S O) in
/-- The probability of the event `E` after `r` more queries, when there have been `j` calls to `S`. The step `step r` is
taken when `r` queries remain. -/
def measuredFrom (step : ℕ → Op ((Q ⊕ R) × W)) (E : (Q ⊕ R) × W → Prop) :
    (r j : ℕ) → Ket (((Q ⊕ R) × W) × S.Memory) → ℝ
  | 0, _, ψ => outcomeProb ψ (E ·.1)
  | r + 1, j, ψ =>
    ∑ b : Bool, measuredFrom step E r (j + b.toNat) (step r ⊗ₖ (1 : Op S.Memory) *ᵥ answerTo S O j b ψ)

theorem measuredAcceptance_eq_measuredFrom (D : QueryAlgorithm (Q ⊕ R) Bool) (step : ℕ → Op ((Q ⊕ R) × D.Work))
    (reversed : ∀ t r, t + (r + 1) = D.queries → D.step t = step r) :
    measuredAcceptance D S O = measuredFrom S O step (D.output · = true) D.queries 0 (tensor D.start S.start) := by
  let rest (r : ℕ) (l : List Bool) := measuredFrom S O step (D.output · = true) r (l.count true) (measuredState D S O l)
  suffices ∀ t r, t + r = D.queries → ∑ o : Fin t → Bool, rest r (List.ofFn o) = rest D.queries [] from this _ 0 rfl
  intro t
  induction t with
  | zero => intro r total; simp [← total]
  | succ t ih =>
    intro r total
    rw [← ih (r + 1) (by omega), sum_outcomes_succ]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [rest, measuredState_cons, List.length_ofFn, reversed t r (by omega)]
    cases b <;> simp

variable {step : ℕ → Op ((Q ⊕ R) × W)} {E : (Q ⊕ R) × W → Prop} {r j : ℕ}

theorem measuredFrom_zero : measuredFrom S O step E r j 0 = 0 := by
  induction r generalizing j with
  | zero => simp [measuredFrom, outcomeProb]
  | succ r ih => simp only [measuredFrom, answerTo, mulVec_zero, ih, Finset.sum_const_zero]

theorem measuredFrom_false (ψ) : measuredFrom S O step (fun _ => False) r j ψ = 0 := by
  induction r generalizing j ψ with
  | zero => exact outcomeProb_false _
  | succ r ih => simp only [measuredFrom, ih, Finset.sum_const_zero]

theorem measuredFrom_true (valid : S.IsValid) (unitary : IsUnitary O) (steps : ∀ i, IsUnitary (step i)) (ψ) :
    measuredFrom S O step (fun _ => True) r j ψ = normSq ψ := by
  induction r generalizing j ψ with
  | zero => exact outcomeProb_true _
  | succ r ih =>
    simp only [measuredFrom, ih, ((steps r).kronecker isUnitary_one).normSq_mulVec, sum_normSq_answerTo valid unitary]

/-- If the interface of the next query is certain, measuring it does nothing. -/
theorem measuredFrom_succ_of_certain {b : Bool} {ψ} (certain : ∀ p, p.1.1.isLeft ≠ b → ψ p = 0) :
    measuredFrom S O step E (r + 1) j ψ = measuredFrom S O step E r (j + b.toNat)
      (step r ⊗ₖ (1 : Op S.Memory) *ᵥ onOuter ((S.beside O).call j) *ᵥ ψ) := by
  have kept : proj (fun z => z.1.1.isLeft = b) *ᵥ ψ = ψ := funext fun p => by
    by_cases side : p.1.1.isLeft = b <;> simp [proj_mulVec, side, certain]
  have lost (b' : Bool) (other : b' ≠ b) : proj (fun z => z.1.1.isLeft = b') *ᵥ ψ = 0 := funext fun p => by
    by_cases side : p.1.1.isLeft = b' <;> simp [proj_mulVec, side, certain, other]
  rw [measuredFrom, Fintype.sum_eq_single b, answerTo, kept]
  intro b' other
  simp only [answerTo, lost b' other, mulVec_zero, measuredFrom_zero]

/-- Two parts of the workspace that never interfere. -/
theorem measuredFrom_sum {step : ℕ → Op ((Q ⊕ R) × (W ⊕ W'))} (step₁ : ℕ → Op ((Q ⊕ R) × W))
    (step₂ : ℕ → Op ((Q ⊕ R) × W')) {E}
    (blocks : ∀ i < r, ActsOn (step i) (Prod.map id .inl) (step₁ i) ∧ ActsOn (step i) (Prod.map id .inr) (step₂ i))
    (ψ) :
    measuredFrom S O step E r j ψ =
      measuredFrom S O step₁ (E ∘ Prod.map id .inl) r j (fun p => ψ (Prod.map id .inl p.1, p.2)) +
      measuredFrom S O step₂ (E ∘ Prod.map id .inr) r j fun p => ψ (Prod.map id .inr p.1, p.2) := by
  induction r generalizing j ψ with
  | zero =>
    simp only [measuredFrom, outcomeProb, Fintype.sum_prod_type, Fintype.sum_sum_type (α₁ := W), Finset.sum_add_distrib]
    rfl
  | succ r ih =>
    obtain ⟨first, second⟩ := blocks r r.lt_succ_self
    simp only [measuredFrom, ih fun i hi => blocks i (by omega), Finset.sum_add_distrib]
    congr 1
    all_goals
      refine Finset.sum_congr rfl fun b _ => congrArg _ (funext fun p => ?_)
      simp only [kronecker_one_mulVec, first _ _, second _ _]
      refine congrFun (congrArg _ (funext ?_)) _
      rintro ⟨x | x, w⟩ <;> simp only [Prod.map, id, answerTo_inl, answerTo_inr]

end QuantumIdealCipher
