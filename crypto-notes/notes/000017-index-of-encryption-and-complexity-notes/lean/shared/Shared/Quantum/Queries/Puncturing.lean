import Shared.Quantum.Queries.Search

/-! # One-way to hiding

These are the theorems of Ambainis, Hamburg and Unruh (*Quantum security proofs using semi-classical oracles*). The sample `ω`
chooses the two oracles, the set on which they differ and the input of the algorithm, with any joint distribution. For the
bounds in terms of query depth, take the oracles `parallel p O` and use `AgreeOff.parallel`. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {Ω : Type*} {Q Out : Type} [Fintype Q] [DecidableEq Q]

/-! ## The punctured run -/

namespace QueryAlgorithm
variable (A : QueryAlgorithm Q Out) {O O' : Op Q} {S : Q → Prop}

theorem guessProb_nonneg (O : Op Q) (S : Q → Prop) : 0 ≤ A.guessProb O S :=
  div_nonneg (A.queryWeight_nonneg O S) (Nat.cast_nonneg _)

theorem queryWeight_eq_mul_guessProb (O : Op Q) (S : Q → Prop) : A.queryWeight O S = A.queries * A.guessProb O S := by
  by_cases h : A.queries = 0
  · simp [queryWeight, h]
  · rw [guessProb, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h)]

theorem findProb_nonneg (O : Op Q) (S : Q → Prop) : 0 ≤ A.findProb O S := sum_nonneg fun _ _ => outcomeProb_nonneg _ _

@[simp] theorem puncturedState_zero (O : Op Q) (S : Q → Prop) : A.puncturedState O S 0 = A.start := one_mulVec _

theorem puncturedState_succ (O : Op Q) (S : Q → Prop) (t : ℕ) : A.puncturedState O S (t + 1) =
    A.step t *ᵥ O ⊗ₖ (1 : Op A.Work) *ᵥ (proj fun z : Q × A.Work => ¬S z.1) *ᵥ A.puncturedState O S t := by
  simp only [puncturedState, evolve_succ, mulVec_mulVec, Matrix.mul_assoc]

/-- The punctured run does not see the oracle on `S`. -/
theorem puncturedState_congr (h : AgreeOff O O' S) : ∀ t, A.puncturedState O S t = A.puncturedState O' S t
  | 0 => by simp
  | t + 1 => by rw [puncturedState_succ, puncturedState_succ, h.mulVec_proj, puncturedState_congr h t]

theorem findProb_congr (h : AgreeOff O O' S) : A.findProb O S = A.findProb O' S := by
  simp only [findProb, A.puncturedState_congr h]

theorem puncturedProb_congr (h : AgreeOff O O' S) (E : Out → Prop) : A.puncturedProb O S E = A.puncturedProb O' S E := by
  simp only [puncturedProb, A.puncturedState_congr h]

/-- Find has exactly the probability that the remaining branch lacks. -/
theorem findProb_add_normSq (hO : IsUnitary O) (S : Q → Prop) :
    A.findProb O S + normSq (A.puncturedState O S A.queries) = 1 := by
  rw [findProb]
  induction A.queries with
  | zero => simpa using A.start_isState.normSq_eq
  | succ t ih =>
    rwa [sum_range_succ, puncturedState_succ, (A.step_isUnitary t).normSq_mulVec,
      (hO.kronecker isUnitary_one).normSq_mulVec, ← outcomeProb_eq_normSq, add_assoc, outcomeProb_add_not]

theorem findProb_le_one (hO : IsUnitary O) (S : Q → Prop) : A.findProb O S ≤ 1 :=
  (le_add_of_nonneg_right (normSq_nonneg _)).trans (A.findProb_add_normSq hO S).le

/-- Each measurement removes a vector whose squared length is its share of Find. -/
theorem norm₂_puncturedState_sub_le (hO : IsUnitary O) (S : Q → Prop) {t : ℕ} (ht : t ≤ A.queries) :
    ‖A.puncturedState O S t - A.state O t‖₂ ≤ √(A.queries * A.findProb O S) := by
  have hU (s : ℕ) : IsUnitary (A.step s * O ⊗ₖ (1 : Op A.Work)) := (A.step_isUnitary s).mul (hO.kronecker isUnitary_one)
  have := norm₂_sub_evolve_le (fun s χ => ((hU s).norm₂_mulVec χ).le) (A.puncturedState O S) t
  rw [puncturedState_zero] at this
  refine this.trans (le_trans (sum_le_sum fun s _ => ?_) (sum_sqrt_le_sqrt_mul (fun _ => outcomeProb_nonneg _ _) ht))
  rw [puncturedState_succ, mulVec_mulVec, ← mulVec_sub, (hU s).norm₂_mulVec, norm₂_sub_comm, sqrt_outcomeProb,
    ← eq_sub_of_add_eq (proj_mulVec_add_not (fun z : Q × A.Work => S z.1) _)]

/-- Puncturing raises the probability of a query in `S` by a factor of at most 4. -/
theorem findProb_le_queryWeight (hO : IsUnitary O) (S : Q → Prop) : A.findProb O S ≤ 4 * A.queryWeight O S := by
  classical
  let E (z : Q × A.Work) : Prop := S z.1
  let e (t : ℕ) := A.state O t - A.puncturedState O S t
  -- At each query, the difference of the two runs trades its own part in `S` for that of the plain run.
  have step (t : ℕ) : normSq (e (t + 1)) + outcomeProb (e t) E = normSq (e t) + outcomeProb (A.state O t) E := by
    simp only [e]
    rw [state_succ, puncturedState_succ, ← mulVec_sub, ← mulVec_sub, (A.step_isUnitary t).normSq_mulVec,
      (hO.kronecker isUnitary_one).normSq_mulVec]
    simp only [normSq, outcomeProb_eq, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by by_cases hz : S z.1 <;> simp [proj_mulVec, E, hz, add_comm]
  have total (t : ℕ) :
      normSq (e t) + ∑ s ∈ range t, outcomeProb (e s) E = ∑ s ∈ range t, outcomeProb (A.state O s) E := by
    induction t with
    | zero => simp [e]
    | succ t ih => rw [sum_range_succ, sum_range_succ]; linarith [step t]
  have each (s : ℕ) :
      outcomeProb (A.puncturedState O S s) E ≤ 2 * outcomeProb (A.state O s) E + 2 * outcomeProb (e s) E := by
    rw [← sub_sub_cancel (A.state O s) (A.puncturedState O S s)]
    simp only [outcomeProb_eq_normSq]
    rw [mulVec_sub _ _ (e s), normSq_sub]
    linarith [normSq_add (proj E *ᵥ A.state O s) (proj E *ᵥ e s), normSq_nonneg (proj E *ᵥ A.state O s + proj E *ᵥ e s)]
  refine (sum_le_sum fun s _ => each s).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  show _ ≤ 4 * ∑ s ∈ range A.queries, outcomeProb (A.state O s) E
  linarith [total A.queries, normSq_nonneg (e A.queries)]

/-- A hidden set that contains each query with probability at most `ε` is found with probability at most 4qε. -/
theorem ex_findProb_le (μ : Law Ω) (hO : IsUnitary O) {S : Ω → Q → Prop} {ε : ℝ} (hε : ∀ q, μ.pr (S · q) ≤ ε) :
    (μ.ex fun ω => A.findProb O (S ω)) ≤ 4 * A.queries * ε := by
  refine (μ.ex_mono fun ω => A.findProb_le_queryWeight hO (S ω)).trans ?_
  rw [μ.ex_const_mul]
  linarith [A.ex_queryWeight_le μ hO hε]

end QueryAlgorithm

/-! ## The theorems -/

variable (μ : Law Ω) (A : Ω → QueryAlgorithm Q Out) {q : ℕ} (hq : ∀ ω, (A ω).queries ≤ q) {O O' : Ω → Op Q}
  {S : Ω → Q → Prop}
include hq

theorem ex_queryWeight_le_guessProb (O : Ω → Op Q) (S : Ω → Q → Prop) :
    (μ.ex fun ω => (A ω).queryWeight (O ω) (S ω)) ≤ q * μ.ex fun ω => (A ω).guessProb (O ω) (S ω) := by
  rw [← μ.ex_const_mul]
  exact μ.ex_mono fun ω => ((A ω).queryWeight_eq_mul_guessProb _ _).trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hq ω)) ((A ω).guessProb_nonneg _ _))

theorem sqrt_ex_queryWeight_le_guessProb (O : Ω → Op Q) (S : Ω → Q → Prop) :
    2 * √(q * μ.ex fun ω => (A ω).queryWeight (O ω) (S ω)) ≤ 2 * q * √(μ.ex fun ω => (A ω).guessProb (O ω) (S ω)) := by
  have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ex_queryWeight_le_guessProb μ A hq O S) q.cast_nonneg)
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)] at this
  linarith

variable (hO : ∀ ω, IsUnitary (O ω))
include hO

/-- **Search in a semi-classical oracle** (their Theorem 2): P_find ≤ 4 q P_guess. -/
theorem ex_findProb_le_guessProb (S : Ω → Q → Prop) :
    (μ.ex fun ω => (A ω).findProb (O ω) (S ω)) ≤ 4 * q * μ.ex fun ω => (A ω).guessProb (O ω) (S ω) := by
  refine (μ.ex_mono fun ω => (A ω).findProb_le_queryWeight (hO ω) (S ω)).trans ?_
  rw [μ.ex_const_mul]
  linarith [ex_queryWeight_le_guessProb μ A hq O S]

/-- The plain run against the punctured run without Find. -/
theorem abs_sqrt_ex_puncturedProb_sub_le (S : Ω → Q → Prop) (E : Ω → Out → Prop) :
    |√(μ.ex fun ω => (A ω).puncturedProb (O ω) (S ω) (E ω)) - √(μ.ex fun ω => (A ω).prob (O ω) (E ω))| ≤
      √(q * μ.ex fun ω => (A ω).findProb (O ω) (S ω)) := by
  have hw ω := (A ω).findProb_nonneg (O ω) (S ω)
  rw [Real.sqrt_mul q.cast_nonneg]
  refine abs_sqrt_ex_sub_le_mul_sqrt μ (Real.sqrt_nonneg _) (fun _ => outcomeProb_nonneg _ _)
    (fun ω => (A ω).prob_nonneg _ _) hw fun ω => ?_
  refine (abs_sqrt_outcomeProb_sub_le _ _ _).trans (((A ω).norm₂_puncturedState_sub_le (hO ω) _ le_rfl).trans ?_)
  rw [← Real.sqrt_mul q.cast_nonneg]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hq ω)) (hw ω))

variable (hO' : ∀ ω, IsUnitary (O' ω)) (h : ∀ ω, AgreeOff (O ω) (O' ω) (S ω)) (E : Ω → Out → Prop)
include hO' h

/-- **One-way to hiding** (their Theorem 3): |P_left − P_right| ≤ 2 q √P_guess. -/
theorem oneWayToHiding : |(μ.ex fun ω => (A ω).prob (O ω) (E ω)) - μ.ex fun ω => (A ω).prob (O' ω) (E ω)| ≤
    2 * q * √(μ.ex fun ω => (A ω).guessProb (O ω) (S ω)) :=
  (abs_ex_prob_sub_le μ A hq hO hO' h E).trans (sqrt_ex_queryWeight_le_guessProb μ A hq O S)

theorem oneWayToHiding_sqrt : |√(μ.ex fun ω => (A ω).prob (O ω) (E ω)) - √(μ.ex fun ω => (A ω).prob (O' ω) (E ω))| ≤
    2 * q * √(μ.ex fun ω => (A ω).guessProb (O ω) (S ω)) :=
  (abs_sqrt_ex_prob_sub_le μ A hq hO hO' h E).trans (sqrt_ex_queryWeight_le_guessProb μ A hq O S)

/-- Both runs are close to their common punctured run. -/
theorem norm₂_state_sub_le_findProb (ω : Ω) :
    ‖(A ω).state (O ω) (A ω).queries - (A ω).state (O' ω) (A ω).queries‖₂ ≤ 2 * √(q * (A ω).findProb (O ω) (S ω)) := by
  have left := (A ω).norm₂_puncturedState_sub_le (hO ω) (S ω) le_rfl
  have right := (A ω).norm₂_puncturedState_sub_le (hO' ω) (S ω) le_rfl
  rw [norm₂_sub_comm] at left
  rw [← (A ω).puncturedState_congr (h ω), ← (A ω).findProb_congr (h ω)] at right
  refine ((norm₂_triangle _ _ _).trans (add_le_add left right)).trans ?_
  linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hq ω)) ((A ω).findProb_nonneg (O ω) (S ω)))]

/-- **Semi-classical one-way to hiding** (their Theorem 1, with q in place of q + 1): |P_left − P_right| ≤ 2 √(q P_find). -/
theorem semiClassical_oneWayToHiding :
    |(μ.ex fun ω => (A ω).prob (O ω) (E ω)) - μ.ex fun ω => (A ω).prob (O' ω) (E ω)| ≤
      2 * √(q * μ.ex fun ω => (A ω).findProb (O ω) (S ω)) := by
  rw [← μ.ex_const_mul]
  exact abs_ex_sub_le_mul_sqrt μ zero_le_two (fun ω => mul_nonneg q.cast_nonneg ((A ω).findProb_nonneg _ _)) fun ω =>
    (abs_outcomeProb_sub_le ((A ω).state_isState (hO ω) _) ((A ω).state_isState (hO' ω) _) _).trans
      (norm₂_state_sub_le_findProb A hq hO hO' h ω)

theorem semiClassical_oneWayToHiding_sqrt :
    |√(μ.ex fun ω => (A ω).prob (O ω) (E ω)) - √(μ.ex fun ω => (A ω).prob (O' ω) (E ω))| ≤
      2 * √(q * μ.ex fun ω => (A ω).findProb (O ω) (S ω)) := by
  rw [← μ.ex_const_mul]
  exact abs_sqrt_ex_sub_le_mul_sqrt μ zero_le_two (fun ω => (A ω).prob_nonneg _ _) (fun ω => (A ω).prob_nonneg _ _)
    (fun ω => mul_nonneg q.cast_nonneg ((A ω).findProb_nonneg _ _)) fun ω =>
      (abs_sqrt_outcomeProb_sub_le _ _ _).trans (norm₂_state_sub_le_findProb A hq hO hO' h ω)

end Shared.Quantum
