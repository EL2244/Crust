import AddingPhases.LowerBound.Observable
import AddingPhases.LowerBound.RandomBox
import AddingPhases.Statements
import Shared.Probability.RandomLinear

/-!
# Checks on the model of Section 5

Its probabilities add up to one, it contains the usual quantum query algorithms, the bound of Lemma 5.2 is attained, and black-box
reductions exist, so that Theorem 5.1 is about something.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Finset Function Shared.Quantum LowerBound

variable {X Out : Type} [Fintype X] [DecidableEq X] {c q : ℕ}

/-- An event and its complement have nonnegative probabilities that add up to one. -/
theorem OracleAlgorithm.prob_total (A : OracleAlgorithm X Out c q) (f : X → F2) (E : Out → Prop) :
    0 ≤ A.prob f E ∧ A.prob f E + A.prob f (¬E ·) = 1 :=
  ⟨prob_nonneg A f E, prob_add_prob_not A f E⟩

/-- A quantum query algorithm in the usual sense is an oracle algorithm without classical evaluations. -/
theorem OracleAlgorithm.exists_of_queryAlgorithm (A : QueryAlgorithm (X × F2) Out) :
    ∃ B : OracleAlgorithm X Out 0 A.queries, ∀ f E, B.prob f E = A.prob (standardOracle f) E := by
  suffices rest : ∀ q t, ∃ P : Program X A.Work Out 0 q, ∀ f E,
      P.prob f E (A.state (standardOracle f) t) = outcomeProb (A.state (standardOracle f) (t + q)) fun z => E (A.output z) by
    obtain ⟨P, h⟩ := rest A.queries 0
    refine ⟨⟨A.Work, A.start, A.start_isState, P⟩, fun f E => ?_⟩
    have := h f E
    rwa [zero_add, show A.state (standardOracle f) 0 = A.start from one_mulVec _] at this
  intro q
  induction q with
  | zero =>
    let z := (Fintype.equivFin ((X × F2) × A.Work)).symm
    refine fun t => ⟨.measure (fun i => proj (· = z i)) ?_ fun i => .output (A.output (z i)), fun f E => ?_⟩
    · simp only [conjTranspose_proj, proj_mul_proj, and_self]
      rw [z.sum_comp fun a => proj (· = a)]
      refine ext_ket fun a => funext fun b => ?_
      rw [sum_mulVec, Finset.sum_apply, one_mulVec, sum_congr rfl fun c _ => proj_mulVec (· = c) (ket a) b]
      simp
    · simp only [Program.prob, ← outcomeProb_eq_normSq, outcomeProb_single]
      rw [outcomeProb, ← z.sum_comp, add_zero]
  | succ q ih =>
    intro t
    obtain ⟨P, h⟩ := ih (t + 1)
    refine ⟨.superposition (.measure (k := 1) (fun _ => A.step t) (by simpa using (A.step_isUnitary t).conjTranspose_mul)
      fun _ => P), fun f E => ?_⟩
    rw [Program.prob, Program.prob, Fin.sum_univ_one, ← A.state_succ, h, add_right_comm, add_assoc]

/-- With one classical evaluation at each point, an algorithm can return any function of the box. -/
theorem OracleAlgorithm.exists_reading_all [Nonempty X] [DecidableEq Out] (result : (X → F2) → Out) :
    ∃ A : OracleAlgorithm X Out (Fintype.card X) 0, ∀ f y, A.prob f (· = y) = if result f = y then 1 else 0 := by
  let ψ : Ket ((X × F2) × Unit) := ket (Classical.arbitrary _)
  suffices reads : ∀ (s : Finset X) (result : (X → F2) → Out), ∃ P : Program X Unit Out s.card 0, ∀ f y,
      P.prob f (· = y) ψ = if result (s.piecewise f 0) = y then 1 else 0 by
    obtain ⟨P, h⟩ := reads univ result
    exact ⟨⟨Unit, ψ, isState_ket _, P⟩, fun f y => (h f y).trans (by simp)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun result => ⟨.output (result 0), fun f y => by simp [Program.prob, ψ]⟩
  | insert x s new ih =>
    intro result
    choose P h using fun b => ih fun f => result (update f x b)
    rw [card_insert_of_notMem new]
    refine ⟨.classical x P, fun f y => ?_⟩
    rw [Program.prob, h, piecewise_insert]

open Real in
/-- One classical evaluation attains the bound of Lemma 5.2: the angle moves by exactly `θ`. -/
theorem OracleAlgorithm.exists_attaining_bound {Ω : Finset X} {x : X} (mem : x ∈ Ω) :
    ∃ A : OracleAlgorithm X F2 1 0, ∀ θ ∈ Set.Icc 0 (π / 4),
      arcsin √((biasedFunction Ω θ).ex fun f => A.prob f (· = 1)) = π / 4 + θ := by
  let ψ : Ket ((X × F2) × Unit) := ket ((x, 0), ())
  refine ⟨⟨Unit, ψ, isState_ket _, .classical x .output⟩, fun θ ⟨lo, hi⟩ => ?_⟩
  have answer (f : X → F2) : (Program.classical (c := 0) (q := 0) x .output).prob f (· = 1) ψ = if f x = 1 then 1 else 0 := by
    simp [Program.prob, ψ]
  have square : (1 + sin (2 * θ)) / 2 = sin (π / 4 + θ) ^ 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (π / 4 + θ) = 2 * θ + π / 2 by ring, cos_add_pi_div_two]; ring
  simp only [OracleAlgorithm.prob, answer]
  rw [biasedFunction, Law.ex_pi_apply (A := fun _ => F2) _ x fun b => if b = 1 then 1 else 0, ite_eq_left mem, square,
    ex_bernoulliBit (sq_nonneg _) (sin_sq_le_one _)]
  have pos := pi_pos
  simp [sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (x := π / 4 + θ) (by linarith) (by linarith)),
    arcsin_sin (x := π / 4 + θ) (by linarith) (by linarith)]

/-- If there are few vectors of weight `t`, then the syndrome almost always determines the error. -/
theorem exists_exhaustive_search {n r t : ℕ} (htn : t ≤ n) (sparse : n.choose t * 2 ≤ 2 ^ r) :
    ∃ solve : Instance n r → Str n, 1 / 2 ≤ success t fun I y => if solve I = y then 1 else 0 := by
  choose! solve weight solves using fun (I : Instance n r) (h : ∃ e : Str n, hammingNorm e = t ∧ I.1 *ᵥ e = I.2) => h
  refine ⟨solve, ?_⟩
  simp only [success, syndromeDecoding, Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm]
  refine Law.const_le_ex_support _ fun e he => ?_
  rw [mem_support_fixedWeight htn] at he
  have rival (e' : Str n) : (unif (Matrix (Fin r) (Fin n) F2)).pr (fun A => e' ≠ e ∧ A *ᵥ e' = A *ᵥ e) ≤ 1 / 2 ^ r := by
    by_cases same : e' = e
    · simp [same]
    · simpa [same] using isUniversalHash_mulVec (m := Fin r) e' e same
  have wrong := (Law.pr_mono _ (E := fun A => ¬solve (A, A *ᵥ e) = e) fun A h =>
    ⟨_, mem_filter.2 ⟨mem_univ _, weight (A, _) ⟨e, he, rfl⟩⟩, h, solves (A, _) ⟨e, he, rfl⟩⟩).trans
    (Law.pr_exists_mem_le_card_mul _ {e' : Str n | hammingNorm e' = t} fun e' _ => rival e')
  have few : (n.choose t : ℝ) * (1 / 2 ^ r) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul]
    exact_mod_cast sparse
  rw [Law.pr_not, Noise.card_weight] at wrong
  rw [← Law.pr_eq]
  linarith

/-- The hypotheses of Theorem 5.1 can be met. A slow reduction reads the whole box, and searches exhaustively for the error if the
box is a distinguisher. -/
theorem exists_blackBoxReduction {n r r' t : ℕ} {ε : ℝ} (ht : 1 ≤ t) (htn : t ≤ n) (pos : 0 < ε)
    (sparse : n.choose t * 2 ^ 12 ≤ 2 ^ r) (large : 2 * Real.logb 2 (1 / ε) + 35 ≤ r * n) (more : r ≤ r') :
    ∃ (c : ℕ) (R : Unit → Instance n r' → OracleAlgorithm (Instance n r) (Str n) c 0), IsBlackBoxReduction t ε (.pure ()) R := by
  obtain ⟨solve, solves⟩ := exists_exhaustive_search (r := r') htn (by have := Nat.pow_le_pow_right two_pos more; omega)
  choose R hR using fun I => OracleAlgorithm.exists_reading_all fun f : Instance n r → F2 =>
    if ε ≤ advantage t (fun I => if f I = 1 then 1 else 0) then solve I else 0
  refine ⟨_, fun _ => R, fun f h => by simpa only [Law.ex_pure, hR, ite_eq_left h.1] using solves, ?_⟩
  -- A uniformly random box is almost never a distinguisher, and the reduction then returns 0, which is wrong.
  have rare : (unif (Instance n r → F2)).pr (fun f => ε ≤ advantage t fun I => if f I = 1 then 1 else 0) ≤ 1 / 2 ^ 20 := by
    rw [← biasedFunction_zero ∅]
    refine le_trans (Law.pr_mono _ fun f h => ?_) (margin_concentrated (t := t) pos large ∅ 0)
    rw [advantage_eq_abs_margin] at h
    simp only [ex_margin, mul_zero, Real.sin_zero, zero_div, sub_zero]
    linarith
  refine (Law.ex_le_add_pr _ le_rfl (fun f => Law.ex_le_const _ fun _ => prob_le_one ..) fun f h => ?_).trans
    ((zero_add _).trans_le (rare.trans (by norm_num)))
  simp only [success, syndromeDecoding, Law.ex_bind, Law.ex_map, Law.ex_pure, hR, ite_eq_right h]
  refine Law.ex_le_const _ fun A => Law.ex_le_const_support _ fun e he => (ite_eq_right ?_).le
  rintro rfl
  rw [mem_support_fixedWeight htn, hammingNorm_zero] at he
  omega

end AddingPhases
