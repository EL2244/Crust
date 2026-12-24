import OneQuantumParty.Attack.Purification

/-!
# The parties do not notice the decoys (Section 10.1)

In the hybrid execution the oracle changes as the protocol goes on, because it takes the values that Eve records.
-/

noncomputable section
namespace OneQuantumParty
open Finset Matrix Shared.Quantum
open scoped Kronecker

/-- A moment in a protocol is the list of the public events so far: `some m` for a message and `none` for a query. -/
abbrev Moment (M : Type) := List (Option M)

namespace Steps
variable {X Y W B M K E Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype W] [DecidableEq W] [Fintype M] [Fintype K] [Fintype E] [DecidableEq E]

/-- The mean of a function `f` of the transcript and the keys, when a query at the moment `e` is answered by `O e`. -/
def mean : Steps X Y (Memory X Y W) B M K → (Moment M → X → Y) → (List M → K → K → ℝ) → B → Op (Memory X Y W) → ℝ
  | aliceComputes Φ _ next, O, f, b, ρ => next.mean O f b (Φ ρ)
  | aliceSends Φ _ next, O, f, b, ρ => ∑ m, (next m).mean (fun e => O (some m :: e)) (fun t => f (m :: t)) b (Φ m ρ)
  | aliceQueries next, O, f, b, ρ => next.mean (fun e => O (none :: e)) f b (quantumQuery (O []) ρ)
  | bobComputes step next, O, f, b, ρ => (step b).ex fun b' => next.mean O f b' ρ
  | bobSends message next, O, f, b, ρ =>
    (next (message b)).mean (fun e => O (some (message b) :: e)) (fun t => f (message b :: t)) b ρ
  | bobQueries point store next, O, f, b, ρ => next.mean (fun e => O (none :: e)) f (store b (O [] (point b))) ρ
  | finish aliceKey _ bobKey, _, f, b, ρ => ∑ a, f [] a (bobKey b) * expectation (aliceKey a) ρ

variable (S : Steps X Y (Memory X Y W) B M K)

open Classical in
/-- If the oracle never changes, this is the real execution. -/
theorem mean_const (H : X → Y) (E F : Event M K) (b : B) (ρ : Op (Memory X Y W)) :
    S.mean (fun _ => H) (fun t a b => (if E t a b then 1 else 0) - if F t a b then 1 else 0) b ρ =
      S.prob H ρ b E - S.prob H ρ b F := by
  induction S generalizing E F b ρ with
  | finish => simp only [mean, prob, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  | _ => simp only [mean, prob, *, sum_sub_distrib, Law.ex_sub]

/-- The rest of the protocol is a test of Alice's state. -/
theorem isTest_mean (O : Moment M → X → Y) {f : List M → K → K → ℝ} (hf : ∀ t a b, |f t a b| ≤ 1) (b : B) :
    IsTest fun ψ : Ket (Memory X Y W × E) => S.mean O f b (reduced ψ) := by
  induction S generalizing E O f b with
  | aliceComputes Φ valid next ih =>
    obtain ⟨d, L, total, same⟩ := purify_channel valid E
    simpa only [mean, same] using (ih O hf b).comp total
  | aliceSends Φ valid next ih =>
    obtain ⟨d, L, total, same⟩ := purify_instrument valid E
    simpa only [mean, same] using
      IsTest.measure (fun m => ih m (fun e => O (some m :: e)) (fun t => hf (m :: t)) b) total
  | aliceQueries next ih =>
    simpa only [mean, quantumQuery_reduced] using
      (ih (E := E) (fun e => O (none :: e)) hf b).comp (normSq_queryOp (O []))
  | bobComputes step next ih => exact .ex _ (ih O hf)
  | bobSends message next ih => exact ih _ _ (fun t => hf _) b
  | bobQueries point store next ih => exact ih _ hf _
  | finish aliceKey valid bobKey =>
    refine ⟨⟨∑ a, f [] a (bobKey b) • aliceKey a ⊗ₖ (1 : Op E), fun ψ => ?_⟩, fun ψ => ?_⟩
    · simp only [mean, expectation_sum_left, expectation_smul_left, reduced, expectation_traceRight]
    · rw [← trace_reduced, ← valid.sum_expectation]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      have nonneg := expectation_nonneg (valid.posSemidef a) (posSemidef_reduced ψ)
      rw [abs_mul, abs_of_nonneg nonneg]
      exact mul_le_of_le_one_left nonneg (hf _ _ _)

/-- **Lemma 10.1.** Let Eve change the oracle, with coins `ω` of which the parties know nothing, so that at each moment
each point is false with probability at most `γ²`. Then each query moves the outcome by at most `4γ`, even given her
coins. -/
theorem real_le_hybrid (μ : Law Ω) (H : X → Y) {O : Ω → Moment M → X → Y} {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (sparse : ∀ e x, (μ.pr fun ω => H x ≠ O ω e x) ≤ γ ^ 2) {f : Ω → List M → K → K → ℝ}
    (hf : ∀ ω t a b, |f ω t a b| ≤ 1) {n : ℕ} (few : S.AtMost n) (b : B) (ψ : Ket (Memory X Y W × E)) :
    (μ.ex fun ω => S.mean (fun _ => H) (f ω) b (reduced ψ)) ≤
      (μ.ex fun ω => S.mean (O ω) (f ω) b (reduced ψ)) + 4 * γ * n * normSq ψ := by
  induction S generalizing E O f n b with
  | aliceComputes Φ valid next ih =>
    obtain ⟨d, L, total, same⟩ := purify_channel valid E
    simpa only [mean, same, total] using ih sparse hf few b (L *ᵥ ψ)
  | aliceSends Φ valid next ih =>
    obtain ⟨d, L, total, same⟩ := purify_instrument valid E
    simp only [mean, same, Law.ex_sum, ← total ψ, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun m _ => ih m (fun e => sparse _) (fun ω t => hf ω _) (few m) b _
  | aliceQueries next ih =>
    have later := ih (fun e => sparse (none :: e)) hf few.2 b (queryOp H *ᵥ ψ)
    have now := ex_test_queryOp_le μ (fun ω => next.isTest_mean (fun e => O ω (none :: e)) (hf ω) b) hγ (sparse []) ψ
    rw [normSq_queryOp, Nat.cast_sub few.1, Nat.cast_one] at later
    simp only [mean, quantumQuery_reduced]
    linarith
  | bobComputes step next ih =>
    have later := (step b).ex_mono fun b' => ih sparse hf few b' ψ
    rwa [Law.ex_add, Law.ex_const, Law.ex_comm, Law.ex_comm (step b)] at later
  | bobSends message next ih => exact ih _ (fun e => sparse _) (fun ω t => hf ω _) (few _) b ψ
  | bobQueries point store next ih =>
    have later := ih (fun e => sparse (none :: e)) hf few.2 (store b (H (point b))) ψ
    have test (ω : Ω) (y : Y) := next.isTest_mean (E := E) (fun e => O ω (none :: e)) (hf ω) (store b y)
    have now (ω : Ω) : next.mean (fun e => O ω (none :: e)) (f ω) (store b (H (point b))) (reduced ψ) ≤
        next.mean (fun e => O ω (none :: e)) (f ω) (store b (O ω [] (point b))) (reduced ψ) +
          (if H (point b) ≠ O ω [] (point b) then 1 else 0) * (2 * normSq ψ) := by
      by_cases h : H (point b) = O ω [] (point b)
      · simp [h]
      · rw [ite_eq_left h]
        linarith [(test ω (H (point b))).le_normSq ψ, (test ω (O ω [] (point b))).neg_normSq_le ψ]
    replace now := μ.ex_mono now
    rw [Law.ex_add, Law.ex_mul_const, ← Law.pr_eq] at now
    rw [Nat.cast_sub few.1, Nat.cast_one] at later
    have rare : (μ.pr fun ω => H (point b) ≠ O ω [] (point b)) ≤ 2 * γ := (sparse [] _).trans (by nlinarith)
    simp only [mean]
    linarith [mul_le_mul_of_nonneg_right rare (normSq_nonneg ψ)]
  | finish => exact le_add_of_nonneg_right (mul_nonneg (by positivity) (normSq_nonneg ψ))

end Steps
end OneQuantumParty
