import EKEM.ChosenCiphertexts.Trees.Process

/-! # Unpredictable marks are hard to find

The probability of being interrupted at a set of questions is at most four times their query weight in a run that does
not test for them (Ambainis, Hamburg and Unruh). That weight is small if each question is unlikely to be in the set,
given all that the attacker has been told. -/

noncomputable section
namespace EKEM.Process
open Matrix Shared.Quantum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Process ι) {W : World} {Z Z' Y : Marks} (s : Record)

/-- The run that also tests for `Y` is in the state `φ`, and the one that does not is in the state `ψ`. Whatever the
first loses to a test brings the two states closer, unless the second has weight on `Y` too. -/
theorem weight_le_dist_add (union : ∀ s k x, Z' s k x ↔ Z s k x ∨ Y s k x) (φ ψ : Ket ι) :
    P.weight W Z' Y s φ ≤ 2 * normSq (φ - ψ) + 4 * P.weight W Z Y s ψ := by
  classical
  have triangle (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by simpa using norm_add_le (a - b) b
    nlinarith [norm_nonneg a, sq_nonneg (‖a - b‖ - ‖b‖)]
  induction P generalizing s φ ψ with
  | halt b => simp [weight, normSq_nonneg]
  | branch K total next ih =>
    simp only [weight, ← total (φ - ψ), mulVec_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => ih ..
  | ask kind x next ih =>
    rw [weight, weight]
    by_cases h : Y s kind x
    · have near : normSq φ ≤ 2 * normSq (φ - ψ) + 2 * normSq ψ := by
        simp only [normSq, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun z _ => triangle ..
      have rest : 0 ≤ (W.pass Z s kind x).elim 0 fun y => (next y).weight W Z Y (s.next kind x) ψ := by
        cases W.pass Z s kind x; exacts [le_rfl, weight_nonneg ..]
      rw [show W.pass Z' s kind x = none by simp [World.pass, union, h], ite_eq_left h, ite_eq_left h, Option.elim_none]
      linarith [normSq_nonneg ψ]
    · rw [show W.pass Z' s kind x = W.pass Z s kind x by simp [World.pass, union, h]]
      cases W.pass Z s kind x <;> simp [h, ih, normSq_nonneg]
  | superposed q next ih =>
    have step : outcomeProb φ (fun z => Y s none (q.question z)) + 2 * normSq (q.pass W Z' s *ᵥ φ - q.pass W Z s *ᵥ ψ) ≤
        2 * normSq (φ - ψ) + 4 * outcomeProb ψ fun z => Y s none (q.question z) := by
      simp only [Superposed.pass, ← mulVec_mulVec, ← mulVec_sub, q.isometry]
      simp only [normSq, outcomeProb, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have := triangle (φ z) (ψ z)
      by_cases hY : Y s none (q.question z) <;> by_cases hZ : Z s none (q.question z) <;>
        simp [proj_mulVec, union, hY, hZ] <;> linarith [sq_nonneg ‖ψ z‖]
    rw [weight, weight]
    linarith [ih s (q.pass W Z' s *ᵥ φ) (q.pass W Z s *ᵥ ψ)]

/-- The world and the set `Y` depend on random choices `ω`. The law `given s ω` draws again all the choices that have
played no part by the time of the record `s`. -/
theorem ex_weight_le {Ω : Type} (given : Record → Ω → Law Ω) {W : Ω → World} {Y : Ω → Marks} {ε : ℝ} (hε : 0 ≤ ε)
    (tower : ∀ s k x ω, (given s ω).bind (given (s.next k x)) = given s ω)
    (known : ∀ (s : Record) k x ω, ∀ ω' ∈ (given (s.next k x) ω).support, (W ω').response s k x = (W ω).response s k x)
    (rare : ∀ s k x ω, (given s ω).pr (Y · s k x) ≤ ε) {Q : ℕ} (asks : P.Asks 1 Q) (ω : Ω) (ψ : Ket ι) :
    (given s ω).ex (fun ω => P.weight (W ω) Z (Y ω) s ψ) ≤ Q * ε * normSq ψ := by
  classical
  have once (s k x ω) {r : ℝ} (hr : 0 ≤ r) : (given s ω).ex (fun ω => if Y ω s k x then r else 0) ≤ ε * r := by
    rw [Law.ex_ite, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (rare s k x ω) hr
  induction P generalizing s ω ψ Q with
  | halt b => simpa [weight] using mul_nonneg (mul_nonneg Q.cast_nonneg hε) (normSq_nonneg ψ)
  | branch K total next ih =>
    simp only [weight, Law.ex_sum, ← total ψ, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => ih b s (asks b) ω _
  | ask kind x next ih =>
    obtain ⟨Q, rfl, asks⟩ := asks
    simp only [weight, Law.ex_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add (once s kind x ω (normSq_nonneg ψ)) ?_
    rw [← tower s kind x, Law.ex_bind]
    refine Law.ex_le_const _ fun ω₁ => ?_
    rw [Law.ex_congr_support _ fun ω' h => by rw [World.pass, known s kind x ω₁ ω' h, ← World.pass]]
    cases (W ω₁).pass Z s kind x with
    | none => simpa using mul_nonneg (mul_nonneg Q.cast_nonneg hε) (normSq_nonneg ψ)
    | some y => exact ih y _ (asks y) ω₁ ψ
  | superposed q next ih =>
    obtain ⟨Q, rfl, asks⟩ := asks
    simp only [weight, Law.ex_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add ?_ ?_
    · simp only [outcomeProb, normSq, Law.ex_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => once s none _ ω (sq_nonneg _)
    · have same (ω') (h : ω' ∈ (given s ω).support) : q.pass (W ω') Z s = q.pass (W ω) Z s := by
        rw [Superposed.pass, funext fun x => Option.some.inj (known s none x ω ω' h), Superposed.pass]
      rw [Law.ex_congr_support _ fun ω' h => by rw [same ω' h]]
      refine (ih s asks ω _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg Q.cast_nonneg hε))
      exact (q.normSq_pass ..).trans_le (sub_le_self _ (outcomeProb_nonneg ..))

end EKEM.Process
