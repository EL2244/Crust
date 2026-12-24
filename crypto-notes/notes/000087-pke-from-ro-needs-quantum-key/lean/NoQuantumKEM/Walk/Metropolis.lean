import NoQuantumKEM.Walk.Move
import Shared.Probability.Uniform

/-!
# One step of the Metropolis algorithm

A walker has a classical position `a` and a quantum key. We write `σ a` for the state of the key at `a`, multiplied by
the probability of `a`. Let `P a` be the projection on the keys that work at `a`. A uniform working pair is then the
state `σ = P`, up to a constant factor.

In one step the walker proposes a new position, and attempts to move there with the key. If proposing twice leads back
to the start, then a uniform working pair stays uniform. Indeed, let `P` and `P'` be the projections at two positions
that propose each other. The first keeps `P - P P' P` from its own rejected moves, and gains `P P' P` from the accepted
moves of the second. This is Step 1 of the paper's proof, which we carry out for moves with errors.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum

variable {W : Register} {α : Type} {attempt : α → α → YesNo W} {propose : α → α}

/-- The walker is at `a` after the step if a move to `a` was accepted, or a move from `a` was rejected. -/
def metropolis (attempt : α → α → YesNo W) (propose : α → α) (σ : α → Op W) (a : α) : Op W :=
  attempt (propose a) a true (σ (propose a)) + attempt a (propose a) false (σ a)

/-- A perfect move splits `P` into the accepted part `P' P P'` and the rejected part `P - P P' P`. This is how far `A`
is from doing so. -/
def moveError (A : YesNo W) (P P' : Op W) : ℝ :=
  traceDist (A true P) (P' * P * P') + traceDist (A false P) (P - P * P' * P)

/-! ## Errors do not grow -/

theorem traceDist_add_add_le (ρ ρ' σ σ' : Op W) : traceDist (ρ + ρ') (σ + σ') ≤ traceDist ρ σ + traceDist ρ' σ' := by
  simpa using traceDist_sum_le univ (cond · ρ ρ') (cond · σ σ')

theorem abs_expectation_sub_le_two_mul {V : Op W} (hV : IsEffect V) (ρ σ : Op W) :
    |expectation V ρ - expectation V σ| ≤ 2 * traceDist ρ σ := by
  rw [← expectation_sub_right, traceDist]
  linarith [hV.abs_expectation_le_traceNorm (ρ - σ)]

/-- If an instrument is given `σ` in place of `ρ`, its two outputs move by no more than the input, in total. -/
theorem traceDist_outcomes_le {A : YesNo W} (h : IsInstrument A) (σ ρ yes no : Op W) :
    traceDist (A true σ) yes + traceDist (A false σ) no ≤
      traceDist σ ρ + (traceDist (A true ρ) yes + traceDist (A false ρ) no) := by
  have contracts := h.isChannel_controlled.traceDist_le σ ρ
  rw [traceDist_controlled, Fintype.sum_bool] at contracts
  linarith [traceDist_triangle (A true σ) (A true ρ) yes, traceDist_triangle (A false σ) (A false ρ) no]

/-! ## Equilibrium -/

/-- **Detailed balance.** A step increases the distance from equilibrium by at most the error of a move. -/
theorem detailed_balance [Finite α] [Nonempty α] (instrument : ∀ a a', IsInstrument (attempt a a'))
    (reversible : propose.Involutive) (P σ : α → Op W) :
    (unif α).ex (fun a => traceDist (metropolis attempt propose σ a) (P a)) ≤
      (unif α).ex (fun a => traceDist (σ a) (P a)) +
        (unif α).ex fun a => moveError (attempt a (propose a)) (P a) (P (propose a)) := by
  let accepted (a : α) := traceDist (attempt a (propose a) true (σ a)) (P (propose a) * P a * P (propose a))
  let rejected (a : α) := traceDist (attempt a (propose a) false (σ a)) (P a - P a * P (propose a) * P a)
  have gains_cancel_losses (a : α) :
      traceDist (metropolis attempt propose σ a) (P a) ≤ accepted (propose a) + rejected a := by
    simp only [accepted, reversible a]
    exact (congrArg _ (add_sub_cancel _ _)).ge.trans (traceDist_add_add_le ..)
  calc _ ≤ (unif α).ex fun a => accepted (propose a) + rejected a := Law.ex_mono _ gains_cancel_losses
    _ = (unif α).ex fun a => accepted a + rejected a := by
        rw [Law.ex_add, Law.ex_add, ex_unif_comp (law_bijective reversible.bijective) accepted]
    _ ≤ _ := (Law.ex_mono _ fun a => traceDist_outcomes_le (instrument _ _) (σ a) (P a) _ _).trans_eq (Law.ex_add ..)

/-- Near equilibrium, a move is rejected about as often as a random working key fails at the new position. -/
theorem trace_rejected_le {A : YesNo W} (h : IsInstrument A) {P : Op W} (hP : IsStarProjection P) (P' σ : Op W) :
    (A false σ).trace.re ≤ expectation (1 - P') P + 2 * (traceDist σ P + moveError A P P') := by
  have perfect : (P - P * P' * P).trace.re = expectation (1 - P') P := by
    rw [expectation, sub_mul, one_mul, trace_sub, trace_sub, trace_mul_cycle, hP.mul_self, trace_mul_comm]
  have close := (abs_le.1 (abs_expectation_sub_le_two_mul isEffect_one (A false σ) (P - P * P' * P))).2
  rw [expectation_one_left, expectation_one_left] at close
  rw [moveError]
  linarith [traceDist_outcomes_le h σ P (P' * P * P') (P - P * P' * P), traceDist_nonneg (A true σ) (P' * P * P')]

/-! ## A step as an algorithm -/

variable [Fintype α]

/-- The mean of a function of the position after a step. -/
theorem sum_trace_metropolis_mul (instrument : ∀ a a', IsInstrument (attempt a a')) (reversible : propose.Involutive)
    (σ : α → Op W) (f : α → ℝ) :
    ∑ a, (metropolis attempt propose σ a).trace.re * f a =
      ∑ a, ((σ a).trace.re * f (propose a) + (attempt a (propose a) false (σ a)).trace.re * (f a - f (propose a))) := by
  simp only [metropolis, trace_add, Complex.add_re, add_mul]
  rw [sum_add_distrib, ← reversible.bijective.sum_comp, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [reversible a, ← (instrument a (propose a)).sum_trace (σ a), Fintype.sum_bool, Complex.add_re]
  ring

/-- A step makes one move. -/
theorem costs_metropolis [DecidableEq α] [Nonempty α] {X Y : Register} [AddCommGroup Y] {q r : ℕ}
    {σ : (X → Y) → α → Op W → Op W} (before : InstrumentCosts σ q) {attempt : (X → Y) → α → α → YesNo W}
    (moves : ∀ a a', InstrumentCosts (attempt · a a') r) (reversible : propose.Involutive) :
    InstrumentCosts (fun H a ρ => metropolis (attempt H) propose (σ H · ρ) a) (q + r) :=
  (before.bind fun a => (moves a (propose a)).map (cond · (propose a) a)).congr fun H a ρ => by
    simp [metropolis, sum_add_distrib, ← reversible.eq_iff, reversible a]

end NoQuantumKEM
