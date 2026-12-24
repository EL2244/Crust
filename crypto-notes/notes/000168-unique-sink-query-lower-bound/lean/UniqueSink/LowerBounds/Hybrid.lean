import UniqueSink.LowerBounds.Simulation
import Shared.Probability.Concentration.Jensen
import Shared.Quantum.Queries.Hybrid

/-!
# From predictions to quantum algorithms

The second half of Proposition 6.2, by the hybrid argument of Bennett, Bernstein, Brassard and Vazirani. In the simulated
execution the state before a round is determined by what has been released. So it has little weight on the queries that will be
mispredicted, the real execution stays close to it, and in the end it has little weight on the solutions.
-/

noncomputable section
namespace UniqueSink
open Finset Matrix Shared.Quantum
open scoped Kronecker

/-! ## The root mean square is a norm -/

section RootMeanSquare
variable {Ω : Type} (μ : Law Ω) {f g : Ω → ℝ}

/-- The paper's `N`. -/
def rms (f : Ω → ℝ) : ℝ := √(μ.ex fun ω => f ω ^ 2)

theorem rms_sqrt (nonneg : ∀ ω, 0 ≤ f ω) : rms μ (fun ω => √(f ω)) = √(μ.ex f) :=
  congrArg Real.sqrt (μ.ex_congr fun ω => Real.sq_sqrt (nonneg ω))

theorem rms_mono (nonneg : ∀ ω, 0 ≤ f ω) (le : ∀ ω, f ω ≤ g ω) : rms μ f ≤ rms μ g :=
  Real.sqrt_le_sqrt (μ.ex_mono fun ω => pow_le_pow_left₀ (nonneg ω) (le ω) 2)

theorem rms_add_le (f g : Ω → ℝ) : rms μ (fun ω => f ω + g ω) ≤ rms μ f + rms μ g := by
  simpa only [rms, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using μ.minkowski f g one_le_two

theorem rms_sum_le (f : ℕ → Ω → ℝ) (s : Finset ℕ) : rms μ (fun ω => ∑ t ∈ s, f t ω) ≤ ∑ t ∈ s, rms μ (f t) :=
  sum_fn s f ▸ le_sum_of_subadditive (rms μ) (by simp [rms]) (rms_add_le μ) s f

end RootMeanSquare

variable {C V X Y : Type} [Finite C] [Finite V] [Nonempty V] {time : C → ℕ} {answer : (C → V) → X → Y}
  {IsSolution : (C → V) → X → Prop} {T : ℕ} {δ : ℝ}

/-- Let each basis state name at most `q` points. A state that is known at time `t` has little amplitude on the basis states that
name a bad point, if at that time every point is unlikely to be bad. -/
theorem rms_amplitude_le {H : Type} [Fintype H] {t q : ℕ} (nonneg : 0 ≤ δ) {Bad : (C → V) → X → Prop}
    (rare : ∀ x J, (given time t J).pr (Bad · x) ≤ δ) {ψ : (C → V) → Ket H} (known : KnownAt time t ψ)
    (state : ∀ I, IsState (ψ I)) (named : H → Finset X) (few : ∀ z, #(named z) ≤ q) :
    rms (unif (C → V)) (fun I => √(outcomeProb (ψ I) fun z => ∃ x ∈ named z, Bad I x)) ≤ q * √δ := by
  rw [rms_sqrt _ fun _ => outcomeProb_nonneg _ _, ← unif_bind_given (time := time) (t := t), Law.ex_bind]
  refine Real.sqrt_le_iff.2 ⟨by positivity, Law.ex_le_const _ fun J => ?_⟩
  calc _ = (given time t J).ex fun I => (state J).law.pr fun z => ∃ x ∈ named z, Bad I x :=
        Law.ex_congr_support _ fun I possible => by rw [known (agreeAt_of_mem_support possible), IsState.pr_law]
    _ = (state J).law.ex fun z => (given time t J).pr fun I => ∃ x ∈ named z, Bad I x := Law.ex_comm ..
    _ ≤ (q ^ 2 : ℕ) * δ := Law.ex_le_const _ fun z => (Law.pr_exists_mem_le_card_mul _ _ fun x _ => rare x J).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((few z).trans (Nat.le_self_pow two_ne_zero q))) nonneg)
    _ = (q * √δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt nonneg, Nat.cast_pow]

/-- **Proposition 6.2, for quantum algorithms.** Round `t` applies a unitary `call t O`, whose action on a basis state `r`
depends only on the values of the oracle `O` at the points `asked t r`, of which there are at most `q t`. -/
theorem HoldsOut.quantum [Nonempty Y] (holds : HoldsOut time answer IsSolution T δ) (nonneg : 0 ≤ δ)
    {Query Work : Type} [Fintype Query] [DecidableEq Query] [Fintype Work] [DecidableEq Work]
    (call : ℕ → (X → Y) → Op Query) (asked : ℕ → Query → Finset X) (q : ℕ → ℕ) (call_isUnitary : ∀ t O, IsUnitary (call t O))
    (few : ∀ t r, #(asked t r) ≤ q t) (agree : ∀ t O O', AgreeOff (call t O) (call t O') fun r => ∃ x ∈ asked t r, O x ≠ O' x)
    {step : ℕ → Op (Query × Work)} (step_isUnitary : ∀ t, IsUnitary (step t)) {start : Ket (Query × Work)}
    (start_isState : IsState start) (output : Query × Work → X) {R : ℕ} (inTime : R < T) :
    (unif (C → V)).ex (fun I => outcomeProb (evolve (fun t => step t * call t (answer I) ⊗ₖ (1 : Op Work)) R *ᵥ start)
      fun z => IsSolution I (output z)) ≤ (2 * (∑ t ∈ range R, q t : ℕ) + 1) ^ 2 * δ := by
  choose! G known rare using fun t => holds.exists_simulated (t := t)
  let Bad (t I x) := ¬(answer I x = G t I x ∧ ¬IsSolution I x)
  let round (t O) := step t * call t O ⊗ₖ (1 : Op Work)
  have unitary (t O) : IsUnitary (round t O) := (step_isUnitary t).mul ((call_isUnitary t O).kronecker isUnitary_one)
  -- The real final state, and the simulated state after `t` rounds.
  let real (I) := evolve (fun t => round t (answer I)) R *ᵥ start
  let ψ (t I) := evolve (fun s => round s (G s I)) t *ᵥ start
  have state (t I) : IsState (ψ t I) := (isUnitary_evolve (fun s => unitary s _) t).isState_mulVec start_isState
  have knownState (t) (ht : t ≤ R) : KnownAt time t (ψ t) := fun I J same =>
    congrArg (· *ᵥ start) (evolve_congr fun s hs =>
      congrArg (round s) ((known s (by omega)).mono (fun _ => (Nat.le_trans · hs)) same))
  -- The amplitude of the simulated state on bad queries in round `t`, and on bad outputs at the end.
  let during (t I) := √(outcomeProb (ψ t I) fun z => ∃ x ∈ asked t z.1, Bad t I x)
  let after (I) := √(outcomeProb (ψ R I) fun z => ∃ x ∈ ({output z} : Finset X), Bad R I x)
  have during_le (t) (ht : t < R) : rms (unif _) (during t) ≤ q t * √δ :=
    rms_amplitude_le nonneg (rare t (by omega)) (knownState t ht.le) (state t) _ fun z => few t z.1
  have after_le : rms (unif _) after ≤ (1 : ℕ) * √δ :=
    rms_amplitude_le nonneg (rare R inTime) (knownState R le_rfl) (state R) _ fun z => (card_singleton _).le
  have close (I) : ‖ψ R I - real I‖₂ ≤ ∑ t ∈ range R, (during t I + during t I) := by
    refine (hybrid _ (fun t => unitary t _) start R).trans (sum_le_sum fun t _ => ?_)
    rw [← Matrix.mul_sub, ← mulVec_mulVec, (step_isUnitary t).norm₂_mulVec, sub_mulVec, ← two_mul]
    exact ((agree t (G t I) (answer I)).mono (T := fun r => ∃ x ∈ asked t r, Bad t I x)
      fun r ⟨x, hx, wrong⟩ => ⟨x, hx, fun right => wrong right.1.symm⟩).norm₂_sub_le (call_isUnitary ..) (call_isUnitary ..) _
  have success (I) : √(outcomeProb (real I) fun z => IsSolution I (output z)) ≤
      ∑ t ∈ range R, (during t I + during t I) + after I := by
    have near := (abs_le.1 (abs_sqrt_outcomeProb_sub_le (ψ R I) (real I) fun z => IsSolution I (output z))).1
    have small : √(outcomeProb (ψ R I) fun z => IsSolution I (output z)) ≤ after I :=
      Real.sqrt_le_sqrt (outcomeProb_mono _ fun z solves => ⟨_, mem_singleton_self _, fun right => right.2 solves⟩)
    linarith [close I]
  have total := calc √((unif (C → V)).ex fun I => outcomeProb (real I) fun z => IsSolution I (output z))
    _ ≤ rms (unif _) fun I => ∑ t ∈ range R, (during t I + during t I) + after I :=
      (rms_sqrt _ fun _ => outcomeProb_nonneg _ _).ge.trans (rms_mono _ (fun _ => Real.sqrt_nonneg _) success)
    _ ≤ ∑ t ∈ range R, (q t * √δ + q t * √δ) + (1 : ℕ) * √δ :=
      (rms_add_le ..).trans (add_le_add ((rms_sum_le ..).trans (sum_le_sum fun t ht =>
        (rms_add_le ..).trans (add_le_add (during_le t (mem_range.1 ht)) (during_le t (mem_range.1 ht))))) after_le)
    _ = (2 * (∑ t ∈ range R, q t : ℕ) + 1) * √δ := by rw [sum_add_distrib, ← sum_mul]; push_cast; ring
  simpa only [mul_pow, Real.sq_sqrt nonneg] using (Real.sqrt_le_iff.1 total).2

end UniqueSink
