import Shared.Cryptography.Ideal.Distinguishing

/-!
# The H-coefficient technique

A possible trace occurs exactly when the oracle agrees with it, so its probability does not depend on the distinguisher. This
removes adaptivity: it is enough to show that the real oracle agrees with most traces almost as often as the ideal one does.
The technique is Patarin's, and its refinement, the expectation method, is Hoang and Tessaro's.

In the general forms a world draws coins `ω`, which determine the oracle `O ω` and some information `key ω` that is added to the
transcript after the last query. That information may depend on the distinguisher's trace.
-/

noncomputable section
namespace Cryptography

variable {Q R K Ω Ω' T : Type}

/-- If no outcome loses more than a fraction `g` of its probability, then the laws differ by at most the mean of `g`. -/
theorem close_of_mass_ratio {real ideal : Law T} {g : T → ℝ} (nonneg : ∀ t ∈ ideal.support, 0 ≤ g t)
    (h : ∀ t ∈ ideal.support, (1 - g t) * ideal.mass t ≤ real.mass t) : Close (ideal.ex g) real ideal := by
  classical
  have oneSide (E : T → Prop) : ideal.pr E - real.pr E ≤ ideal.ex g := by
    have part : ∑ t ∈ ideal.support.filter E, real.mass t ≤ real.pr E :=
      (real.pr_mem _).ge.trans (real.pr_mono fun t ht => (Finset.mem_filter.1 ht).2)
    have loss : ∑ t ∈ ideal.support.filter E, (ideal.mass t - real.mass t) ≤ ideal.ex g := by
      rw [ideal.ex_eq_sum_support, Finset.sum_filter]
      refine Finset.sum_le_sum fun t ht => ?_
      split_ifs
      · linarith [h t ht]
      · exact mul_nonneg (ideal.mass_nonneg t) (nonneg t ht)
    rw [Finset.sum_sub_distrib, ← ideal.pr_eq_sum_support] at loss
    linarith
  refine fun E => abs_sub_le_iff.2 ⟨?_, oneSide E⟩
  have := oneSide fun t => ¬E t
  rw [Law.pr_not, Law.pr_not] at this
  linarith

namespace QueryAlg

/-- The probability of a possible trace is the probability that the oracle agrees with it. -/
theorem pr_trace_eq {α : Type} (A : QueryAlg Q R α) (μ : Law (Q → R)) (O : Q → R) :
    μ.pr (A.trace · = A.trace O) = μ.pr (Agrees · (A.trace O)) := μ.pr_congr fun _ => trace_eq_iff

variable (D : QueryAlg Q R Bool)

/-- The advantage is at most the statistical distance between the transcripts. -/
theorem advantage_le_of_close {real : Law Ω} {ideal : Law Ω'} {O : Ω → Q → R} {O' : Ω' → Q → R} {key : Ω → K}
    {key' : Ω' → K} {ε : ℝ}
    (h : Close ε (real.map fun ω => (D.trace (O ω), key ω)) (ideal.map fun ω => (D.trace (O' ω), key' ω))) :
    D.advantage (real.map O) (ideal.map O') ≤ ε := by
  have accepts (f : Q → R) : (∃ f', D.trace f = D.trace f' ∧ D.run f' = true) ↔ D.run f = true :=
    ⟨fun ⟨_, e, h⟩ => (run_eq_of_trace_eq e).trans h, fun h => ⟨f, rfl, h⟩⟩
  simpa only [advantage, Law.pr_map, accepts] using h fun t => ∃ f', t.1 = D.trace f' ∧ D.run f' = true

/-- **The expectation method,** with information revealed at the end. -/
theorem expectation_method_keyed (real : Law Ω) (ideal : Law Ω') (O : Ω → Q → R) (O' : Ω' → Q → R) (key : Ω → K)
    (key' : Ω' → K) (g : List (Q × R) → K → ℝ) (nonneg : ∀ τ k, 0 ≤ g τ k)
    (ratio : ∀ ω ∈ ideal.support, ∀ τ k, D.trace (O' ω) = τ → key' ω = k →
      (1 - g τ k) * (ideal.pr fun w => Agrees (O' w) τ ∧ key' w = k) ≤ real.pr fun w => Agrees (O w) τ ∧ key w = k) :
    D.advantage (real.map O) (ideal.map O') ≤ ideal.ex fun ω => g (D.trace (O' ω)) (key' ω) := by
  refine D.advantage_le_of_close (key := key) (key' := key')
    (close_of_mass_ratio (ideal := ideal.map fun ω => (D.trace (O' ω), key' ω)) (g := Function.uncurry g)
      (fun _ _ => nonneg _ _) fun t ht => ?_)
  obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 ht
  simpa only [Function.uncurry, Law.mass_map, Prod.mk.injEq, trace_eq_iff] using ratio ω hω _ _ rfl rfl

/-- **The H-coefficient technique,** with information revealed at the end. -/
theorem h_coefficient_keyed (real : Law Ω) (ideal : Law Ω') (O : Ω → Q → R) (O' : Ω' → Q → R) (key : Ω → K)
    (key' : Ω' → K) (bad : List (Q × R) → K → Prop) {ε : ℝ} (nonneg : 0 ≤ ε)
    (ratio : ∀ ω ∈ ideal.support, ∀ τ k, D.trace (O' ω) = τ → key' ω = k → ¬bad τ k →
      (1 - ε) * (ideal.pr fun w => Agrees (O' w) τ ∧ key' w = k) ≤ real.pr fun w => Agrees (O w) τ ∧ key w = k) :
    D.advantage (real.map O) (ideal.map O') ≤ ε + ideal.pr fun ω => bad (D.trace (O' ω)) (key' ω) := by
  classical
  refine (D.expectation_method_keyed real ideal O O' key key' (fun τ k => ε + if bad τ k then 1 else 0)
    (fun _ _ => by split_ifs <;> linarith) fun ω hω τ k eτ ek => ?_).trans_eq
    (by rw [Law.ex_add, Law.ex_const, Law.pr_eq])
  split_ifs with h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Law.pr_nonneg _ _)).trans (Law.pr_nonneg _ _)
  · simpa using ratio ω hω τ k eτ ek h

/-- **The expectation method.** -/
theorem expectation_method (real ideal : Law (Q → R)) (g : List (Q × R) → ℝ) (nonneg : ∀ τ, 0 ≤ g τ)
    (ratio : ∀ O ∈ ideal.support, ∀ τ, D.trace O = τ → (1 - g τ) * ideal.pr (Agrees · τ) ≤ real.pr (Agrees · τ)) :
    D.advantage real ideal ≤ ideal.ex fun O => g (D.trace O) :=
  D.expectation_method_keyed real ideal id id (fun _ => ()) (fun _ => ()) (fun τ _ => g τ) (fun τ _ => nonneg τ)
    fun O hO τ _ e _ => by simpa using ratio O hO τ e

/-- **The H-coefficient technique.** -/
theorem h_coefficient (real ideal : Law (Q → R)) (bad : List (Q × R) → Prop) {ε : ℝ} (nonneg : 0 ≤ ε)
    (ratio : ∀ O ∈ ideal.support, ∀ τ, D.trace O = τ → ¬bad τ → (1 - ε) * ideal.pr (Agrees · τ) ≤ real.pr (Agrees · τ)) :
    D.advantage real ideal ≤ ε + ideal.pr fun O => bad (D.trace O) :=
  D.h_coefficient_keyed real ideal id id (fun _ => ()) (fun _ => ()) (fun τ _ => bad τ) nonneg
    fun O hO τ _ e _ good => by simpa using ratio O hO τ e good

end QueryAlg

/-- The case with no bad transcripts. -/
theorem QueryIndist.of_agrees {real ideal : Law (Q → R)} {q : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε)
    (ratio : ∀ τ, τ.length ≤ q → ∀ O ∈ ideal.support, Agrees O τ →
      (1 - ε) * ideal.pr (Agrees · τ) ≤ real.pr (Agrees · τ)) : QueryIndist q ε real ideal := fun D hD => by
  simpa using D.h_coefficient real ideal (fun _ => False) nonneg fun O hO τ e _ =>
    ratio τ (e ▸ hD.length_trace_le O) O hO (e ▸ D.agrees_trace O)

end Cryptography
