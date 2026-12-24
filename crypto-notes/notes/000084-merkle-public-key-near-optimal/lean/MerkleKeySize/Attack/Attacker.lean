import MerkleKeySize.Attack.Rehearsal

/-!
# The attacker (Section 4.3)

Eve runs Bob `s` times, so that he will miss her lies. Then she rehearses `j` times, for a uniform `j < t`, so that the next
rehearsal is unlikely to notice the public key. She does that one with Bob's ciphertext.
-/

noncomputable section
namespace MerkleKeySize.KEM
open Cryptography Record Real
open scoped Classical

variable {PK CT Key α : Type} {E : KEM PK CT Key} {W a : ℕ}

/-- **A short public key needs few lies.** On a fresh oracle, the forger matches an honest public key of `G` nats with at most
`√(2Ga)` lies on average, however Alice chooses her `a` queries. The attack uses the weighted form, `lieWeight_le_sqrt`. -/
theorem few_lies [Fintype PK] (ha : E.GenQueriesAtMost a) :
    (E.start.ex fun σ => σ.coins.ex fun r => σ.record.oracles.ex fun O =>
      (imagined (σ.Yields r) (E.gen r) σ.record O).ex fun O' => (lies O O').card) ≤ √(2 * log (Fintype.card PK) * a) :=
  calc _ ≤ E.start.ex fun σ => √(2 * σ.potential * a) := Law.ex_mono _ fun σ => by
        have := σ.lieWeight_le_sqrt (p := fun _ _ => 1) fun _ _ => zero_le_one
        simp only [State.lieWeight, one_pow, Finset.sum_const, nsmul_one] at this
        refine this.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two σ.potential_nonneg)))
        exact Law.ex_le_const _ fun w => Nat.cast_le.2 (card_newQueries_le.trans (ha _ _))
    _ ≤ _ := ex_sqrt_mul_le _ (fun σ : E.State => mul_nonneg zero_le_two σ.potential_nonneg) fun _ => a.cast_nonneg
    _ ≤ _ := by rw [Law.ex_const_mul, Law.ex_const]; gcongr; exact ex_start_potential_le

/-! ## Keeping the lies out of Bob's way -/

namespace State
variable (σ : E.State)

theorem ex_next_exposure_le (Z : Law (QueryAlg E.Point E.Value α)) : (σ.next Z).ex exposure ≤ σ.exposure := by
  refine (σ.ex_next_posterior Z fun pk L w => ∑ x ∈ L.newQueries (E.gen w.1) w.2, E.visits pk w.2 x ^ 2).trans_le ?_
  refine Z.ex_le_const fun A => Law.ex_mono _ fun w => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  simp +contextual [Finset.subset_iff, add_eq_none]

/-- The exposure that will be left after `s` runs of Bob, each of which misses `x` with probability `1 - p_x`. -/
def exposureAfter (s : ℕ) : ℝ := σ.posterior.ex fun w =>
  ∑ x ∈ σ.record.newQueries (E.gen w.1) w.2, E.visits σ.pk w.2 x ^ 2 * (1 - E.visits σ.pk w.2 x) ^ s

theorem ex_next_exposureAfter (s : ℕ) : (σ.next σ.encryption).ex (·.exposureAfter s) = σ.exposureAfter (s + 1) := by
  refine (σ.ex_next_posterior _ fun pk L w =>
    ∑ x ∈ L.newQueries (E.gen w.1) w.2, E.visits pk w.2 x ^ 2 * (1 - E.visits pk w.2 x) ^ s).trans ?_
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun w => ?_)
  simp only [encryption, ex_law, newQueries_add, Finset.sum_filter, Law.ex_sum, Law.ex_ite, Law.pr_not, visits]
  exact Finset.sum_congr rfl fun x _ => by ring

end State

/-- A point that Bob visits often is unlikely to be missed by `s` runs. -/
theorem sq_mul_one_sub_pow_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : ℕ} (hs : 0 < s) :
    p ^ 2 * (1 - p) ^ s ≤ (2 / (exp 1 * s)) ^ 2 := by
  have peak : p * exp (-(s * p / 2)) ≤ 2 / (exp 1 * s) := by
    have := mul_exp_neg_le_exp_neg_one (s * p / 2)
    rw [exp_neg 1, ← one_div, le_div_iff₀ (exp_pos 1)] at this
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  calc p ^ 2 * (1 - p) ^ s ≤ p ^ 2 * exp (-(s * p)) := by gcongr; exact one_sub_pow_le_exp_neg_mul h1 s
    _ = (p * exp (-(s * p / 2))) ^ 2 := by rw [mul_pow, sq (exp _), ← exp_add, ← neg_add, add_halves]
    _ ≤ _ := by gcongr

variable (E) in
/-- Eve's state after `s` runs of Bob. -/
def afterRuns (s : ℕ) : Law E.State := E.start.steps (fun σ => σ.next σ.encryption) s

/-- **Bob misses the lies.** -/
theorem ex_afterRuns_exposure_le (ha : E.GenQueriesAtMost a) {s : ℕ} (hs : 0 < s) :
    (E.afterRuns s).ex State.exposure ≤ a * (2 / (exp 1 * s)) ^ 2 := by
  have runs i k : (E.afterRuns i).ex (·.exposureAfter k) = E.start.ex (·.exposureAfter (i + k)) := by
    induction i generalizing k with
    | zero => rw [zero_add]; rfl
    | succ i ih =>
      rw [add_assoc, add_comm 1, ← ih]
      exact Law.ex_congr (E.afterRuns i) fun σ => σ.ex_next_exposureAfter k
  rw [show State.exposure = fun σ : E.State => σ.exposureAfter 0 by ext; simp [State.exposure, State.exposureAfter], runs]
  refine Law.ex_le_const _ fun σ => Law.ex_le_const _ fun w => ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => sq_mul_one_sub_pow_le (Law.pr_nonneg ..) (Law.pr_le_one ..) hs).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_newQueries_le.trans (ha _ _))) (sq_nonneg _)

/-! ## The three steps together -/

variable (E) in
/-- Eve's state after `s` runs of Bob and a uniform number `j < t` of rehearsals. -/
def afterRehearsals (s t : ℕ) [NeZero t] : Law E.State := stopAtRandom (E.afterRuns s) (fun σ => σ.next σ.rehearsal) t

/-- Alice decrypts as often as ever. -/
theorem ex_afterRehearsals_agreement (s t : ℕ) [NeZero t] : (E.afterRehearsals s t).ex State.agreement = E.agreement :=
  (ex_stopAtRandom_eq (fun σ : E.State => σ.ex_next_agreement _) t).trans
    ((ex_steps_eq (fun σ : E.State => σ.ex_next_agreement _) s).trans ex_start_agreement)

/-- **The total.** With `j` rehearsals, the attack takes `(s + 2j + 1) W` queries. -/
theorem ex_afterRehearsals_value_le [Nonempty Key] (hW : E.QueriesAtMost W) (s t : ℕ) [NeZero t] :
    (E.afterRehearsals s t).ex (·.value W) ≤ (unif (Fin t)).ex fun j => E.start.ex (·.value ((s + 2 * j + 1) * W)) := by
  refine (unif (Fin t)).ex_mono fun j => ?_
  rw [show (s + 2 * j + 1) * W = s * W + (j * (2 * W) + W) by ring]
  exact (ex_steps_value_le _ (fun σ => σ.rehearsal_queries hW) j W).trans
    (ex_steps_value_le _ (fun σ => σ.encryption_queries hW) s _)

/-- **Theorem 3.3, on average over the number `j` of rehearsals.** Here `G` is the length of the public key in nats. -/
theorem attack_on_average [Fintype PK] [Nonempty Key] (hW : E.QueriesAtMost W) (ha : E.GenQueriesAtMost a) {s : ℕ}
    (hs : 0 < s) (t : ℕ) [NeZero t] {G : ℝ} (hG : log (Fintype.card PK) = G) :
    E.agreement - 2 * √(2 * G * a) / (exp 1 * s) - √(G / (2 * t)) ≤
      (unif (Fin t)).ex fun j => E.start.ex (·.value ((s + 2 * j + 1) * W)) := by
  set D := E.afterRehearsals s t
  have budget : (E.afterRuns s).ex State.potential ≤ G :=
    (ex_steps_le (fun σ : E.State => σ.ex_next_potential_le _) s).trans (hG ▸ ex_start_potential_le)
  -- The `t` rehearsals notice at most `G` nats between them.
  have unnoticed : (D.ex fun σ => √(σ.noticed σ.rehearsal / 2)) ≤ √(G / (2 * t)) := by
    rw [mul_comm, ← div_div]
    exact ex_sqrt_half_le D (fun σ => σ.noticed_nonneg _) ((ex_stopAtRandom_le_div State.potential_nonneg
      (fun σ => (σ.noticed_add_ex_next_potential _).le) t).trans (by gcongr))
  -- There are few lies, and Bob misses them.
  have missed : (D.ex fun σ => √(2 * σ.potential * σ.exposure)) ≤ 2 * √(2 * G * a) / (exp 1 * s) := by
    have potential : D.ex State.potential ≤ G :=
      (ex_stopAtRandom_le (fun σ : E.State => σ.ex_next_potential_le _) t).trans budget
    have exposure : D.ex State.exposure ≤ a * (2 / (exp 1 * s)) ^ 2 :=
      (ex_stopAtRandom_le (fun σ : E.State => σ.ex_next_exposure_le _) t).trans (ex_afterRuns_exposure_le ha hs)
    have := (D.ex_nonneg _ State.potential_nonneg).trans potential
    have := D.ex_nonneg _ State.exposure_nonneg
    calc _ ≤ √((D.ex fun σ => 2 * σ.potential) * D.ex State.exposure) :=
          ex_sqrt_mul_le D (fun σ => mul_nonneg zero_le_two σ.potential_nonneg) State.exposure_nonneg
      _ ≤ √(2 * G * (a * (2 / (exp 1 * s)) ^ 2)) := by rw [Law.ex_const_mul]; gcongr
      _ = _ := by rw [← mul_assoc, sqrt_mul (by positivity), sqrt_sq (by positivity)]; ring
  have decrypts := D.ex_mono fun σ => σ.agreement_le_value hW
  rw [Law.ex_add, Law.ex_add, ex_afterRehearsals_agreement] at decrypts
  linarith [ex_afterRehearsals_value_le hW s t]

end MerkleKeySize.KEM
