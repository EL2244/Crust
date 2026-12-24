import SemiHonest.Deterministic.Rehearsal.Objections
import SemiHonest.Background.Partition

/-!
# The distance between inputs

The distance between two inputs of the sender of round `t` is the advantage with which a test can tell them apart, once it has
seen this message and the reply. Only the runs that had revealed little before are counted. Privacy puts adjacent inputs close
together, provided that rehearsals rarely meet with an objection (Lemma 8.14).
-/

noncomputable section
namespace SemiHonest.Deterministic.Setting
open DecisionList

variable {Z V M X Y O : Type} [Finite V] (s : Setting Z V M X Y O) {t : ℕ} {e e' : X × Y} {h : Run Z V M → ℝ}

/-- The run has revealed little before round `t`: a rehearsal would not have been called off, and would have had a fair chance
of sampling it. The paper calls such a round *good*. -/
def quiet (t : ℕ) (e : X × Y) (ω : Run Z V M) : ℝ := s.L t ω * (1 - s.U t e ω)

theorem test_quiet (t : ℕ) (e : X × Y) : Test t (s.N * s.S₀ + s.S) (s.quiet t e) := (s.test_L t).mul (s.test_U t e).one_sub

/-- The probability that round `t` is quiet and that `h` accepts, when the sender has its input from `e`. The paper writes
`μ_{t,x}[h]`. -/
def quietly (t : ℕ) (e : X × Y) (h : Run Z V M → ℝ) : ℝ := (s.runs t e).ex fun ω => s.quiet t e ω * h ω

/-- The best advantage of a test in telling the sender's two inputs apart, on the runs in which round `t` is quiet. -/
def distance (t : ℕ) (e e' : X × Y) : ℝ := ⨆ h : {h // Test (t + 2) s.S h}, |s.quietly t e h.1 - s.quietly t e' h.1|

theorem quietly_nonneg (nonneg : ∀ ω, 0 ≤ h ω) : 0 ≤ s.quietly t e h :=
  Law.ex_nonneg _ _ fun ω => mul_nonneg ((s.test_quiet t e).nonneg ω) (nonneg ω)

theorem quietly_le (nonneg : ∀ ω, 0 ≤ h ω) : s.quietly t e h ≤ (s.runs t e).ex h :=
  Law.ex_mono _ fun ω => mul_le_of_le_one_left (nonneg ω) ((s.test_quiet t e).le_one ω)

theorem abs_quietly_sub_le_one (test : Test (t + 2) s.S h) : |s.quietly t e h - s.quietly t e' h| ≤ 1 := by
  have low (e) : 0 ≤ s.quietly t e h := s.quietly_nonneg test.nonneg
  have high (e) : s.quietly t e h ≤ 1 := (s.quietly_le test.nonneg).trans (Law.ex_le_const _ test.le_one)
  exact abs_sub_le_of_nonneg_of_le (low e) (high e) (low e') (high e')

theorem le_distance (test : Test (t + 2) s.S h) (e e' : X × Y) : |s.quietly t e h - s.quietly t e' h| ≤ s.distance t e e' :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun h => s.abs_quietly_sub_le_one h.2⟩ ⟨h, test⟩ le_rfl

theorem distance_le {d : ℝ} (le : ∀ h, Test (t + 2) s.S h → |s.quietly t e h - s.quietly t e' h| ≤ d) : s.distance t e e' ≤ d :=
  Real.iSup_le (fun h => le h.1 h.2) ((abs_nonneg _).trans (le _ (.const le_rfl zero_le_one)))

theorem distance_le_one (t : ℕ) (e e' : X × Y) : s.distance t e e' ≤ 1 := s.distance_le fun _ => s.abs_quietly_sub_le_one

theorem distance_eq_zero (same : SameInput (speaker t) e e') : s.distance t e e' = 0 := by
  simp [distance, quietly, quiet, U, s.runs_congr same]

/-- The distance is a pseudometric. -/
def pseudoMetric (t : ℕ) : PseudoMetric (X × Y) ℝ where
  toFun := s.distance t
  refl' e := s.distance_eq_zero (by cases speaker t <;> rfl)
  symm' e e' := by simp only [distance, abs_sub_comm]
  triangle' e e' e'' := s.distance_le fun _ test =>
    (abs_sub_le _ _ _).trans (add_le_add (s.le_distance test e e') (s.le_distance test e' e''))

variable {s} {A : Run Z V M → ℝ}

/-- A run that has ruled out few inputs but is implausible for the receiver makes the receiver object. -/
theorem Plausible.ex_implausible_le (plausible : s.Plausible t e e' A) (le : t ≤ s.R) :
    (s.random.ex fun ω => s.L t ω * (1 - A ω)) ≤ s.objectionRate e + 5 * s.ζ := by
  have each (ω) : s.L t ω * (1 - A ω) ≤ (s.threshold.pr fun θ => Stops s.R (s.rehearsal (ω, θ)) e) + s.ζ +
      if A ω = 0 ∧ ∀ j < t, s.D j e ω ≤ 1 / 2 then 1 else 0 := by
    have := s.threshold.pr_nonneg fun θ => Stops s.R (s.rehearsal (ω, θ)) e
    have := s.ζ_pos
    have := (s.test_L t).le_one ω
    rcases plausible.zero_or_one ω with zero | one
    swap
    · rw [ite_eq_right (by simp [one]), one]; linarith
    simp only [zero, true_and]
    split_ifs with low
    · linarith
    rcases le_total (1 / 16) (s.ruledOut t ω) with off | on
    · linarith [s.L_rejects le off]
    obtain ⟨j, lt, high⟩ : ∃ j < t, 1 / 2 < s.D j e ω := by simpa using low
    rw [Law.pr_eq_one_iff.2 fun θ hθ =>
      ⟨j, by omega, (s.ruledOut_mono lt ω).trans on, (s.threshold_bounds hθ).2.trans_lt high⟩]
    linarith
  refine (s.random.ex_mono each).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_const, ← Law.pr_eq, objectionRate, coins, Law.pr_prod]
  linarith [plausible.rarely_fails]

/-- Within the plausible runs, adjacent inputs are very close. -/
theorem Plausible.close (plausible : s.Plausible t e e' A) (test : Test (t + 2) s.S h) :
    |(s.quietly t e fun ω => A ω * h ω) - s.quietly t e' fun ω => A ω * h ω| ≤ 7 * s.ζ := by
  have change_test : |(s.quietly t e fun ω => A ω * h ω) - (s.runs t e).ex fun ω => A ω * (s.quiet t e' ω * h ω)| ≤ 6 * s.ζ := by
    refine (Law.abs_ex_sub_le _ fun ω => ?_).trans plausible.agree_U
    have both := ((s.test_L t).mono (t.le_add_right 2) le_rfl).mul test
    rw [show s.quiet t e ω * (A ω * h ω) - A ω * (s.quiet t e' ω * h ω) =
      s.L t ω * h ω * (A ω * (s.U t e' ω - s.U t e ω)) by unfold quiet; ring, abs_mul, abs_of_nonneg (both.nonneg ω)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (both.le_one ω)).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (plausible.test.nonneg ω), abs_sub_comm]
  have change_input := plausible.alike _ ((((s.test_quiet t e').mono (t.le_add_right 2) le_rfl).mul test).mono le_rfl
    (by have := s.le_S; omega))
  rw [show (s.quietly t e' fun ω => A ω * h ω) = (s.runs t e').ex fun ω => A ω * (s.quiet t e' ω * h ω) from
    Law.ex_congr _ fun ω => mul_left_comm _ _ _]
  exact (abs_sub_le _ _ _).trans ((add_le_add change_test change_input).trans (by linarith [s.ζ_pow_le]))

/-- **Lemma 8.14.** Adjacent inputs are close, if rehearsals rarely meet with an objection. -/
theorem distance_adjacent_le (lt : t < s.R) (adjacent : Adjacent s.dom s.f (!speaker t) e e') :
    s.distance t e e' ≤ 7 * s.ζ + √((2 * s.objectionRate e + 12 * s.ζ) / s.τ) := by
  obtain ⟨A, plausible⟩ := s.exists_plausible lt adjacent
  have rejects := plausible.test.one_sub
  refine s.distance_le fun h test => ?_
  -- The implausible runs are rare on random inputs, so `U` catches them on every input.
  have high (z) : (s.quietly t z fun ω => (1 - A ω) * h ω) ≤ √((2 * s.objectionRate e + 12 * s.ζ) / s.τ) := by
    have caught : ((s.runs t z).ex fun ω => s.L t ω * (1 - A ω) * (1 - s.U t z ω)) ^ 2 ≤
        2 * ((s.random.ex fun ω => s.L t ω * (1 - A ω)) / s.τ) + 2 * s.ζ ^ 2 :=
      (s.choiceU t).chosen_catches (s.runs t z) s.random ((s.test_L t).mul rejects)
    refine le_trans (Law.ex_mono _ fun ω => ?_) (Real.le_sqrt_of_sq_le (caught.trans ?_))
    · have := mul_le_of_le_one_right (((s.test_quiet t z).mul rejects).nonneg ω) (test.le_one ω)
      unfold quiet at this ⊢
      linarith
    · have small : s.ζ * s.τ ≤ 1 := mul_le_one₀ s.ζ_le_one s.τ_pos.le (by linarith [s.τ_le])
      rw [le_div_iff₀ s.τ_pos, add_mul, mul_assoc, div_mul_cancel₀ _ s.τ_pos.ne']
      linarith [plausible.ex_implausible_le lt.le, mul_le_of_le_one_right s.ζ_pos.le small]
  have low (z) : 0 ≤ s.quietly t z fun ω => (1 - A ω) * h ω :=
    s.quietly_nonneg fun ω => mul_nonneg (rejects.nonneg ω) (test.nonneg ω)
  have split (z) : s.quietly t z h = (s.quietly t z fun ω => A ω * h ω) + s.quietly t z fun ω => (1 - A ω) * h ω :=
    (Law.ex_congr _ fun ω => by ring).trans (Law.ex_add _ _ _)
  rw [split, split, add_sub_add_comm]
  grw [abs_add_le, plausible.close test, abs_sub_le_of_nonneg_of_le (low e) (high e) (low e') (high e')]

end SemiHonest.Deterministic.Setting
