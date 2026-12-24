import OneInstance.Solver.Candidates
import OneInstance.Solver.IdealRates
import OneInstance.Solver.Mixing
import OneInstance.Solver.Shuffling
import OneInstance.Solver.Votes
import Shared.Probability.Triangular

/-!
# Why the solver succeeds (Section 6.3)

The steps are those of the paper. Step 2, the chance that some padding fits, is in `Padding`, and `Constants` fills in the
numbers. Here the difference `√(ι p₁) - √(ι p₀)` is divided into three shares, which are left open:
* `x`, four times, for the errors that come from having only one matrix;
* `α`, which the vote on the padding may lose;
* `β`, which remains to tell a right guess from a wrong one.
-/

noncomputable section
namespace OneInstance
open Matrix

/-- If a first step fails with probability at most `a`, and then a second with probability at most `b`, the two add. -/
theorem failures_add {Ω : Type} {μ : Law Ω} {good : Ω → Prop} {success : Ω → ℝ} {a b : ℝ} (first : 1 - a ≤ μ.pr good)
    (second : ∀ ω, good ω → 1 - b ≤ success ω) (nonneg : ∀ ω, 0 ≤ success ω) (b_nonneg : 0 ≤ b) :
    1 - (a + b) ≤ μ.ex success := by
  classical
  have : (μ.ex fun ω => (if good ω then 1 else 0) - b) ≤ μ.ex success := μ.ex_mono fun ω => by
    split_ifs with h
    exacts [second ω h, by linarith [nonneg ω]]
  rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq] at this
  linarith

/-- Every entry of the secret is among the guesses. -/
theorem Parameters.secret_mem_guesses {P : Parameters} {s} (possible : s ∈ P.lwe.secret.support) (j) :
    s j ∈ guesses P.η := by
  obtain ⟨heads, tossed, value⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 possible j)
  exact Finset.mem_image.2 ⟨heads, Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_mem_support_binomial tossed)), value⟩

/-! ## Step 1: trials on a uniform matrix -/

/-- The probability that the elimination in a trial succeeds. -/
def Parameters.ι (P : Parameters) : ℝ := invertibleProb Zq (Fin P.n)

variable {P : Parameters}

/-- If the solution is any secret vector of the scheme, then Run accepts at the ideal rate `ι p₁`. -/
theorem idealRate_run (D : P.Test) {e : P.Pair} (secret : e ∈ P.Ω) : idealRate (run D) e = P.ι * P.p₁ D := by
  rw [run, idealRate_shuffled, P.law_shuffle secret, Law.ex_congr _ (idealRate_eliminated D), Law.ex_const_mul, Law.ex_comm]
  rfl

/-- If the right-hand side is uniform, then Run accepts at the rate `ι p₀`. -/
theorem uniformRate_run (D : P.Test) : uniformRate (run D) = P.ι * P.p₀ D :=
  (uniformRate_shuffled _).trans (uniformRate_eliminated D)

namespace Layout
variable (K : Layout P) (R₁ R₂ : ℕ) (D : P.Test) (s : Fin P.n₀ → Zq) (e : Fin P.r₀ → Zq) {x α β : ℝ}

/-! ## Step 3: a good matrix -/

/-- The matrices `H` of the solver's system. -/
abbrev SystemMatrix := Matrix ((Fin P.n ⊕ Fin P.ℓA) ⊕ Fin K.spare) (Fin P.n ⊕ Fin P.n) Zq

/-- The matrix `H` is good if every kind of trial has nearly its ideal rate: the square roots differ by at most `x`. -/
def Good (x : ℝ) (H : K.SystemMatrix) : Prop :=
  ∀ f ∈ paddings K.pad P.η,
    let Accurate T := |√(rate T (K.solution s e f) H) - √(idealRate T (K.solution s e f))| ≤ x
    Accurate (run D) ∧ ∀ j, ∀ g ∈ guesses P.η, Accurate (guessed (K.column j) g (run D))

/-- The union bound, over all kinds of trial, for a matrix that is not good. -/
def matrixFailure (x : ℝ) : ℝ := K.nP * (1 + (2 * P.η + 1) * P.n₀) / 8191 ^ K.spare / x ^ 2

theorem matrix_is_good (x_pos : 0 < x) : 1 - K.matrixFailure x ≤ (unif K.SystemMatrix).pr (K.Good D s e x) := by
  let Off T f (H : K.SystemMatrix) := x < |√(rate T (K.solution s e f) H) - √(idealRate T (K.solution s e f))|
  let rare : ℝ := 1 / 8191 ^ K.spare / x ^ 2
  have rare_nonneg : 0 ≤ rare := by simp only [rare]; positivity
  have one (T f) : (unif _).pr (Off T f) ≤ rare :=
    (pr_rate_off_le T (K.solution s e f) x_pos).trans (by simp only [rare, ZMod.card, Fintype.card_fin]; norm_num)
  have allGuesses (f) : ((unif _).pr fun H => ∃ j, ∃ g ∈ guesses P.η, Off (guessed (K.column j) g (run D)) f H)
      ≤ Fintype.card (Fin P.n₀) * ((2 * P.η + 1 : ℕ) * rare) :=
    Law.pr_exists_le_card_mul_const _ fun j => (Law.pr_exists_mem_le_card_mul _ _ fun g _ => one _ f).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_guesses_le P.η)) rare_nonneg)
  have allPaddings := (Law.pr_exists_mem_le_card_mul _ (paddings K.pad P.η) fun f _ =>
    (Law.pr_or_le _ _ _).trans (add_le_add (one (run D) f) (allGuesses f))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 K.card_paddings_le) (by positivity))
  have notGood : ((unif _).pr fun H => ¬K.Good D s e x H) ≤ K.matrixFailure x := by
    refine ((Law.pr_mono _ fun H bad => ?_).trans allPaddings).trans (le_of_eq ?_)
    · simpa only [Good, Off, not_forall, not_and_or, not_le, exists_prop] using bad
    · simp only [matrixFailure, rare, Fintype.card_fin]
      push_cast
      ring
  linarith [(unif _).pr_not (K.Good D s e x)]

/-! ## Step 4: the two stages succeed -/

/-- The first stage of the solver, on the systems `(H, H e_f)`, is the vote on the padding. -/
def firstStage (H : K.SystemMatrix) : Law (Fin K.pad → Zq) :=
  vote R₁ (paddings K.pad P.η) fun f => mixed (run D) (H, H *ᵥ K.solution s e f)

/-- The second stage, with the padding `f`, is one vote on each entry of the secret. -/
def secondStage (H : K.SystemMatrix) (f : Fin K.pad → Zq) : Law (Fin P.n₀ → Zq) :=
  Law.pi fun j => vote R₂ (guesses P.η) fun g => mixed (guessed (K.column j) g (run D)) (H, H *ᵥ K.solution s e f)

/-- The union bound for a wrong vote, over the paddings and over the wrong guesses. -/
def voteFailure (α β : ℝ) : ℝ := K.nP * Real.exp (-R₁ * α ^ 2) + 2 * P.η * P.n₀ * Real.exp (-R₂ * β ^ 2)

/-- A padding is useful if its ideal rate is well above `ι p₀`. It need not be the padding that fits. -/
def Useful (lead : ℝ) (f : Fin K.pad → Zq) : Prop :=
  f ∈ paddings K.pad P.η ∧ √(P.ι * P.p₀ D) + lead < √(idealRate (run D) (K.solution s e f))

variable {K D s e} {H : K.SystemMatrix}

/-- The first stage keeps a useful padding, because the padding that fits is ahead of every useless one. -/
theorem first_stage_succeeds (good : K.Good D s e x H) (fits : K.Fits s e) (α_nonneg : 0 ≤ α)
    (gap : √(P.ι * P.p₀ D) + (α + β + 4 * x) < √(P.ι * P.p₁ D)) :
    1 - K.nP * Real.exp (-R₁ * α ^ 2) ≤ (K.firstStage R₁ D s e H).pr (K.Useful D s e (β + 2 * x)) := by
  obtain ⟨fitting, stands, secret⟩ := fits
  refine vote_succeeds R₁ stands (K.card_paddings_le.trans (Nat.le_succ _)) α_nonneg fun f rival useless => ?_
  have high := (abs_le.1 (good fitting stands).1).1
  have low := (abs_le.1 (good f rival).1).2
  rw [idealRate_run D secret] at high
  show √(rate (run D) (K.solution s e f) H) + α < √(rate (run D) (K.solution s e fitting) H)
  linarith [not_lt.1 fun ahead => useless ⟨rival, ahead⟩]

/-- With a useful padding the second stage finds the secret, because a right guess keeps the ideal rate of that padding
and a wrong one has the ideal rate `ι p₀`. -/
theorem second_stage_succeeds (good : K.Good D s e x H) (small : ∀ j, s j ∈ guesses P.η) (β_nonneg : 0 ≤ β) {f}
    (useful : K.Useful D s e (β + 2 * x) f) :
    1 - 2 * P.η * P.n₀ * Real.exp (-R₂ * β ^ 2) ≤ (K.secondStage R₂ D s e H f).mass s := by
  let votes (j) := vote R₂ (guesses P.η) fun g => mixed (guessed (K.column j) g (run D)) (H, H *ᵥ K.solution s e f)
  have entry (j) : 1 - (2 * P.η : ℕ) * Real.exp (-R₂ * β ^ 2) ≤ (votes j).pr (· = s j) := by
    refine vote_succeeds R₂ (small j) (card_guesses_le P.η) β_nonneg fun g rival wrong => ?_
    have high := (abs_le.1 ((good f useful.1).2 j (s j) (small j))).1
    have low := (abs_le.1 ((good f useful.1).2 j g rival)).2
    have column : K.solution s e f (K.column j) = s j := by simp [solution, column]
    rw [idealRate_guessed, column, ite_eq_left rfl] at high
    rw [idealRate_guessed, column, ite_eq_right wrong, uniformRate_run] at low
    show √(rate (guessed (K.column j) g (run D)) (K.solution s e f) H) + β
      < √(rate (guessed (K.column j) (s j) (run D)) (K.solution s e f) H)
    linarith [useful.2]
  have someWrong : ((Law.pi votes).pr fun guess => ¬guess = s)
      ≤ Fintype.card (Fin P.n₀) * ((2 * P.η : ℕ) * Real.exp (-R₂ * β ^ 2)) := by
    refine (Law.pr_mono _ fun _ => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ fun j => ?_)
    refine ((Law.pr_pi_apply votes j fun g => ¬g = s j).trans (Law.pr_not _ _)).le.trans ?_
    linarith [entry j]
  rw [Law.pr_not, Fintype.card_fin] at someWrong
  push_cast at someWrong
  show _ ≤ (Law.pi votes).pr (· = s)
  linarith

/-! ## Step 5: the success probability -/

variable (K D s e) in
/-- The solver's right-hand sides are `y_f = H e_f`. So it runs the two stages on the matrix `H = (V A₀ | V | H')`. -/
theorem solver_eq (A₀ : Matrix (Fin P.r₀) (Fin P.n₀) Zq) : K.solver R₁ R₂ D (A₀, A₀ *ᵥ s + e) =
    (unif (Matrix (Fin P.r₀) (Fin P.r₀) Zq)).bind fun V => (unif _).bind fun H' =>
      let H := (fromCols (fromCols (V * A₀) V) H').submatrix K.rows K.columns
      (K.firstStage R₁ D s e H).bind (K.secondStage R₂ D s e H) := by
  have solved (V H' f) : K.system V H' (A₀, A₀ *ᵥ s + e) f =
      let H := (fromCols (fromCols (V * A₀) V) H').submatrix K.rows K.columns
      (H, H *ᵥ K.solution s e f) := by
    have renamed (M : Matrix _ _ Zq) (v) : M.submatrix K.rows K.columns *ᵥ (v ∘ K.columns) = (M *ᵥ v) ∘ K.rows :=
      funext fun i => Equiv.sum_comp K.columns fun k => M (K.rows i) k * v k
    simp only [system, solution, renamed, fromCols_mulVec_sumElim, mulVec_add, mulVec_mulVec]
  unfold firstStage secondStage
  simp only [solver, solved]

/-- For a secret and noise that some padding fits, the solver rarely fails. -/
theorem solver_succeeds_if_fits (fits : K.Fits s e) (small : ∀ j, s j ∈ guesses P.η) (x_pos : 0 < x) (α_nonneg : 0 ≤ α)
    (β_nonneg : 0 ≤ β) (gap : √(P.ι * P.p₀ D) + (α + β + 4 * x) < √(P.ι * P.p₁ D)) :
    1 - (K.matrixFailure x + K.voteFailure R₁ R₂ α β) - 1 / 8190
      ≤ (unif _).ex fun A₀ => (K.solver R₁ R₂ D (A₀, A₀ *ᵥ s + e)).mass s := by
  let success (H : K.SystemMatrix) := ((K.firstStage R₁ D s e H).bind (K.secondStage R₂ D s e H)).mass s
  have onGood (H) (good : K.Good D s e x H) : 1 - K.voteFailure R₁ R₂ α β ≤ success H := by
    simp only [success, Law.mass_bind]
    exact failures_add (first_stage_succeeds R₁ good fits α_nonneg gap)
      (fun _ => second_stage_succeeds R₂ good small β_nonneg) (fun _ => Law.mass_nonneg _ _) (by positivity)
  have onUniform : 1 - (K.matrixFailure x + K.voteFailure R₁ R₂ α β) ≤ (unif _).ex success :=
    failures_add (K.matrix_is_good D s e x_pos) onGood (fun _ => Law.mass_nonneg _ _) (by unfold voteFailure; positivity)
  -- The solver's own matrix is almost uniform.
  have close := almost_uniform (φ := fun M => (unif _).ex fun H' => success ((fromCols M H').submatrix K.rows K.columns))
    (fun _ => Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _) fun _ => Law.ex_le_const _ fun _ => Law.mass_le_one _ _
  rw [← ex_unif_comp (law_submatrix K.rows.injective K.columns.injective), ex_unif_fromCols] at onUniform
  simp only [solver_eq, Law.mass_bind]
  exact (sub_le_sub onUniform (by norm_num [ZMod.card])).trans close

/-- **The success probability of the solver.** -/
theorem solver_succeeds (x_pos : 0 < x) (α_nonneg : 0 ≤ α) (β_nonneg : 0 ≤ β)
    (gap : √(P.ι * P.p₀ D) + (α + β + 4 * x) < √(P.ι * P.p₁ D)) :
    K.fitProb * (1 - (K.matrixFailure x + K.voteFailure R₁ R₂ α β) - 1 / 8190) ≤ P.solves (K.solver R₁ R₂ D) := by
  classical
  have secretFirst (S : P.Solver) : P.solves S =
      (P.lwe.secret.prod P.lwe.error).ex fun w => (unif _).ex fun A₀ => (S (A₀, A₀ *ᵥ w.1 + w.2)).mass w.1 :=
    (unif _).ex_comm (P.lwe.secret.prod P.lwe.error) fun A₀ w => (S (A₀, A₀ *ᵥ w.1 + w.2)).mass w.1
  rw [secretFirst, fitProb, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono_support _ fun w possible => ?_
  split_ifs with fits
  · rw [one_mul]
    exact solver_succeeds_if_fits R₁ R₂ fits (P.secret_mem_guesses (Law.mem_support_prod.1 possible).1)
      x_pos α_nonneg β_nonneg gap
  · rw [zero_mul]
    exact Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _

end Layout
end OneInstance
