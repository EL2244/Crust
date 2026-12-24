import ShortCollisions.Definitions
import ShortCollisions.Runs.Offline

/-!
# Trading the advice for earlier runs

Guessing the advice costs each of `S` runs a factor of two. So with a fixed advice string `S` runs all succeed with probability
`ε ^ S`, and with about that probability they leave a transcript given which a further run succeeds with probability `ε / 2`.

The paper conditions on the success of the offline runs and keeps their salts random. Here the salts are fixed by averaging, and
we condition on the transcript being helpful. The one property that needs random salts is carried along as `typical`.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

namespace Game
variable {Ω Q R C α : Type} (G : Game Ω Q R C α) {S T : ℕ}

theorem success_le_one (A : Adversary Ω Q R C α S T) : G.success A ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- The coins can be fixed. -/
theorem advantage_le {b : ℝ} (nonneg : 0 ≤ b) (h : ∀ A : Adversary Ω Q R C α S T, G.success A ≤ b) : G.advantage S T ≤ b :=
  Real.iSup_le (fun A => A.ex_le_const h) nonneg

theorem advantage_le_one (S T : ℕ) : G.advantage S T ≤ 1 := G.advantage_le zero_le_one G.success_le_one

/-- The supremum in the definition of the advantage is a true upper bound. -/
theorem ex_success_le_advantage (A : Law (Adversary Ω Q R C α S T)) : A.ex G.success ≤ G.advantage S T :=
  le_ciSup (f := fun A : Law (Adversary Ω Q R C α S T) => A.ex G.success)
    ⟨1, by rintro _ ⟨A, rfl⟩; exact A.ex_le_const G.success_le_one⟩ A

end Game

variable {Ω Q R V C α : Type} [Finite Ω] [Nonempty Ω] {S T : ℕ} {ε : ℝ}

/-- **Guessing the advice.** -/
theorem guess_advice (p : (Fin S → Bool) → Ω → ℝ) (nonneg : ∀ z F, 0 ≤ p z F) (advice : Ω → Fin S → Bool) (hε : 0 ≤ ε)
    (success : ε ≤ (unif Ω).ex fun F => p (advice F) F) : ∃ z, (ε / 2) ^ S ≤ (unif Ω).ex fun F => p z F ^ S := by
  obtain ⟨z, best⟩ := (unif (Fin S → Bool)).exists_ex_le fun z => (unif Ω).ex fun F => p z F ^ S
  refine ⟨z, le_trans ?_ best⟩
  calc (ε / 2) ^ S ≤ ((unif Ω).ex fun F => p (advice F) F ^ S) / 2 ^ S := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hε success S).trans (Law.jensen_pow _ (fun F _ => nonneg _ F) S))
          (by positivity)
    _ ≤ _ := by
        rw [Law.ex_comm, ← Law.ex_div_const]
        refine Law.ex_mono _ fun F => le_trans (le_of_eq ?_) (Law.mass_mul_le_ex _ (fun z => pow_nonneg (nonneg z F) S) (advice F))
        simp [mass_unif, div_eq_inv_mul]

/-- Given `S` successes, one more is at least as likely as they were on average. -/
theorem moment_succ (μ : Law α) {p : α → ℝ} (nonneg : ∀ a, 0 ≤ p a) (hε : 0 ≤ ε) (hS : 1 ≤ S)
    (moment : ε ^ S ≤ μ.ex (p · ^ S)) : ε * μ.ex (p · ^ S) ≤ μ.ex fun a => p a ^ S * p a := by
  have split {x : ℝ} (hx : 0 ≤ x) : x ^ (1 + (S : ℝ)⁻¹) = x * x ^ (S : ℝ)⁻¹ := rpow_one_add' hx (by positivity)
  have root {x : ℝ} (hx : 0 ≤ x) : (x ^ S) ^ (S : ℝ)⁻¹ = x := pow_rpow_inv_natCast hx (by omega)
  have mean : 0 ≤ μ.ex (p · ^ S) := (pow_nonneg hε S).trans moment
  calc ε * μ.ex (p · ^ S) = μ.ex (p · ^ S) * (ε ^ S) ^ (S : ℝ)⁻¹ := by rw [root hε, mul_comm]
    _ ≤ μ.ex (p · ^ S) ^ (1 + (S : ℝ)⁻¹) := by rw [split mean]; gcongr
    _ ≤ μ.ex fun a => (p a ^ S) ^ (1 + (S : ℝ)⁻¹) := μ.jensen_rpow (fun a _ => pow_nonneg (nonneg a) S) (by simp)
    _ = _ := μ.ex_congr fun a => by rw [split (pow_nonneg (nonneg a) S), root (nonneg a)]

variable [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Finite C] [Nonempty C] (M : Model Ω Q R V)
  (run : C → Strategy Q R α) (wins : Ω → C → Prop)

/-- **The multi-instance reduction.** Suppose that whether a run wins is decided by its own view, and that `S` runs all win with
probability `ε ^ S`. Then for some salts, the transcript of the `S` runs is often one that helps a further run. -/
theorem exists_helpful_salts (hε : 0 < ε) (hS : 1 ≤ S)
    (decided : ∀ F F' a, (run a).view (M.answer F') T = (run a).view (M.answer F) T → wins F a → wins F' a)
    (moment : ε ^ S ≤ (unif Ω).ex fun F => (unif C).pr (wins F) ^ S) (typical : Ω → (Fin S → C) → Prop)
    (rare : ∀ F, ((unif (Fin S → C)).pr fun a => (∀ ρ, wins F (a ρ)) ∧ ¬typical F a) ≤ ε / 4 * (unif C).pr (wins F) ^ S) :
    ∃ salts : Fin S → C, ε ^ (S + 1) / 4 ≤ (unif Ω).pr fun F => typical F salts ∧
      ε / 2 ≤ ((Exploration.ofRuns M (fun ρ => run (salts ρ)) T).given F).ex fun F' => (unif C).pr (wins F') := by
  let p (F : Ω) : ℝ := (unif C).pr (wins F)
  let value (a : Fin S → C) (F : Ω) : ℝ := ((Exploration.ofRuns M (fun ρ => run (a ρ)) T).given F).ex p
  let won (a : Fin S → C) (F : Ω) : Prop := ∀ ρ, wins F (a ρ)
  obtain ⟨salts, best⟩ := (unif (Fin S → C)).exists_ex_le fun a => (unif Ω).pr fun F => typical F a ∧ ε / 2 ≤ value a F
  refine ⟨salts, le_trans ?_ best⟩
  -- For fixed salts, only a typical and helpful transcript can add more than `ε / 2` to the chance of a further success.
  have each (a : Fin S → C) :
      ((unif Ω).ex fun F => ind (won a F) * p F - ε / 2 * ind (won a F) - ind (won a F ∧ ¬typical F a)) ≤
        (unif Ω).pr fun F => typical F a ∧ ε / 2 ≤ value a F := by
    have known : (Exploration.ofRuns M (fun ρ => run (a ρ)) T).Determines fun F => ind (won a F) := fun F F' same =>
      have views := Exploration.inOrder_same.1 same
      ind_congr (forall_congr' fun ρ => ⟨decided _ _ _ (views ρ).symm, decided _ _ _ (views ρ)⟩)
    rw [Law.ex_sub, Law.ex_sub, ← Exploration.ex_mul_given _ known, ← Law.ex_sub, ← Law.ex_sub, ← ex_ind]
    refine Law.ex_mono _ fun F => ?_
    have : value a F ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _
    change _ * value a F - _ - _ ≤ _
    by_cases h₁ : won a F <;> by_cases h₂ : typical F a <;> by_cases h₃ : ε / 2 ≤ value a F <;>
      simp only [h₁, h₂, h₃, not_true, not_false_iff, and_true, and_false, ind_true, ind_false] <;> linarith
  refine le_trans ?_ (Law.ex_mono _ each)
  -- Over random salts, that chance is at least `ε`, and the transcripts that are not typical account for at most `ε / 4`.
  have step := moment_succ (unif Ω) (p := p) (fun _ => Law.pr_nonneg _ _) hε.le hS moment
  calc ε ^ (S + 1) / 4 ≤ (unif Ω).ex fun F => p F ^ S * p F - 3 / 4 * ε * p F ^ S := by
        have : ε * ε ^ S ≤ ε * (unif Ω).ex (p · ^ S) := mul_le_mul_of_nonneg_left moment hε.le
        rw [Law.ex_sub, Law.ex_const_mul, pow_succ']
        linarith
    _ ≤ _ := by
        rw [Law.ex_comm]
        refine Law.ex_mono _ fun F => ?_
        have all : (unif (Fin S → C)).pr (won · F) = p F ^ S := by simpa using pr_unif_forall (ι := Fin S) (wins F)
        have : ((unif (Fin S → C)).pr fun a => won a F ∧ ¬typical F a) ≤ ε / 4 * p F ^ S := rare F
        simp only [Law.ex_sub, Law.ex_mul_const, Law.ex_const_mul, ex_ind, all]
        linarith

/-- The form in which the reduction is used when nothing is asked of the salts. -/
theorem exists_offline (hε : 0 < ε) (hS : 1 ≤ S)
    (decided : ∀ F F' a, (run a).view (M.answer F') T = (run a).view (M.answer F) T → wins F a → wins F' a)
    (moment : ε ^ S ≤ (unif Ω).ex fun F => (unif C).pr (wins F) ^ S) {L : ℝ} (le_one : ε ≤ 1) (hL : exp (-L) ≤ ε ^ 2 / 4) :
    ∃ off : Offline M S T L, ε / 2 ≤ off.law.ex fun F => (unif C).pr (wins F) := by
  obtain ⟨salts, often⟩ := exists_helpful_salts M run wins hε hS decided moment (fun _ _ => True) fun F => by
    have := (unif C).pr_nonneg (wins F)
    simp only [not_true, and_false, Law.pr_false]; positivity
  let runs := Exploration.ofRuns M (fun ρ => run (salts ρ)) T
  have likely : exp (-(S * L)) ≤ ε ^ (S + 1) / 4 :=
    calc exp (-(S * L)) ≤ (ε ^ 2 / 4) ^ S := by rw [← mul_neg, exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le hL S
      _ = ε ^ S * (ε / 4) ^ S := by rw [← mul_pow]; congr 1; ring
      _ ≤ ε ^ S * (ε / 4) := mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) (by linarith) (by omega)) (by positivity)
      _ = _ := by ring
  let off : Offline M S T L := ⟨runs, _, fun F F' same => by simp only [runs, runs.determines_given F F' same], likely.trans often⟩
  exact ⟨off, (off.law.const_le_ex_support fun F hF => (off.lucky_of_mem hF).2).trans (off.ex_given _).le⟩

end ShortCollisions
