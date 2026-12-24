import Foundations.Prob.ClosePi
import LearningDnf.NoisyParities.Samples

/-! # A distinguisher for noisy parities, run on projected examples -/

noncomputable section
namespace LearningDnf.NoisyParities
open Pke Finset Distinguishers
open NoisyParity (nz)

variable {N Q b k s : ℕ} {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

/-- Q noisy parities with one uniform secret. -/
def lpn (N Q : ℕ) (t : Fin (b + 1)) : Law ((Fin Q → V N) × V Q) :=
  law fun ω : (Fin Q → V N) × V N × (Fin Q → Fin (b + 1)) => (ω.1, fun i => ω.1 i ⬝ᵥ ω.2.1 + nz t (ω.2.2 i))

variable (A : (Fin Q → V N) × V Q → F2) (c : F2)

/-- Add a uniform string to the secret and c to each label, and run A. -/
def withNewSecret (e : Fin Q → Example N) : ℝ :=
  (unif (V N)).pr fun σ => A (fun i => (e i).1, fun i => (e i).2 + ((e i).1 ⬝ᵥ σ + c)) = 1

/-- The whole test: project the examples along u first. -/
def lpnTest (u : Fin k → Example N) (e : Fin Q → Example N) : ℝ :=
  (unif (Fin Q → V k)).ex fun r => withNewSecret A c fun i => e i + ∑ j, r i j • u j

variable {A} in
theorem isTest_lpnTest (small : HasCirc A s) (u : Fin k → Example N) :
    IsTest (s + Q * (N + 1) * (Q * (N + 1) + 2)) (lpnTest A c u) := by
  have rekey (σ : V N) : IsAffine fun e : Fin Q → Example N => (fun i => (e i).1, fun i => (e i).2 + ((e i).1 ⬝ᵥ σ + c)) := by
    unfold dotProduct
    fun_prop
  have shift (r : Fin Q → V k) : IsShift fun (e : Fin Q → Example N) i => e i + ∑ j, r i j • u j := by fun_prop
  refine ((IsTest.of_circuits fun σ => small.comp (rekey σ).hasCirc).after fun r => (shift r).hasCirc).mono (le_of_eq ?_)
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
  ring

theorem withNewSecret_noisy (t : Fin (b + 1)) (σ : V N) :
    (samples (Fin Q) (noisyParity t σ c)).ex (withNewSecret A c) = (lpn N Q t).pr (A · = 1) := by
  simp only [ex_samples, ex_unif_pairs, lpn, pr_law, pr_unif_prod, withNewSecret]
  simp only [Law.pr_eq]
  refine congrArg (unif _).ex (funext fun X => ?_)
  rw [Law.ex_comm]
  conv_rhs => rw [← law_add_left σ]
  refine congrArg (unif _).ex (funext fun σ' => congrArg (unif _).ex (funext fun e => ?_))
  have labels (i) : X i ⬝ᵥ σ + nz t (e i) + c + (X i ⬝ᵥ σ' + c) = X i ⬝ᵥ (σ + σ') + nz t (e i) := by
    rw [dotProduct_add]
    linear_combination CharTwo.add_self_eq_zero c
  simp only [noisyParity, labels]

theorem withNewSecret_uniform : (samples (Fin Q) fun w : Example N => w).ex (withNewSecret A c) = (unif _).pr (A · = 1) := by
  simp only [ex_samples, ex_unif_pairs, pr_unif_prod, withNewSecret]
  simp only [Law.pr_eq]
  refine congrArg (unif _).ex (funext fun X => ?_)
  rw [Law.ex_comm]
  refine Eq.trans (congrArg (unif _).ex (funext fun σ => ?_)) (Law.ex_const (unif (V N)) _)
  conv_rhs => rw [← law_add_right fun i => X i ⬝ᵥ σ + c]
  rfl

theorem lpnTest_close {δ : ℝ} {u : Fin k → Example N} {X : Ω → Example N} {Y : Ω' → Example N}
    (h : Close δ (law (project u X)) (law Y)) :
    |(samples (Fin Q) X).ex (lpnTest A c u) - (samples (Fin Q) Y).ex (withNewSecret A c)| ≤ Q * δ := by
  have projected : (samples (Fin Q) X).ex (lpnTest A c u) = (samples (Fin Q) (project u X)).ex (withNewSecret A c) :=
    (ex_unif_pairs fun ξ => withNewSecret A c fun i => project u X (ξ i)).symm
  have all : Close (Q * δ) (samples (Fin Q) (project u X)) (samples (Fin Q) Y) :=
    (Close.pi fun _ : Fin Q => h).mono (by simp)
  rw [projected]
  unfold withNewSecret
  simp only [Law.pr_eq]
  rw [Law.ex_comm, (samples (Fin Q) Y).ex_comm]
  exact Law.abs_ex_sub_le_const _ fun σ => by
    simpa only [Law.pr_eq] using all fun e => A (fun i => (e i).1, fun i => (e i).2 + ((e i).1 ⬝ᵥ σ + c)) = 1

/-- When the projection works, the test has nearly the advantage of A. -/
theorem advantage_lpnTest {L : ℕ} {C : Class N} {d : HardLabels C L} {ω : d.Ω} {δ : ℝ} {u : Fin k → Example N} {t : Fin (b + 1)}
    {σ : V N} (noisy : Close δ (law (project u (trueExample d ω))) (law (noisyParity t σ c)))
    (uniform : Close δ (law (project u (tossedExample d ω))) (unif _)) :
    |(lpn N Q t).pr (A · = 1) - (unif _).pr (A · = 1)| ≤ |advantage d (lpnTest A c u) ω| + 2 * (Q * δ) := by
  have first := abs_le.1 (lpnTest_close A c noisy)
  have second := abs_le.1 (lpnTest_close A c (Y := fun w : Example N => w) uniform)
  rw [withNewSecret_noisy] at first
  rw [withNewSecret_uniform] at second
  have third := abs_le.1 (le_refl |advantage d (lpnTest A c u) ω|)
  unfold advantage at third ⊢
  exact abs_le.2 ⟨by linarith [first.2, second.1, third.1], by linarith [first.1, second.2, third.2]⟩

end LearningDnf.NoisyParities
