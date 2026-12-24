import Forrelation.Definitions
import Shared.Complexity.Boolean.Smolensky
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.Hoeffding

/-!
# Probabilistic polynomials

Small circuits have probabilistic polynomials of low degree, and the error of a probabilistic polynomial can be reduced by a
majority vote, even though its wrong values need not be bits.
-/

noncomputable section
namespace Forrelation
open Complexity Finset

variable {K ι : Type} [Field K] {A : PromiseProblem (ι → Bool)} {d m : ℕ}

/-- **Fact 6.7** (Razborov and Smolensky), with error 1/3. -/
theorem probDegreeLE_of_circuit {p s h : ℕ} [Fact p.Prime] {f : (ι → Bool) → Bool} (hf : InSizeDepth (.andOrMod p) f s h)
    (solves : A.SolvedBy f) : ProbDegreeLE (ZMod p) A (((p - 1) * (Nat.log 2 s + 3)) ^ h) := by
  obtain ⟨μ, degree, error⟩ := hf.razborov_smolensky (t := Nat.log 2 s + 3) (by omega)
  have small : (s / p ^ (Nat.log 2 s + 3) : ℝ) ≤ 1 / 3 := by
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two s
    have := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (Nat.log 2 s + 3)
    have : (3 * s : ℝ) ≤ p ^ (Nat.log 2 s + 3) := mod_cast by grind
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
  choose! P low value using degree
  have right (x) : 2 / 3 ≤ (μ.map P).pr fun P => MvPolynomial.eval (cubePoint x) P = if f x then 1 else 0 := by
    refine le_trans ?_ (μ.pr_mono_support (E := fun g => g x = f x) fun g hg e => e ▸ (value g hg x).symm)
    linarith [error x, μ.pr_not fun g => g x = f x]
  refine ⟨μ.map P, fun Q hQ => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hQ
    exact low g hg
  · simpa [solves.1 x hx] using right x
  · simpa [solves.2 x hx] using right x

/-! ## Reducing the error -/

/-- The multilinear polynomial that computes the majority of `m` bits. -/
def majority (v : Fin m → K) : K := ∑ S : Finset (Fin m) with m < 2 * #S, (∏ i ∈ S, v i) * ∏ i ∈ Sᶜ, (1 - v i)

theorem hasCubeDegreeLE_majority {Q : Fin m → (ι → Bool) → K} (hQ : ∀ i, HasCubeDegreeLE (Q i) d) :
    HasCubeDegreeLE (fun x => majority (Q · x)) (m * d) :=
  .sum fun S _ => ((HasDegreeLEIn.prod fun i _ => hQ i).mul (.prod fun i _ => (HasDegreeLEIn.const 1).sub (hQ i))).mono <| by
    rw [sum_add_sum_compl]
    simp

/-- If more than half of the arguments are 0, the other arguments do not matter. -/
theorem majority_eq_zero [DecidableEq K] (v : Fin m → K) (h : m < 2 * #{i | v i = 0}) : majority v = 0 :=
  sum_eq_zero fun S hS => by
    obtain ⟨i, both⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ S) (subset_univ {i | v i = 0})
      (by rw [card_fin]; linarith [(mem_filter.1 hS).2])
    obtain ⟨hi, zero⟩ : i ∈ S ∧ v i = 0 := by simpa using both
    rw [prod_eq_zero hi zero, zero_mul]

/-- The same holds for 1. -/
theorem majority_eq_one [DecidableEq K] (v : Fin m → K) (h : m < 2 * #{i | v i = 1}) : majority v = 1 := by
  refine (sum_filter_of_ne fun S _ ne => not_le.1 fun hS => ne ?_).trans ?_
  · obtain ⟨i, both⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ Sᶜ) (subset_univ {i | v i = 1})
      (by rw [card_fin, card_compl, Fintype.card_fin]; omega)
    obtain ⟨hi, one⟩ : i ∈ Sᶜ ∧ v i = 1 := by simpa using both
    rw [prod_eq_zero hi (sub_eq_zero.2 one.symm), mul_zero]
  · simpa [compl_eq_univ_sdiff] using (prod_add v (1 - v ·) univ).symm

/-- The majority of 100 independent copies is wrong with probability at most 1/100. -/
theorem ProbDegreeLE.amplify (h : ProbDegreeLE K A d) :
    ∃ ν : Law ((ι → Bool) → K), (∀ P ∈ ν.support, HasCubeDegreeLE P (100 * d)) ∧
      (∀ x ∈ A.yes, 0.99 ≤ ν.pr (· x = 1)) ∧ ∀ x ∈ A.no, 0.99 ≤ ν.pr (· x = 0) := by
  classical
  obtain ⟨μ, degree, yes, no⟩ := h
  let ν := (μ.iid (Fin 100)).map fun Q (x : ι → Bool) => majority fun i => MvPolynomial.eval (cubePoint x) (Q i)
  have vote {x} {b : K} (wins : ∀ v : Fin 100 → K, 100 < 2 * #{i | v i = b} → majority v = b)
      (right : 2 / 3 ≤ μ.pr fun Q => MvPolynomial.eval (cubePoint x) Q = b) : 0.99 ≤ ν.pr (· x = b) := by
    have hoeffding := Law.hoeffding_majority (ε := 1 / 6) (fun _ : Fin 100 => μ)
      (fun _ Q => MvPolynomial.eval (cubePoint x) Q = b) (fun _ => by linarith) (by norm_num)
    rw [Fintype.card_fin] at hoeffding
    have wrong : ν.pr (¬ · x = b) ≤ 0.01 :=
      ((Law.pr_mono (μ.iid _) fun Q ne => not_lt.1 fun lt => ne (wins _ lt)).trans hoeffding).trans (by numerical)
    linarith [ν.pr_not (· x = b)]
  refine ⟨ν, fun P hP => ?_, fun x hx => vote majority_eq_one (yes x hx), fun x hx => vote majority_eq_zero (no x hx)⟩
  obtain ⟨Q, hQ, rfl⟩ := Law.mem_support_map.1 hP
  exact hasCubeDegreeLE_majority fun i => .of_eval (degree _ (Law.mem_support_pi.1 hQ i))

end Forrelation
