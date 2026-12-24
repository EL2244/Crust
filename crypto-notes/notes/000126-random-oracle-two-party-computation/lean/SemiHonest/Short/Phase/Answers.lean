import Shared.Probability.Fourier.Cube
import SemiHonest.Short.Phase.Rules

/-!
# How the weights respond to an answer

When Eve learns the bit at `z`, a candidate that has not queried `z` keeps its weight. One that has either doubles its weight or
loses it (`weight_set`). So under a random answer every weighted sum is a martingale, whose step comes only from the candidates
that have queried `z`. The analysis of a phase uses nothing else about weights.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S : Type}

namespace Phase
variable {P Q : Prop}

/-- The indicator of a condition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_eq [Decidable P] : ind P = if P then 1 else 0 := by unfold ind; congr
theorem ind_pos (h : P) : ind P = 1 := ite_eq_left h
theorem ind_neg (h : ¬P) : ind P = 0 := ite_eq_right h
@[simp] theorem ind_true : ind True = 1 := ind_pos trivial
@[simp] theorem ind_false : ind False = 0 := ind_neg id
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := ite_nonneg zero_le_one le_rfl
theorem ind_le_one (P : Prop) : ind P ≤ 1 := ite_le_one le_rfl zero_le_one

positivity_lemma ind_nonneg

@[gcongr] theorem ind_mono (h : P → Q) : ind P ≤ ind Q := by by_cases hP : P <;> simp [hP, h, ind_nonneg]

theorem ind_and : ind (P ∧ Q) = ind P * ind Q := by by_cases h : P <;> simp [h]

theorem ind_or_le : ind (P ∨ Q) ≤ ind P + ind Q := by by_cases h : P <;> simp [h, ind_nonneg]

/-- The answer at `z` in the view `u`, as `1` or `-1`, and `0` if there is none. -/
def signAt (z : Z) (u : View Z I S) : ℝ := (u.2 z).elim 0 bitSign

theorem abs_signAt [Fintype Z] (z : Z) (u : View Z I S) : |signAt z u| = ind (z ∈ u.2.dom) := by
  rcases h : u.2 z with _ | _ | _ <;> simp [signAt, Table.mem_dom, h]

end Phase

namespace Side
open Phase
variable [Fintype Z] (A : Side Z I S) {σ : Table Z Bool} {z : Z}

theorem weight_set (new : σ z = none) (c : Bool) (u : View Z I S) :
    A.weight (σ.set z c) u = A.weight σ u * (1 + bitSign c * signAt z u) := by
  have factors (σ : Table Z Bool) : σ.law.pr u.2.Agrees = ((σ.answer z).pr fun c => ∀ c', u.2 z = some c' → c = c') *
      ∏ z' ∈ univ.erase z, (σ.answer z').pr fun c => ∀ c', u.2 z' = some c' → c = c' :=
    (Law.pr_pi_forall σ.answer fun z' c => ∀ c', u.2 z' = some c' → c = c').trans (mul_prod_erase _ _ (mem_univ z)).symm
  have others : ∀ z' ∈ univ.erase z, (σ.set z c).answer z' = σ.answer z' := fun z' h => by
    simp [Table.answer, Table.set, (mem_erase.1 h).1]
  have here : (((σ.set z c).answer z).pr fun c => ∀ c', u.2 z = some c' → c = c') =
      ((σ.answer z).pr fun c => ∀ c', u.2 z = some c' → c = c') * (1 + bitSign c * signAt z u) := by
    rcases h : u.2 z with _ | _ | _ <;> cases c <;>
      simp [Table.answer, Table.set, new, signAt, h, Law.pr_eq, ex_unif_bool] <;> norm_num
  rw [weight, weight, factors, factors σ, here, prod_congr rfl fun z' h => by rw [others z' h]]
  ring

variable [Fintype I] [Fintype S] (σ)

/-- The sum of `φ` over the candidates, each with its weight. -/
def integral (φ : View Z I S → ℝ) : ℝ := A.weight σ ⬝ᵥ φ

theorem integral_add (φ ψ : View Z I S → ℝ) : (A.integral σ fun u => φ u + ψ u) = A.integral σ φ + A.integral σ ψ :=
  dotProduct_add _ φ ψ

theorem integral_sub (φ ψ : View Z I S → ℝ) : (A.integral σ fun u => φ u - ψ u) = A.integral σ φ - A.integral σ ψ :=
  dotProduct_sub _ φ ψ

theorem integral_const_mul (c : ℝ) (φ : View Z I S → ℝ) : (A.integral σ fun u => c * φ u) = c * A.integral σ φ :=
  dotProduct_smul c _ φ

theorem integral_mul_const (φ : View Z I S → ℝ) (c : ℝ) : (A.integral σ fun u => φ u * c) = A.integral σ φ * c := by
  simp only [mul_comm _ c, integral_const_mul]

theorem integral_sum {ι : Type} (s : Finset ι) (φ : ι → View Z I S → ℝ) :
    (A.integral σ fun u => ∑ j ∈ s, φ j u) = ∑ j ∈ s, A.integral σ (φ j) := by
  simp only [integral, ← dotProduct_sum, sum_fn]

theorem integral_const (c : ℝ) : (A.integral σ fun _ => c) = A.total σ * c := (sum_mul ..).symm

theorem integral_ind (E : View Z I S → Prop) : (A.integral σ fun u => ind (E u)) = A.mass σ E :=
  sum_congr rfl fun u _ => by by_cases h : E u <;> simp [h]

@[gcongr] theorem integral_mono {φ ψ : View Z I S → ℝ} (h : ∀ u, A.prior u ≠ 0 → φ u ≤ ψ u) :
    A.integral σ φ ≤ A.integral σ ψ := sum_le_sum fun u _ => by
  by_cases zero : A.prior u = 0
  · simp [weight, zero]
  · grw [h u zero]

theorem integral_nonneg {φ : View Z I S → ℝ} (h : ∀ u, 0 ≤ φ u) : 0 ≤ A.integral σ φ :=
  dotProduct_nonneg_of_nonneg (A.weight_nonneg σ) h

theorem abs_integral_le {φ ψ : View Z I S → ℝ} (h : ∀ u, A.prior u ≠ 0 → |φ u| ≤ ψ u) :
    |A.integral σ φ| ≤ A.integral σ ψ := by
  refine ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun u _ => ?_)).trans (A.integral_mono σ h)
  rw [abs_mul, abs_of_nonneg (weight_nonneg ..)]

/-- The step of a weighted sum is bounded by the weight of the candidates that have queried `z`. -/
theorem abs_step_le (z : Z) {φ : View Z I S → ℝ} {M : ℝ} (h : ∀ u, A.prior u ≠ 0 → |φ u| ≤ M) :
    |A.integral σ fun u => signAt z u * φ u| ≤ A.massAt σ z * M := by
  rw [massAt, ← integral_ind, ← integral_mul_const]
  exact A.abs_integral_le σ fun u hu => by grw [abs_mul, abs_signAt, h u hu]

theorem massAt_nonneg (z : Z) : 0 ≤ A.massAt σ z := mass_nonneg ..

positivity_lemma massAt_nonneg

theorem ex_sampleQueries {E : View Z I S → Prop} (pos : 0 < A.mass σ E) (φ : Finset Z → ℝ) :
    (A.sampleQueries σ E).ex φ = (A.integral σ fun u => ind (E u) * φ u.2.dom) / A.mass σ E := by
  rw [sampleQueries, dite_eq_left pos, Law.ex_map, Law.ex_ofMass, integral, dotProduct, sum_div]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : E u
  · rw [ite_eq_left h, ind_pos h]; ring
  · simp [h]

variable {σ}

theorem integral_set (new : σ z = none) (c : Bool) (φ : View Z I S → ℝ) :
    A.integral (σ.set z c) φ = A.integral σ φ + bitSign c * A.integral σ fun u => signAt z u * φ u := by
  simp only [integral, dotProduct, A.weight_set new, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- Every weighted sum is a martingale. -/
theorem ex_integral_set (new : σ z = none) (φ : View Z I S → ℝ) :
    ((unif Bool).ex fun c => A.integral (σ.set z c) φ) = A.integral σ φ := by
  simp [ex_unif_bool, A.integral_set new]; ring

theorem ex_total_set (new : σ z = none) : ((unif Bool).ex fun c => A.total (σ.set z c)) = A.total σ := by
  simpa only [integral_const, mul_one] using A.ex_integral_set new fun _ => 1

/-- A sum over candidates that have not queried `z` does not move at all. -/
theorem integral_set_of_unasked (new : σ z = none) (c : Bool) {φ : View Z I S → ℝ} (h : ∀ u, z ∈ u.2.dom → φ u = 0) :
    A.integral (σ.set z c) φ = A.integral σ φ := by
  have (u : View Z I S) : signAt z u * φ u = 0 := by
    by_cases hz : z ∈ u.2.dom
    · simp [h u hz]
    · simp [signAt, Table.notMem_dom.1 hz]
  simp [A.integral_set new, this, integral_const]

end Side
end SemiHonest.Short
