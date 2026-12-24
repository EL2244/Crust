import Shared.Probability.Divergence.ChiSquared

/-!
# Comparing an array with independent entries (Step 1 of Section 8.2)

Each entry of an array is a function of one sample for its row and one for its column. The divergence of the array from
independent entries is bounded by a second moment, in which two independent samples stand for the same column.
-/

noncomputable section
namespace EarlyWarning.Failure

variable {Θ A B ι κ : Type} [DecidableEq Θ] [Fintype ι] [Fintype κ] {ν : Law Θ}

/-- `1 / ν(τ)` if both types are `τ`, and zero if they differ. -/
def agreement (ν : Law Θ) (τ τ' : Θ) : ℝ := if τ = τ' then (ν.mass τ)⁻¹ else 0

theorem agreement_nonneg (τ τ' : Θ) : 0 ≤ agreement ν τ τ' := by
  unfold agreement
  split_ifs
  exacts [inv_nonneg.2 (ν.mass_nonneg τ), le_rfl]

/-- The divergence of one column is at most its `χ²` divergence. -/
theorem klAtMost_column (full : ∀ τ, τ ∈ ν.support) (σ : Law B) (column : B → ι → Θ) :
    KLAtMost (σ.map column) (ν.iid ι) ((σ.ex fun f => σ.ex fun f' => ∏ i, agreement ν (column f i) (column f' i)) - 1) := by
  have sub : (σ.map column).support ⊆ (ν.iid ι).support := fun x _ => Law.mem_support_pi.2 fun i => full (x i)
  refine ⟨sub, (klDiv_le_chiSq sub).trans (le_sub_iff_add_le'.2 (le_of_eq ?_))⟩
  rw [one_add_chiSq_eq_ex_ratio sub, Law.ex_map]
  refine σ.ex_congr fun f => ?_
  rw [Law.mass_map, Law.pr_eq, ← Law.ex_div_const, Law.mass_pi]
  refine σ.ex_congr fun f' => ?_
  by_cases same : column f' = column f
  · simp [same, agreement]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 same
    rw [ite_eq_right same, zero_div]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi.symm)).symm

/-- Given the samples `e` of the rows, the columns are independent, so their divergences add up. The mean over `e` then
splits into one factor for each row. -/
theorem klAtMost_array (full : ∀ τ, τ ∈ ν.support) (ρ : Law A) (σ : Law B) (entry : ι → κ → A → B → Θ) {ε : ℝ}
    (moment : ∀ j, (σ.ex fun f => σ.ex fun f' => ∏ i, ρ.ex fun e => agreement ν (entry i j e f) (entry i j e f')) ≤ 1 + ε) :
    KLAtMost ((ρ.iid ι).bind fun e => (σ.iid κ).map fun f j i => entry i j (e i) (f j)) ((ν.iid ι).iid κ)
      (Fintype.card κ * ε) := by
  have given (e : ι → A) := KLAtMost.pi fun j : κ => klAtMost_column full σ fun f i => entry i j (e i) f
  have mixed := (KLAtMost.refl (ρ.iid ι)).bind fun e _ => given e
  simp only [Law.pi_map, Law.bind_const] at mixed
  refine mixed.mono ?_
  rw [zero_add, Law.ex_sum]
  refine (Finset.sum_le_sum (g := fun _ => ε) fun j _ => ?_).trans (by simp)
  rw [Law.ex_sub, Law.ex_const, sub_le_iff_le_add', Law.ex_comm]
  refine le_of_eq_of_le (σ.ex_congr fun f => ?_) (moment j)
  rw [Law.ex_comm]
  exact σ.ex_congr fun f' => Law.ex_pi_prod (fun _ => ρ) fun i e => agreement ν (entry i j e f) (entry i j e f')

/-- A small divergence keeps the probability of an event from growing much. This is the inequality of Donsker and
Varadhan, for the function that is `log r` on the event and zero elsewhere. -/
theorem pr_mul_log_le {μ μ' : Law A} {Δ r : ℝ} (h : KLAtMost μ μ' Δ) (E : A → Prop) (pos : 0 < r) :
    μ.pr E * Real.log r ≤ Δ + Real.log (1 + (r - 1) * μ'.pr E) := by
  classical
  have := ex_le_klDiv_add_log_ex_exp h.1 fun a => if E a then Real.log r else 0
  simp only [apply_ite Real.exp, Real.exp_log pos, Real.exp_zero, Law.ex_ite] at this
  rw [show μ'.pr E * r + (1 - μ'.pr E) * 1 = 1 + (r - 1) * μ'.pr E by ring] at this
  linarith [h.2]

end EarlyWarning.Failure
