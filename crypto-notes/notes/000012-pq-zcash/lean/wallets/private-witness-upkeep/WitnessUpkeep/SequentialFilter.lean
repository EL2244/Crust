import SeedDeviceProofs.SharedTools
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! Sequential filter bound: the information step of the bounds on Worlds and on Indexed.
y_1..y_n are drawn in sequence from kernels κ; φ is any randomised test on (σ, y_{<i}, u). -/
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep.RetainedStateBound
variable {O S U : Type} [Fintype O] [Fintype S] [Fintype U] [Nonempty U]

def Causal {n : ℕ} (k : Fin n → (Fin n → U) → U → ℝ) : Prop :=
  ∀ i y y', (∀ j < i, y j = y' j) → k i y = k i y'

theorem causal_sum : ∀ {n : ℕ} (k : Fin n → (Fin n → U) → U → ℝ), Causal k →
    (∀ i y, ∑ u, k i y u = 1) → ∑ y : Fin n → U, ∏ i, k i y (y i) = 1
  | 0, _, _, _ => by simp
  | n+1, k, hc, h1 => by
    rw [← (Fin.consEquiv (fun _ => U)).sum_comp, Fintype.sum_prod_type,
      ← h1 0 (Classical.arbitrary _)]
    refine sum_congr rfl fun t _ => ?_
    have := causal_sum (fun i y => k i.succ (Fin.cons t y)) (fun i y y' h => hc _ _ _ fun j hj => by
      revert hj; refine Fin.cases (fun _ => rfl) (fun j hj => ?_) j
      simpa using h j (Fin.succ_lt_succ_iff.1 hj)) fun i y => h1 _ _
    have e : ∀ y, k 0 y = k 0 (Classical.arbitrary _) := fun y => hc _ _ _ fun j hj => by simp at hj
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sum_congr rfl fun y _ => by rw [e], ← mul_sum, this, mul_one]

structure Seq (O S U : Type) [Fintype O] [Fintype S] [Fintype U] (n : ℕ) (ε g : ℝ) where
  μ : O → ℝ
  κ : O → Fin n → (Fin n → U) → U → ℝ
  P : O → S → (Fin n → U) → ℝ
  φ : O → S → Fin n → (Fin n → U) → U → ℝ
  μ0 : ∀ o, 0 ≤ μ o
  μ1 : ∑ o, μ o = 1
  κ0 : ∀ o i y u, 0 ≤ κ o i y u
  κ1 : ∀ o i y, ∑ u, κ o i y u = 1
  κc : ∀ o, Causal (κ o)
  φc : ∀ o σ, Causal (φ o σ)
  φ0 : ∀ o σ i y u, 0 ≤ φ o σ i y u ∧ φ o σ i y u ≤ 1
  P0 : ∀ o σ y, 0 ≤ P o σ y
  marg : ∀ o y, ∑ σ, P o σ y = μ o * ∏ i, κ o i y (y i)
  /-- the test passes on a fresh draw from κ with average probability ≤ ε -/
  fp : ∑ o, ∑ σ, ∑ y, P o σ y * ∑ i, ∑ u, κ o i y u * φ o σ i y u ≤ n * ε
  /-- and on the real y_i with average probability ≥ 1 - g -/
  hit : n * (1 - g) ≤ ∑ o, ∑ σ, ∑ y, P o σ y * ∑ i, φ o σ i y (y i)

variable {n : ℕ} {ε g : ℝ} (M : Seq O S U n ε g)

theorem Seq.total : ∑ o, ∑ σ, ∑ y, M.P o σ y = 1 := by
  rw [← M.μ1]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  simp only [M.marg, ← mul_sum, causal_sum _ (M.κc o) (M.κ1 o), mul_one]

theorem Seq.core (q : O → S → ℝ) (q0 : ∀ o σ, 0 ≤ q o σ) (q1 : ∀ o, ∑ σ, q o σ ≤ 1)
    (qP : ∀ o σ y, 0 < M.P o σ y → 0 < q o σ) (lam : ℝ) (hl : 1 ≤ lam) (hε : 0 ≤ ε) :
    n * ((1 - g) * log lam - log (1 + (lam - 1) * ε))
      ≤ ∑ o, ∑ σ, ∑ y, M.P o σ y * -log (q o σ) := by
  set Z0 := 1 + (lam - 1) * ε with hZ0
  have hl' := sub_nonneg.2 hl
  have Z0p : 0 < Z0 := by positivity
  let m := fun o σ i y => ∑ u, M.κ o i y u * M.φ o σ i y u
  let w := fun o σ i y u => (1 + (lam - 1) * M.φ o σ i y u) / (1 + (lam - 1) * m o σ i y)
  have m0 : ∀ o σ i y, 0 ≤ m o σ i y := fun o σ i y =>
    sum_nonneg fun u _ => mul_nonneg (M.κ0 ..) (M.φ0 ..).1
  have wp : ∀ o σ i y u, 0 < w o σ i y u := fun o σ i y u => by
    have := m0 o σ i y; have := (M.φ0 o σ i y u).1; positivity
  have norm : ∀ o σ, ∑ y : Fin n → U, (∏ i, M.κ o i y (y i)) * ∏ i, w o σ i y (y i) = 1 := by
    intro o σ
    simp only [← prod_mul_distrib]
    refine causal_sum (fun i y u => M.κ o i y u * w o σ i y u) (fun i y y' h => by
      simp only [w, m, M.κc o i y y' h, M.φc o σ i y y' h]) fun i y => ?_
    have := m0 o σ i y
    simp only [w, ← mul_div_assoc, ← sum_div]
    rw [div_eq_one_iff_eq (by positivity)]
    simp only [mul_add, mul_one, sum_add_distrib, M.κ1, m, mul_sum, mul_left_comm]
  have lw : ∀ o σ i y u, log lam * M.φ o σ i y u - (log Z0 - 1 + 1 / Z0)
      - (lam - 1) / Z0 * m o σ i y ≤ log (w o σ i y u) := by
    intro o σ i y u
    have := m0 o σ i y
    obtain ⟨f0, f1⟩ := M.φ0 o σ i y u
    have h1 := rpow_one_add_le_one_add_mul_self (s := lam - 1) (by linarith) f0 f1
    have h2 := log_le_log (by positivity) h1
    rw [log_rpow (by positivity), add_sub_cancel, mul_comm _ (lam - 1)] at h2
    have h3 := log_le_sub_one_of_pos (show 0 < (1 + (lam - 1) * m o σ i y) / Z0 by positivity)
    rw [log_div (by positivity) Z0p.ne', add_div, mul_div_right_comm] at h3
    rw [log_div (by positivity) (by positivity)]
    linarith
  have pt : ∀ o σ y, log lam * (M.P o σ y * ∑ i, M.φ o σ i y (y i))
        + (1 - n * (log Z0 - 1 + 1 / Z0)) * M.P o σ y
      ≤ M.P o σ y * -log (q o σ) + (lam - 1) / Z0 * (M.P o σ y * ∑ i, m o σ i y)
        + M.μ o * (q o σ * ((∏ i, M.κ o i y (y i)) * ∏ i, w o σ i y (y i))) := by
    intro o σ y
    have hle : M.P o σ y ≤ M.μ o * ∏ i, M.κ o i y (y i) := by
      rw [← M.marg]; exact single_le_sum (f := fun σ => M.P o σ y) (fun _ _ => M.P0 _ _ _) (mem_univ _)
    have hp : 0 < ∏ i, w o σ i y (y i) := prod_pos fun i _ => wp ..
    have h1 := mul_le_mul_of_nonneg_right hle (mul_nonneg (q0 o σ) hp.le)
    rcases (M.P0 o σ y).eq_or_lt with h | h
    · rw [← h] at h1 ⊢; nlinarith
    have hq := qP o σ y h
    have h2 := log_le_sub_one_of_pos (mul_pos hq hp)
    rw [log_mul hq.ne' hp.ne', log_prod fun i _ => (wp ..).ne'] at h2
    have h3 := sum_le_sum (s := univ) fun i _ => lw o σ i y (y i)
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h6 := mul_le_mul_of_nonneg_left h2 h.le
    have h7 := mul_le_mul_of_nonneg_left h3 h.le
    nlinarith
  have tot := sum_le_sum (s := univ) fun o _ => sum_le_sum (s := univ) fun σ _ =>
    sum_le_sum (s := univ) fun y _ => pt o σ y
  have last : ∑ o, ∑ σ, ∑ y : Fin n → U,
      M.μ o * (q o σ * ((∏ i, M.κ o i y (y i)) * ∏ i, w o σ i y (y i))) ≤ 1 := by
    rw [← M.μ1]
    refine sum_le_sum fun o _ => ?_
    simp only [← mul_sum, norm, mul_one]
    exact mul_le_of_le_one_right (M.μ0 o) (q1 o)
  have pull : ∀ (c : ℝ) (f : O → S → (Fin n → U) → ℝ),
      ∑ o, ∑ σ, ∑ s, c * f o σ s = c * ∑ o, ∑ σ, ∑ s, f o σ s := fun c f => by simp only [mul_sum]
  simp only [sum_add_distrib] at tot
  rw [pull, pull, pull, M.total] at tot
  have a1 := mul_le_mul_of_nonneg_left M.hit (log_nonneg hl)
  have a2 := mul_le_mul_of_nonneg_left M.fp (show 0 ≤ (lam - 1) / Z0 by positivity)
  have a3 : (lam - 1) / Z0 * (n * ε) = n * (1 - 1 / Z0) := by field_simp; rw [hZ0]; ring
  simp only [m] at tot
  nlinarith

include M in
theorem Seq.card_core (lam : ℝ) (hl : 1 ≤ lam) (hε : 0 ≤ ε) :
    n * ((1 - g) * log lam - log (1 + (lam - 1) * ε)) ≤ log (Fintype.card S) := by
  have hS : (0:ℝ) < Fintype.card S := by
    have := M.total
    rcases isEmpty_or_nonempty S with h | h
    · simp at this
    · exact_mod_cast Fintype.card_pos
  have := M.core (fun _ _ => (Fintype.card S : ℝ)⁻¹) (fun _ _ => by positivity)
    (fun _ => by simp [hS.ne']) (fun _ _ _ _ => by positivity) lam hl hε
  simpa only [log_inv, neg_neg, ← sum_mul, M.total, one_mul] using this

theorem bits {x : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (h : n * ((1 - g) * log (1/ε) - log (1 + (1/ε - 1) * ε)) ≤ x) :
    n * ((1 - g) * logb 2 (1/ε) - 1) ≤ x / log 2 := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  have e : 1 + (1/ε - 1) * ε = 2 - ε := by field_simp; ring
  have : log (2 - ε) ≤ log 2 := log_le_log (by linarith) (by linarith)
  rw [e] at h
  rw [le_div_iff₀ l2, logb]
  have e2 : n * ((1 - g) * (log (1/ε) / log 2) - 1) * log 2 = n * ((1 - g) * log (1/ε) - log 2) := by
    field_simp
  rw [e2]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

include M in
/-- Counting form, as used in Worlds.card_counting_bound (read ε + δ for ε and η + δ for g). -/
theorem Seq.counting (h0 : 0 < ε) (h1 : ε ≤ 1) :
    n * ((1 - g) * logb 2 (1/ε) - 1) ≤ logb 2 (Fintype.card S) :=
  bits h0 h1 (M.card_core _ (one_le_one_div h0 h1) h0.le)

include M in
/-- Divergence form (read ε + δ for ε and η + δ for g): log |S| ≥ n d(g ‖ 1-ε). -/
theorem Seq.kl (h0 : 0 < ε) (hg : 0 < g) (h : ε + g ≤ 1) :
    n * (g * log (g / (1 - ε)) + (1 - g) * log ((1 - g) / ε)) ≤ log (Fintype.card S) := by
  have a : 0 < 1 - g := by linarith
  have b : 0 < 1 - ε := by linarith
  have := M.card_core ((1 - g) / ε * ((1 - ε) / g)) (one_le_mul_of_one_le_of_one_le
    ((one_le_div h0).2 (by linarith)) ((one_le_div hg).2 (by linarith))) h0.le
  rw [show 1 + ((1 - g) / ε * ((1 - ε) / g) - 1) * ε = (1 - ε) / g by field_simp; ring,
    log_mul (by positivity) (by positivity)] at this
  rw [← inv_div (1 - ε) g, log_inv]
  linarith

/-- g = 0: log |S| ≥ n log (1/ε), nothing lost. -/
theorem Seq.exact (M : Seq O S U n ε 0) (h0 : 0 < ε) : n * log (1/ε) ≤ log (Fintype.card S) := by
  refine le_of_forall_pos_le_add fun c hc => ?_
  have hn := Nat.cast_nonneg (α := ℝ) n
  set lam := 1 + n / (c * ε) with hl
  have l1 : 1 ≤ lam := le_add_of_nonneg_right (by positivity)
  have l0 := sub_nonneg.2 l1
  have h := M.card_core lam l1 h0.le
  have h2 := log_le_sub_one_of_pos (show 0 < (1 + (lam - 1) * ε) / (lam * ε) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) h0.ne'] at h2
  have h3 : n * ((1 + (lam - 1) * ε) / (lam * ε) - 1) ≤ c := by
    have e : c * (lam * ε) = c * ε + n := by rw [hl]; field_simp
    rw [div_sub_one (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity), e]
    nlinarith [mul_pos hc h0, mul_nonneg hn h0.le]
  rw [one_div, log_inv]
  nlinarith [mul_le_mul_of_nonneg_left h2 hn]

end WitnessUpkeep.RetainedStateBound
