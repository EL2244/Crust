import Mathlib
import AddingPhases.Definitions.Decoding
import AddingPhases.Definitions.OracleAlgorithms
import Shared.Cryptography.Noise.FixedWeight
import Shared.LinearAlgebra.Logb
import Shared.Probability.Concentration.Chebyshev

/-!
# A random function with a slight bias on syndromes is a distinguisher

Its signed advantage is a sum of many small independent terms, so it is almost always close to its mean.
-/

noncomputable section
namespace AddingPhases.LowerBound
open Complexity Cryptography Matrix Finset Real

/-! ## Any two distributions -/

section General
variable {X : Type} [Fintype X] [DecidableEq X] (Ω : Finset X) (θ : ℝ) (P₁ P₀ : Law X)

theorem biasedFunction_zero : biasedFunction Ω 0 = unif (X → F2) := by
  simp only [biasedFunction, mul_zero, sin_zero, add_zero, ite_self, bernoulliBit_half, unif_fun]

/-- How much more often `f` accepts under `P₁` than under `P₀`. -/
def margin (f : X → F2) : ℝ := P₁.ex (fun x => if f x = 1 then 1 else 0) - P₀.ex fun x => if f x = 1 then 1 else 0

theorem ex_margin : (biasedFunction Ω θ).ex (margin P₁ P₀) = (P₁.pr (· ∈ Ω) - P₀.pr (· ∈ Ω)) * (sin (2 * θ) / 2) := by
  have value (x : X) : (biasedFunction Ω θ).ex (fun f => if f x = 1 then 1 else 0) =
      if x ∈ Ω then (1 + sin (2 * θ)) / 2 else 1 / 2 := by
    rw [biasedFunction, Law.ex_pi_apply (A := fun _ => F2) _ x fun b => if b = 1 then 1 else 0, ex_bernoulliBit]
    · simp
    all_goals split_ifs <;> linarith [sin_le_one (2 * θ), neg_one_le_sin (2 * θ)]
  unfold margin
  rw [Law.ex_sub, Law.ex_comm _ P₁, Law.ex_comm _ P₀]
  simp only [value]
  rw [Law.ex_ite, Law.ex_ite]; ring

theorem variance_margin_le {κ : ℝ} (h₁ : ∀ x, P₁.mass x ≤ κ) (h₀ : ∀ x, P₀.mass x ≤ κ) :
    (biasedFunction Ω θ).variance (margin P₁ P₀) ≤ κ / 2 := by
  have terms : margin P₁ P₀ = fun f => ∑ x, (P₁.mass x - P₀.mass x) * if f x = 1 then 1 else 0 := by
    ext f; simp only [margin, Law.ex_eq_sum_mass, sub_mul, sum_sub_distrib]
  have each (μ : Law F2) (x : X) :
      μ.variance (fun b => (P₁.mass x - P₀.mass x) * if b = 1 then 1 else 0) ≤ κ * (P₁.mass x + P₀.mass x) * (1 / 4) := by
    have square : (P₁.mass x - P₀.mass x) ^ 2 ≤ κ * (P₁.mass x + P₀.mass x) := by
      linarith [mul_le_mul_of_nonneg_right (h₁ x) (P₁.mass_nonneg x), mul_le_mul_of_nonneg_right (h₀ x) (P₀.mass_nonneg x),
        mul_nonneg (P₁.mass_nonneg x) (P₀.mass_nonneg x)]
    rw [Law.variance_const_mul]
    refine mul_le_mul square ?_ (Law.variance_nonneg _ _) ((sq_nonneg _).trans square)
    rw [Law.variance_indicator]
    linarith [sq_nonneg (μ.pr (· = 1) - 1 / 2)]
  rw [terms, biasedFunction, Law.variance_pi_sum _ _ fun x (b : F2) => (P₁.mass x - P₀.mass x) * if b = 1 then 1 else 0]
  refine (sum_le_sum fun x _ => each _ x).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_add_distrib, Law.sum_mass, Law.sum_mass]; ring

end General

/-! ## Syndromes and uniform vectors -/

variable {n r t : ℕ} {ε : ℝ}

/-- The input with a syndrome, `P₁` in the paper. Its support is `Ω`. -/
def withSyndrome (n r t : ℕ) : Law (Instance n r) := (syndromeDecoding r (fixedWeight n t)).map Prod.fst

theorem advantage_eq_abs_margin (f : Instance n r → F2) :
    advantage t (fun I => if f I = 1 then 1 else 0) = |margin (withSyndrome n r t) (unif _) f| := rfl

/-- An input is no more likely than its matrix. -/
theorem mass_le_of_uniform_matrix {P : Law (Instance n r)} (h : P.map Prod.fst = unif _) (I : Instance n r) :
    P.mass I ≤ 1 / 2 ^ (r * n) := by
  have card : Fintype.card (Matrix (Fin r) (Fin n) F2) = 2 ^ (r * n) := by
    rw [← Fintype.card_congr Matrix.of]; simp [← pow_mul, mul_comm]
  calc P.mass I ≤ (P.map Prod.fst).mass I.1 := P.mass_le_pr (E := (·.1 = I.1)) rfl
    _ = 1 / 2 ^ (r * n) := by rw [h, mass_unif, card]; simp

/-- Few vectors are syndromes. -/
theorem pr_syndrome_le (htn : t ≤ n) :
    (unif (Instance n r)).pr (· ∈ (withSyndrome n r t).support) ≤ n.choose t * (1 / 2 ^ r) := by
  rw [Law.pr, ex_unif_pair, ← Noise.card_weight n t]
  refine Law.ex_le_const _ fun A => le_trans (Law.pr_mono _ fun s h => ?_)
    ((unif (Str r)).pr_exists_mem_le_card_mul _ (E := fun e s => s = A *ᵥ e) fun e _ => by simp [← Law.mass_def, mass_unif])
  simp only [withSyndrome, syndromeDecoding, Law.mem_support_map, Law.mem_support_bind, mem_support_fixedWeight htn] at h
  obtain ⟨_, ⟨_, -, e, weight, rfl⟩, ⟨⟩⟩ := h
  exact ⟨e, by simpa using weight, rfl⟩

/-- Chebyshev's inequality, for any bias. -/
theorem margin_concentrated (pos : 0 < ε) (large : 2 * logb 2 (1 / ε) + 35 ≤ r * n) (Ω : Finset (Instance n r)) (θ : ℝ) :
    let Z := margin (withSyndrome n r t) (unif _)
    (biasedFunction Ω θ).pr (fun f => 0.009 * ε ≤ |Z f - (biasedFunction Ω θ).ex Z|) ≤ 1 / 2 ^ 20 := by
  have variance := variance_margin_le Ω θ (withSyndrome n r t) (unif _)
    (mass_le_of_uniform_matrix (Law.ext' fun φ => by simp [withSyndrome, syndromeDecoding]))
    (mass_le_of_uniform_matrix (Law.ext' fun φ => by simp [ex_unif_pair]))
  have many : (1 / ε) ^ 2 * 2 ^ 35 ≤ 2 ^ (r * n) := by
    rw [← logb_le_iff_le_pow one_lt_two (by positivity), logb_mul (by positivity) (by positivity), logb_pow, logb_two_two_pow]
    exact_mod_cast large
  have small : (1 : ℝ) / 2 ^ (r * n) ≤ ε ^ 2 / 2 ^ 35 := (one_div_le_one_div_of_le (by positivity) many).trans_eq (by field_simp)
  refine (Law.chebyshev _ _ (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
  linarith [sq_nonneg ε]

/-- With the bias `θ = 1.01 ε` on syndromes, the advantage is almost always between `ε` and `2ε`. -/
theorem biased_box_distinguishes (htn : t ≤ n) (pos : 0 < ε) (small : ε ≤ 1 / 2 ^ 10) (sparse : n.choose t * 2 ^ 12 ≤ 2 ^ r)
    (large : 2 * logb 2 (1 / ε) + 35 ≤ r * n) :
    (biasedFunction (withSyndrome n r t).support (1.01 * ε)).pr
      (fun f => advantage t (fun I => if f I = 1 then 1 else 0) ∉ Set.Icc ε (2 * ε)) ≤ 1 / 2 ^ 20 := by
  refine le_trans (Law.pr_mono _ fun f outside => not_lt.1 fun near => outside ?_) (margin_concentrated (t := t) pos large _ _)
  rw [ex_margin, Law.pr_eq_one_iff.2 fun _ h => h, abs_lt] at near
  have rare : (unif (Instance n r)).pr (· ∈ (withSyndrome n r t).support) ≤ 1 / 2 ^ 12 := (pr_syndrome_le htn).trans <| by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast sparse
  have nonneg := (unif (Instance n r)).pr_nonneg (· ∈ (withSyndrome n r t).support)
  generalize (unif (Instance n r)).pr (· ∈ (withSyndrome n r t).support) = p at near rare nonneg
  have above : sin (2 * (1.01 * ε)) ≤ 2 * (1.01 * ε) := sin_le (by positivity)
  have below : 2.019 * ε ≤ sin (2 * (1.01 * ε)) := by
    have : ε * ε ^ 2 ≤ ε * (1 / 2 ^ 10) ^ 2 := by gcongr
    linarith [sin_gt_sub_cube (x := 2 * (1.01 * ε)) (by positivity)]
  have lost : p * sin (2 * (1.01 * ε)) ≤ 1 / 2 ^ 12 * (2 * (1.01 * ε)) := mul_le_mul rare above (by linarith) (by positivity)
  have : 0 ≤ p * sin (2 * (1.01 * ε)) := mul_nonneg nonneg (by linarith)
  rw [advantage_eq_abs_margin, abs_of_nonneg (by linarith [near.1])]
  exact ⟨by linarith [near.1], by linarith [near.2]⟩

end AddingPhases.LowerBound
