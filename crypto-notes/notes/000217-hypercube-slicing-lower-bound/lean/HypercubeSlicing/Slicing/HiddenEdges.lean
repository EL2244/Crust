import HypercubeSlicing.Slicing.Experiment
import HypercubeSlicing.Background.Pairing

/-!
# Dividing reveals a hidden edge (Lemma 3.1)

A sliced edge is *hidden* if `P_k` keeps its sign along it. If `ℓ_g` slices the edge, then the quotient `P_k / ℓ_g` does
change sign there. So the outcome `(k, x)` has a partner `(k - e_g, x)` in the same experiment that reveals the edge.
Unless the spread is small, the partner is less likely by at most a factor of 16.
-/

namespace HypercubeSlicing

open Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {ℓ : Fin m → Hyperplane ι} {ν : Law (Fin m → ℕ)}
  {k : Fin m → ℕ} {g : Fin m} {x : Vertex ι} {i : ι}

/-- The quotient changes sign along a hidden edge. -/
theorem quotient_reveals (hℓ : MissesVertices ℓ) (hk : AllPositive k) (slices : (ℓ g).Slices x i)
    (hidden : ¬ChangesSign (P ℓ k) x i) : ChangesSign (P ℓ (k - e g)) x i := by
  have same_sign : 0 < P ℓ k x * P ℓ k (flipAt i x) :=
    (not_lt.1 hidden).lt_of_ne' (mul_ne_zero (hℓ.P_ne_zero _ _) (hℓ.P_ne_zero _ _))
  rw [P_eq_mul_quotient ℓ hk g, P_eq_mul_quotient ℓ hk g, mul_mul_mul_comm] at same_sign
  exact (neg_iff_neg_of_mul_pos same_sign).1 slices

/-- An end of a sliced edge is close to the hyperplane, so it keeps an eighth of its probability under the division. -/
theorem quotient_keeps_weight (hℓ : MissesVertices ℓ) (hk : AllPositive k) (slices : (ℓ g).Slices x i)
    (spread : ¬SmallSpread ℓ i k) : (weightedBy (P ℓ k)).mass x ≤ 8 * (weightedBy (P ℓ (k - e g))).mass x := by
  have close : (ℓ g).eval x ^ 2 * normSq (P ℓ (k - e g)) ≤ 8 * normSq (P ℓ k) :=
    calc _ ≤ quotientSize ℓ i k g := mul_le_mul_of_nonneg_right slices.eval_sq_lt.le (normSq_nonneg _)
      _ ≤ _ := le_of_not_ge fun h => spread ⟨g, h⟩
  rw [mass_weightedBy (hℓ.P_ne_zero _), mass_weightedBy (hℓ.P_ne_zero _), P_eq_mul_quotient ℓ hk g, ← mul_div_assoc,
    div_le_div_iff₀ (normSq_pos (hℓ.P_ne_zero _)) (normSq_pos (hℓ.P_ne_zero _))]
  linarith [mul_le_mul_of_nonneg_left close (sq_nonneg (P ℓ (k - e g) x))]

/-- A hidden edge, with positive exponents and no small spread, is at most 16 times as likely as a change of sign. -/
theorem pr_hidden_le (hℓ : MissesVertices ℓ) (hν : Admissible ν) (i : ι) :
    (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ ¬SmallSpread ℓ i k ∧ Sliced ℓ x i ∧ ¬ChangesSign (P ℓ k) x i) ≤
      (16 : ℝ) * (experiment ℓ ν).pr fun (k, x) => ChangesSign (P ℓ k) x i := by
  -- The hyperplane by which we divide depends only on `x`, so no partner is shared.
  refine pr_le_of_partners _ (by norm_num) (fun (k, x) b => ∃ h : Sliced ℓ x i, b = (k - e h.choose, x)) ?_ ?_
  · rintro ⟨k, x⟩ ⟨hk, spread, sliced, hidden⟩
    refine ⟨_, ⟨sliced, rfl⟩, quotient_reveals hℓ hk sliced.choose_spec hidden, ?_⟩
    rw [mass_experiment, mass_experiment]
    linarith [mul_le_mul (hν.mass_le k hk sliced.choose) (quotient_keeps_weight hℓ hk sliced.choose_spec spread)
      (Law.mass_nonneg _ _) (mul_nonneg zero_le_two (Law.mass_nonneg _ _))]
  · rintro ⟨k, x⟩ ⟨l, y⟩ _ ⟨hk, -⟩ ⟨hl, -⟩ ⟨_, rfl⟩ ⟨_, same⟩
    obtain ⟨lowered, rfl⟩ := Prod.mk.inj same
    rw [eq_of_sub_e_eq hk hl lowered]

/-- **Lemma 3.1.** A sliced edge is a change of sign or is hidden, and the influence bounds both. -/
theorem pr_sliced_of_large_spread_le (hℓ : MissesVertices ℓ) (hν : Admissible ν) (i : ι) :
    (experiment ℓ ν).pr (fun (k, x) => AllPositive k ∧ ¬SmallSpread ℓ i k ∧ Sliced ℓ x i) ≤
      17 / 2 * ν.ex fun k => Inf i (P ℓ k) := by
  have signs : (experiment ℓ ν).pr (fun (k, x) => ChangesSign (P ℓ k) x i) ≤ (ν.ex fun k => Inf i (P ℓ k)) / 2 := by
    rw [← Law.ex_div_const]
    exact ν.ex_mono fun k => pr_changesSign_le (hℓ.P_ne_zero k) i
  calc _ ≤ (experiment ℓ ν).pr (fun (k, x) => ChangesSign (P ℓ k) x i) + (experiment ℓ ν).pr
          (fun (k, x) => AllPositive k ∧ ¬SmallSpread ℓ i k ∧ Sliced ℓ x i ∧ ¬ChangesSign (P ℓ k) x i) :=
        Law.pr_le_add _ fun (k, x) => by tauto
    _ ≤ _ := by linarith [pr_hidden_le hℓ hν i]

end HypercubeSlicing
