import LinearLength.Attacks.LowNoise.Spread
import LinearLength.Background.Field
import Shared.LinearAlgebra.Logb

/-!
# The test rejects random equations (Theorem 5.1)

The multipliers range over the small field `F`, while each parity check of the code imposes a condition over the large
field `K`. So a small fraction of checks is enough to reject every multiplier of large support. By the inequality (5.1),
every large set of positions does have its share of the checks.
-/

noncomputable section

namespace LinearLength.LowNoise
open Finset Fintype LinearCode Real

variable {E F K Ω : Type} [Fintype E] [Field F] [Field K] [Fintype K] [Field Ω] [Algebra F Ω] [Algebra K Ω]
  {C : LinearCode Ω E} {r d γ ρ τ : ℝ}

/-- If a code has its full rate outside `S`, then few of its words vanish there. -/
theorem IsSpread.dim_vanishingOn_le [DecidableEq E] (spread : IsSpread C r d) (small : C.dim ≤ r * card E)
    (S : Finset E) : (C.vanishingOn (Sᶜ : Finset E)).dim ≤ r * #S + d := by
  rw [← dim_restricted_add_dim_vanishingOn C Sᶜ, ← card_add_card_compl S] at small
  rw [Nat.cast_add, Nat.cast_add] at small
  linarith [spread Sᶜ]

/-- For a fixed multiplier `β` of large support, `β y ∈ C` determines `d` coordinates of `y` from the others. -/
theorem IsSpread.pr_times_mem_le [DecidableEq F] (spread : IsSpread C r d) (small : C.dim ≤ r * card E) {β : E → F}
    (heavy : 2 * d ≤ (1 - r) * #{e | β e ≠ 0}) : (unif (E → K)).pr (times Ω · β ∈ C) ≤ (card K : ℝ) ^ (-d) := by
  classical
  let S : Finset E := {e | β e ≠ 0}
  have injective (e : E) (he : e ∈ S) : Function.Injective fun a => β e • algebraMap K Ω a :=
    (smul_right_injective Ω (mem_filter.1 he).2).comp (algebraMap K Ω).injective
  calc _ ≤ (unif (E → K)).pr (times Ω · β ∈ C.vanishingOn (Sᶜ : Finset E)) :=
        Law.pr_mono _ fun y mem => ⟨mem, fun e he => by simp [show β e = 0 by simpa [S] using he]⟩
    _ ≤ _ := pr_mem_le _ S injective _ (by linarith [spread.dim_vanishingOn_le small S])

variable [Fintype F]

/-- So `Z` is unlikely to be large, since it would then contain a multiplier of large support. -/
theorem IsSpread.pr_many_locators_le (spread : IsSpread C r d) (small : C.dim ≤ r * card E) (rate : r ≤ 1)
    (T : LinearCode F E) {t : ℝ} (checks : 2 * d ≤ (1 - r) * t) :
    (unif (E → K)).pr (fun y => t ≤ (locators T C y).dim) ≤ card F ^ card E * (card K : ℝ) ^ (-d) := by
  classical
  calc _ ≤ (unif (E → K)).pr fun y => ∃ β : E → F, t ≤ #{e | β e ≠ 0} ∧ times Ω y β ∈ C :=
        Law.pr_mono _ fun y many =>
          let ⟨β, locator, heavy⟩ := exists_heavy_word (locators T C y)
          ⟨β, many.trans (Nat.cast_le.2 heavy), (mem_locators.1 locator).2⟩
    _ ≤ card (E → F) * (card K : ℝ) ^ (-d) := pr_exists_and_le _ (rpow_nonneg (Nat.cast_nonneg _) _) fun β heavy =>
        spread.pr_times_mem_le small (checks.trans (mul_le_mul_of_nonneg_left heavy (sub_nonneg.2 rate)))
    _ = _ := by simp

variable (Ω) {H : Triples} {T : LinearCode F H.Edge} {L : H.Unknown → LinearCode F H.Edge}

variable (K) in
/-- The test accepts random equations only if some multiplier is lucky, or the inequality (5.1) fails. -/
theorem pr_accepts_le (codes : H.HasLocalCodes T L γ ρ) (rate : ρ ≤ 1 / 3) {ε : ℝ} (hε : ε = (1 - 3 * ρ) * τ / 2) :
    (randomEquations H (nonzero K)).pr (Accepts Ω H T L τ) ≤
      card F ^ H.M * (card K : ℝ) ^ (-(ε * H.M)) + 4 ^ H.M * (card K - 1 : ℝ) ^ (-(ε * H.M)) := by
  rw [randomEquations, randomEquation, Law.iid, Law.pi_prod, Law.pr_map, Law.pr_prod]
  refine (Law.ex_le_add_pr _ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (Nat.cast_nonneg _) _))
    (fun _ => Law.pr_le_one ..) fun c spread => ?_).trans
    (add_le_add le_rfl (pr_not_isSpread_le K Ω codes rate (ε * H.M)))
  rw [← unif_pi]
  exact (not_not.1 spread).pr_many_locators_le (dim_code_le codes c) (by linarith) T (by rw [hε]; linarith)

/-- Either term is exponentially small if the field is large. -/
theorem pow_mul_rpow_neg_le {a Q ε : ℝ} (nonneg : 0 ≤ a) (pos : 0 < Q) (large : 8 * a ≤ Q ^ ε) (M : ℕ) :
    a ^ M * Q ^ (-(ε * M)) ≤ (1 / 8) ^ M := by
  rw [rpow_neg pos.le, rpow_mul pos.le, rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 (by linarith)) M

theorem two_rpow_le_card_sub_one (n : ℕ) : (2 : ℝ) ^ (n - 1 : ℝ) ≤ card (GF n) - 1 := by
  have size : (2 : ℝ) ^ n ≤ card (GF n) := by exact_mod_cast GF.two_pow_le_card
  rw [rpow_sub two_pos, rpow_natCast, rpow_one]
  linarith [two_le_card (GF n)]

/-- **Soundness.** If a field element has enough bits, the test accepts random equations with probability at most
`exp (-M)`. -/
theorem pr_accepts_le_exp {n : ℕ} [Algebra (GF n) Ω] (codes : H.HasLocalCodes T L γ ρ) (rate : ρ < 1 / 3) (pos : 0 < τ)
    (bits : logb 2 (card F) + 4 ≤ (n - 1) * ((1 - 3 * ρ) * τ / 2)) :
    (randomEquations H (nonzero (GF n))).pr (Accepts Ω H T L τ) ≤ exp (-H.M) := by
  obtain empty | nonempty := eq_or_ne H.M 0
  · simpa [empty] using Law.pr_le_one ..
  have ε_pos : 0 < (1 - 3 * ρ) * τ / 2 := half_pos (mul_pos (by linarith) pos)
  generalize hε : (1 - 3 * ρ) * τ / 2 = ε at bits ε_pos
  have small_field := two_le_card F
  have large_field := two_le_card (GF n)
  have gap : card F * 16 ≤ (card (GF n) - 1 : ℝ) ^ ε :=
    calc (card F * 16 : ℝ) = 2 ^ (logb 2 (card F) + (4 : ℕ)) := by
          rw [rpow_add two_pos, rpow_logb two_pos (by norm_num) (by linarith), rpow_natCast]
          norm_num
      _ ≤ (2 ^ (n - 1 : ℝ)) ^ ε := rpow_mul zero_le_two .. ▸ rpow_le_rpow_of_exponent_le one_le_two bits
      _ ≤ _ := rpow_le_rpow (by positivity) (two_rpow_le_card_sub_one n) ε_pos.le
  have gap' : card F * 16 ≤ (card (GF n) : ℝ) ^ ε := gap.trans (rpow_le_rpow (by linarith) (by linarith) ε_pos.le)
  calc _ ≤ (1 / 8 : ℝ) ^ H.M + (1 / 8) ^ H.M := by
        refine (pr_accepts_le (GF n) Ω codes rate.le hε.symm).trans (add_le_add ?_ ?_) <;>
          exact pow_mul_rpow_neg_le (by linarith) (by linarith) (by linarith) H.M
    _ ≤ (1 / 8 + 1 / 8) ^ H.M := pow_add_pow_le (by norm_num) (by norm_num) nonempty
    _ ≤ exp (-1) ^ H.M := by
        refine pow_le_pow_left₀ (by norm_num) ?_ _
        rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos 1)]
        exact exp_one_lt_three.le.trans (by norm_num)
    _ = exp (-H.M) := by rw [← exp_nat_mul, mul_neg_one]

end LinearLength.LowNoise
