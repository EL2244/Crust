import OrDegree.Rounds.GoodRound
import Shared.LinearAlgebra.Numerical

/-!
# Section 5: one polynomial at many scales

Set the variables to `0` in random rounds, keeping a fraction `θ` each time. Most rounds are good (Lemma 5.3), in a good round
the support is large up to a loss (Lemma 5.7), and the expected loss is small (Lemma 5.6).
-/

namespace OrDegree

open Finset Function Real

/-- Jensen's inequality on an event of probability at least `q`, by way of the tangent to `exp` at `-a`. -/
theorem mul_exp_le_ex {Ω : Type} {ν : Law Ω} {G : Ω → Prop} {Y Z : Ω → ℝ} {c q a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hY : ∀ ω, 0 ≤ Y ω) (hZ : ∀ ω, 0 ≤ Z ω) (likely : q ≤ ν.pr G) (small : ν.ex Y ≤ q * a)
    (large : ∀ ω ∈ ν.support, G ω → c * exp (-Y ω) ≤ Z ω) : c * exp (-a) * q ≤ ν.ex Z := by
  classical
  calc c * exp (-a) * q ≤ c * exp (-a) * (ν.pr G * (a + 1) - ν.ex Y) := by gcongr; nlinarith
    _ = ν.ex fun ω => c * exp (-a) * ((if G ω then 1 else 0) * (a + 1) - Y ω) := by
        rw [Law.ex_const_mul, Law.ex_sub, Law.ex_mul_const, Law.pr_eq]
    _ ≤ ν.ex Z := Law.ex_mono_support _ fun ω hω => ?_
  split_ifs with h
  · calc _ ≤ c * exp (-a) * exp (a - Y ω) := by gcongr; linarith [add_one_le_exp (a - Y ω)]
      _ = c * exp (-Y ω) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ Z ω := large ω hω h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hY ω])).trans (hZ ω)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ m d : ℕ} [NeZero m]

/-- **Lemma 5.3**, for a random round. -/
theorem pr_isGood_ge {P : Multilinear ι} (h0 : ∅ ∈ P.monomials) (degree : ∀ S ∈ P.monomials, #S ≤ d) (hκ : 0 < κ)
    (low : 20 * d ≤ κ * m) (life : ι → ℕ) :
    0.9 ≤ (unif (Fin m)).pr fun j => IsGood κ (P.atRound life (j + 1)) (after (j + 1) life) := by
  classical
  let good (j : ℕ) := IsGood κ (P.atRound life (j + 1)) (after (j + 1) life)
  have few : #{j ∈ range m | ¬good j} * 10 ≤ m :=
    Nat.le_of_mul_le_mul_left (by linarith [card_not_good_le h0 degree κ life m]) hκ
  have rare : ((unif (Fin m)).pr fun j => ¬good j) ≤ 1 / 10 := by
    rw [Law.pr_eq, ex_unif, Fin.sum_univ_eq_sum_range fun j => if ¬good j then (1 : ℝ) else 0, sum_boole,
      Fintype.card_fin, div_le_div_iff₀ (mod_cast NeZero.pos m) (by norm_num), one_mul]
    exact_mod_cast few
  rw [Law.pr_not] at rare
  change _ ≤ (unif (Fin m)).pr fun j => good j
  linarith

/-- **Theorem 5.1.** -/
theorem le_pr_scaleMixture {B : Set (ι → Bool)} (hB : IsSupport d B) (h0 : origin ∈ B) (hκ : 0 < κ)
    (low : 20 * d ≤ κ * m) : 1.8 / 3 ^ κ ≤ (scaleMixture ι m).pr (· ∈ B) := by
  obtain ⟨f, hf, rfl⟩ := hB
  obtain ⟨P, degree, rfl⟩ := Multilinear.exists_eval_eq hf
  -- Choose random lifetimes and a random round.
  let experiment := ((lifetime m).iid ι).prod (unif (Fin m))
  let Q (ω : (ι → ℕ) × Fin m) := P.atRound ω.1 (ω.2 + 1)
  let life (ω : (ι → ℕ) × Fin m) := after (ω.2 + 1) ω.1
  have mostly_good : 0.9 ≤ experiment.pr fun ω => IsGood κ (Q ω) (life ω) := by
    rw [Law.pr_prod]
    exact Law.const_le_ex _ (pr_isGood_ge (P.empty_mem_monomials h0) degree hκ low)
  have small_loss : (experiment.ex fun ω => totalLoss κ (Q ω) (life ω) m) ≤ 0.9 * (κ * (0.34 / 0.9)) := by
    rw [Law.ex_prod']
    exact Law.ex_le_const _ fun j => (ex_totalLoss_le κ P m (j + 1)).trans_eq (by ring)
  have large_support (ω) (hω : ω ∈ experiment.support) (good : IsGood κ (Q ω) (life ω)) :
      2 / 2 ^ κ * exp (-totalLoss κ (Q ω) (life ω) m) ≤ μ (support (Q ω).eval) :=
    good.le_μ_support hκ fun i => (after_le _ _ i).trans
      (le_of_mem_support_lifetime (Law.mem_support_pi.1 (Law.mem_support_prod.1 hω).1 i))
  calc (1.8 / 3 ^ κ : ℝ) = 2 / 2 ^ κ * (2 / 3) ^ κ * 0.9 := by rw [div_pow]; field_simp; norm_num
    _ ≤ 2 / 2 ^ κ * exp (-(κ * (0.34 / 0.9))) * 0.9 := by
        rw [← mul_neg, exp_nat_mul]
        gcongr
        numerical
    _ ≤ experiment.ex fun ω => μ (support (Q ω).eval) :=
        mul_exp_le_ex (by positivity) (by positivity) (fun _ => totalLoss_nonneg _ _ _ _) (fun _ => μ_nonneg _)
          mostly_good small_loss large_support
    _ = (scaleMixture ι m).pr fun x => P.eval x ≠ 0 := by
        rw [Law.ex_prod', scaleMixture, Law.pr_bind]
        exact Law.ex_congr _ fun j => ex_μ_support_atRound P (j := j + 1) j.isLt

end OrDegree
