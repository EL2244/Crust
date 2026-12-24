import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Basic

/-! # Estimating a mean, and fixing coins -/

noncomputable section
namespace Garbling.Separation
open Classical

variable {α β Ω : Type} {w : ℕ}

/-- The mean of `w²` samples is on average within `1 / w` of the true mean. -/
theorem ex_abs_mean_le (pos : 0 < w) (μ : Law α) {f : α → ℝ} (bounded : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    ((μ.iid (Fin (w * w))).ex fun x => |(∑ i, f (x i)) / (w * w : ℕ) - μ.ex f|) ≤ 1 / w := by
  have wpos : (0 : ℝ) < w := by exact_mod_cast pos
  have one : μ.variance f ≤ 1 := (Law.variance_le_of_bounded (μ := μ) (X := f) fun a _ => bounded a).trans (by norm_num)
  have var := Law.variance_pi_sum (fun _ : Fin (w * w) => μ) Finset.univ fun _ => f
  rw [Law.variance, Law.ex_pi_sum (fun _ : Fin (w * w) => μ) Finset.univ fun _ => f] at var
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at var
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans ?_)
  calc _ = (w * w : ℕ) * μ.variance f / ((w * w : ℕ) : ℝ) ^ 2 := by
        rw [← var, ← Law.ex_div_const]
        exact Law.ex_congr _ fun x => by rw [sq_abs]; push_cast; field_simp
    _ ≤ (w * w : ℕ) * 1 / ((w * w : ℕ) : ℝ) ^ 2 := by gcongr
    _ = _ := by push_cast; field_simp

/-- A fixed list of `w²` coins is, on average over `ω`, as good as random coins, up to `1 / w`. -/
theorem exists_coin_list (pos : 0 < w) (T : Law Ω) (μ : Law α) {f : Ω → α → ℝ}
    (bounded : ∀ ω a, 0 ≤ f ω a ∧ f ω a ≤ 1) :
    ∃ x : Fin (w * w) → α, (∀ i, x i ∈ μ.support) ∧
      (T.ex fun ω => |(∑ i, f ω (x i)) / (w * w : ℕ) - μ.ex (f ω)|) ≤ 1 / w := by
  obtain ⟨x, mem, le⟩ := (μ.iid (Fin (w * w))).exists_mem_le_ex fun x =>
    T.ex fun ω => |(∑ i, f ω (x i)) / (w * w : ℕ) - μ.ex (f ω)|
  rw [Law.ex_comm] at le
  exact ⟨x, Law.mem_support_pi.1 mem, le.trans (T.ex_le_const fun ω => ex_abs_mean_le pos μ (bounded ω))⟩

/-- An algorithm that sees only `X ω` loses nothing by using the best coins for each input. -/
theorem exists_best_coins (μ : Law Ω) (X : Ω → α) (coins : α → Law β) (loss : Ω → β → ℝ) :
    ∃ best : α → β, (∀ a, best a ∈ (coins a).support) ∧
      (μ.ex fun ω => loss ω (best (X ω))) ≤ μ.ex fun ω => (coins (X ω)).ex (loss ω) := by
  choose best mem le using fun a => (coins a).exists_mem_le_ex fun b => (μ.cond (X · = a)).ex (loss · b)
  refine ⟨best, mem, ?_⟩
  rw [← μ.ex_ex_cond X fun a ω => loss ω (best a), ← μ.ex_ex_cond X fun a ω => (coins a).ex (loss ω)]
  exact Law.ex_mono _ fun a => (le a).trans (Law.ex_comm _ _ _).le

end Garbling.Separation
