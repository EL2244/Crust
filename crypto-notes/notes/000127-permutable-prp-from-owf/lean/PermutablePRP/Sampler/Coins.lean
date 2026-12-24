import PermutablePRP.Sampler.Reals
import Shared.Cryptography.Approximate.Permutations
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Coupling
import Shared.Probability.Sampling

/-!
# Biased coins and repeated trials

`PApprox e μ` is the shared library's claim that `μ` can be sampled to any precision in polynomial time. Here are two more
rules for it, which hold all the bookkeeping of errors that rejection sampling needs.
-/

noncomputable section
namespace PermutablePRP.Sampling
open Complexity Cryptography Finset

/-- `k` fair coins are a uniform number below `2 ^ k`. -/
theorem ex_num (k : ℕ) (φ : ℕ → ℝ) : ((unif (Str k)).ex fun ρ => φ (num ρ)) = (∑ r ∈ range (2 ^ k), φ r) / 2 ^ k := by
  rw [ex_unif, ← Fin.sum_univ_eq_sum_range, ← (binEquiv k).symm.sum_comp]
  simp [binEquiv]

/-- Comparing that number with `q · 2 ^ k` is nearly a coin of any bias `p` near `q`. -/
theorem close_coin {p : ℝ} (hp : p ∈ Set.Icc 0 1) {q : ℚ} {k : ℕ} (near : |q - p| ≤ 1 / 2 ^ k) :
    Close (2 * (1 / 2 ^ k)) (law fun ρ : Str k => decide ((num ρ : ℚ) < q * 2 ^ k)) (coin p) := by
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  have count : ((unif (Str k)).pr fun ρ => (num ρ : ℚ) < q * 2 ^ k) = (min (2 ^ k) ⌈(q * 2 ^ k : ℝ)⌉₊ : ℕ) / 2 ^ k := by
    rw [Law.pr_eq, ex_num k fun r => if (r : ℚ) < q * 2 ^ k then 1 else 0, sum_boole, ← card_range (min _ _)]
    congr 3
    ext r
    simp only [mem_filter, mem_range, lt_min_iff, Nat.lt_ceil]
    exact and_congr_right' (by norm_cast)
  have error : |((unif (Str k)).pr fun ρ => (num ρ : ℚ) < q * 2 ^ k) - p| ≤ 2 * (1 / 2 ^ k) := by
    rw [le_div_iff₀ pos, ← abs_of_pos pos, ← abs_mul, sub_mul, abs_le] at near
    rw [count, ← mul_div_cancel_right₀ p pos.ne', ← sub_div, abs_div, abs_of_pos pos, mul_one_div]
    gcongr
    have := mul_nonneg hp.1 pos.le
    have := mul_le_of_le_one_left pos.le hp.2
    have := Nat.le_ceil (q * 2 ^ k : ℝ)
    have : (⌈(q * 2 ^ k : ℝ)⌉₊ : ℝ) < p * 2 ^ k + 1 + 1 :=
      lt_of_le_of_lt (Nat.cast_le.2 (Nat.ceil_mono (by linarith))) (Nat.ceil_lt_add_one (by linarith))
    push_cast
    rw [abs_le, min_def]
    split_ifs <;> constructor <;> linarith
  rw [law, Law.map_eq_coin, ← statDist_le_iff, statDist_coin (Law.pr_nonneg _ _) (Law.pr_le_one _ _) hp.1 hp.2]
  simpa only [decide_eq_true_eq] using error

variable {α : Type} {e : α → Tree}

/-- **A coin can be tossed if its bias can be computed to any number of places.** -/
theorem approx_coin {p : α → ℝ} (h : Approximable e p) (range : ∀ a, p a ∈ Set.Icc 0 1) : PApprox e fun a => coin (p a) := by
  obtain ⟨q, hq, near⟩ := (h.pull (e' := ext e fun _ => ℕ) _ ptree_ext).exists_rat (n := fun p => p.2 + 1) (by ptime)
  refine ⟨fun a => law fun ρ : Str (a.2 + 1) => decide ((num ρ : ℚ) < q a * 2 ^ (a.2 + 1)), .law (by ptime) ?_,
    fun a => (close_coin (range a.1) (near a)).mono (le_of_eq (by field_simp; ring))⟩
  unfold num
  exact .decide (.ltRat (by polytime) (by polytime))

/-- **Repeating a trial until it succeeds,** if it does so with probability at least `1 / J`. After `J · k` failures we give
up, which has probability at most `2 ^ -k`. -/
theorem approx_cond {X : Type} [Coded X] {x₀ : X} {μ : α → Law X} {E : X → Prop} [DecidablePred E] {J : α → ℕ}
    (hμ : PApprox e μ) (hE : PDec (ext e fun _ => X) fun p => E p.2) (hJ : PTime e J) (often : ∀ a, 1 ≤ J a * (μ a).pr E) :
    PApprox e fun a => (μ a).cond E := by
  have trials : PApprox (ext e fun _ => ℕ) fun p =>
      ((μ p.1).iid (Fin (J p.1 * (p.2 + 1)))).map fun x => ((List.ofFn x).find? (E ·)).getD x₀ :=
    ((hμ.pull _ ptree_ext).iid (by ptime)).map (by ptime)
  obtain ⟨ρ, hρ, close⟩ := trials.exists_sample (k := fun p => p.2 + 1) (by ptime)
  refine ⟨ρ, hρ, fun p => ((close p).trans (Law.close_iid_find? _ E _ x₀)).mono ?_⟩
  have half : (1 - (μ p.1).pr E) ^ J p.1 ≤ 2⁻¹ :=
    (Real.one_sub_pow_le_inv (Law.pr_nonneg _ _) (Law.pr_le_one _ _) _).trans (inv_anti₀ two_pos (by linarith [often p.1]))
  have fail := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (Law.pr_le_one _ _)) _) half (p.2 + 1)
  rw [pow_mul]
  exact (add_le_add le_rfl fail).trans_eq (by rw [inv_pow]; field_simp; ring)

end PermutablePRP.Sampling
