import Mathlib
import CircuitBounds.Generators.SmallBias
import Shared.Probability.RandomLinear
/-!
# What small bias is used for

Both keys use one consequence of small bias. The outputs on at most `N` inputs satisfy a system of at most `N`
independent linear equations with at most three times the probability that uniform outputs would have.
-/
noncomputable section
namespace CircuitBounds.Algebraic
variable {Key J : Type} [Fintype J] {n N p : ℕ} [Fact p.Prime]

/-- If no nonzero linear form in `Y` is 0 much more often than for a uniform vector, then neither is `Y` itself. For the
proof, take a random linear form. -/
theorem pr_eq_zero_le (μ : Law Key) (Y : Key → J → ZMod p) {ε : ℝ} (nonneg : 0 ≤ ε)
    (bias : ∀ l ≠ 0, (μ.pr fun key => l ⬝ᵥ Y key = 0) ≤ 1 / p + ε) :
    (μ.pr fun key => Y key = 0) ≤ 1 / p ^ Fintype.card J + 2 * ε := by
  classical
  have half : (1 / p : ℝ) ≤ 1 / 2 := by gcongr; exact_mod_cast (Fact.out : p.Prime).two_le
  have form (y : J → ZMod p) : ((unif (J → ZMod p)).pr fun l => l ⬝ᵥ y = 0) = if y = 0 then 1 else (1 / p : ℝ) := by
    split_ifs with zero
    · simp [zero]
    · rw [pr_eq_of_unif (law_dotProduct_left zero), ZMod.card]
  have count := calc
    (μ.ex fun key => if Y key = 0 then 1 else (1 / p : ℝ)) = (unif _).ex fun l => μ.pr fun key => l ⬝ᵥ Y key = 0 := by
      simp only [← form, Law.pr]; exact Law.ex_comm ..
    _ ≤ (unif (J → ZMod p)).ex fun l => if l = 0 then 1 else 1 / p + ε := Law.ex_mono _ fun l => by
      split_ifs with zero
      exacts [μ.pr_le_one _, bias l zero]
  rw [Law.ex_ite, Law.ex_ite, pr_unif_eq, Fintype.card_fun, ZMod.card, Nat.cast_pow] at count
  have small : (0 : ℝ) ≤ 1 / p ^ Fintype.card J := by positivity
  generalize (1 / p ^ Fintype.card J : ℝ) = δ at *
  generalize (1 / p : ℝ) = r at *
  by_contra! large
  nlinarith [mul_nonneg small nonneg, mul_nonneg (sub_nonneg.2 half) (sub_nonneg.2 large.le),
    mul_nonneg (sub_nonneg.2 half) nonneg]

/-- The equations are independent because each has an output that no other one mentions. -/
theorem pr_equations_le [Fintype Key] [Nonempty Key] {G : Key → Input n → Fin N → ZMod p} (bias : HasSmallBias G)
    (few : Fintype.card J ≤ N) {S : Finset (Input n)} (small : S.card ≤ N) (c : J → Input n → Fin N → ZMod p)
    (own : ∀ j, ∃ α ∈ S, ∃ k, c j α k ≠ 0 ∧ ∀ j' ≠ j, c j' α k = 0) (t : J → ZMod p) :
    ((unif Key).pr fun key => ∀ j, ∑ α ∈ S, c j α ⬝ᵥ G key α = t j) ≤ 3 / p ^ Fintype.card J := by
  have one_le : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  let Y (key : Key) (j : J) := ∑ α ∈ S, c j α ⬝ᵥ G key α
  have forms (l : J → ZMod p) (nonzero : l ≠ 0) : ((unif Key).pr fun key => l ⬝ᵥ (Y key - t) = 0) ≤ 1 / p + 1 / p ^ N := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 nonzero
    obtain ⟨α, mem, k, mine, others⟩ := own j
    have survives : ∑ j, l j • c j α ≠ 0 := Function.ne_iff.2 ⟨k, by
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ ne => by simp [others j' ne]]
      exact mul_ne_zero hj mine⟩
    have := (abs_le.1 (bias S (fun α => ∑ j, l j • c j α) small ⟨α, mem, survives⟩ (l ⬝ᵥ t))).2
    refine le_trans (le_of_eq (Law.pr_congr _ fun key => ?_)) (sub_le_iff_le_add'.1 this)
    simp only [dotProduct_sub, sub_eq_zero, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rfl
  calc _ = (unif Key).pr fun key => Y key - t = 0 := Law.pr_congr _ fun key => by rw [sub_eq_zero, funext_iff]
    _ ≤ 1 / p ^ Fintype.card J + 2 * (1 / p ^ N) := pr_eq_zero_le _ _ (by positivity) forms
    _ ≤ 1 / p ^ Fintype.card J + 2 * (1 / p ^ Fintype.card J) := by gcongr
    _ = _ := by ring

end CircuitBounds.Algebraic
