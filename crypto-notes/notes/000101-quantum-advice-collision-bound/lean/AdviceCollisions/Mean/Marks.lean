import AdviceCollisions.Mean
import AdviceCollisions.Reduction.Independent

/-!
# Proposition 5.2 as it is printed

In our version of the proposition, a position is blank with probability `1/2`. In the paper's, it holds a value with probability
about `1/e`, and otherwise one of the marks `⊥` and `⊤`. The paper's version follows from ours: we toss coins to blank out some more
positions and to choose their marks. Once the coins are fixed, that costs neither queries nor memory, and it makes no collision.

The main theorem does not need this file.
-/

noncomputable section
namespace AdviceCollisions
open Finset
variable {X V Mark : Type} [Fintype V] [Nonempty V] {p : ℝ} {S T h ℓ k : ℕ}

variable (V) in
/-- A position that holds a uniform value with probability `p`, and otherwise a random mark. -/
def valueOrMark (p : ℝ) (marks : Law Mark) : Law (V ⊕ Mark) :=
  (coin p).bind fun value => if value then (unif V).map .inl else marks.map .inr

/-- A value stays if the coin says so. Everything else is replaced by the given mark. -/
def thin : Bool × Mark → Option V → V ⊕ Mark
  | (true, _), some v => .inl v
  | (_, mark), _ => .inr mark

theorem valueOrMark_eq (nonneg : 0 ≤ p) (le_half : p ≤ 1 / 2) (marks : Law Mark) :
    valueOrMark V p marks = (((coin (2 * p)).prod marks).prod (blankWith V (1 / 2))).map fun z => thin z.1 z.2 :=
  Law.ext' fun φ => by
    simp only [Law.ex_map, Law.ex_prod, ex_blankWith (V := V) (q := 1 / 2) (by norm_num) (by norm_num)]
    rw [valueOrMark, Law.ex_bind, ex_coin nonneg (by linarith), ex_coin (by linarith) (by linarith)]
    simp only [thin, ite_true, Bool.false_eq_true, ite_false, Law.ex_map, Law.ex_add, Law.ex_const_mul, Law.ex_const]
    ring

variable [Fintype X] [DecidableEq X] [DecidableEq V] [Fintype Mark] {φ : (X → V ⊕ Mark) → ℂ}

/-- Proposition 5.2 holds for any marks, as long as at most half of the positions hold values. -/
theorem norm_mean_le_of_marks (nonneg : 0 ≤ p) (le_half : p ≤ 1 / 2) (marks : Law Mark)
    (sizes : Sizes (Fintype.card X) (Fintype.card V) S T h ℓ k) (amplitude : IsAmplitude T (2 ^ S) φ)
    (needs : ∀ f, (collisionNumber fun j => (f j).getLeft?) < k → φ f = 0) :
    ‖∑ f, ((valueOrMark V p marks).iid X).mass f * φ f‖ ≤ (W S T h ℓ / (k ^ 2 * Fintype.card V)) ^ k := by
  let coins := ((coin (2 * p)).prod marks).iid X
  have fewer (ω : X → Bool × Mark) (f : X → Option V) :
      (collisionNumber fun j => (thin (ω j) (f j)).getLeft?) ≤ collisionNumber f :=
    collisionNumber_le id fun j v kept => ⟨j, by unfold thin at kept; split at kept <;> simp_all, rfl⟩
  have fixed (ω : X → Bool × Mark) := norm_mean_le sizes (amplitude.substitute id fun j => thin (ω j))
    fun f few => needs _ ((fewer ω f).trans_lt few)
  have real (ψ : (X → V ⊕ Mark) → ℝ) : ∑ f, ((valueOrMark V p marks).iid X).mass f * ψ f =
      ∑ ω, coins.mass ω * ∑ f, ((blankWith V (1 / 2)).iid X).mass f * ψ fun j => thin (ω j) (f j) := by
    simp only [← Law.ex_eq_sum_mass]
    rw [valueOrMark_eq nonneg le_half, ex_iid_map, ex_iid_prod]
  calc _ = ‖∑ ω, coins.mass ω * ∑ f, ((blankWith V (1 / 2)).iid X).mass f * φ fun j => thin (ω j) (f j)‖ := by
        refine congrArg _ (Complex.ext ?_ ?_)
        · simpa only [Complex.re_sum, Complex.re_ofReal_mul] using real fun f => (φ f).re
        · simpa only [Complex.im_sum, Complex.im_ofReal_mul] using real fun f => (φ f).im
    _ ≤ ∑ ω, coins.mass ω * (W S T h ℓ / (k ^ 2 * Fintype.card V)) ^ k := norm_sum_le_of_le _ fun ω _ => by
        rw [norm_mul, Complex.norm_of_nonneg (coins.mass_nonneg ω)]
        exact mul_le_mul_of_nonneg_left (fixed ω) (coins.mass_nonneg ω)
    _ = _ := by rw [← sum_mul, Law.sum_mass, one_mul]

/-- The probability that a position holds a value under the paper's law `μ₁`, from its equation (5.1). -/
def valueProb (N : ℕ) : ℝ := N * (Real.exp (1 / N) - 1) / Real.exp 1

theorem valueProb_mem {N : ℕ} (hN : 16 ≤ N) : 0 ≤ valueProb N ∧ valueProb N ≤ 1 / 2 := by
  have N_ge : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have N_pos : (0 : ℝ) < N := by linarith
  have lt_one : (1 / N : ℝ) < 1 := (div_lt_one N_pos).2 (by linarith)
  have lower := sub_nonneg.2 (Real.one_le_exp (one_div_pos.2 N_pos).le)
  have upper : (N - 1) * (Real.exp (1 / N) - 1) ≤ 1 := by
    have := (le_div_iff₀ (sub_pos.2 lt_one)).1 (Real.exp_bound_div_one_sub_of_interval (one_div_pos.2 N_pos).le lt_one)
    linear_combination (N : ℝ) * this + Real.exp (1 / N) * mul_inv_cancel₀ N_pos.ne'
  refine ⟨div_nonneg (mul_nonneg N_pos.le lower) (Real.exp_pos 1).le, (div_le_iff₀ (Real.exp_pos 1)).2 ?_⟩
  linarith [mul_le_mul_of_nonneg_right N_ge lower, Real.exp_one_gt_d9]

/-- **Proposition 5.2,** with the paper's law. It does not matter how the remaining probability is divided among the marks. -/
theorem norm_mean_le_as_printed (marks : Law Mark) (sizes : Sizes (Fintype.card X) (Fintype.card V) S T h ℓ k)
    (amplitude : IsAmplitude T (2 ^ S) φ) (needs : ∀ f, (collisionNumber fun j => (f j).getLeft?) < k → φ f = 0) :
    ‖∑ f, ((valueOrMark V (valueProb (Fintype.card V)) marks).iid X).mass f * φ f‖ ≤
      (W S T h ℓ / (k ^ 2 * Fintype.card V)) ^ k :=
  norm_mean_le_of_marks (valueProb_mem sizes.sixteen_le_N).1 (valueProb_mem sizes.sixteen_le_N).2 marks sizes amplitude needs

end AdviceCollisions
