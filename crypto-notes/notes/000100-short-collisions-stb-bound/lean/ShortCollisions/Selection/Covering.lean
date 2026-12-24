import ShortCollisions.Selection.Evidence
import Shared.Probability.Concentration.Chebyshev
import Shared.LinearAlgebra.Logb

/-!
# The covering lemma

Bob pools the evidence from `k` independent conversations into a guess about which vertices the selector prefers. In the paper the
guess is a small set `W`, one for each level of preference, and an index into `W` saves bits. Here it is a weight on the vertices,
which serves all levels at once: its mean is constant, and its logarithm, the saving, is about `ln (g / b)` at a vertex of
preference `g`, where `b` is the length of a conversation.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {R V ι Talk : Type} [Fintype R] [Nonempty R] [Fintype V] [Fintype ι] {vertex : R → V} {k : ℕ} {b : ℝ}

variable (vertex b) in
/-- Bob's guess, from the cells of `k` conversations. -/
def guess (cells : Fin k → (ι → R) → Prop) (v : V) : ℝ := 1 + max 0 ((∑ j, absence vertex (cells j) v) / (k * b))

theorem one_le_guess (cells : Fin k → (ι → R) → Prop) (v : V) : 1 ≤ guess vertex b cells v :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem guess_le (hb : 1 ≤ b) (hk : 0 < k) (cells : Fin k → (ι → R) → Prop) (v : V) : guess vertex b cells v ≤ 1 + card ι := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have total : ∑ j, absence vertex (cells j) v ≤ k * card ι :=
    (Finset.sum_le_sum fun j _ => absence_le vertex (cells j) v).trans (by simp)
  refine add_le_add le_rfl (max_le (Nat.cast_nonneg _) ?_)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg pos.le (Nat.cast_nonneg (card ι)))]

theorem log_le_add_div {x : ℝ} (pos : 0 < x) (n : ℕ) : log x ≤ n - 1 + x / 2 ^ n := by
  have := log_le_sub_one_of_pos (show 0 < x / 2 ^ n by positivity)
  rw [log_div pos.ne' (by positivity), log_pow] at this
  nlinarith [mul_le_mul_of_nonneg_left log_two_lt_one.le (Nat.cast_nonneg (α := ℝ) n)]

variable [Nonempty V] (uniform : law vertex = unif V) (hb : 0 < b) (hk : 0 < k) (enough : card ι ≤ k * b)
  (talk : (ι → R) → Talk) (v : V)
include uniform hb hk enough

/-- With `D / b` conversations, the pooled evidence is a good estimate of `a = noticed / b`. -/
theorem ex_error_le : (((unif (ι → R)).iid (Fin k)).ex fun ys =>
    ((∑ j, absence vertex (talk · = talk (ys j)) v) / (k * b) - noticed vertex talk v / b) ^ 2 /
      (1 + noticed vertex talk v / b)) ≤ 2 := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have nonneg := noticed_nonneg uniform talk v
  let X (y₀ : ι → R) : ℝ := absence vertex (talk · = talk y₀) v
  have mean : (((unif (ι → R)).iid (Fin k)).ex fun ys => (∑ j, X (ys j)) / (k * b)) = noticed vertex talk v / b := by
    rw [Law.ex_div_const, Law.ex_pi_sum (fun _ : Fin k => unif (ι → R)) Finset.univ fun _ => X]
    simp only [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul]
    exact mul_div_mul_left _ _ pos.ne'
  have variance : (((unif (ι → R)).iid (Fin k)).variance fun ys => (∑ j, X (ys j)) / (k * b)) ≤
      2 * (noticed vertex talk v / b) := by
    have one : (unif (ι → R)).variance X ≤ k * b * (2 * noticed vertex talk v) :=
      (Law.variance_le_ex_sq _ _).trans ((ex_absence_sq_le uniform talk v).trans (by gcongr))
    rw [Law.variance_div_const, Law.variance_pi_sum (fun _ : Fin k => unif (ι → R)) Finset.univ fun _ => X]
    simp only [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left one pos.le).trans (le_of_eq (by field_simp))
  rw [Law.variance, mean] at variance
  rw [Law.ex_div_const, div_le_iff₀ (by positivity)]
  exact variance.trans (by linarith)

/-- **The guess is small** wherever little is noticed. -/
theorem ex_guess_le : (((unif (ι → R)).iid (Fin k)).ex fun ys => guess vertex b (fun j => (talk · = talk (ys j))) v) ≤
    3 + 2 * (noticed vertex talk v / b) := by
  have error := ex_error_le uniform hb hk enough talk v
  have nonneg : 0 ≤ noticed vertex talk v / b := div_nonneg (noticed_nonneg uniform talk v) hb.le
  generalize noticed vertex talk v / b = a at *
  have each (x : ℝ) : 1 + max 0 x ≤ 2 + 2 * a + 1 / 4 * ((x - a) ^ 2 / (1 + a)) := by
    have h₀ : 0 ≤ (x - a) ^ 2 / (1 + a) := by positivity
    have h₁ : 4 * (x - 1 - 2 * a) ≤ (x - a) ^ 2 / (1 + a) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - 2 - 3 * a)]
    have : max 0 x ≤ 1 + 2 * a + 1 / 4 * ((x - a) ^ 2 / (1 + a)) := max_le (by linarith) (by linarith)
    linarith
  refine (Law.ex_mono _ fun ys => each _).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
  linarith

/-- **The guess is large at a vertex of large preference `g`.** -/
theorem le_ex_log_guess {g : ℝ} (hg : 0 ≤ g) (preferred : g ≤ 4 * noticed vertex talk v) :
    log (1 + g / b) - 6 ≤ ((unif (ι → R)).iid (Fin k)).ex fun ys => log (guess vertex b (fun j => (talk · = talk (ys j))) v) := by
  have error := ex_error_le uniform hb hk enough talk v
  have nonneg : 0 ≤ noticed vertex talk v / b := div_nonneg (noticed_nonneg uniform talk v) hb.le
  have le : g / b ≤ 4 * (noticed vertex talk v / b) := by rw [← mul_div_assoc]; gcongr
  have pos : 0 < 1 + g / b := by positivity
  generalize noticed vertex talk v / b = a at *
  have each (x : ℝ) : log (1 + g / b) - 5 - 1 / 2 * ((x - a) ^ 2 / (1 + a)) ≤ log (1 + max 0 x) := by
    have h₀ : 0 ≤ (x - a) ^ 2 / (1 + a) := by positivity
    have hx := le_max_left 0 x
    have ratio : (1 + g / b) / (1 + max 0 x) ≤ 8 + 16 * ((x - a) ^ 2 / (1 + a)) := by
      rw [div_le_iff₀ (by positivity)]
      by_cases close : 1 + a ≤ 2 * (1 + max 0 x)
      · nlinarith [mul_nonneg h₀ hx]
      · have far : 1 + a ≤ 2 * (a - x) := by linarith [le_max_right 0 x]
        have : (1 + a) / 4 ≤ (x - a) ^ 2 / (1 + a) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [mul_self_le_mul_self (by positivity) far]
        nlinarith [mul_nonneg h₀ hx]
    have := log_le_add_div (show 0 < (1 + g / b) / (1 + max 0 x) by positivity) 5
    rw [log_div pos.ne' (by positivity)] at this
    norm_num at this
    linarith
  refine le_trans ?_ (Law.ex_mono _ fun ys => each _)
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul]
  linarith

end ShortCollisions.Selection
