import EarlyWarning.Failure.Supports
import EarlyWarning.Failure.Tables
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.WithoutReplacement

/-!
# The distributions of the weight and of the overlap

For each of them there is a table of the likely values, and a Chernoff bound for the very unlikely ones.
-/

noncomputable section
namespace EarlyWarning.Failure
open Finset

/-! ## The weight -/

/-- The numbers of errors that raise, keep and lower the weight `w`. -/
def weightOdds (w : ℕ) : Odds := ⟨(n - w) * (q - 1), n - w + w * (q - 1), w⟩

/-- The distribution of `t` minus the weight, up to 10. -/
def deficitTable : List ℕ := counterTable (fun v d => weightOdds (v - d)) (n * q) 10 t

theorem below_deficitTable : Below deficitTable ((χ t).map fun e => t - #(supp e)) := by
  rw [deficitTable]
  refine below_counterTable (by norm_num [n_eq, q_eq]) (fun v => (χ v).map fun e => v - #(supp e)) (by simp) (fun v ψ => ?_) _ _
  simp only [χ_succ, Law.ex_map, Law.ex_bind]
  rw [Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun e he => ?_
  rw [Nat.cast_mul, ex_weight_add_error e (fun w => ψ (v + 1 - w)) rfl]
  have le_v := card_supp_le he
  have le_n := card_supp_le_n e
  generalize #(supp e) = w at le_v le_n ⊢
  have lowered : (w : ℝ) * ψ (v + 1 - (w - 1)) = w * ψ (v - w + 2) := by
    rcases w.eq_zero_or_pos with rfl | pos
    · simp
    · rw [show v + 1 - (w - 1) = v - w + 2 by omega]
  rw [lowered, Nat.sub_sub_self le_v, Nat.add_sub_add_right, Nat.sub_add_comm le_v, Odds.next, weightOdds]
  push_cast [Nat.cast_sub le_n, Nat.cast_sub (NeZero.one_le : 1 ≤ q)]
  rfl

theorem ex_pow_weight_le {v : ℕ} (le : v ≤ 384) : ((χ v).ex fun e => (1 / 16 : ℝ) ^ #(supp e)) ≤ 0.0682 ^ v := by
  induction v with
  | zero => simp [card_supp]
  | succ v ih =>
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)).trans_eq (pow_succ ..).symm)
    simp only [χ_succ, Law.ex_map, Law.ex_bind]
    rw [Law.ex_comm, ← Law.ex_mul_const]
    refine Law.ex_mono_support _ fun e he => le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n * q by norm_num [n_eq, q_eq])
    rw [ex_weight_add_error e (fun w => (1 / 16 : ℝ) ^ w) rfl]
    have light : (#(supp e) : ℝ) ≤ 384 := by exact_mod_cast (card_supp_le he).trans (by omega : v ≤ 384)
    generalize #(supp e) = w at light ⊢
    have lowered : w * (1 / 16 : ℝ) ^ (w - 1) = 16 * w * (1 / 16) ^ w := by
      cases w
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    have pos : (0 : ℝ) ≤ (1 / 16) ^ w := by positivity
    rw [lowered, pow_succ, n_eq, q_eq]
    generalize (1 / 16 : ℝ) ^ w = x at pos ⊢
    push_cast
    linarith [mul_le_mul_of_nonneg_right light pos]

/-- The weight is almost never much below `t`. -/
theorem pr_light_le : ((χ t).pr fun e => #(supp e) ≤ 350) ≤ 1 / 2 ^ 80 := by
  rw [t_eq]
  calc ((χ 384).pr fun e => #(supp e) ≤ 350)
    _ ≤ (χ 384).pr fun e => (1 / 16 : ℝ) ^ 350 ≤ (1 / 16) ^ #(supp e) :=
      Law.pr_mono _ fun _ => pow_le_pow_of_le_one (by norm_num) (by norm_num)
    _ ≤ 0.0682 ^ 384 / (1 / 16 : ℝ) ^ 350 :=
      have pos (w : ℕ) : (0 : ℝ) < (1 / 16) ^ w := by positivity
      (Law.pr_ge_le _ (fun _ => (pos _).le) (pos 350)).trans (div_le_div_of_nonneg_right (ex_pow_weight_le le_rfl) (pos 350).le)
    _ ≤ 1 / 2 ^ 80 := by numerical

/-! ## The overlap -/

/-- The hypergeometric probabilities, each computed from the one before. -/
def overlapMass (m m' : ℕ) : ℕ → ℕ
  | 0 => scale * (n - m).descFactorial m' / n.descFactorial m'
  | o + 1 => overlapMass m m' o * ((m - o) * (m' - o)) / ((o + 1) * (n - m - m' + o + 1))

theorem overlapMass_le {S T : Finset Position} (fit : #S + #T ≤ n) (o : ℕ) :
    (overlapMass #S #T o : ℝ) ≤ scale * (overlap S T).mass o := by
  have mass {o : ℕ} := card_position_eq ▸ mass_overlap S T (o := o)
  generalize #S = m, #T = m', overlap S T = μ at fit mass ⊢
  induction o with
  | zero =>
    rw [overlapMass]
    refine Nat.cast_div_le.trans_eq ?_
    rw [mass m'.zero_le, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 m'.factorial_ne_zero)]
    simp
  | succ o ih =>
    rw [overlapMass]
    rcases le_or_gt m' o with beyond | within
    · simpa [Nat.sub_eq_zero_of_le beyond] using mul_nonneg (Nat.cast_nonneg scale) (μ.mass_nonneg (o + 1))
    have ratio : m.choose o * (n - m).choose (m' - o) * ((m - o) * (m' - o)) =
        m.choose (o + 1) * (n - m).choose (m' - (o + 1)) * ((o + 1) * (n - m - m' + o + 1)) := by
      rw [mul_mul_mul_comm, mul_mul_mul_comm (m.choose (o + 1)), Nat.choose_succ_right_eq,
        show m' - o = m' - (o + 1) + 1 by omega, Nat.choose_succ_right_eq,
        show n - m - (m' - (o + 1)) = n - m - m' + o + 1 by omega]
    have pos : 0 < (o + 1) * (n - m - m' + o + 1) := Nat.mul_pos o.succ_pos (Nat.succ_pos _)
    generalize (m - o) * (m' - o) = a, (o + 1) * (n - m - m' + o + 1) = b at ratio pos ⊢
    refine Nat.cast_div_le.trans ((div_le_iff₀ (Nat.cast_pos.2 pos)).2 ?_)
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right ih a.cast_nonneg).trans_eq ?_
    have ratio := congrArg (Nat.cast : ℕ → ℝ) ratio
    push_cast at ratio
    rw [mass within.le, mass within]
    linear_combination (scale / n.choose m' : ℝ) * ratio

/-- The distribution of the overlap, up to 14. -/
def overlapTable (m m' : ℕ) : List ℕ := (List.range' 0 15).map (overlapMass m m')

theorem below_overlapTable {S T : Finset Position} (fit : #S + #T ≤ n) : Below (overlapTable #S #T) (overlap S T) := by
  rw [overlapTable]
  exact below_of_le_mass (overlapMass_le fit) 15

/-- An overlap of six times the mean or more is exponentially unlikely. -/
theorem pr_large_overlap_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S T : Finset ι} {o : ℕ}
    (large : 6 * (#T * #S) ≤ o * Fintype.card ι) : (overlap S T).pr (o ≤ ·) ≤ 1 / 2 ^ o := by
  have some : ((univ : Finset ι).powersetCard #T).Nonempty := powersetCard_nonempty.2 (card_le_univ T)
  have chernoff := (subPoisson_subset_count some (· ∈ S)).six_times (t := o) (by
    rw [pr_unif_mem, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast large) o.cast_nonneg
  rw [← law_perm_image, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div] at chernoff
  simpa only [overlap, pr_law, filter_mem_eq_inter, inter_comm S, Nat.cast_le] using chernoff

end EarlyWarning.Failure
