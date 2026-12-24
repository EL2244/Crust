import WhiteBox.Lattice.RunningTime

/-!
# The paper's parameters

With words of `⌈log₂ t⌉²` bits, the moduli are superpolynomial. So all the error terms of the earlier files are negligible.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography Filter Shared

/-- The sizes of Section 9.2. At `t = 0` we take `d = 1`, since a cipher has at least one table. -/
def sizes (t : ℕ) : Sizes where
  d := max 1 t
  b := wordLength t
  N := 2 * wordLength t * t + 2 * t
  d_pos := by omega
  b_pos := by unfold wordLength; omega

theorem psizes : PSizes enc sizes := by constructor <;> simp only [sizes, wordLength] <;> ptime

theorem negligible_div_two_pow {m : ℕ → ℕ} (hm : PTime enc m) : Negligible fun t => m t / 2 ^ (sizes t).b := by
  suffices one : Negligible fun t => 1 / 2 ^ (sizes t).b by
    simpa only [mul_one_div] using one.poly_mul (polyBounded_of_pbound hm.pbound)
  refine negligible_def.2 fun c => ?_
  filter_upwards [eventually_gt_atTop (2 ^ c)] with t large
  have bits := Nat.le_pow_clog one_lt_two t
  have long : c ≤ Nat.clog 2 t := (Nat.pow_le_pow_iff_right one_lt_two).1 (large.le.trans bits)
  have beats : t ^ c ≤ 2 ^ wordLength t := (Nat.pow_le_pow_left bits c).trans <| by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (le_max_of_le_right ((Nat.mul_le_mul_left _ long).trans (sq _).ge))
  have pos : 0 < t := (Nat.zero_le _).trans_lt large
  rw [abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast beats)

theorem negligible_slack : Negligible fun t => (sizes t).slack := negligible_div_two_pow (by have := psizes; ptime)

theorem negligible_addressBias : Negligible fun t => (sizes t).addressBias := by
  refine (Negligible.inv_two_pow.add (negligible_slack.poly_mul (.const 3))).of_le ?_
  filter_upwards [eventually_ge_atTop 1] with t pos
  exact (abs_of_nonneg (Law.ex_nonneg _ _ fun _ => statDist_nonneg ..)).trans_le
    (addressBias_le (le_of_eq (by simp only [sizes, max_eq_right pos]; ring)))

/-- The solver that is made from an efficient adversary is efficient. -/
theorem adversary_solver {σ : ℕ → Sizes} (hσ : PSizes enc σ) (le : ∀ t, t ≤ (σ t).d) {s : Setting}
    {A : ∀ t, View (σ t) → Law (Key (σ t).params)} (hA : s.Adversary A) :
    s.Adversary fun t => onDigits (le t) (solver (fairChoices _) (A t)) := by
  have := hσ.params
  have length := (BTime.const 2).clog (btime_Q hσ)
  replace hA := Sample.of_adversary hA
  refine Sample.adversary ?_
  exact sample_solver (hσ.pull _ ptree_ext) (fun x => le x.1) (hA.pull _ (ptree_ext.ext_map fun t => View (σ t)))
    (by ptime) PTime.var

/-- So under LWE it almost never succeeds. -/
theorem negligible_solver {s : Setting} {χ : ℕ → Law ℤ} (hard : SearchLWE s χ)
    {A : ∀ t, View (sizes t) → Law (Key (sizes t).params)} (hA : s.Adversary A) :
    Negligible fun t => success (solver (fairChoices _) (A t)) ((sizes t).lwe (χ t)).planted := by
  refine negligible_def.2 fun c => ?_
  filter_upwards [hard c _ (adversary_solver psizes (le_max_right 1) hA), eventually_ge_atTop 1] with t small pos
  exact (abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)).trans_le
    ((success_le_onDigits _ (max_eq_right pos) _ _).trans small)

end WhiteBox.Lattice
