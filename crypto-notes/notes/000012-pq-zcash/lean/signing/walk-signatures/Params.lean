import CoverBound
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
open Finset
set_option linter.deprecated false
namespace Walk

def facQ (p r : ℚ) (w prev cur : ℕ) : ℚ :=
  p ^ min (cur - prev) w + if w < cur then (1 - p ^ min (cur - prev) w) * (r - 1) * p ^ w else 0
def bndQ (p : ℚ) (w : ℕ) (j : ℕ → ℕ) (K r : ℕ) : ℚ := r * ∏ l ∈ range K, facQ p r w (j l) (j (l+1))
/-- M^q times the bound; terms with r ≥ R use the trivial bound 1 -/
def tot (a M q w : ℕ) (j : ℕ → ℕ) (K R : ℕ) : ℚ :=
  ∑ r ∈ range (q + 1), ((q.descFactorial r / r.factorial * (M - 1) ^ (q - r) : ℕ) : ℚ)
    * if r < R then bndQ (a:ℚ)⁻¹ w j K r else 1

/-- same value, computed from the first R terms only (binomial theorem for the tail) -/
def tot' (a M q w : ℕ) (j : ℕ → ℕ) (K R : ℕ) : ℚ :=
  ((M ^ q : ℕ) : ℚ) - ∑ r ∈ range R, ((q.descFactorial r / r.factorial * (M - 1) ^ (q - r) : ℕ) : ℚ)
    * (1 - bndQ (a:ℚ)⁻¹ w j K r)

lemma tot_eq (a M q w j K R) (hM : 0 < M) (hR : R ≤ q + 1) : tot a M q w j K R = tot' a M q w j K R := by
  have e : M ^ q = ∑ r ∈ range (q + 1), q.descFactorial r / r.factorial * (M - 1) ^ (q - r) := by
    conv_lhs => rw [show M = 1 + (M - 1) by omega, add_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [← Nat.choose_eq_descFactorial_div_factorial]; simp [mul_comm]
  unfold tot tot'
  rw [e, Nat.cast_sum, ← sum_range_add_sum_Ico _ hR, ← sum_range_add_sum_Ico _ hR, add_sub_right_comm,
    ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    rw [if_pos (mem_range.1 hr)]; ring
  · refine sum_congr rfl fun r hr => ?_
    rw [if_neg (not_lt.2 (mem_Ico.1 hr).1), mul_one]

lemma bnd_cast (p : ℚ) (w j K r) : ((bndQ p w j K r : ℚ) : ℝ) = bnd p w j K r := by
  unfold bndQ bnd; push_cast
  congr 1; refine prod_congr rfl fun l _ => ?_
  unfold facQ fac; split_ifs <;> push_cast <;> rfl

open Classical in
/-- probability that q uniform (instance, digit string) pairs cover a fixed target -/
noncomputable def coverProb (a M q n w : ℕ) (j : ℕ → ℕ) (K : ℕ) (b : Fin M) (y : Fin n → Fin a) : ℝ :=
  ((univ.filter fun s : (Fin q → Fin M) × (Fin q → Fin n → Fin a) =>
      ∀ k ≤ K, ∃ i, s.1 i = b ∧ Match y w (j k) (s.2 i)).card : ℝ)
    / Fintype.card ((Fin q → Fin M) × (Fin q → Fin n → Fin a))

theorem certify (a M q n w : ℕ) [NeZero a] (j : ℕ → ℕ) (K R lam : ℕ) (h0 : j 0 = 0) (hm : Monotone j)
    (hK : j K ≤ n) (hR : R ≤ q + 1) (hc : tot' a M q w j K R * ((2 ^ lam : ℕ) : ℚ) ≤ ((M ^ q : ℕ) : ℚ)) (b y) :
    coverProb a M q n w j K b y ≤ 1 / 2 ^ lam := by
  have h := cover_bound_instances (ι := Fin q) w j h0 hm K hK b y
  have hM : (0:ℝ) < M := by exact_mod_cast b.pos
  have hc' : ((tot a M q w j K R : ℚ) : ℝ) * 2 ^ lam ≤ (M:ℝ) ^ q := by
    rw [← tot_eq _ _ _ _ _ _ _ b.pos hR] at hc
    have := (Rat.cast_le (K := ℝ)).2 hc
    push_cast at this; exact this
  unfold coverProb
  refine le_trans (by convert h) ?_
  simp only [Fintype.card_fin]
  have : ((tot a M q w j K R : ℚ) : ℝ) / (M:ℝ) ^ q ≤ 1 / 2 ^ lam := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hc'
  refine le_trans ?_ this
  unfold tot
  rw [Rat.cast_sum, sum_div]
  refine sum_le_sum fun r _ => ?_
  rw [← Nat.choose_eq_descFactorial_div_factorial, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, mul_div_right_comm _ (Rat.cast _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs
  · rw [bnd_cast]; push_cast; exact min_le_right _ _
  · push_cast; exact min_le_left _ _

/-- a=4, h=4 (M=256), w=4, L=84 rows (79 instance digits), q=2^12, no grinding: 2^-128 -/
theorem single_q12 (b y) : coverProb 4 256 4096 79 4 id 79 b y ≤ 1 / 2 ^ 128 :=
  certify _ _ _ _ _ _ _ 200 _ rfl monotone_id le_rfl (by decide +kernel) (by decide +kernel) b y

/-- a=3, h=6 (M=729), w=5, L=184 rows (177 instance digits), q=2^12: 2^-256 -/
theorem ternary_q12 (b y) : coverProb 3 729 4096 177 5 id 177 b y ≤ 1 / 2 ^ 256 :=
  certify _ _ _ _ _ _ _ 150 _ rfl monotone_id le_rfl (by decide +kernel) (by decide +kernel) b y

#print axioms single_q12
#print axioms ternary_q12
end Walk
