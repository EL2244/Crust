import PRFDepth.Score.Definition
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
/-!
# One lie makes up for `ρ` lies, and no more (Lemma 5.2)

A weight of `2 ^ (-v)` is a *cost* of `v` bits. Working backward from the output, each round divides the cost of a random
string by at most `ρ`, which is the number of bits that a lie wins back for each bit that it costs. The paper keeps costs
integral. With real costs its case distinction becomes the inequality `min 1 x ≤ x ^ (1 / ρ)`, and nothing is lost to
rounding.
-/
noncomputable section
namespace PRFDepth
open Finset

/-- The cap is below a root. -/
theorem min_one_le_root {b x ρ : ℝ} (hb : 1 ≤ b) (hρ : 1 ≤ ρ) : min 1 (b * 2 ^ x) ≤ b * (2 : ℝ) ^ (x / ρ) := by
  have pos : 0 < ρ := by linarith
  rcases le_total 0 x with hx | hx
  · exact (min_le_left ..).trans (one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow one_le_two (by positivity)))
  · refine (min_le_right ..).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by linarith))
    rw [le_div_iff₀ pos]
    nlinarith

variable {Q α Seed : Type} [DecidableEq Q] [DecidableEq α] [Fintype Seed] {R : Q → Type} [∀ q, Fintype (R q)]
  {π bits : Q → ℝ} {ρ η M : ℝ} {r w : ℕ} {allowed : Q → Prop} {ν : Law α}

/-- The answer to `p` has `bits p` bits. After a factor `η` has been set aside for the choice of the call, a lie about it
still costs `bits p / ρ` bits. -/
structure LiesAreCostly (R : Q → Type) [∀ q, Fintype (R q)] (π bits : Q → ℝ) (ρ η : ℝ) (allowed : Q → Prop) : Prop where
  penalty_nonneg : ∀ p, 0 ≤ π p
  one_le_ratio : 1 ≤ ρ
  reserve_nonneg : 0 ≤ η
  card : ∀ p, (Fintype.card (R p) : ℝ) = 2 ^ bits p
  costly : ∀ p, allowed p → π p * 2 ^ (bits p / ρ) ≤ η

/-- **One round divides the cost by at most `ρ`**, however many calls it has. -/
theorem ex_withLies_le (H : LiesAreCostly R π bits ρ η allowed) {calls : Finset Q} (ok : ∀ p ∈ calls, allowed p)
    {rest : α → (∀ q, R q) → ℝ} {b v : ℝ} (hb : 1 ≤ b) (later : ∀ h, ν.ex (rest · h) ≤ b * 2 ^ (-v)) (h : ∀ q, R q) :
    (ν.ex fun y => withLies π calls (rest y) h) ≤ (1 + η) ^ calls.card * (b * 2 ^ (-(v / ρ))) := by
  have pos : 0 ≤ b := by linarith
  rw [← prod_const, prod_one_add, sum_mul]
  simp only [withLies, ν.ex_sum, ν.ex_const_mul]
  refine sum_le_sum fun J hJ => ?_
  -- The free choice of the lies on `J` wins back their number of bits.
  have count : ((variants h J).card : ℝ) ≤ 2 ^ ∑ p ∈ J, bits p := by
    simp only [Real.rpow_sum_of_pos two_pos, ← H.card]
    exact_mod_cast card_variants_le
  have free : (ν.ex fun y => ∑ h' ∈ variants h J, rest y h') ≤ b * 2 ^ (∑ p ∈ J, bits p + -v) := by
    rw [ν.ex_sum, Real.rpow_add two_pos, mul_left_comm]
    refine (sum_le_sum fun h' _ => later h').trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count (by positivity)
  have capped := (le_min (ν.ex_le_const fun y => min_le_left 1 (∑ h' ∈ variants h J, rest y h'))
    ((ν.ex_mono fun _ => min_le_right ..).trans free)).trans (min_one_le_root hb H.one_le_ratio)
  calc _ ≤ (∏ p ∈ J, π p) * (b * 2 ^ ((∑ p ∈ J, bits p + -v) / ρ)) :=
        mul_le_mul_of_nonneg_left capped (prod_nonneg fun p _ => H.penalty_nonneg p)
    _ = (∏ p ∈ J, π p * 2 ^ (bits p / ρ)) * (b * 2 ^ (-(v / ρ))) := by
        rw [add_div, Real.rpow_add two_pos, sum_div, Real.rpow_sum_of_pos two_pos, prod_mul_distrib, neg_div]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun p _ => mul_nonneg (H.penalty_nonneg p) (by positivity))
        fun p hp => H.costly p (ok p (mem_powerset.1 hJ hp))) (by positivity)

/-- **Soundness of the weight.** A target of `M` random bits still costs `M / ρ ^ r` bits, `r` rounds before the end. -/
theorem ex_weight_le (H : LiesAreCostly R π bits ρ η allowed) (hM : 0 ≤ M) (random : ∀ y, ν.mass y ≤ 2 ^ (-M))
    {t : ParallelTree R α} (ht : t.Within r w allowed) :
    ∀ h, ν.ex (weight π · t h) ≤ (1 + η) ^ (r * w) * 2 ^ (-(M / ρ ^ r)) := by
  have base : 1 ≤ 1 + η := by linarith [H.reserve_nonneg]
  refine ht.induction (fun a r h => ?_) fun calls next r narrow ok ih h => ?_
  · calc _ = ν.mass a := (ν.pr_eq _).symm
      _ ≤ 2 ^ (-(M / ρ ^ r)) := (random a).trans <| Real.rpow_le_rpow_of_exponent_le one_le_two <|
          neg_le_neg (div_le_self hM (one_le_pow₀ H.one_le_ratio))
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ base)
  · refine (ex_withLies_le H ok (rest := fun y h => weight π y (next fun q => h q) h) (one_le_pow₀ base)
      (fun h => ih _ h) h).trans ?_
    rw [← mul_assoc, ← pow_add, div_div, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base (by rw [Nat.succ_mul]; omega)) (by positivity)

/-- **Soundness of the score.** -/
theorem ex_score_le (H : LiesAreCostly R π bits ρ η allowed) (hM : 0 ≤ M) (random : ∀ y, ν.mass y ≤ 2 ^ (-M))
    (few : 2 * (r * w : ℕ) * η ≤ 1) {tree : Seed → ParallelTree R α} (ht : ∀ x, (tree x).Within r w allowed)
    (h : ∀ q, R q) : ν.ex (score π tree · h) ≤ Fintype.card Seed * (2 * 2 ^ (-(M / ρ ^ r))) := by
  -- The choice of which calls to lie about gains at most a factor 2 in all.
  have two : (1 + η) ^ (r * w) ≤ 2 := (Real.one_add_pow_le_one_add_two_mul H.reserve_nonneg (by linarith)).trans (by linarith)
  calc _ ≤ ∑ x, ν.ex (weight π · (tree x) h) := (ν.ex_mono fun _ => min_le_right ..).trans_eq (ν.ex_sum ..)
    _ ≤ ∑ _x : Seed, 2 * (2 : ℝ) ^ (-(M / ρ ^ r)) := sum_le_sum fun x _ =>
        (ex_weight_le H hM random (ht x) h).trans (mul_le_mul_of_nonneg_right two (by positivity))
    _ = _ := by simp

end PRFDepth
