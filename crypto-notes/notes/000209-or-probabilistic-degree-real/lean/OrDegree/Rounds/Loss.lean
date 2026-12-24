import OrDegree.Growth
import OrDegree.Rounds.Unions
import OrDegree.Rounds.Lifetimes
import Shared.Probability.Concentration.Jensen
import Shared.LinearAlgebra.Sums

/-!
# Section 5.3: the growth of the unions

In step `b` there are `O(κ b)` admissible unions, each of degree `O(κ b)`, and the freed variables have density `θᵇ`. By the
growth lemma the expected loss falls geometrically with `b`, so the total loss is `O(κ)`, whatever the degree of the
polynomial.
-/

noncomputable section

namespace OrDegree

open Finset Real

variable {ι : Type} [Fintype ι] {𝓑 : Finset (Set (ι → Bool))}

/-! ## The growth lemma for several supports at once -/

/-- The largest factor by which a set in `𝓑` grows when the coordinates in `R` are freed, or `1` if `𝓑` is empty. -/
def maxGrowth (𝓑 : Finset (Set (ι → Bool))) (R : Finset ι) : ℝ := 𝓑.fold max 1 fun B => μ (cylinder B R) / μ B

theorem maxGrowth_pos (𝓑 : Finset (Set (ι → Bool))) (R : Finset ι) : 0 < maxGrowth 𝓑 R :=
  (lt_fold_max _).2 (.inl one_pos)

theorem μ_cylinder_le_maxGrowth {B : Set (ι → Bool)} (hB : B ∈ 𝓑) (ne : B.Nonempty) (R : Finset ι) :
    μ (cylinder B R) ≤ maxGrowth 𝓑 R * μ B :=
  (div_le_iff₀ (μ_pos ne)).1 ((le_fold_max _).2 (.inr ⟨B, hB, le_rfl⟩))

theorem maxGrowth_le_sum (ne : ∀ B ∈ 𝓑, B.Nonempty) (R : Finset ι) :
    maxGrowth 𝓑 R ≤ 1 + ∑ B ∈ 𝓑, (μ (cylinder B R) / μ B - 1) := by
  have grows (B) (hB : B ∈ 𝓑) : 0 ≤ μ (cylinder B R) / μ B - 1 :=
    sub_nonneg.2 ((one_le_div (μ_pos (ne B hB))).2 (μ_mono (subset_cylinder B R)))
  exact (fold_max_le _).2 ⟨by linarith [sum_nonneg grows], fun B hB => by linarith [single_le_sum grows hB]⟩

theorem one_add_sq_le_exp {z : ℝ} (hz : 0 ≤ z) : 1 + z ^ 2 ≤ exp z := by
  refine le_trans ?_ (sum_le_exp_of_nonneg hz 4)
  norm_num [sum_range_succ, Nat.factorial]
  linarith [mul_nonneg hz (sq_nonneg (z - 3 / 2))]

variable [DecidableEq ι]

/-- Taking the worst of `M` supports raises the exponent `δ` of Lemma 2.1 by at most `√(M δ)`. Here `z` is any
upper bound on that root. -/
theorem ex_log_maxGrowth_le {k : ℕ} {η δ z : ℝ} {p : ι → ℝ} (h : ∀ B ∈ 𝓑, B.Nonempty ∧ IsSupport k B)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ i, p i ∈ Set.Icc 0 η) (hδ : 3 * k * η ^ (1 / 3 : ℝ) = δ) (hz : 0 ≤ z)
    (few : #𝓑 * δ ≤ z ^ 2) : ((independentSubset p).ex fun R => log (maxGrowth 𝓑 R)) ≤ δ + z := by
  refine (Law.jensen_log _ fun R _ => maxGrowth_pos 𝓑 R).trans ?_
  rw [log_le_iff_le_exp (Law.ex_pos _ (maxGrowth_pos 𝓑))]
  have one_le : 1 ≤ exp δ := one_le_exp (hδ ▸ mul_nonneg (by positivity) (rpow_nonneg hη.1 _))
  have tangent : exp δ - 1 ≤ δ * exp δ := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp (-δ)) (exp_pos δ).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  calc (independentSubset p).ex (maxGrowth 𝓑)
      ≤ (independentSubset p).ex fun R => 1 + ∑ B ∈ 𝓑, (μ (cylinder B R) / μ B - 1) :=
        Law.ex_mono _ (maxGrowth_le_sum fun B hB => (h B hB).1)
    _ ≤ exp δ + ∑ _B ∈ 𝓑, δ * exp δ := by
        simp only [Law.ex_add, Law.ex_sum, Law.ex_sub, Law.ex_div_const, Law.ex_const]
        refine add_le_add one_le (sum_le_sum fun B hB => tangent.trans' (sub_le_sub_right ?_ 1))
        rw [div_le_iff₀ (μ_pos (h B hB).1), ← hδ]
        exact ex_μ_cylinder_le (h B hB).2 hη hp
    _ = exp δ * (1 + #𝓑 * δ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ exp (δ + z) := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [one_add_sq_le_exp hz]) (exp_pos δ).le

/-! ## The loss in a round -/

/-- The loss `ln X_b` in step `b`: the largest growth of an admissible union along the variables of lifetime exactly `b`. -/
def loss (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (b : ℕ) : ℝ :=
  log (maxGrowth (admissibleUnions κ b Q (after b life)) {i | life i = b})

/-- The total loss `Y` in the steps `1, …, m`. -/
def totalLoss (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (m : ℕ) : ℝ := ∑ b ∈ Icc 1 m, loss κ Q life b

theorem totalLoss_nonneg (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (m : ℕ) : 0 ≤ totalLoss κ Q life m :=
  sum_nonneg fun _ _ => log_nonneg ((le_fold_max _).2 (.inl le_rfl))

theorem θ_pow_cube_root (b : ℕ) : (θ ^ b) ^ (1 / 3 : ℝ) = (1 / 256) ^ b := by
  rw [show θ = (1 / 256) ^ 3 by norm_num [θ], pow_right_comm, ← rpow_natCast _ 3, ← rpow_mul (by positivity)]
  norm_num

/-- The expected loss in step `b`. The number `4.25` is just above the paper's `√18`. -/
theorem ex_loss_le (κ : ℕ) (P : Multilinear ι) (m j : ℕ) {b : ℕ} (hb : 0 < b) :
    (((lifetime m).iid ι).ex fun life => loss κ (P.atRound life j) (after j life) b) ≤
      9 * κ * (b * (1 / 256) ^ b) + 4.25 * κ * (b * (1 / 16) ^ b) := by
  refine ex_lifetime_le hb (fun T later R => log (maxGrowth (admissibleUnions κ b (P.restrict T) later) R))
    fun T later p hp => ex_log_maxGrowth_le (k := 3 * (κ * b)) (fun B hB => ?_) (θ_pow_mem_Icc b) hp ?_
      (by positivity) ?_
  · obtain ⟨D, hD, rfl⟩ := mem_admissibleUnions.1 hB
    exact ⟨hD.nonempty, hD.low_degree⟩
  · rw [θ_pow_cube_root]
    push_cast
    ring
  · have few : (#(admissibleUnions κ b (P.restrict T) later) : ℝ) ≤ 2 * (κ * b) :=
      mod_cast card_admissibleUnions_le κ b _ later
    refine (mul_le_mul_of_nonneg_right few (by positivity)).trans ?_
    rw [show (1 / 256 : ℝ) = 1 / 16 * (1 / 16) by norm_num, mul_pow (1 / 16 : ℝ)]
    generalize (1 / 16 : ℝ) ^ b = q
    linarith [sq_nonneg (κ * b * q)]

/-- **Lemma 5.6**, averaged over `Tⱼ`. The expected total loss in any round is at most `0.34 κ`. -/
theorem ex_totalLoss_le (κ : ℕ) (P : Multilinear ι) (m j : ℕ) :
    (((lifetime m).iid ι).ex fun life => totalLoss κ (P.atRound life j) (after j life) m) ≤ 0.34 * κ :=
  calc _ ≤ ∑ b ∈ Icc 1 m, (9 * κ * (b * (1 / 256) ^ b) + 4.25 * κ * (b * (1 / 16) ^ b) : ℝ) := by
        simp only [totalLoss, Law.ex_sum]
        exact sum_le_sum fun b hb => ex_loss_le κ P m j (mem_Icc.1 hb).1
    _ ≤ 9 * κ * (1 / 256 / (1 - 1 / 256) ^ 2) + 4.25 * κ * (1 / 16 / (1 - 1 / 16) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        gcongr <;> exact sum_natCast_mul_pow_le (by norm_num) (by norm_num) _
    _ ≤ 0.34 * κ := by
        norm_num
        linarith [κ.cast_nonneg (α := ℝ)]

end OrDegree
