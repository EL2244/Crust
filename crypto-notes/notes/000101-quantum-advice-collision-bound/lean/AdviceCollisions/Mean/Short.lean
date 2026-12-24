import AdviceCollisions.Mean.Dial
import AdviceCollisions.Mean.Expansion
import AdviceCollisions.Mean.ExpSeries

/-!
# The size of a short computation (Lemma 6.12)

After `t` queries the state is a sum of `2 ^ O(t ℓ)` terms, each a character that involves at most `t` positions. Such a character
has size `exp O(t)` as long as a cluster is unlikely to contain many of its positions, which is true up to `|θ| ≈ 1 / √t`.
-/

noncomputable section
namespace AdviceCollisions
open Finset ComplexConjugate Shared.Quantum CollisionMemory CollisionMemory.Surroundings
variable {X Γ Kind E : Type} [DecidableEq X]

theorem norm_pairExponent_le {β α : ℂ} {r : ℝ} {t : ℕ} {A' A : Finset X} (hβ : ‖β‖ ≤ r) (hα : ‖α‖ ≤ r) (hA' : A'.card ≤ t)
    (hA : A.card ≤ t) : ‖pairExponent β α A' A‖ ≤ 4 * t * Real.exp (r * r * t) ^ 3 := by
  have count {n : ℕ} (h : n ≤ t) : ‖(n : ℂ)‖ ≤ t := by rwa [Complex.norm_natCast, Nat.cast_le]
  have mean {x : ℂ} {B : Finset X} (hx : ‖x‖ ≤ r) (h : B.card ≤ t) : ‖meanExponent x B‖ ≤ t * Real.exp (r * r * t) :=
    norm_expSlope_le (by rw [sq]; exact norm_mul_le_of_le hx hx) ((norm_neg _).trans_le (count h))
  have left : ‖-(β * A'.card)‖ ≤ r * t := (norm_neg _).trans_le (norm_mul_le_of_le hβ (count hA'))
  have right : ‖-(α * A.card)‖ ≤ r * t := (norm_neg _).trans_le (norm_mul_le_of_le hα (count hA))
  have linked : ‖link β α A' A‖ ≤ _ := norm_add_le_of_le
    (norm_mul_le_of_le
      ((Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.2 (norm_add_le_of_le (norm_mul_le_of_le hβ left) (norm_mul_le_of_le hα right))))
      (norm_expSlope_le (norm_mul_le_of_le hβ hα) (count ((card_le_card inter_subset_right).trans hA))))
    (norm_mul_le_of_le (norm_expSlope_le hβ left) (norm_expSlope_le hα right))
  refine (norm_add_le_of_le (norm_add_le_of_le (mean hβ hA') (mean hα hA)) linked).trans ?_
  rw [Real.exp_add, ← mul_assoc r r]
  have le_exp := Real.add_one_le_exp (r * r * t)
  have one_le := Real.one_le_exp (mul_nonneg (mul_self_nonneg r) t.cast_nonneg)
  generalize Real.exp (r * r * t) = e at le_exp one_le
  have nonneg : 0 ≤ t * e ^ 2 := by positivity
  linarith only [nonneg, mul_le_mul_of_nonneg_right le_exp nonneg,
    mul_le_mul_of_nonneg_left (le_self_pow₀ one_le three_ne_zero) t.cast_nonneg]

namespace Mixture
variable [Fintype X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype Kind] [Fintype E] (p : Mixture Γ Kind) {c : Clusters Γ}
  {t D : ℕ} {θ : ℂ}

/-- The inner product of two characters that involve at most `t` positions each. -/
theorem norm_pairKernel_le (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) (small : ‖θ‖ ^ 2 * t ≤ 1 / 16) {a' a : X → Γ}
    (ha' : ∀ y, (exposed a' y).card ≤ t) (ha : ∀ y, (exposed a y).card ≤ t) :
    ‖p.pairKernel c (conj θ) θ a' a‖ ≤ Real.exp (16 * t) := by
  have prior : ‖(c.prior (a' ⊓ a) : ℂ)‖ ≤ 1 :=
    (Complex.norm_of_nonneg (prod_nonneg fun _ _ => Law.pr_nonneg _ _)).trans_le
      (prod_le_one₀ (fun _ _ => Law.pr_nonneg _ _) fun _ _ => Law.pr_le_one _ _)
  have each (z : Γ × Kind) : ‖pairExponent (p.scale z * conj θ) (p.scale z * θ) (exposed a' z.1) (exposed a z.1)‖ ≤
      4 * t * Real.exp (p.scale z ^ 2 / 5) := by
    have scale := (Complex.norm_of_nonneg (p.scale_pos z).le).le
    refine (norm_pairExponent_le (norm_mul_le_of_le scale (Complex.norm_conj θ).le) (norm_mul_le_of_le scale le_rfl) (ha' z.1)
      (ha z.1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left small (sq_nonneg (p.scale z)), sq_nonneg (p.scale z)]
  refine (norm_mul_le_of_le prior ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))).trans_eq (one_mul _)
  refine (norm_sum_le_of_le _ fun z _ => norm_mul_le_of_le (Complex.norm_of_nonneg (p.rate_nonneg c z)).le (each z)).trans ?_
  simp only [mul_left_comm (p.rate c _), ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (p.sum_rate_mul_exp_le rates) t.cast_nonneg]

/-- **A count of terms bounds the size,** whatever the memory is. -/
theorem size_le_of_short (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) {G : (X → Γ) → Ket E} (state : QueryState t D G)
    (small : ‖θ‖ ^ 2 * t ≤ 1 / 16) :
    (p.dial X c).size G θ ≤ (1 + 2 * Fintype.card X * Fintype.card Γ) ^ t * Real.exp (8 * t) := by
  have expand : (p.dial X c).overlap G G (conj θ) θ =
      ∑ a', ∑ a, braket (hatKet G a') (hatKet G a) * p.pairKernel c (conj θ) θ a' a := by
    simp only [Dial.overlap, pair_eq, hat_star, braket_def, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  have term (a' a : X → Γ) : ‖braket (hatKet G a') (hatKet G a) * p.pairKernel c (conj θ) θ a' a‖ ≤
      ‖hatKet G a'‖₂ * ‖hatKet G a‖₂ * Real.exp (16 * t) := by
    by_cases absent' : hatKet G a' = 0
    · simp [absent']
    by_cases absent : hatKet G a = 0
    · simp [absent]
    exact norm_mul_le_of_le (norm_braket_le _ _)
      (p.norm_pairKernel_le rates small (card_exposed_le state absent') (card_exposed_le state absent))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_norm_hatKet_le state) (Real.exp_pos _).le)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (sum_nonneg fun _ _ => norm₂_nonneg _) (Real.exp_pos _).le, (Complex.re_le_norm _).trans ?_⟩
  rw [expand, sq, mul_mul_mul_comm, ← Real.exp_add, sum_mul_sum, show (8 * t + 8 * t : ℝ) = 16 * t by ring]
  simp only [sum_mul]
  exact norm_sum_le_of_le _ fun a' _ => norm_sum_le_of_le _ fun a _ => term a' a

end Mixture
end AdviceCollisions
