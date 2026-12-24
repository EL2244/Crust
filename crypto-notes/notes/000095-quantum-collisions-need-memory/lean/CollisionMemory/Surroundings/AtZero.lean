import CollisionMemory.Surroundings.Contraction
import CollisionMemory.Surroundings.TinySettings

/-!
# The surroundings at the setting zero

This is Step 1 of Lemma 6.10. The squared norm of `G'[0] *_θ G[0]` is an exponential series in `|θ|²`. Its term of order `k`
counts `k` clusters that are shared by the two states, and involves `k` differences of each. The bound on the moments turns
the series into `exp (3 Δ² |θ|²)`.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset Shared.Quantum ComplexConjugate
variable {X Γ L O E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Fintype L] [Fintype O] [Fintype E]

omit [Fintype Γ] in
theorem sensitivity_nonneg (k : ℕ) (y : Fin k → Γ) (G : (X → Γ) → Ket E) (g : X → Γ) : 0 ≤ sensitivity k y G g := by
  induction k generalizing G with
  | zero => exact normSq_nonneg _
  | succ k ih => exact sum_nonneg fun _ _ => ih _ _

/-- The pairings of four characters by a cluster with the value `y`. -/
def pairingsAt (y : Γ) (a : Two X Γ × Two X Γ) : ℂ :=
  pairings (exposed a.2.1 y) (exposed a.2.2 y) (exposed a.1.1 y) (exposed a.1.2 y)

variable (G₁ : (X → Γ) → Ket (O × E)) (G₂ : (X → Γ) → Ket (L × E)) (G₃ : (X → Γ) → Ket (O × E))
  (G₄ : (X → Γ) → Ket (L × E))

/-- A pairing takes one difference of each state. -/
theorem coefficient_mul_pairingsAt (y : Γ) (a : Two X Γ × Two X Γ) :
    coefficient G₁ G₂ G₃ G₄ a * pairingsAt y a =
      ∑ i, ∑ j, coefficient (difference i y G₁) (difference i y G₂) (difference j y G₃) (difference j y G₄) a +
      ∑ i, ∑ j, coefficient (difference i y G₁) (difference j y G₂) (difference i y G₃) (difference j y G₄) a +
      ∑ i, ∑ j, coefficient (difference i y G₁) (difference j y G₂) (difference j y G₃) (difference i y G₄) a := by
  simp only [pairingsAt, pairings, card_eq_sum_indicator, sum_mul_sum]
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [coefficient, productHat, hatKet_difference, contract_smul, braket_smul_left, braket_smul_right, Complex.star_def,
    map_mul, map_neg, conj_indicator, indicator_inter]
  ring

/-- The term of order `k`, at a fixed input and fixed values. -/
theorem norm_sum_pairings_le (k : ℕ) (y : Fin k → Γ) (g : X → Γ) :
    ‖∑ a, coefficient G₁ G₂ G₃ G₄ a * ((∏ i, pairingsAt (y i) a) * character (meet a) g)‖ ≤
      3 ^ k * (√(sensitivity k y G₁ g) * √(sensitivity k y G₂ g) * (√(sensitivity k y G₃ g) * √(sensitivity k y G₄ g))) := by
  induction k generalizing G₁ G₂ G₃ G₄ with
  | zero => simpa only [univ_eq_empty, prod_empty, one_mul, pow_zero, sensitivity] using norm_sum_coefficient_le G₁ G₂ G₃ G₄ g
  | succ k ih =>
    -- The Cauchy–Schwarz inequality over each of the two positions.
    have pairing {t : X → X → Two X Γ × Two X Γ → ℂ} {w : Two X Γ × Two X Γ → ℂ} {E₁ E₂ E₃ E₄ : Type} [Fintype E₁] [Fintype E₂]
        [Fintype E₃] [Fintype E₄] (H₁ : (X → Γ) → Ket E₁) (H₂ : (X → Γ) → Ket E₂) (H₃ : (X → Γ) → Ket E₃) (H₄ : (X → Γ) → Ket E₄)
        (h : ∀ i j, ‖∑ a, t i j a * w a‖ ≤ 3 ^ k *
          (√(sensitivity k (Fin.tail y) (difference i (y 0) H₁) g) * √(sensitivity k (Fin.tail y) (difference i (y 0) H₂) g) *
          (√(sensitivity k (Fin.tail y) (difference j (y 0) H₃) g) * √(sensitivity k (Fin.tail y) (difference j (y 0) H₄) g)))) :
        ‖∑ a, (∑ i, ∑ j, t i j a) * w a‖ ≤ 3 ^ k * (√(sensitivity (k + 1) y H₁ g) * √(sensitivity (k + 1) y H₂ g) *
          (√(sensitivity (k + 1) y H₃ g) * √(sensitivity (k + 1) y H₄ g))) := by
      have swap : ∑ a, (∑ i, ∑ j, t i j a) * w a = ∑ i, ∑ j, ∑ a, t i j a * w a := by
        simp only [sum_mul]
        exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
      rw [swap]
      refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => h i j).trans ?_
      simp only [← mul_sum]
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.sum_sqrt_mul_sqrt_le _ (fun _ => sensitivity_nonneg _ _ _ _) fun _ => sensitivity_nonneg _ _ _ _)
        (Real.sum_sqrt_mul_sqrt_le _ (fun _ => sensitivity_nonneg _ _ _ _) fun _ => sensitivity_nonneg _ _ _ _)
        (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    have split (a : Two X Γ × Two X Γ) : coefficient G₁ G₂ G₃ G₄ a * ((∏ i, pairingsAt (y i) a) * character (meet a) g) =
        coefficient G₁ G₂ G₃ G₄ a * pairingsAt (y 0) a * ((∏ i, pairingsAt (Fin.tail y i) a) * character (meet a) g) := by
      simp only [Fin.prod_univ_succ, Fin.tail, mul_assoc]
    simp only [split, coefficient_mul_pairingsAt, add_mul, sum_add_distrib]
    refine (norm_add_le_of_le (norm_add_le_of_le (pairing G₁ G₂ G₃ G₄ fun i j => ih _ _ _ _ _)
      (pairing G₁ G₃ G₂ G₄ fun i j => (ih _ _ _ _ _).trans_eq ?_))
      (pairing G₁ G₄ G₂ G₃ fun i j => (ih _ _ _ _ _).trans_eq ?_)).trans_eq ?_ <;> ring

variable [Nonempty Γ] {c : Clusters Γ} {Δ B₁ B₂ B₃ B₄ : ℝ} {G₁ G₂ G₃ G₄}

/-- The inequality of the arithmetic and geometric means, with weights. -/
theorem prod_sqrt_le {s₁ s₂ s₃ s₄ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (h₃ : 0 ≤ s₃) (h₄ : 0 ≤ s₄) (p₁ : 0 < B₁) (p₂ : 0 < B₂)
    (p₃ : 0 < B₃) (p₄ : 0 < B₄) : √s₁ * √s₂ * (√s₃ * √s₄) ≤
      B₁ * B₂ * B₃ * B₄ / 4 * (s₁ ^ 2 / B₁ ^ 4 + s₂ ^ 2 / B₂ ^ 4 + s₃ ^ 2 / B₃ ^ 4 + s₄ ^ 2 / B₄ ^ 4) := by
  have means (a b c d : ℝ) : 4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
    linarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]
  have fourth {s : ℝ} (h : 0 ≤ s) (B : ℝ) : s ^ 2 / B ^ 4 = (√s / B) ^ 4 := by
    rw [div_pow, show √s ^ 4 = (√s ^ 2) ^ 2 by ring, Real.sq_sqrt h]
  rw [fourth h₁, fourth h₂, fourth h₃, fourth h₄]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (means _ _ _ _) (by positivity))
  field_simp

/-- The term of order `k`, on average. -/
theorem norm_term_le (m₁ : c.HasMoments Δ B₁ G₁) (m₂ : c.HasMoments Δ B₂ G₂) (m₃ : c.HasMoments Δ B₃ G₃)
    (m₄ : c.HasMoments Δ B₄ G₄) (p₁ : 0 < B₁) (p₂ : 0 < B₂) (p₃ : 0 < B₃) (p₄ : 0 < B₄) (k : ℕ) :
    ‖∑ a, coefficient G₁ G₂ G₃ G₄ a * ((∑ g, character (meet a) g) / Fintype.card (X → Γ)) *
      (∑ y, c.rate y * pairingsAt y a) ^ k‖ ≤ B₁ * B₂ * B₃ * B₄ * (3 * Δ ^ 2) ^ k := by
  have weight (y : Fin k → Γ) : 0 ≤ ∏ i, c.rate (y i) := prod_nonneg fun _ _ => c.rate_nonneg _
  have moment {E : Type} [Fintype E] {G : (X → Γ) → Ket E} {B : ℝ} (m : c.HasMoments Δ B G) (p : 0 < B) :=
    (div_le_iff₀' (pow_pos p 4)).2 (m k)
  calc _ = ‖∑ y : Fin k → Γ, ((∏ i, c.rate (y i) : ℝ) : ℂ) * ((∑ g, ∑ a, coefficient G₁ G₂ G₃ G₄ a *
          ((∏ i, pairingsAt (y i) a) * character (meet a) g)) / Fintype.card (X → Γ))‖ := by
        simp only [Fintype.sum_pow, sum_div, mul_sum, sum_mul, prod_mul_distrib, Complex.ofReal_prod]
        refine congrArg _ (sum_comm.trans (sum_congr rfl fun y _ => sum_comm.trans
          (sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_)))
        ring
    _ ≤ ∑ y : Fin k → Γ, (∏ i, c.rate (y i)) * (unif (X → Γ)).ex fun g => 3 ^ k * (B₁ * B₂ * B₃ * B₄ / 4 *
          (sensitivity k y G₁ g ^ 2 / B₁ ^ 4 + sensitivity k y G₂ g ^ 2 / B₂ ^ 4 + sensitivity k y G₃ g ^ 2 / B₃ ^ 4 +
            sensitivity k y G₄ g ^ 2 / B₄ ^ 4)) := by
        refine norm_sum_le_of_le _ fun y _ => ?_
        rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_of_nonneg (weight y), ex_unif]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun g _ => ?_)
          (Nat.cast_nonneg _)) (weight y)
        exact (norm_sum_pairings_le G₁ G₂ G₃ G₄ k y g).trans (mul_le_mul_of_nonneg_left (prod_sqrt_le
          (sensitivity_nonneg ..) (sensitivity_nonneg ..) (sensitivity_nonneg ..) (sensitivity_nonneg ..) p₁ p₂ p₃ p₄)
          (by positivity))
    _ ≤ 3 ^ k * (B₁ * B₂ * B₃ * B₄ / 4) * (Δ ^ (2 * k) + Δ ^ (2 * k) + Δ ^ (2 * k) + Δ ^ (2 * k)) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (add_le_add (moment m₁ p₁) (moment m₂ p₂)) (moment m₃ p₃)) (moment m₄ p₄)) (by positivity))
        simp only [Law.ex_const_mul, Law.ex_add, Law.ex_div_const, sum_div, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [mul_pow, pow_mul]; ring

/-- **The surroundings at the setting zero.** -/
theorem norm_at_zero_le (m₁ : c.HasMoments Δ B₁ G₁) (m₂ : c.HasMoments Δ B₂ G₂) (m₃ : c.HasMoments Δ B₃ G₃)
    (m₄ : c.HasMoments Δ B₄ G₄) (p₁ : 0 < B₁) (p₂ : 0 < B₂) (p₃ : 0 < B₃) (p₄ : 0 < B₄) (z : ℂ) :
    ‖∑ a, coefficient G₁ G₂ G₃ G₄ a * ((∑ g, character (meet a) g) / Fintype.card (X → Γ)) *
      Complex.exp (z * ∑ y, c.rate y * pairingsAt y a)‖ ≤ B₁ * B₂ * B₃ * B₄ * Real.exp (3 * Δ ^ 2 * ‖z‖) := by
  have series {Q : Type} [Fintype Q] (t x : Q → ℂ) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
      (h : ∀ k : ℕ, ‖∑ a, t a * x a ^ k‖ ≤ C * r ^ k) : ‖∑ a, t a * Complex.exp (z * x a)‖ ≤ C * Real.exp (r * ‖z‖) := by
    refine le_of_tendsto' (tendsto_finsetSum univ fun a _ => (tendsto_exp_series (z * x a)).const_mul (t a)).norm fun n => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) n) hC)
    simp only [mul_sum]
    rw [sum_comm]
    refine norm_sum_le_of_le _ fun k _ => ?_
    calc _ = ‖(∑ a, t a * x a ^ k) * (z ^ k / k.factorial)‖ := by
          rw [sum_mul]
          exact congrArg _ (sum_congr rfl fun _ _ => by rw [mul_pow]; ring)
      _ ≤ C * r ^ k * (‖z‖ ^ k / k.factorial) := by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (h k) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  exact series _ _ (by positivity) (by positivity) (norm_term_le m₁ m₂ m₃ m₄ p₁ p₂ p₃ p₄)

end CollisionMemory.Surroundings
