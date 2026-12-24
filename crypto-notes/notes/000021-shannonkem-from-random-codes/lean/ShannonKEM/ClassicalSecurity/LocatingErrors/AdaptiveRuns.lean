import ShannonKEM.Background.Powers
import ShannonKEM.Background.KeepTactic
/-!
# Adaptive runs on one matrix

The solver has a single matrix, and each of its runs depends on the outcomes of the earlier ones. For a
fixed state, the acceptance probability is close to an ideal one for most matrices. This file shows that
the same holds for a whole adaptive sequence of runs.

The proof follows the likelihood ratio `L y` of the matrix `y`, given the outcomes so far. Each run
moves it only a little further from 1 in mean square, so the outcomes say almost nothing about `y`.
-/
noncomputable section
namespace ShannonKEM.Search
variable {A Θ Y : Type} {prepare : A → Θ → A} {reward : A → A} {v η ι : ℚ}

/-- The mean of `φ` after `n` runs. Each run prepares the state with fresh coins. It then accepts with
the probability `p` of the new state, and in that case applies `reward`. -/
def meanAfterRuns (prepare : A → Θ → A) (reward : A → A) (p φ : A → ℚ) : ℕ → A → ℚ
  | 0, a => φ a
  | n + 1, a => avg fun θ =>
    p (prepare a θ) * meanAfterRuns prepare reward p φ n (reward (prepare a θ)) +
      (1 - p (prepare a θ)) * meanAfterRuns prepare reward p φ n (prepare a θ)

/-- What `n` runs lose by sharing one matrix, if each acceptance probability has the relative variance
`v`, apart from an error of mean `η`. The number `ι > 0` is free. -/
def sharedMatrixLoss (ι v η : ℚ) (n : ℕ) : ℚ := ι⁻¹ / 4 + ι * (n * (2 * v)) + n * η

/-- If one run multiplies the mean of a potential `f` by at most `k`, then `n` runs multiply it by at
most `k ^ n`. -/
theorem meanAfterRuns_le_pow {p f : A → ℚ} {k : ℚ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hk : 0 ≤ k)
    (oneRun : ∀ a, meanAfterRuns prepare reward p f 1 a ≤ k * f a) (n : ℕ) (a : A) :
    meanAfterRuns prepare reward p f n a ≤ k ^ n * f a := by
  induction n generalizing a with
  | zero => simp [meanAfterRuns]
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (oneRun a) (pow_nonneg hk n))
    simp only [meanAfterRuns, ← avg_mul]
    refine avg_le fun θ => ?_
    generalize prepare a θ = b
    linarith [mul_le_mul_of_nonneg_left (ih (reward b)) (hp b).1,
      mul_le_mul_of_nonneg_left (ih b) (sub_nonneg.2 (hp b).2)]

variable [Finite Θ] [Nonempty Θ] [Finite Y] [Nonempty Y]

theorem meanAfterRuns_range {p φ : A → ℚ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hφ : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) (n : ℕ) (a : A) :
    0 ≤ meanAfterRuns prepare reward p φ n a ∧ meanAfterRuns prepare reward p φ n a ≤ 1 := by
  induction n generalizing a with
  | zero => exact hφ a
  | succ n ih =>
    exact avg_01 fun θ =>
      convex_Icc (𝕜 := ℚ) (0 : ℚ) 1 (ih _) (ih _) (hp _).1 (sub_nonneg.2 (hp _).2) (add_sub_cancel _ _)

theorem meanAfterRuns_affine (p f g : A → ℚ) (c β : ℚ) (n : ℕ) (a : A) :
    meanAfterRuns prepare reward p (fun a => c * (1 - β * f a - g a)) n a =
      c * (1 - β * meanAfterRuns prepare reward p f n a - meanAfterRuns prepare reward p g n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have affine (x y : Θ → ℚ) :
        c * (1 - β * avg x - avg y) = avg fun θ => c * (1 - β * x θ - y θ) := by
      rw [avg_mul, avg_sub, avg_sub, avg_mul, avg_const]
    rw [meanAfterRuns, meanAfterRuns, meanAfterRuns, affine]
    exact avg_congr fun θ => by rw [ih, ih]; ring

/-- A weight that is close to 1 hardly lowers a mean. -/
theorem le_avg_weighted {L φ : Y → ℚ} (hι : 0 < ι) (hL : ∀ y, L y ≤ 1) (hφ : ∀ y, φ y ≤ 1) :
    avg φ - (ι⁻¹ / 4 + ι * meanSquareDeviation L 1) ≤ avg fun y => L y * φ y := by
  rw [meanSquareDeviation, ← avg_mul, ← avg_const (α := Y) (ι⁻¹ / 4), ← avg_add, ← avg_sub]
  refine avg_le fun y => ?_
  have square : ι⁻¹ / 4 * (1 - 2 * ι * (1 - L y)) ^ 2 =
      ι⁻¹ / 4 + ι * ((L y - 1) * (L y - 1)) - (1 - L y) := by
    field_simp
    ring
  have : 0 ≤ ι⁻¹ / 4 * (1 - 2 * ι * (1 - L y)) ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left (hφ y) (sub_nonneg.2 (hL y))]

/-- A run whose acceptance probability `r y` is close to `p` splits the likelihood ratio `L` into `L₁`
after an acceptance and `L₀` after a rejection. On average they are only `2 v` further from 1, and with
them the run may be replaced by an ideal one. -/
theorem split_likelihood {r L : Y → ℚ} {p : ℚ} (near : Close r p v η) (hp : 0 ≤ p ∧ p ≤ 1) (hv : 0 ≤ v)
    (hL : ∀ y, 0 ≤ L y ∧ L y ≤ 1) :
    ∃ L₁ L₀ : Y → ℚ, (∀ y, 0 ≤ L₁ y ∧ L₁ y ≤ 1) ∧ (∀ y, 0 ≤ L₀ y ∧ L₀ y ≤ 1) ∧
      p * meanSquareDeviation L₁ 1 + (1 - p) * meanSquareDeviation L₀ 1 ≤
        meanSquareDeviation L 1 + 2 * v ∧
      ∀ s₁ s₀ : Y → ℚ, (∀ y, 0 ≤ s₁ y ∧ s₁ y ≤ 1) → (∀ y, 0 ≤ s₀ y ∧ s₀ y ≤ 1) →
        p * (avg fun y => L₁ y * s₁ y) + (1 - p) * (avg fun y => L₀ y * s₀ y) - η ≤
          avg fun y => L y * (r y * s₁ y + (1 - r y) * s₀ y) := by
  obtain ⟨h, error, approx, variance₁, variance₀, small⟩ := near
  obtain ⟨L₁, range₁, below₁, moved₁⟩ := ratio hp.1 hv (fun y => (approx y).2.1) variance₁ hL
  obtain ⟨L₀, range₀, below₀, moved₀⟩ := ratio (h := fun y => 1 - h y) (sub_nonneg.2 hp.2) hv
    (fun y => sub_nonneg.2 (approx y).2.2) ((avg_congr fun y => by ring).trans_le variance₀) hL
  -- The terms of first order have opposite signs for the two outcomes.
  rw [avg_congr (g := fun y => -1 * (L y * (1 - L y) * (h y - p))) fun y => by ring, avg_mul] at moved₀
  refine ⟨L₁, L₀, range₁, range₀, by linarith, fun s₁ s₀ hs₁ hs₀ => ?_⟩
  refine (sub_le_sub_left small _).trans ?_
  simp only [← avg_mul, ← avg_sub, ← avg_add]
  refine avg_le fun y => ?_
  have stake : |L y * (s₁ y - s₀ y)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hL y).1]
    exact mul_le_one₀ (hL y).2 (abs_nonneg _)
      (abs_sub_le_of_nonneg_of_le (hs₁ y).1 (hs₁ y).2 (hs₀ y).1 (hs₀ y).2)
  have replaced : (h y - r y) * (L y * (s₁ y - s₀ y)) ≤ error y := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) stake).trans
      (abs_le.2 ⟨by linarith [(approx y).1.2], by linarith [(approx y).1.1]⟩)
  linarith [mul_le_mul_of_nonneg_left (below₁ y) (hs₁ y).1,
    mul_le_mul_of_nonneg_left (below₀ y) (hs₀ y).1]

/-- **Runs on one matrix are almost as good as ideal runs.** On the matrix `y` and in the state `a`, a run
accepts with probability `r y a`, and stopping is worth `φ y a`. Ideally these are `p a` and `c a`. -/
theorem ideal_runs_sub_loss_le {r φ : Y → A → ℚ} {p c : A → ℚ}
    (hr : ∀ y a, 0 ≤ r y a ∧ r y a ≤ 1) (hφ : ∀ y a, 0 ≤ φ y a ∧ φ y a ≤ 1)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (near : ∀ a, Close (fun y => r y a) (p a) v η)
    (hv : 0 ≤ v) (hι : 0 < ι) (atTheEnd : ∀ a, c a ≤ avg fun y => φ y a) (n : ℕ) (a : A) :
    meanAfterRuns prepare reward p c n a - sharedMatrixLoss ι v η n ≤
      avg fun y => meanAfterRuns prepare reward (r y) (φ y) n a := by
  suffices weighted : ∀ L : Y → ℚ, (∀ y, 0 ≤ L y ∧ L y ≤ 1) →
      meanAfterRuns prepare reward p c n a - (sharedMatrixLoss ι v η n + ι * meanSquareDeviation L 1) ≤
        avg fun y => L y * meanAfterRuns prepare reward (r y) (φ y) n a by
    simpa [meanSquareDeviation, avg_const] using weighted (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  induction n generalizing a with
  | zero =>
    intro L hL
    simp only [meanAfterRuns, sharedMatrixLoss, Nat.cast_zero]
    linarith [atTheEnd a, le_avg_weighted hι (fun y => (hL y).2) fun y => (hφ y a).2]
  | succ n ih =>
    intro L hL
    simp only [meanAfterRuns, ← avg_mul]
    rw [avg_comm, ← avg_const (α := Θ) (sharedMatrixLoss ι v η (n + 1) + _), ← avg_sub]
    refine avg_le fun θ => ?_
    generalize prepare a θ = b
    obtain ⟨L₁, L₀, range₁, range₀, moved, replaced⟩ := split_likelihood (near b) (hp b) hv hL
    refine le_trans ?_ (replaced _ _ (fun y => meanAfterRuns_range (hr y) (hφ y) n (reward b))
      fun y => meanAfterRuns_range (hr y) (hφ y) n b)
    have accepted := mul_le_mul_of_nonneg_left (ih (reward b) L₁ range₁) (hp b).1
    have rejected := mul_le_mul_of_nonneg_left (ih b L₀ range₀) (sub_nonneg.2 (hp b).2)
    simp only [sharedMatrixLoss, Nat.cast_succ] at accepted rejected ⊢
    linarith [mul_le_mul_of_nonneg_left moved hι.le]

end ShannonKEM.Search
