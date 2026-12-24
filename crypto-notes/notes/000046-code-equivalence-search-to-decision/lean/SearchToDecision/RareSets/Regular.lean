import SearchToDecision.RareSets.Mass
import SearchToDecision.RareSets.MiddlePoints

/-!
# Large values at three middle points force a large value at the far end

Let `p'` be `p` smoothed once, and let `p''` be `p` smoothed twice. Where `p'` is Gowers-uniform at the far end `y`, the
product of its values at three middle points has mean about `p''(y)³`. So when `x` is drawn from the density `p`, that product
rarely exceeds `τ p(x) p''(y)²`. This is the "rare event" in the proof of Lemma 11.3. We call `x` regular if the event is
unlikely given `x`.
-/

noncomputable section
namespace SearchToDecision
open Fintype (card)
namespace RareSets

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] {m : ℕ} {α τ : ℝ} {p ν : Matrix ρ ι F → ℝ}
  {Bad : Matrix ρ ι F → Prop}

/-- `p` has mean `α`, and its values lie between `α/2` and 1. -/
structure Floored (α : ℝ) (p : Matrix ρ ι F → ℝ) : Prop where
  mean_pos : 0 < α
  floor : ∀ x, α / 2 ≤ p x
  le_one : ∀ x, p x ≤ 1
  mean : 𝔼 x, p x = α

theorem Floored.pos (hp : Floored α p) (x : Matrix ρ ι F) : 0 < p x := (half_pos hp.mean_pos).trans_le (hp.floor x)

theorem Floored.abs_le_one (hp : Floored α p) (x : Matrix ρ ι F) : |p x| ≤ 1 := (abs_of_pos (hp.pos x)).trans_le (hp.le_one x)

theorem Floored.smooth (hp : Floored α p) (m : ℕ) : Floored α (T m p) :=
  ⟨hp.mean_pos, const_le_T m hp.floor, T_le_const m hp.le_one, (mean_T m p).trans hp.mean⟩

/-- The three middle points `c` are distinct, and the product of `T p` over them is exceptionally large. -/
def Exceptional (τ : ℝ) (p : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) (ℓ : Line F ρ ι m) (c : F × F × F) : Prop :=
  (c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2) ∧ τ * p x * T m (T m p) (far x ℓ) ^ 2 ≤
    T m p (middle x ℓ c.1) * T m p (middle x ℓ c.2.1) * T m p (middle x ℓ c.2.2)

/-- From `x`, an exceptional triple of middle points is unlikely. -/
def Regular (τ : ℝ) (m : ℕ) (p : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) : Prop :=
  ℙ[ℓ : Line F ρ ι m, ∃ c, Exceptional τ p x ℓ c] ≤ 1 / 2 ^ 21

/-- At a point of uniformity, the product of `p` over three middle points has at most twice the mean of independent values. -/
theorem Floored.mean_three_middles_le (hp : Floored α p) {c d e : F} (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) {y : Matrix ρ ι F}
    (uniform : UniformAt ((α / 2) ^ 3) m p y) :
    𝔼 ℓ : Line F ρ ι m, p (middle y ℓ c) * p (middle y ℓ d) * p (middle y ℓ e) ≤ 2 * T m p y ^ 3 := by
  have half := (half_pos hp.mean_pos).le
  have close := (abs_le.1 (mean_three_middles hcd hce hde (pow_nonneg half 3) uniform hp.abs_le_one hp.abs_le_one)).2
  linarith [pow_le_pow_left₀ half ((hp.smooth m).floor y) 3]

/-- A given triple is rarely exceptional while `T p` is uniform at the far end. -/
theorem mass_exceptional_le (hp : Floored α p) (hτ : 0 < τ) (le : ∀ x, ν x ≤ p x)
    (uniform : ∀ y, ¬Bad y → UniformAt ((α / 2) ^ 3) m (T m p) y) (c : F × F × F) :
    𝔼 x, ν x * ℙ[ℓ : Line F ρ ι m, ¬Bad (far x ℓ) ∧ Exceptional τ p x ℓ c] ≤ 2 * α / τ := by
  have once := hp.smooth m
  have twice := once.smooth m
  by_cases distinct : c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2
  case neg =>
    simp only [Exceptional, distinct, false_and, and_false, Law.pr_false, mul_zero, Law.ex_const]
    positivity [hp.mean_pos]
  -- On the event, `τ ν(x)` is at most the following ratio, which can be averaged from the far end.
  let ratio (y : Matrix ρ ι F) (E : F → Matrix ρ ι F) : ℝ :=
    ind (¬Bad y) * (T m p (E c.1) * T m p (E c.2.1) * T m p (E c.2.2) / T m (T m p) y ^ 2)
  have le_ratio (x) (ℓ : Line F ρ ι m) :
      τ * (ν x * ind (¬Bad (far x ℓ) ∧ Exceptional τ p x ℓ c)) ≤ ratio (far x ℓ) (middle x ℓ) := by
    by_cases event : ¬Bad (far x ℓ) ∧ Exceptional τ p x ℓ c
    · simp only [ratio, ind_true event, ind_true event.1, mul_one, one_mul]
      grw [le_div_iff₀ (pow_pos (twice.pos _) 2), le x, event.2.2]
    · simp only [ratio, ind_false event, mul_zero]
      positivity [fun y => (hp.pos y).le]
  have mean_ratio (y) : 𝔼 ℓ : Line F ρ ι m, ratio y (middle y ℓ) ≤ 2 * T m (T m p) y := by
    by_cases good : ¬Bad y
    · simp only [ratio, ind_true good, one_mul, Law.ex_div_const]
      rw [div_le_iff₀ (pow_pos (twice.pos y) 2)]
      linarith [once.mean_three_middles_le distinct.1 distinct.2.1 distinct.2.2 (uniform y good)]
    · simp only [ratio, ind_false good, zero_mul, Law.ex_const]
      linarith [twice.pos y]
  rw [le_div_iff₀' hτ]
  calc _ = 𝔼 x, 𝔼 ℓ : Line F ρ ι m, τ * (ν x * ind (¬Bad (far x ℓ) ∧ Exceptional τ p x ℓ c)) := by
        simp only [pr_eq_ex_ind, Law.ex_const_mul]
    _ ≤ 𝔼 x, 𝔼 ℓ : Line F ρ ι m, ratio (far x ℓ) (middle x ℓ) := Law.ex_mono _ fun x => Law.ex_mono _ (le_ratio x)
    _ = 𝔼 y, 𝔼 ℓ : Line F ρ ι m, ratio y (middle y ℓ) := mean_reverse ratio
    _ ≤ 𝔼 y, 2 * T m (T m p) y := Law.ex_mono _ mean_ratio
    _ = 2 * α := by rw [Law.ex_const_mul, twice.mean]

/-- A density below `p` has little mass on the irregular points, unless two steps often lead to a failure of uniformity. -/
theorem massOn_not_regular_le (hp : Floored α p) (hτ : 0 < τ) (nonneg : ∀ x, 0 ≤ ν x) (le : ∀ x, ν x ≤ p x)
    (uniform : ∀ y, ¬Bad y → UniformAt ((α / 2) ^ 3) m (T m p) y) :
    1 / 2 ^ 21 * massOn ν (fun x => ¬Regular τ m p x) ≤ massOn (T (m + m) ν) Bad + (card F : ℝ) ^ 3 * (2 * α / τ) := by
  have union (x) : ℙ[ℓ : Line F ρ ι m, ∃ c, Exceptional τ p x ℓ c] ≤
      T (m + m) (fun y => ind (Bad y)) x + ∑ c, ℙ[ℓ : Line F ρ ι m, ¬Bad (far x ℓ) ∧ Exceptional τ p x ℓ c] := by
    rw [T_add]
    refine (Law.pr_le_add _ (F := fun ℓ => Bad (far x ℓ)) fun ℓ ⟨c, hc⟩ => ?_).trans
      (add_le_add (mean_two_steps (fun _ y => ind (Bad y)) x).le (Law.pr_exists_le _ _))
    exact (Classical.em _).imp_right fun good => ⟨c, good, hc⟩
  calc _ ≤ 𝔼 x, ν x * ℙ[ℓ : Line F ρ ι m, ∃ c, Exceptional τ p x ℓ c] :=
        mul_massOn_le nonneg (fun _ => Law.pr_nonneg _ _) fun _ _ irregular => (not_le.1 irregular).le
    _ ≤ _ := Law.ex_mono _ fun x => mul_le_mul_of_nonneg_left (union x) (nonneg x)
    _ = massOn (T (m + m) ν) Bad + ∑ c, 𝔼 x, ν x * ℙ[ℓ : Line F ρ ι m, ¬Bad (far x ℓ) ∧ Exceptional τ p x ℓ c] := by
        simp only [massOn_T, mul_add, Finset.mul_sum, Law.ex_add, Law.ex_sum]
    _ ≤ massOn (T (m + m) ν) Bad + ∑ _c : F × F × F, 2 * α / τ := by
        gcongr with c
        exact mass_exceptional_le hp hτ le uniform c
    _ = _ := by simp [pow_three]

end RareSets

end SearchToDecision
