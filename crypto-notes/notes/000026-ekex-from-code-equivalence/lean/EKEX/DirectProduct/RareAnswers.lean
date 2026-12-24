import EKEX.DirectProduct.Amplifies
import EKEX.DirectProduct.Unamplify

/-! # A constant bound for large observers is a small bound for rare answers

Suppose that observers of size T tell two laws apart by at most τ ρ + σ T. A procedure of U gates that answers with
probability at most ρ can be amplified about 1 / √ρ times. So its own answers differ between the laws by no more than
about τ ρ + 2 σ U √ρ, which shrinks together with ρ. -/

noncomputable section
namespace EKEX
open Complexity Real
variable {α : Type} [Bits α] {O : Observers} {μ ν : Law α} {T₀ τ σ U V ρ : ℝ}

theorem abs_ex_weight_le (K : Law (Option Bool)) : |K.ex weight| ≤ K.pr (· ≠ none) := by
  rw [Law.pr_eq]
  exact (K.abs_ex_le _).trans (K.ex_mono (by rintro (_ | _ | _) <;> simp [weight]))

/-- The sizes `U` and `V` of a procedure are in the range where the bound `τ ρ + σ T` for `T ≥ T₀` applies. The last two
conditions exclude only procedures far smaller than the batch that they draw. -/
structure InRange (T₀ τ σ U V : ℝ) : Prop where
  τ_nonneg : 0 ≤ τ
  σ_pos : 0 < σ
  U_pos : 0 < U
  V_nonneg : 0 ≤ V
  V_large : T₀ ≤ V
  U_large : 1 ≤ 2 ^ 16 * σ * U ^ 2

/-- The coefficient of ρ in the bound for rare answers. -/
def leak (τ σ U V : ℝ) : ℝ := 1.26 * τ + 2.77 * (σ * V) + 550 * (σ * U) + 0.00014

/-- The bound for a procedure that answers with probability at most s² ≤ 2⁻¹⁶. -/
theorem Observers.Amplifies.bounds {K : α → Law (Option Bool)} (A : O.Amplifies K U V)
    (close : ∀ T, T₀ ≤ T → O.Indist T τ (σ * T) μ ν) (range : InRange T₀ τ σ U V) {s : ℝ} (nonneg : 0 ≤ s)
    (small : s ≤ 1 / 256) (rare : ∀ x, (K x).pr (· ≠ none) ≤ s ^ 2) :
    |(μ.ex fun x => (K x).ex weight) - ν.ex fun x => (K x).ex weight| ≤
      (1.26 * τ + 2.77 * (σ * V) + 0.00014) * s ^ 2 + 2.14 * (σ * U) * s ∧
    |(μ.ex fun x => (K x).pr (· ≠ none)) - ν.ex fun x => (K x).pr (· ≠ none)| ≤
      (0.63 * τ + 1.385 * (σ * V) + 0.00014) * s ^ 2 + 1.07 * (σ * U) * s := by
  obtain ⟨hτ, hσ, hU, hV, large, big⟩ := range
  have k := mul_pos hσ hU
  have k' := mul_nonneg hσ.le hV
  have := mul_nonneg hτ (sq_nonneg s)
  have := mul_nonneg k' (sq_nonneg s)
  have := mul_nonneg k.le nonneg
  have := sq_nonneg s
  rcases le_or_gt s (σ * U) with tiny | far
  · -- The answers are so rare that the bound is trivial.
    have := mul_le_mul_of_nonneg_right tiny nonneg
    have signed (ω : Law α) := _root_.abs_le.mp (ω.abs_ex_le_const fun x => (abs_ex_weight_le (K x)).trans (rare x))
    have lower (ω : Law α) := ω.ex_nonneg _ fun x => (K x).pr_nonneg (· ≠ none)
    exact ⟨_root_.abs_le.mpr ⟨by linarith [(signed μ).1, (signed ν).2], by linarith [(signed μ).2, (signed ν).1]⟩,
      _root_.abs_le.mpr ⟨by linarith [lower μ, ν.ex_le_const rare], by linarith [lower ν, μ.ex_le_const rare]⟩⟩
  have pos := k.trans far
  choose ϑ angle answers using fun x => Wave.exists_angle ((K x).pr_nonneg (· ≠ none)) (rare x) pos small
  have (x : α) : ∃ ξ : ℝ, |ξ| ≤ 1 ∧ (K x).ex weight = ξ * sin (ϑ x) ^ 2 := by
    have le := answers x ▸ abs_ex_weight_le (K x)
    rcases (sq_nonneg (sin (ϑ x))).eq_or_lt with zero | pos
    · exact ⟨0, by simp, by rw [zero_mul]; exact abs_nonpos_iff.mp (zero ▸ le)⟩
    · exact ⟨(K x).ex weight / sin (ϑ x) ^ 2, by rwa [abs_div, abs_of_pos pos, div_le_one pos], (div_mul_cancel₀ _ pos.ne').symm⟩
  choose ξ sign leans using this
  have bias (m : ℕ) (odd : Odd m) (few : m * (1.0001 * s) ≤ 11) := A ϑ ξ answers leans m odd <|
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left far.le m.cast_nonneg]) k
  have size (m : ℕ) := close (m * U + V) (by linarith [mul_nonneg m.cast_nonneg hU.le])
  constructor
  · simp only [leans]
    refine (Wave.unamplify μ ν (by positivity) (by linarith) angle sign hτ k.le k' fun m odd few r le => ?_).trans (by linarith)
    have within (x : α) := _root_.abs_le.mp (show |ξ x * sin (m * ϑ x) ^ 2| ≤ r by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (sin _))]; exact (mul_le_of_le_one_left (sq_nonneg _) (sign x)).trans (le x))
    exact (size m _ r (bias m odd few).1 fun x y => by linarith [(within x).2, (within y).1]).trans (by linarith)
  · have := Wave.unamplify μ ν (ξ := fun _ => 1) (a := τ / 2) (b := σ * U / 2) (c := σ * V / 2) (by positivity) (by linarith)
      angle (by simp) (by positivity) (by positivity) (by positivity) fun m odd few r le => by
        have := size m _ r (bias m odd few).2 fun x y => by linarith [le x, sq_nonneg (sin (m * ϑ y))]
        simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_const, one_mul, _root_.abs_le] at this ⊢
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    simp only [one_mul] at this
    simp only [answers]
    exact this.trans (by linarith)

/-- A procedure that answers with probability `p x`, and whose answer has the mean `f x`, can be amplified, also after it has
been made to answer less often. -/
def Observers.Rarely (O : Observers) (p f : α → ℝ) (U V : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    ∃ K, O.Amplifies K U V ∧ (∀ x, (K x).pr (· ≠ none) = θ * p x) ∧ ∀ x, (K x).ex weight = θ * f x

/-- **Rare answers.** The first bound is for the mean of the answer, and the second for its probability. -/
theorem Observers.Rarely.bounds {p f : α → ℝ} (A : O.Rarely p f U V) (close : ∀ T, T₀ ≤ T → O.Indist T τ (σ * T) μ ν)
    (range : InRange T₀ τ σ U V) (nonneg : 0 ≤ ρ) (rare : ∀ x, p x ≤ ρ) :
    |μ.ex f - ν.ex f| ≤ leak τ σ U V * ρ + 2.14 * (σ * U) * √ρ ∧
    |μ.ex p - ν.ex p| ≤ (leak τ σ U V / 2 + 0.00007) * ρ + 1.07 * (σ * U) * √ρ := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ ρ = s ^ 2 := ⟨√ρ, sqrt_nonneg _, (sq_sqrt nonneg).symm⟩
  -- Answers that are not rare enough are thinned out by the factor t².
  obtain ⟨t, pos, le, small, enough⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * s ≤ 1 / 256 ∧ 1 ≤ t + 256 * (t * s) := by
    rcases le_or_gt s (1 / 256) with h | h
    · exact ⟨1, one_pos, le_rfl, by linarith, by linarith⟩
    · have pos : 0 < s := by linarith
      have : 0 < 1 / 256 / s := by positivity
      exact ⟨1 / 256 / s, this, (div_le_one pos).mpr h.le, by rw [div_mul_cancel₀ _ pos.ne'],
        by rw [div_mul_cancel₀ _ pos.ne']; linarith⟩
  obtain ⟨K, amplifies, answers, leans⟩ := A (t ^ 2) (sq_nonneg t) (pow_le_one₀ pos.le le)
  have both := amplifies.bounds close range (mul_nonneg pos.le hs) small fun x => by
    rw [answers, mul_pow]; exact mul_le_mul_of_nonneg_left (rare x) (sq_nonneg t)
  simp only [answers, leans, Law.ex_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)] at both
  have k := (mul_pos range.σ_pos range.U_pos).le
  have := mul_le_mul_of_nonneg_left enough (mul_nonneg k (mul_nonneg pos.le hs))
  have := mul_nonneg k (sq_nonneg (t * s))
  rw [sqrt_sq hs, leak]
  exact ⟨le_of_mul_le_mul_left (both.1.trans (by linarith)) (pow_pos pos 2),
    le_of_mul_le_mul_left (both.2.trans (by linarith)) (pow_pos pos 2)⟩

end EKEX
