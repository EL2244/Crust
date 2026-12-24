import OTThreshold.Background.Tapes
import OTThreshold.Definitions.Advice

/-! # Outputs that are random signs

Applications of the threshold let a party output a random sign whose mean is the value of a predictor. The party tosses more
coins for this, and they become part of its view. They are of no use in estimating the other's sign, since a predictor can
toss them itself. With `κ` coins for the sign, its mean is off by at most `2 / 2 ^ κ`. -/

noncomputable section
namespace OTThreshold.Criterion
open Complexity Cryptography Filter

variable {Ω V : Type} [Coded V] {μ : ℕ → Law Ω} {n : ℕ → ℕ} {X Y : ℕ → Ω → Tape → F2} {x y : ℕ → Ω → ℝ} {I : Set ℕ} {a : ℝ}

/-- Over a tape of `n κ` coins, the sign `X` has nearly the mean `x`. -/
def HasMean (μ : ℕ → Law Ω) (n : ℕ → ℕ) (X : ℕ → Ω → Tape → F2) (x : ℕ → Ω → ℝ) : Prop :=
  ∀ κ, ∀ ω ∈ (μ κ).support, |((randomTape (n κ)).ex fun r => bitSign (X κ ω r)) - x κ ω| ≤ 2 / 2 ^ κ

theorem exists_sign (f : Predictor V) (view : Ω → V) (hμ : Samplable fun κ => (μ κ).map view) :
    ∃ (m : ℕ → ℕ) (X : ℕ → V × Tape → F2), PolyTime m ∧ Efficient X ∧
      ∀ n ≥ m, HasMean μ n (fun κ ω r => X κ (view ω, r)) fun κ ω => f.mean κ (view ω) := by
  obtain ⟨m, X, hm, hX, law⟩ := exists_tape f.ppt_toTest hμ
  refine ⟨m, X, hm, hX, fun n le κ ω hω => ?_⟩
  have near := f.abs_ex_toTest_sub_le κ (view ω)
  rwa [← law κ _ (Law.mem_support_map.2 ⟨ω, hω, rfl⟩) _ (le κ)] at near

/-- The correlation of the signs is nearly that of their means. -/
theorem HasMean.le_correlation (hX : HasMean μ n X x) (hY : HasMean μ n Y y) (bounded : ∀ κ ω, |x κ ω| ≤ 1) (κ : ℕ) :
    ((μ κ).ex fun ω => x κ ω * y κ ω) - 4 / 2 ^ κ ≤ (μ κ).ex fun ω =>
      (randomTape (n κ)).ex fun r => (randomTape (n κ)).ex fun s => bitSign (X κ ω r) * bitSign (Y κ ω s) := by
  rw [← (μ κ).ex_const (4 / 2 ^ κ), ← Law.ex_sub]
  refine (μ κ).ex_mono_support fun ω hω => ?_
  have first := mul_le_mul (hX κ ω hω) ((randomTape (n κ)).abs_ex_le_const fun s => (abs_bitSign (Y κ ω s)).le)
    (abs_nonneg _) (by positivity)
  have second := mul_le_mul (hY κ ω hω) (bounded κ ω) (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at first second
  simp only [Law.ex_const_mul, Law.ex_mul_const]
  linear_combination first.1 + second.1

/-- A bound on estimating the other party's mean is a bound on estimating its sign, even with one's own tape in view. -/
theorem HasMean.adv₂LE (hY : HasMean μ n Y y) (hn : PolyTime n) (view : Ω → V) (z : ℕ → Advice)
    (hard : ∀ f : Predictor (V × Advice),
      LimsupLE I (fun κ => (μ κ).ex fun ω => (f.run κ (view ω, z κ)).ex fun t => 2 * y κ ω * t.val - t.val ^ 2) a) :
    Adv₂LE I (fun κ => (μ κ).bind fun ω => (randomTape (n κ)).bind fun r => (randomTape (n κ)).map fun s =>
      (((view ω, r), z κ), Y κ ω s)) a := fun f => limsupLE_iff.2 fun δ hδ => by
  let tossing : Predictor (V × Advice) :=
    ⟨fun κ v => (randomTape (n κ)).bind fun r => f.run κ ((v.1, r), v.2), by efficient [hn.call]⟩
  filter_upwards [(hard tossing).eventually_le_add (half_pos hδ), (NegligibleOn.div_two_pow 4).eventually_le (half_pos hδ)]
    with κ hard tiny
  calc _ ≤ (μ κ).ex fun ω => (randomTape (n κ)).ex fun r => (f.run κ ((view ω, r), z κ)).ex fun t =>
          2 * y κ ω * t.val - t.val ^ 2 + 4 / 2 ^ κ := by
        simp only [Predictor.ex, Law.ex_bind, Law.ex_map]
        refine (μ κ).ex_mono_support fun ω hω => Law.ex_mono _ fun r => (Law.ex_comm ..).trans_le (Law.ex_mono _ fun t => ?_)
        have near := mul_le_mul (hY κ ω hω) t.abs_cast_le (abs_nonneg _) (by positivity)
        rw [← abs_mul, abs_le] at near
        simp only [Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
        linear_combination 2 * near.2
    _ ≤ a + δ := by
      simp only [tossing, Law.ex_bind] at hard
      simp only [Law.ex_add, Law.ex_const]
      linarith

end OTThreshold.Criterion
