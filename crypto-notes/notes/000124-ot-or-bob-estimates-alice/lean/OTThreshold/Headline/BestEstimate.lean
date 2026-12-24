import OTThreshold.Background.Predictors

/-! # Nearly best estimates (Step 1 of Theorem 12.1)

A best efficient estimate need not exist: more time may always buy a slightly better one, and the quality of each may swing
with `κ`. But some estimate is nearly best for infinitely many `κ`.

The paper first makes the quality of every predictor converge, by a diagonal argument over the countably many of them. Here
that is not needed. It is enough to take a predictor that is infinitely often nearly as good as any is infinitely often, and
to keep the `κ` at which it does so well. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

variable {A B : Type} [Coded A] [Coded B] {I J : Set ℕ} {a η : ℝ}

namespace Headline

/-- Alice and Bob have the views `μ`, and Bob computes the number `y`. By how much does Alice's estimate `f` of that number
beat the estimate `0`, in mean-square error? -/
def gain (μ : ℕ → Law (A × B)) (y : Predictor B) (f : Predictor A) (κ : ℕ) : ℝ :=
  (μ κ).ex fun v => (f.run κ v.1).ex fun t => 2 * y.mean κ v.2 * t.val - t.val ^ 2

/-- On `J`, no efficient estimate of `y` gains Alice more than `a`. -/
def KnowsAtMost (J : Set ℕ) (μ : ℕ → Law (A × B)) (y : Predictor B) (a : ℝ) : Prop :=
  ∀ f, ∀ᶠ κ in along J, gain μ y f κ ≤ a

theorem KnowsAtMost.subset {μ : ℕ → Law (A × B)} {y : Predictor B} (h : KnowsAtMost I μ y a) (sub : J ⊆ I) :
    KnowsAtMost J μ y a := fun f => (h f).filter_mono (along_mono sub)

theorem gain_le_one (μ : ℕ → Law (A × B)) (y : Predictor B) (f : Predictor A) (κ : ℕ) : gain μ y f κ ≤ 1 :=
  (μ κ).ex_le_const fun v => (f.run κ v.1).ex_le_const fun t => by
    linarith [sq_nonneg (y.mean κ v.2 - t.val), (sq_le_one_iff_abs_le_one _).2 (y.abs_mean_le κ v.2)]

/-- On some infinite set, one estimate `f` comes within `η` of all that Alice can efficiently know. -/
theorem exists_nearly_best (μ : ℕ → Law (A × B)) (y : Predictor B) (hI : I.Infinite) (hη : 0 < η) :
    ∃ J ⊆ I, J.Infinite ∧ ∃ (f : Predictor A) (a : ℝ), 0 ≤ a ∧ KnowsAtMost J μ y a ∧ ∀ κ ∈ J, a - η ≤ gain μ y f κ := by
  let reaches (f : Predictor A) (n : ℕ) : Set ℕ := {κ | κ ∈ I ∧ n * η ≤ gain μ y f κ}
  -- Let `n * η` be the last multiple of `η` that some predictor reaches infinitely often.
  obtain ⟨N, large⟩ := exists_nat_gt (1 / η)
  have first : ∃ f, (reaches f 0).Infinite :=
    ⟨⟨fun _ _ => .pure ⟨0, by simp⟩, by efficient⟩, hI.mono fun κ hκ => ⟨hκ, by simp [gain]⟩⟩
  have fails : ¬∃ f, (reaches f N).Infinite := fun ⟨f, often⟩ =>
    let ⟨κ, _, le⟩ := often.nonempty
    not_le.2 ((div_lt_iff₀ hη).1 large) (le.trans (gain_le_one μ y f κ))
  obtain ⟨n, reached, last⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬∃ f, (reaches f n).Infinite) (not_not.2 first) ⟨N, fails⟩
  obtain ⟨f, often⟩ := not_not.1 reached
  refine ⟨reaches f n, fun _ hκ => hκ.1, often, f, (n + 1 : ℕ) * η, by positivity, fun f' => ?_, fun κ hκ => ?_⟩
  · have rarely := not_frequently.1 fun h => last ⟨f', Nat.frequently_atTop_iff_infinite.1 h⟩
    exact eventually_along.2 (rarely.mono fun κ misses hκ => (not_le.1 fun le => misses ⟨hκ.1, le⟩).le)
  · push_cast
    linarith [hκ.2]

end Headline

/-- On `J`, no predictor beats the mean-square error of `f` by more than `δ`. -/
def NearlyBest (J : Set ℕ) (δ : ℝ) (ρ : ℕ → Law (A × F2)) (f : Predictor A) : Prop :=
  ∀ f' : Predictor A, ∀ᶠ κ in along J, f.error κ (ρ κ) ≤ f'.error κ (ρ κ) + δ

open Headline in
/-- If Bob's number is a sign, then the error of an estimate is one minus its gain. -/
theorem nearlyBest_of_gain {μ : ℕ → Law (A × B)} {Y : ℕ → B → F2} {hY : Efficient Y} {f : Predictor A}
    (best : ∀ f', ∀ᶠ κ in along J, gain μ (.ofBit hY) f' κ ≤ gain μ (.ofBit hY) f κ + η) :
    NearlyBest J η (fun κ => (μ κ).map fun v => (v.1, Y κ v.2)) f := fun f' => (best f').mono fun κ le => by
  simp only [Predictor.error, Predictor.ex, gain, Predictor.mean_ofBit, sub_sq, bitSign_sq, Law.ex_map, Law.ex_add,
    Law.ex_sub, Law.ex_const] at le ⊢
  linarith

end OTThreshold
