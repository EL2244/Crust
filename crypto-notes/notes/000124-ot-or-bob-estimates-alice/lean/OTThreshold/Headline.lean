import Shared.LinearAlgebra.Estimates
import OTThreshold.Headline.BestEstimate
import OTThreshold.Headline.NewOutput
import OTThreshold.Headline.Rabin

/-! # Alice outputs her estimate (Section 5, and Step 2 of Theorem 12.1)

Let `f` be Alice's nearly best estimate of Bob's sign `Y`, and let `g` be Bob's nearly best estimate of `f`. They gain nearly
`a` and `b`, the most that efficient estimates can. Now let Alice output a sign with mean `f`. Its correlation with `Y` is
`α = E[Y f]`, and expanding a square gives

    E[(f - g)²] = 2 E[Y f] - E[2 Y f - f²] - E[2 f g - g²] ≈ 2 α - a - b.

Either the two signs are past the threshold, or `α ≤ √(ab) ≤ (a + b) / 2`, and then `g` is nearly `f`. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter Headline

variable {A B Z : Type}

/-- The views `μ`, with the parties' roles exchanged. -/
def swapped (μ : ℕ → Law (A × B)) (κ : ℕ) : Law (B × A) := (μ κ).map Prod.swap

/-- The results when Alice runs `f` on her view and Bob runs `g` on his, with fresh coins. -/
def bothRun (μ : Law (A × B)) (f : A → Law Z) (g : B → Law Z) : Law (Z × Z) := μ.bind fun v => (f v.1).prod (g v.2)

variable [Coded A] [Coded B] {μ : ℕ → Law (A × B)} {I : Set ℕ} {δ : ℝ}

/-- Alice has a nearly best estimate `f` of Bob's number `y`, and Bob can compute it. -/
def BobKnows (J : Set ℕ) (δ : ℝ) (μ : ℕ → Law (A × B)) (y : Predictor B) : Prop :=
  ∃ (f : Predictor A) (g : Predictor B), (∀ f', ∀ᶠ κ in along J, gain μ y f' κ ≤ gain μ y f κ + δ) ∧
    ∀ κ ∈ J, (bothRun (μ κ) (f.run κ) (g.run κ)).ex (fun t => (t.1.val - t.2.val : ℝ) ^ 2) ≤ δ

namespace Headline

/-- The correlation of two signs that Alice and Bob draw with the means `x` and `y`. -/
def correlation (μ : ℕ → Law (A × B)) (x : Predictor A) (y : Predictor B) (κ : ℕ) : ℝ :=
  (μ κ).ex fun v => x.mean κ v.1 * y.mean κ v.2

/-- The line of algebra. -/
theorem distance_eq (μ : ℕ → Law (A × B)) (y : Predictor B) (f : Predictor A) (g : Predictor B) (κ : ℕ) :
    (bothRun (μ κ) (f.run κ) (g.run κ)).ex (fun t => (t.1.val - t.2.val : ℝ) ^ 2) =
      2 * correlation μ f y κ - gain μ y f κ - gain (swapped μ) f g κ := by
  simp only [bothRun, correlation, gain, swapped, Law.ex_bind, Law.ex_map, Law.ex_prod, Prod.fst_swap, Prod.snd_swap]
  rw [← Law.ex_const_mul, ← Law.ex_sub, ← Law.ex_sub]
  refine (μ κ).ex_congr fun v => ?_
  simp only [sub_sq, Predictor.mean, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
  ring

end Headline

/-- **Either Bob knows Alice's estimate, or she can draw a sign that is past the threshold with his.** -/
theorem bobKnows_or_pastThreshold (μ : ℕ → Law (A × B)) (y : Predictor B) (hδ : 0 < δ) :
    Often fun J => BobKnows J δ μ y ∨ ∃ f α a b, PastThreshold J μ f y α a b := by
  intro I hI
  have hη : 0 < δ / 4 := by positivity
  -- Alice estimates Bob's sign, and Bob estimates her estimate.
  obtain ⟨I₁, sub₁, infinite₁, f, a, ha, alice, f_gains⟩ := exists_nearly_best μ y hI hη
  obtain ⟨I₂, sub₂, infinite₂, g, b, hb, bob, g_gains⟩ := exists_nearly_best (swapped μ) f infinite₁ hη
  -- Alice outputs her estimate. Infinitely often the correlation is on the same side of the threshold.
  obtain ⟨J, sub, infinite, past | below⟩ :=
    often_or (fun κ => le_total (√(a * b) + δ / 4) (correlation μ f y κ)) I₂ infinite₂
  · exact ⟨J, sub.trans (sub₂.trans sub₁), infinite, .inr ⟨f, √(a * b) + δ / 4, a, b,
      { margin := lt_add_of_pos_right _ hη
        correlation := eventually_mem_along.mono past
        alice h := .of_eventually (alice.subset (sub.trans sub₂) h)
        bob h := .of_eventually (bob.subset sub h) }⟩⟩
  refine ⟨J, sub.trans (sub₂.trans sub₁), infinite, .inl ⟨f, g, fun f' => ?_, fun κ hκ => ?_⟩⟩
  · filter_upwards [alice.subset (sub.trans sub₂) f', eventually_mem_along] with κ f'_gains hκ
    linarith [f_gains κ (sub₂ (sub hκ))]
  · calc _ = 2 * correlation μ f y κ - gain μ y f κ - gain (swapped μ) f g κ := distance_eq ..
      _ ≤ 2 * (√(a * b) + δ / 4) - (a - δ / 4) - (b - δ / 4) := by
        linarith [below κ hκ, f_gains κ (sub₂ (sub hκ)), g_gains κ (sub hκ)]
      _ ≤ δ := by linarith [Real.sqrt_mul_le_add_div_two ha hb]

theorem BobKnows.alicesEstimate {π : ℕ → Protocol Unit F2} {hY : Efficient fun κ => (π κ).outB}
    (h : BobKnows I δ (fun κ => (π κ).views () ()) (.ofBit hY)) : BobKnowsAlicesEstimate I δ π :=
  let ⟨f, g, best, close⟩ := h
  ⟨f, g, nearlyBest_of_gain best, close⟩

theorem bob_knows_or_past_threshold : BobKnowsOrPastThreshold := fun π hπ δ hδ => by
  refine (bobKnows_or_pastThreshold (fun κ => (π κ).views () ()) (.ofBit hπ.outB) hδ).imp ?_
  rintro J (knows | ⟨f, α, a, b, past⟩)
  · exact .inl knows.alicesEstimate
  · obtain ⟨n, out, ppt, α, a, b, margin, parameters⟩ := past.exists_newOutput hπ
    obtain ⟨Amp, works, ot⟩ := parameters.exists_amplifier ppt margin
    exact .inr ⟨n, out, α, a, b, Amp, ppt, margin, parameters, works, ot⟩

/-! ## Without OT -/

/-- Whatever signs the parties draw from the views `μ`, these are past the threshold for at most finitely many `κ`. -/
def BelowThreshold (μ : ℕ → Law (A × B)) : Prop := ∀ ⦃J f g α a b⦄, J.Infinite → ¬PastThreshold J μ f g α a b

/-- The threshold for protocols, read backwards. -/
theorem Generated.belowThreshold (hμ : Generated μ) (noOT : ¬IoOTExists) : BelowThreshold μ :=
  fun J _ _ _ _ _ hJ past => noOT ⟨J, hJ, past.otExistsOn hμ⟩

theorem BelowThreshold.swap (below : BelowThreshold μ) : BelowThreshold (swapped μ) := fun _ g f α b a hJ past =>
  below (f := f) (g := g) (α := α) hJ ⟨mul_comm a b ▸ past.margin,
    past.correlation.mono fun κ le => le.trans ((μ κ).ex_mono fun _ => (mul_comm _ _).le), past.bob, past.alice⟩

/-- Below the threshold, only the first case is left. -/
theorem BelowThreshold.exists_common_estimate (below : BelowThreshold μ) (y : Predictor B) (hδ : 0 < δ) (hI : I.Infinite) :
    ∃ J ⊆ I, J.Infinite ∧ BobKnows J δ μ y :=
  let ⟨J, sub, hJ, either⟩ := bobKnows_or_pastThreshold μ y hδ I hI
  ⟨J, sub, hJ, either.resolve_right fun ⟨_, _, _, _, past⟩ => below hJ past⟩

theorem without_ot_bob_knows : WithoutOTBobKnows := by
  constructor
  · intro noOT π hπ δ hδ I hI
    obtain ⟨J, sub, hJ, knows⟩ := (hπ.generated.belowThreshold noOT).exists_common_estimate (.ofBit hπ.outB) hδ hI
    exact ⟨J, sub, hJ, knows.alicesEstimate⟩
  · rintro knows ⟨I, hI, π, hπ, ot⟩
    obtain ⟨J, sub, hJ, knows⟩ := knows _ hπ.asRabin (1 / 100) (by norm_num) I hI
    exact ot.not_bobKnows hπ sub hJ knows

end OTThreshold
