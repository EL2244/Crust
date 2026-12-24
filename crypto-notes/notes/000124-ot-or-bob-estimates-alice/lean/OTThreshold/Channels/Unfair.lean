import OTThreshold.Channels.Examples
import OTThreshold.PlainCommunication.Independent
import OTThreshold.PlainCommunication.LessNoisy

/-! # Passive unfair noisy channels (Section 10.4)

The definition leaves open the form of the side information. This file gives two forms: the usual one, and one that plain
communication produces when `δ ≥ 2γ(1 - γ)`. It then shows that the form does not matter, since all that a view says about
the other party's bit is a guess that is wrong with probability `γ`. -/

noncomputable section
namespace OTThreshold
open Complexity

variable {V U X : Type} {γ δ : ℝ}

theorem Source.IsUnfairChannel.atMostSure {S : Source F2 F2} (h : S.IsUnfairChannel γ δ) : S.AtMostSure (1 - γ) :=
  fun v hv => (h.sideInformation v hv).imp Eq.le Eq.le

theorem Source.IsUnfairChannel.agreement_eq {S : Source F2 F2} (h : S.IsUnfairChannel γ δ) (nonneg : 0 ≤ δ) (le : δ ≤ 1) :
    S.agreement = 1 - δ := by
  change S.outputs.pr (fun p => p.1 = p.2) = _
  rw [h.flips, Law.pr_eq]
  simp [ex_bernoulliBit nonneg le]

/-! ## Two forms of side information -/

/-- Noise of a suitable rate `η` lowers a correlation `x` to any smaller one. -/
private theorem exists_rate {x y : ℝ} (pos : 0 < y) (le : y ≤ x) : ∃ η, 0 ≤ η ∧ η ≤ 1 ∧ y = x * (1 - 2 * η) := by
  have x_pos := pos.trans_le le
  exact ⟨(1 - y / x) / 2, by linarith [(div_le_one x_pos).2 le], by linarith [div_pos pos x_pos], by field_simp; ring⟩

/-- The usual model of the channel. The noise has two parts, of rates `η` and `γ`, and both parties see the first. -/
abbrev twoPartNoise (γ η : ℝ) : Source F2 F2 where
  views := (unif F2).bind fun x => (bernoulliBit η).bind fun d => (bernoulliBit γ).map fun e => ((x, d), (x + d + e, d))
  outA := Prod.fst
  outB := Prod.fst

/-- There is a passive unfair noisy channel for every pair of parameters. -/
theorem exists_unfairChannel (nonneg : 0 ≤ γ) (le : γ ≤ δ) (lt : δ < 1 / 2) : ∃ S : Source F2 F2, S.IsUnfairChannel γ δ := by
  obtain ⟨η, η0, η1, rate⟩ := exists_rate (x := 1 - 2 * γ) (y := 1 - 2 * δ) (by linarith) (by linarith)
  have exγ := ex_bernoulliBit nonneg (by linarith)
  have exδ := ex_bernoulliBit (nonneg.trans le) (by linarith)
  refine ⟨twoPartNoise γ η, Law.ext' fun φ => ?_, fun v hv =>
    ⟨KnownUpTo.confidence_eq ⟨fun v => v.1 + v.2, fun f => ?_⟩ (by linarith) hv,
      KnownUpTo.confidence_eq ⟨fun v => v.1 + v.2, fun f => ?_⟩ (by linarith) hv⟩⟩
  all_goals
    simp only [Source.outputs, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_pure, ex_unif_F2, exγ, exδ,
      ex_bernoulliBit η0 η1, zero_add, add_zero, CharTwo.add_self_eq_zero, bitSign_zero, bitSign_one]
    obtain rfl : δ = (1 - (1 - 2 * γ) * (1 - 2 * η)) / 2 := by linarith
    ring

/-- The channel as plain communication simulates it: a public coin and a public shift of rate `η`, to which each party adds
its own noise of rate `γ`. -/
abbrev simulatedChannel (γ η : ℝ) : Source F2 F2 where
  views := ((unif F2).prod (bernoulliBit η)).bind fun z =>
    (bernoulliBit γ).bind fun e => (bernoulliBit γ).map fun e' => ((z, e), (z, e'))
  outA v := v.1.1 + v.2
  outB v := v.1.1 + v.1.2 + v.2

theorem exists_plain_unfairChannel (nonneg : 0 ≤ γ) (le : γ ≤ δ) (lt : δ < 1 / 2) (trivial : 2 * γ * (1 - γ) ≤ δ) :
    ∃ S : Source F2 F2, S.IsUnfairChannel γ δ ∧ IsPlain S.views := by
  obtain ⟨η, η0, η1, rate⟩ := exists_rate (x := (1 - 2 * γ) ^ 2) (y := 1 - 2 * δ) (by linarith) (by linarith)
  have exγ := ex_bernoulliBit nonneg (by linarith)
  have exδ := ex_bernoulliBit (nonneg.trans le) (by linarith)
  refine ⟨simulatedChannel γ η, ⟨Law.ext' fun φ => ?_, fun v hv =>
    ⟨KnownUpTo.confidence_eq ⟨fun v => v.1.1 + v.1.2, fun f => ?_⟩ (by linarith) hv,
      KnownUpTo.confidence_eq ⟨fun v => v.1.1, fun f => ?_⟩ (by linarith) hv⟩⟩, isPlain_public ..⟩
  all_goals
    simp only [Source.outputs, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_pure, ex_unif_F2, exγ,
      exδ, ex_bernoulliBit η0 η1, zero_add, add_zero, CharTwo.add_self_eq_zero, bitSign_zero, bitSign_one]
    obtain rfl : δ = (1 - (1 - 2 * γ) ^ 2 * (1 - 2 * η)) / 2 := by linarith
    ring

/-! ## The form does not matter -/

section
variable {μ : Law (V × F2)} {ν : Law (U × F2)} {guess : V → F2}

theorem KnownUpTo.of_confidence {Ω : Type} {μ : Law Ω} {view : Ω → V} {bit : Ω → F2}
    (h : ∀ ω ∈ μ.support, confidence (μ.map fun ω => (view ω, bit ω)) (view ω) = 1 - γ) :
    KnownUpTo (μ.map fun ω => (view ω, bit ω)) γ := by
  choose likelier abs_eq using exists_bitSign_mul_eq_abs
  refine ⟨fun v => likelier (condMean (μ.map fun ω => (view ω, bit ω)) v), fun f => ?_⟩
  refine (isCondMean_condMean _ f).trans (μ.ex_congr_support fun ω hω => congrArg (· * f (view ω)) ?_)
  have sure := h ω hω
  rw [confidence, ← abs_eq] at sure
  dsimp only
  generalize condMean _ (view ω) = s at sure
  linear_combination 2 * bitSign (likelier s) * sure - s * bitSign_mul_self (likelier s)

/-- The bit is the guess, flipped with probability `γ` whatever the view. -/
theorem IsCondMean.ex_eq_flip (h : IsCondMean μ fun v => (1 - 2 * γ) * bitSign (guess v)) (φ : V → F2 → ℝ) :
    (μ.ex fun p => φ p.1 p.2) = μ.ex fun p => (1 - γ) * φ p.1 (guess p.1) + γ * φ p.1 (guess p.1 + 1) := by
  have affine (v : V) (y : F2) : φ v y = (φ v 0 + φ v 1) / 2 + bitSign y * ((φ v 0 - φ v 1) / 2) := by
    rcases F2.eq_zero_or_one y with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;> ring
  rw [μ.ex_congr fun p => affine p.1 p.2, Law.ex_add, h fun v => (φ v 0 - φ v 1) / 2, ← Law.ex_add]
  refine μ.ex_congr fun p => ?_
  rw [affine p.1 (guess p.1), affine p.1 (guess p.1 + 1), bitSign_add, bitSign_one]
  ring

/-- The flips can be undone on average, so the law of the two outputs fixes that of one's own output and one's guess. -/
theorem IsCondMean.ex_guess (h : IsCondMean μ fun v => (1 - 2 * γ) * bitSign (guess v)) (ψ : V → F2 → ℝ) :
    (1 - 2 * γ) * (μ.ex fun p => ψ p.1 (guess p.1)) = μ.ex fun p => (1 - γ) * ψ p.1 p.2 - γ * ψ p.1 (p.2 + 1) := by
  rw [h.ex_eq_flip fun v y => (1 - γ) * ψ v y - γ * ψ v (y + 1), ← Law.ex_const_mul]
  refine μ.ex_congr fun p => ?_
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  ring

/-- Two views that determine the outputs `x` and `x'`, and the other party's bit up to the same error, are equally noisy. An
estimate from one of them is replaced by its mean given the output and the guess. -/
theorem KnownUpTo.lessNoisy (hμ : KnownUpTo μ γ) (hν : KnownUpTo ν γ) (nonneg : 0 ≤ γ) (lt : γ < 1 / 2) (x : V → X)
    (x' : U → X) (same : (ν.map fun p => (x' p.1, p.2)) = μ.map fun p => (x p.1, p.2)) :
    LessNoisy (μ.map fun p => (p.1, x p.1, p.2)) (ν.map fun p => (p.1, x' p.1, p.2)) := fun f => by
  obtain ⟨guess, hμ⟩ := hμ
  obtain ⟨guess', hν⟩ := hν
  let known (p : U × F2) := (x' p.1, guess' p.1)
  let mean (k : X × F2) : ℝ := (ν.cond (known · = k)).ex fun p => f p.1
  refine ⟨fun v => mean (x v, guess v), fun Q hQ => ?_⟩
  let payoff (k : X × F2) (t : ℝ) : ℝ := (1 - γ) * Q k t + γ * Q (k.1, k.2 + 1) t
  calc _ = ν.ex fun p => payoff (known p) (f p.1) := hν.ex_eq_flip fun u y => Q (x' u, y) (f u)
    _ ≤ ν.ex fun p => payoff (known p) (mean (known p)) := by
      rw [← ν.ex_ex_cond known fun k p => payoff k (f p.1)]
      refine (ν.map known).ex_mono (ψ := fun k => payoff k (mean k)) fun k => ?_
      simp only [payoff, Law.ex_add, Law.ex_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((hQ _).ex_le ..) (by linarith))
        (mul_le_mul_of_nonneg_left ((hQ _).ex_le ..) nonneg)
    _ = μ.ex fun p => payoff (x p.1, guess p.1) (mean (x p.1, guess p.1)) := by
      let ψ (k : X × F2) := payoff k (mean k)
      refine mul_left_cancel₀ (show 1 - 2 * γ ≠ 0 by linarith) ?_
      refine (hν.ex_guess fun u g => ψ (x' u, g)).trans (.trans ?_ (hμ.ex_guess fun v g => ψ (x v, g)).symm)
      exact congrArg (Law.ex · fun k => (1 - γ) * ψ k - γ * ψ (k.1, k.2 + 1)) same
    _ = _ := (hμ.ex_eq_flip fun v y => Q (x v, y) (mean (x v, guess v))).symm

end

theorem Source.IsUnfairChannel.revealsMore {S S' : Source F2 F2} (h : S.IsUnfairChannel γ δ) (h' : S'.IsUnfairChannel γ δ)
    (nonneg : 0 ≤ γ) (lt : γ < 1 / 2) : S.RevealsMore S' := by
  have known {S : Source F2 F2} (h : S.IsUnfairChannel γ δ) : KnownUpTo S.forAlice γ ∧ KnownUpTo S.forBob γ :=
    ⟨.of_confidence fun v hv => (h.sideInformation v hv).1, .of_confidence fun v hv => (h.sideInformation v hv).2⟩
  have same : S'.outputs = S.outputs := h'.flips.trans h.flips.symm
  refine ⟨(known h).1.lessNoisy (known h').1 nonneg lt S.outA S'.outA same, fun f => ?_⟩
  obtain ⟨g, hg⟩ := (known h).2.lessNoisy (known h').2 nonneg lt S.outB S'.outB (congrArg (Law.map · Prod.swap) same) f
  exact ⟨g, fun Q hQ => hg (fun p => Q p.swap) fun _ => hQ _⟩

end OTThreshold
