import Shared.Probability.Basic

/-!
# Properties of a posterior

We often say that, given what Eve sees, a secret has a law of some kind. This file makes that precise, with room for a
small statistical error.
-/

noncomputable section

namespace PlantedClique

variable {X X' Y Y' Ω : Type} {ε δ : ℝ} {P : Law Y → Prop} {P' : Law Y' → Prop} {μ ν : Law (X × Y)}

/-- Given the first member of the pair, the law of the second has the property `P`. That is, up to the distance `ε`, we
may draw the first member together with such a law, and then draw the second from that law. So we are free to condition
on more than the first member, as the paper does with its Ω. -/
def Given (ε : ℝ) (P : Law Y → Prop) (μ : Law (X × Y)) : Prop :=
  ∃ prior : Law (X × {κ // P κ}), Close ε μ (prior.bind fun ω => ω.2.1.map (ω.1, ·))

namespace Given

/-- If Eve sees a constant, she learns nothing. -/
theorem const (x : X) {κ : Law Y} (h : P κ) : Given 0 P (κ.map (x, ·)) := ⟨.pure (x, ⟨κ, h⟩), .refl _⟩

theorem mono (h : Given ε P μ) (le : ε ≤ δ) : Given δ P μ := h.imp fun _ close => close.mono le

theorem congr (h : Given ε P μ) (same : ν = μ) : Given ε P ν := same ▸ h

theorem of_close (h : Given ε P μ) (close : Close δ ν μ) : Given (δ + ε) P ν := h.imp fun _ => close.trans

/-- Eve may forget a part of what she sees. -/
theorem map (h : Given ε P μ) (f : X → X') : Given ε P (μ.map fun r => (f r.1, r.2)) :=
  let ⟨prior, close⟩ := h
  ⟨prior.map fun ω => (f ω.1, ω.2), close.map _⟩

/-- We may condition on the first step of an experiment. -/
theorem mix (π : Law Ω) {μ : Ω → Law (X × Y)} (h : ∀ ω, Given ε P (μ ω)) : Given ε P (π.bind μ) := by
  choose prior close using h
  exact ⟨π.bind prior, .bind π close⟩

/-- A few outcomes of the first step may be bad. -/
theorem mix_of_rare (π : Law Ω) {μ : Ω → Law (X × Y)} {bad : Ω → Prop} (rare : π.pr bad ≤ δ) (lt : δ < 1)
    (h : ∀ ω, ¬ bad ω → Given ε P (μ ω)) : Given (δ + ε) P (π.bind μ) := by
  classical
  obtain ⟨ω₀, -, good⟩ := π.exists_not_of_pr_lt_one (rare.trans_lt lt)
  exact (mix π (μ := fun ω => if bad ω then μ ω₀ else μ ω) fun ω => by split_ifs <;> exact h _ ‹_›).of_close
    ((Close.of_bad π fun _ good => (ite_eq_right good).symm).mono rare)

/-- A second secret is drawn from the first, and Eve sees nothing new. -/
theorem bind (h : Given ε P μ) (next : Y → Law Y') (step : ∀ κ, P κ → P' (κ.bind next)) :
    Given ε P' (μ.bind fun r => (next r.2).map (r.1, ·)) :=
  let ⟨prior, close⟩ := h
  ⟨prior.map fun ω => (ω.1, ⟨ω.2.1.bind next, step _ ω.2.2⟩), close.bind_left _⟩

end Given

end PlantedClique
