import ConcreteGap.Circuit.Stage
import ConcreteGap.Protocol.Security
import ConcreteGap.Halves

/-!
# From parameters to a gap

The three parts of the proof meet here. The parties' circuit implements the protocol; the protocol is secure against
circuits that take turns; and by the numerical criterion, all small circuits take turns.
-/

namespace ConcreteGap
open Complexity

/-- Every circuit that implements the protocol with the parameters `p` is secure against fewer than `bound` gates. -/
def Parameters.SecureBelow (p : Parameters) (bound : ℝ) : Prop :=
  ∀ P, p.ImplementedBy P → ∀ S : ℕ, S < bound → P.Unpredictable S (1 / 2 ^ 40) ∧ P.Indistinguishable S (1 / 2 ^ 40)

/-- The parameters `p` meet the criterion `C` for a cut with the variance factor `Λ`. -/
structure Parameters.Meets (p : Parameters) (C : Criterion) (Λ : ℝ) : Prop where
  stages : p.K = C.K ∧ ∀ j < p.K, p.excludedShare j ≤ C.δ j
  needs : p.Needs fun j => C.E j * p.q
  long : Λ ≤ C.Λ * p.q ∧ (p.seedLength 0 + 100 : ℝ) ≤ C.ε * p.q

/-- **The lower bound.** The eavesdropper needs `C.S` gates for each bit of the string. -/
theorem Parameters.Meets.secure {p : Parameters} {C : Criterion} {Λ : ℝ} (meets : p.Meets C Λ) (holds : C.Holds)
    (cuts : RandomCuts C.c Λ) : p.SecureBelow (C.S * p.q) := by
  obtain ⟨⟨K, δ⟩, needs, hΛ, hℓ⟩ := meets
  refine fun P implements S hS => implements.secure needs ?_
  intro B T Q _ _ _ hB hT A small
  obtain ⟨I, g, hidden, turns⟩ := Criterion.smallCircuitsTakeTurns holds cuts hΛ hS.le hℓ B T Q hB hT A small
  refine ⟨I, g, fun j hj => (hidden j (K ▸ hj)).trans ?_, K ▸ turns⟩
  have := δ j hj
  dsimp only; gcongr

theorem Parameters.SecureBelow.mono {p : Parameters} {a b : ℝ} (h : p.SecureBelow a) (le : b ≤ a) : p.SecureBelow b :=
  fun P implements S hS => h P implements S (hS.trans_le le)

/-- The parameters `p n` have the gap `ρ` at each of the sizes `n` in a set. -/
structure GapOn (p : ℕ → Parameters) (ρ : ℝ) (sizes : ℕ → Prop) : Prop where
  /-- Circuits of size `n` for the parties are printed in polynomial time. -/
  built : ∃ P : ℕ → Protocol 128, PTime enc P ∧ ∀ n, sizes n → (P n).size ≤ n ∧ (p n).ImplementedBy (P n)
  secure : ∀ n, sizes n → (p n).SecureBelow (ρ * n)

/-- **The gap.** It is the ratio of the gates that the criterion covers to the parties' budget. -/
theorem Family.gapOn (F : Family) {C : Criterion} {Λ ρ : ℝ} {sizes : ℕ → Prop} (holds : C.Holds) (cuts : RandomCuts C.c Λ)
    (meets : ∀ n, sizes n → (F.p n).Meets C Λ ∧ (F.p n).size ≤ n ∧ ρ * n ≤ C.S * (F.p n).q) : GapOn F.p ρ sizes where
  built := F.implemented.imp fun _ ⟨printed, right⟩ => ⟨printed, fun n hn => ⟨(right n).1.trans (meets n hn).2.1, (right n).2⟩⟩
  secure n hn := ((meets n hn).1.secure holds cuts).mono (meets n hn).2.2

variable {p q : ℕ → Parameters} {ρ ρ' : ℝ}

theorem GapOn.mono {sizes : ℕ → Prop} (h : GapOn p ρ sizes) (le : ρ' ≤ ρ) : GapOn p ρ' sizes :=
  ⟨h.built, fun n hn => (h.secure n hn).mono (mul_le_mul_of_nonneg_right le n.cast_nonneg)⟩

theorem GapOn.congr {sizes : ℕ → Prop} (h : GapOn p ρ sizes) (same : ∀ n, sizes n → p n = q n) : GapOn q ρ sizes :=
  ⟨h.built.imp fun _ ⟨printed, right⟩ => ⟨printed, fun n hn => same n hn ▸ right n hn⟩, fun n hn => same n hn ▸ h.secure n hn⟩

/-- The printer first looks up the range in which the size lies. -/
theorem GapOn.append {low high : ℕ} (first : GapOn p ρ fun n => low ≤ n ∧ n < high) (rest : GapOn q ρ (high ≤ ·)) :
    GapOn (fun n => if n < high then p n else q n) ρ (low ≤ ·) := by
  obtain ⟨P, hP, below⟩ := first.built
  obtain ⟨Q, hQ, above⟩ := rest.built
  refine ⟨⟨fun n => if n < high then P n else Q n, .ite (by ptime) hP hQ, fun n hn => ?_⟩, fun n hn => ?_⟩ <;>
    beta_reduce <;> split_ifs with h
  exacts [below n ⟨hn, h⟩, above n (not_lt.1 h), first.secure n ⟨hn, h⟩, rest.secure n (not_lt.1 h)]

end ConcreteGap
