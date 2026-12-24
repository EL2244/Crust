import Foundations.Prob.Hiding

/-! Defines indistinguishability of distributions on pairs against size-s circuits run on the second component.
Proves closure under averaging over advice and under shifts depending on the first component, and derives
indistinguishability of shifted views. -/

noncomputable section

namespace Pke

/-- Every test that runs a circuit of size s on the second component, with circuit and accepting value
depending arbitrarily on the first component, has advantage at most ε. -/
def IndistGiven {A α : Type} [Bits α] (s : ℕ) (ε : ℝ) (μ ν : Law (A × α)) : Prop :=
  ∀ (T : A → α → F2) (c : A → F2), (∀ a, HasCirc (T a) s) →
    |(μ.pr fun p => T p.1 p.2 = c p.1) - ν.pr fun p => T p.1 p.2 = c p.1| ≤ ε

variable {A B α β Ξ Ω Ω' : Type} [Bits α] [Bits β] {s s' : ℕ} {ε δ : ℝ}

namespace IndistGiven
variable {μ ν π : Law (A × α)}

theorem of_eq (h : μ = ν) : IndistGiven s 0 μ ν := fun _ _ _ => by simp [h]
/-- The relation is preserved by averaging over advice. -/
theorem bind (ρ : Law Ξ) {f g : Ξ → Law (A × α)} (h : ∀ ξ, IndistGiven s ε (f ξ) (g ξ)) :
    IndistGiven s ε (ρ.bind f) (ρ.bind g) :=
  fun T c hT => ρ.abs_ex_sub_le_const fun ξ => h ξ T c hT

/-- The relation is preserved by applying an arbitrary function to the first component and, to the second,
a shift that may depend on the first. -/
theorem map (h : IndistGiven s ε μ ν) (f : A → B) {Φ : A → α → β} (hΦ : ∀ a, IsShift (Φ a)) :
    IndistGiven s ε (μ.map fun p => (f p.1, Φ p.1 p.2)) (ν.map fun p => (f p.1, Φ p.1 p.2)) := fun T c hT => by
  choose u d hu e using fun a => (hT (f a)).exists_comp_shift (hΦ a)
  simpa only [Law.pr_map, e, ← eq_sub_iff_add_eq] using h u (fun a => c (f a) - d a) hu

/-- Views that are, for each first component, a shift of the second component are indistinguishable. -/
theorem indist (h : IndistGiven s ε μ ν) {Φ : A → α → β} (hΦ : ∀ a, IsShift (Φ a)) :
    (μ.map fun p => Φ p.1 p.2) ≈[s, ε] ν.map fun p => Φ p.1 p.2 :=
  fun D hD => h.map (fun _ => ()) hΦ (fun _ => D) (fun _ => 1) fun _ => hD

section Coins
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

theorem law_prod {X : Ξ × Ω → A × α} {Y : Ξ × Ω' → A × α}
    (h : ∀ ξ, IndistGiven s ε (law fun ω => X (ξ, ω)) (law fun ω => Y (ξ, ω))) : IndistGiven s ε (law X) (law Y) := by
  rw [Pke.law_prod X, Pke.law_prod Y]
  exact bind _ h

/-- Views that use advice and are a shift of the second component are indistinguishable. -/
theorem shift_advice {X : Ω → A × α} {Y : Ω' → A × α} (h : IndistGiven s ε (law X) (law Y)) {Φ : Ξ → A → α → β}
    (hΦ : ∀ ξ a, IsShift (Φ ξ a)) :
    (law fun p : Ξ × Ω => Φ p.1 (X p.2).1 (X p.2).2) ≈[s, ε] law fun p : Ξ × Ω' => Φ p.1 (Y p.2).1 (Y p.2).2 :=
  Indist.law_prod fun ξ => h.indist (hΦ ξ)
end Coins

end IndistGiven

end Pke
