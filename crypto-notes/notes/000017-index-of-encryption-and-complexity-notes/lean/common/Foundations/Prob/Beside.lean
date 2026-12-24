import Foundations.Prob.Hiding

/-! Pseudorandom strings together with uniform coins. -/

noncomputable section

namespace Pke

variable {α β K Ξ : Type} [Bits α] [Bits β] [Finite α] [Nonempty α] [Finite K] [Nonempty K] [Finite Ξ] [Nonempty Ξ]
  {s s' t : ℕ} {ε : ℝ} {G : K → α} (h : Pseudorandom s ε G)
include h

/-- If two circuits have equal output laws on uniform inputs, their outputs on pseudorandom inputs are
indistinguishable. -/
theorem Pseudorandom.indist_of_law_eq {Φ : α → β} {Φ' : Ξ → α → β} (hΦ : HasCirc Φ t) (hΦ' : ∀ ξ, HasCirc (Φ' ξ) t)
    (hs : s' + t ≤ s) (ideal : law Φ = law fun p : α × Ξ => Φ' p.2 p.1) :
    (law fun k => Φ (G k)) ≈[s', 2 * ε] law fun p : K × Ξ => Φ' p.2 (G p.1) := by
  have back : (law fun p : K × Ξ => Φ' p.2 (G p.1)) ≈[s', ε] law fun p : α × Ξ => Φ' p.2 p.1 :=
    .law_prod' fun ξ => (h.coins_circ (hΦ' ξ) hs :)
  rw [two_mul]
  exact (h.coins_circ hΦ hs).trans (ideal ▸ back.symm)

variable [Finite β] [Nonempty β]

/-- A uniform string followed by a pseudorandom one is pseudorandom. -/
theorem Pseudorandom.unif_pair : Pseudorandom s ε fun p : β × K => (p.1, G p.2) :=
  (Pseudorandom.id.pair fun _ => h).mono le_rfl (zero_add ε).le

/-- A pseudorandom string followed by a uniform one is pseudorandom. -/
theorem Pseudorandom.pair_unif : Pseudorandom s ε fun p : K × β => (G p.1, p.2) :=
  (h.pair fun _ => .id).mono le_rfl (add_zero ε).le

end Pke
