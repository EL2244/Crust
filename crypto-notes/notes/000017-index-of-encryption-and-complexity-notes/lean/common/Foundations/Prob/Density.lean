import Foundations.Prob.Indist
import Foundations.Prob.Majority

/-! Laws given by a density relative to the uniform law. -/

noncomputable section

namespace Pke

open Finset

variable {α β Ξ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]

/-- `Λ` is the density of the law relative to the uniform law. -/
def HasDensity (μ : Law α) (Λ : α → ℝ) : Prop := ∀ f, μ.ex f = (unif α).ex fun a => Λ a * f a

variable {μ : Law α} {Λ Λ' : α → ℝ}

theorem hasDensity_unif : HasDensity (unif α) fun _ => 1 := fun _ => by simp only [one_mul]
theorem HasDensity.congr (h : HasDensity μ Λ) (e : ∀ a, Λ' a = Λ a) : HasDensity μ Λ' := (funext e : Λ' = Λ) ▸ h
/-- The density at a point equals the number of points times the probability of that point. -/
theorem hasDensity_iff {α : Type} [Fintype α] [Nonempty α] {μ : Law α} {Λ : α → ℝ} :
    HasDensity μ Λ ↔ ∀ a, μ.pr (· = a) = Λ a / Fintype.card α := by
  classical
  refine ⟨fun h a => ?_, fun h f => ?_⟩
  · rw [Law.pr_eq, h, ex_unif, Fintype.expect_eq_sum_div_card]
    simp
  · simp only [μ.ex_eq_sum f, (unif α).ex_eq_sum, h, pr_unif_eq]
    exact sum_congr rfl fun a _ => by ring
open Classical in
theorem hasDensity_pure {α : Type} [Fintype α] [Nonempty α] (b : α) :
    HasDensity (.pure b) fun a => if a = b then Fintype.card α else 0 := fun f => by
  rw [ex_unif, Fintype.expect_eq_sum_div_card]
  simp
/-- The density of a mixture of laws. -/
theorem HasDensity.bind (ρ : Law Ξ) {μ : Ξ → Law α} {Λ : Ξ → α → ℝ} (h : ∀ ξ, HasDensity (μ ξ) (Λ ξ)) :
    HasDensity (ρ.bind μ) fun a => ρ.ex (Λ · a) := fun f => by
  simp only [Law.ex_bind, h _ f, ← Law.ex_comm (unif α) ρ, mul_comm _ (f _), Law.ex_const_mul]
/-- The density of a pair whose second component is drawn given the first. -/
theorem HasDensity.pair (h : HasDensity μ Λ) {ν : α → Law β} {Γ : α → β → ℝ} (h' : ∀ a, HasDensity (ν a) (Γ a)) :
    HasDensity (μ.bind fun a => (ν a).map fun b => (a, b)) fun p => Λ p.1 * Γ p.1 p.2 := fun f => by
  rw [unif_prod, Law.ex_bind, Law.ex_bind, h]
  simp only [Law.ex_map, h' _ _, mul_assoc, Law.ex_const_mul]
/-- The density of the image under a map that preserves the uniform law. -/
theorem HasDensity.map {e : α → β} (he : law e = unif β) {Γ : β → ℝ} (h : HasDensity μ fun a => Γ (e a)) :
    HasDensity (μ.map e) Γ :=
  fun f => (h fun a => f (e a)).trans (congrArg (·.ex fun b => Γ b * f b) he)
/-- Independent coordinates: if the laws agree in each coordinate, then the joint laws agree. -/
theorem HasDensity.pi {ι : Type} [Fintype ι] {K A : ι → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)]
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {X : ∀ i, K i → A i} {Λ : ∀ i, A i → ℝ}
    (h : ∀ i, HasDensity (law (X i)) (Λ i)) :
    HasDensity (law fun (k : ∀ i, K i) i => X i (k i)) fun a => ∏ i, Λ i (a i) := by
  classical
  have := fun i => Fintype.ofFinite (A i)
  refine hasDensity_iff.2 fun a => ?_
  have point (i : ι) : ((unif (K i)).ex fun k => if X i k = a i then 1 else 0) = Λ i (a i) / Fintype.card (A i) :=
    (Law.pr_eq _ _).symm.trans (hasDensity_iff.1 (h i) (a i))
  rw [Fintype.card_pi, Nat.cast_prod, ← prod_div_distrib, ← prod_congr rfl fun i _ => point i, ← ex_unif_prod,
    pr_law, Law.pr_eq]
  simp only [Fintype.prod_boole, funext_iff]

end Pke
