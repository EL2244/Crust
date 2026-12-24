import GowersFour.Marton.Ruzsa
/-! # The distributions on a finite set form a compact space, on which entropy is continuous -/

noncomputable section

open Law

namespace GowersFour

variable {T α : Type} [TopologicalSpace T]

/-- Distributions are close if each of their probabilities is close. -/
scoped instance : TopologicalSpace (Law α) := .induced mass inferInstance

@[fun_prop] theorem continuous_mass (a : α) : Continuous fun μ : Law α => μ.mass a :=
  continuous_pi_iff.1 continuous_induced_dom a

variable [Finite α]

scoped instance : CompactSpace (Law α) := by
  have := Fintype.ofFinite α
  have simplex : Set.range (mass (α := α)) = stdSimplex ℝ α :=
    (Set.range_eq_iff _ _).2 ⟨fun μ => ⟨μ.mass_nonneg, μ.sum_mass⟩, fun w h => ⟨_, funext (mass_ofMass w h.1 h.2)⟩⟩
  rw [← isCompact_univ_iff, (Topology.IsInducing.induced mass).isCompact_iff, Set.image_univ, simplex]
  exact isCompact_stdSimplex ℝ α

theorem continuous_ex {μ : T → Law α} {φ : T → α → ℝ} (hμ : Continuous μ) (hφ : ∀ a, Continuous (φ · a)) :
    Continuous fun t => (μ t).ex (φ t) := by
  have := Fintype.ofFinite α
  simp only [ex_eq_sum_mass]
  fun_prop

scoped instance [AddCommGroup α] : ContinuousAdd (Law α) where
  continuous_add := continuous_induced_rng.2 <| continuous_pi fun a => by
    change Continuous fun μ : Law α × Law α => μ.1.ex fun x => μ.2.ex fun y => (Law.pure (x + y)).mass a
    exact continuous_ex continuous_fst fun _ => continuous_ex continuous_snd fun _ => continuous_const

@[fun_prop] theorem continuous_entropy : Continuous fun μ : Law α => μ.entropy := by
  have := Fintype.ofFinite α
  simp only [entropy_eq_sum, Real.logb, ← mul_div_assoc]
  exact (continuous_finsetSum _ fun a _ => (Real.continuous_mul_log.comp (continuous_mass a)).div_const _).neg

end GowersFour
