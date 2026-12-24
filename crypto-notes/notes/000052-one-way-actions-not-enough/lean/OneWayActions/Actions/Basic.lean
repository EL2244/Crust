import OneWayActions.Definitions.Actions
import Shared.Probability.Basic
import Shared.Complexity.Bits.Basic
import Shared.Complexity.Boolean.Compose

/-! # Simple facts about actions on strings -/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-- It makes no difference whether the bits are read in `𝔽₂` or as truth values. -/
theorem bitsOf_injective_iff {X : Type} [Bits X] : (bitsOf : X → _).Injective ↔ Faithful X :=
  have asBool : Function.Injective fun b : F2 => decide (b = 1) := by decide
  (asBool.comp_left.of_comp_iff (bits (α := X))).trans ⟨Faithful.mk, fun h => h.inj⟩

theorem bitsOf_injective {X : Type} [Bits X] [Faithful X] : (bitsOf : X → _).Injective := bitsOf_injective_iff.2 ‹_›

namespace Action
variable {G : Type} [Group G] {A : Action G} {O : Oracle} {S p : ℝ}

/-- If the orbit of every point that can be drawn has mass at most `p`, then every orbit does; orbits that contain no point that can be drawn have probability 0. -/
theorem orbitMass_le (nonneg : 0 ≤ p) (h : ∀ x ∈ A.points.support, A.orbitMass x ≤ p) (x : Str A.length) :
    A.orbitMass x ≤ p := by
  by_cases meets : ∃ g, A.act g x ∈ A.points.support
  · obtain ⟨g, mem⟩ := meets
    exact le_trans (Law.pr_mono _ fun y ⟨k, eq⟩ => ⟨k * g⁻¹, by simpa using eq⟩) (h _ mem)
  · exact (Law.pr_eq_zero_iff.2 fun y mem ⟨g, eq⟩ => meets ⟨g, eq ▸ mem⟩).trans_le nonneg

variable [Finite G]

/-- An invariant distribution on one orbit is uniform on it. -/
theorem points_eq_law {x : Str A.length} (one : A.orbitMass x = 1) : A.points = law fun g => A.act g x :=
  calc A.points = (unif G).bind fun g => A.points.map (A.act g) := by simp only [A.invariant, Law.bind_const]
    _ = A.points.bind fun y => law fun g => A.act g y := Law.bind_comm _ _ _
    _ = _ := by
      refine (Law.bind_congr_support _ fun y mem => ?_).trans (Law.bind_const _ _)
      obtain ⟨h, rfl⟩ := Law.pr_eq_one_iff.1 one y mem
      simp only [← Equiv.Perm.mul_apply, ← map_mul]
      exact congrArg (Law.map · fun g => A.act g x) (law_mul_right h)

/-- One-wayness at every point gives one-wayness at a random point. -/
theorem oneWay_of_forall [Bits G] (h : ∀ x ∈ A.points.support, A.OneWayFrom O S (.pure x)) : A.OneWay O S :=
  ⟨fun C circuit => A.points.ex_le_const_support fun x mem => h x mem C circuit, h⟩

/-- A list of one sample differs from a sample only in how its bits are numbered. -/
theorem PseudorandomOn.pseudorandom (h : A.PseudorandomOn O S 1) : A.Pseudorandom O S := fun D circuit => by
  let wire (i : Idx (Str A.length × Str A.length)) : Idx (Fin 1 → Str A.length × Str A.length) := ⟨0, i⟩
  have first (μ : Law (Str A.length × Str A.length)) :
      ((μ.iid (Fin 1)).pr fun x => D (fun i => bitsOf x (wire i)) ()) = μ.pr fun x => D (bitsOf x) () :=
    congrArg (Law.pr · fun x => D (bitsOf x) ()) (Law.pi_map_apply (fun _ : Fin 1 => μ) 0)
  have bound := h _ (MapInSize.rename circuit wire)
  simp only [Law.pr_bind, first] at bound
  exact le_of_eq_of_le (congrArg (|· - _|) (Law.ex_comm _ _ _)) bound

end Action
end OneWayActions
