import EKEX.Geometry.Uniform
import Shared.Probability.Distance

/-! # Drawing uniform choices together or in stages -/

noncomputable section
namespace EKEX.Run
export Geometry (uniformOn_eq_cond uniformOn_of_not uniformOn_congr mem_support_uniformOn eq_uniformOn cond_uniformOn)
variable {α β : Type} [Finite α] [Inhabited α] {P : α → Prop}

theorem uniformOn_of_all (h : ∀ a, P a) : uniformOn P = unif α :=
  (uniformOn_eq_cond ⟨default, h _⟩).trans (Law.cond_eq_self fun a _ => h a)

/-- A bijection between two sets carries the one uniform law to the other. -/
theorem uniformOn_map [Finite β] [Inhabited β] {Q : β → Prop} {f : α → β} (h : ∃ a, P a)
    (image : ∀ b, Q b ↔ ∃ a, P a ∧ f a = b) (inj : ∀ a b, P a → P b → f a = f b → a = b) :
    (uniformOn P).map f = uniformOn Q :=
  Geometry.map_uniformOn h (fun a ha => (image _).2 ⟨a, ha, rfl⟩) inj fun b => (image b).1

theorem uniformOn_prod [Finite β] [Inhabited β] {Q : β → Prop} (hP : ∃ a, P a) (hQ : ∃ b, Q b) :
    (uniformOn P).prod (uniformOn Q) = uniformOn fun x : α × β => P x.1 ∧ Q x.2 := by
  rw [uniformOn_eq_cond hP, uniformOn_eq_cond hQ, ← Law.prod_cond (pr_unif_pos hP) (pr_unif_pos hQ), unif_prod_unif]
  exact (uniformOn_eq_cond ⟨(hP.choose, hQ.choose), hP.choose_spec, hQ.choose_spec⟩).symm

/-- One may draw `f a` first, and then `a`. -/
theorem uniformOn_fibers (h : ∃ a, P a) (f : α → β) :
    uniformOn P = ((uniformOn P).map f).bind fun b => uniformOn fun a => P a ∧ f a = b := by
  refine (Law.map_bind_cond _ f).symm.trans (Law.bind_congr_support _ fun b hb => cond_uniformOn ?_)
  simpa only [Law.mem_support_map, mem_support_uniformOn h] using hb

/-- Two product laws that differ only at `i`. -/
theorem ex_pi_off {V X : Type} [Finite V] [DecidableEq V] {μ ν : V → Law X} (i : V) (same : ∀ j, j ≠ i → ν j = μ j)
    (φ : (V → X) → ℝ) : (Law.pi ν).ex φ = (ν i).ex fun a => (Law.pi μ).ex fun x => φ (Function.update x i a) := by
  have : ν = Function.update μ i (ν i) := Function.eq_update_iff.2 ⟨rfl, same⟩
  rw [Law.ex_comm]
  conv_lhs => rw [this, Law.pi_update]
  rfl

end EKEX.Run
