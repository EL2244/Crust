import Shared.Probability.Basic

/-! # Four ways to redraw a table of independent entries -/

namespace AdviceCollisions
variable {α β ι κ : Type} [Finite ι] [Finite κ] (μ : Law α)

theorem ex_iid_map (F : α → β) (Φ : (ι → β) → ℝ) : ((μ.map F).iid ι).ex Φ = (μ.iid ι).ex fun a => Φ fun i => F (a i) :=
  congrArg (·.ex Φ) (Law.pi_map (fun _ : ι => μ) fun _ => F)

theorem ex_iid_prod (ν : Law β) (Φ : (ι → α × β) → ℝ) :
    ((μ.prod ν).iid ι).ex Φ = (μ.iid ι).ex fun a => (ν.iid ι).ex fun b => Φ fun i => (a i, b i) :=
  congrArg (·.ex Φ) (Law.pi_prod (fun _ : ι => μ) fun _ => ν)

theorem ex_iid_rows (Φ : (ι × κ → α) → ℝ) : (μ.iid (ι × κ)).ex Φ = ((μ.iid κ).iid ι).ex fun a => Φ fun p => a p.1 p.2 :=
  congrArg (·.ex Φ) (Law.pi_uncurry fun _ : ι × κ => μ)

theorem ex_iid_comp {e : κ → ι} (injective : e.Injective) (Φ : (κ → α) → ℝ) :
    ((μ.iid ι).ex fun a => Φ fun j => a (e j)) = (μ.iid κ).ex Φ :=
  congrArg (·.ex Φ) (Law.pi_map_comp (fun _ : ι => μ) injective)

end AdviceCollisions
