import Shared.Probability.Basic

/-! # Algorithms that output lists

All that matters about a list is the set of its entries. -/

noncomputable section
namespace AverageThreeSum

variable {I J : Type}

/-- The entries of a list in which some places may be empty. -/
def entries (list : I → Option J) : Set J := {j | ∃ i, list i = some j}

/-- Run several algorithms independently, and collect their lists. -/
def collect [Finite I] (μ : I → Law (Set J)) : Law (Set J) := (Law.pi μ).map fun S => ⋃ i, S i

/-- The random choices of all the runs can be made beforehand. -/
theorem collect_bind [Finite I] {Ω : Type} [Finite Ω] [Nonempty Ω] (k : Ω → Law (Set J)) :
    (collect fun _ : I => (unif Ω).bind k) = (unif (I → Ω)).bind fun ω => collect fun i => k (ω i) := by
  rw [collect, Law.pi_bind, unif_fun, Law.bind_map]
  rfl

theorem pr_le_pr_collect [Finite I] (μ : I → Law (Set J)) (i : I) (j : J) :
    (μ i).pr (j ∈ ·) ≤ (collect μ).pr (j ∈ ·) := by
  rw [← Law.pr_pi_apply μ i, collect, Law.pr_map]
  exact Law.pr_mono _ fun _ => Set.mem_iUnion_of_mem i

theorem pr_notMem_collect (μ : Law (Set J)) (t : ℕ) (j : J) :
    (collect fun _ : Fin t => μ).pr (j ∉ ·) = (1 - μ.pr (j ∈ ·)) ^ t := by
  have always := Law.pr_iid_forall (ι := Fin t) μ (j ∉ ·)
  rw [Fintype.card_fin, Law.pr_not] at always
  rw [← always, collect, Law.pr_map]
  exact Law.pr_congr _ fun _ => by simp

end AverageThreeSum
