import Shared.Probability.Basic

/-!
# Twins

An observer has a partial view of a random outcome. A *twin* of the outcome is what she gets if she draws an outcome of her
own, conditioned on that view. The pair is symmetric, and whatever she could do with a random twin she can do with one that
is fixed for each view.
-/

noncomputable section
namespace OneWayActions.Attack
open Classical

variable {Ω V : Type} (μ : Law Ω) (view : Ω → V)

/-- Two outcomes with the same view, which are independent given that view. -/
def twins : Law (Ω × Ω) := μ.bind fun x => (μ.cond (view · = view x)).prod (μ.cond (view · = view x))

theorem pr_twins_swap (E : Ω → Ω → Prop) :
    ((twins μ view).pr fun x => E x.2 x.1) = (twins μ view).pr fun x => E x.1 x.2 :=
  μ.ex_congr fun _ => (Law.pr_prod' _ _ fun x : Ω × Ω => E x.2 x.1)

theorem pr_twins_fst (E : Ω → Prop) : ((twins μ view).pr fun x => E x.1) = μ.pr E := by
  rw [← Law.pr_map (twins μ view) Prod.fst E, twins, Law.bind_map]
  simp only [Law.prod_map_fst]
  exact congrArg (Law.pr · E) (μ.map_bind_cond view)

theorem pr_twins_snd (E : Ω → Prop) : ((twins μ view).pr fun x => E x.2) = μ.pr E :=
  (pr_twins_swap μ view fun x _ => E x).trans (pr_twins_fst μ view E)

/-- An event is at least as likely to happen to both twins as to two independent outcomes. -/
theorem sq_pr_le_pr_twins (E : Ω → Prop) : μ.pr E ^ 2 ≤ (twins μ view).pr fun x => E x.1 ∧ E x.2 := by
  have total : μ.pr E = μ.ex fun x => (μ.cond (view · = view x)).pr E :=
    congrArg (Law.pr · E) (μ.map_bind_cond view).symm
  rw [total, twins, Law.pr_bind]
  simpa only [Law.pr_prod_and, ← sq] using μ.ex_sq_le fun x => (μ.cond (view · = view x)).pr E

/-- For each view, some fixed outcome makes an event no likelier than a random twin does. -/
theorem exists_pr_le_pr_twins (E : Ω → Ω → Prop) :
    ∃ twin : V → Ω, (μ.pr fun x => E (twin (view x)) x) ≤ (twins μ view).pr fun x => E x.1 x.2 := by
  choose twin best using fun v => (μ.cond (view · = v)).exists_le_ex fun x => (μ.cond (view · = v)).pr (E x)
  refine ⟨twin, le_trans (le_of_eq ?_) (μ.ex_mono fun x => best (view x))⟩
  exact (μ.ex_ex_cond view fun v x => if E (twin v) x then 1 else 0).symm

/-- And some fixed outcome makes it at least as likely. -/
theorem exists_pr_twins_le_pr (E : Ω → Ω → Prop) :
    ∃ twin : V → Ω, ((twins μ view).pr fun x => E x.1 x.2) ≤ μ.pr fun x => E (twin (view x)) x := by
  obtain ⟨twin, best⟩ := exists_pr_le_pr_twins μ view fun x x' => ¬E x x'
  rw [Law.pr_not, Law.pr_not] at best
  exact ⟨twin, by linarith⟩

variable {μ view}

/-- Twins are possible outcomes, and have the same view. -/
theorem of_mem_support_twins {x : Ω × Ω} (mem : x ∈ (twins μ view).support) :
    x.1 ∈ μ.support ∧ x.2 ∈ μ.support ∧ view x.2 = view x.1 := by
  obtain ⟨y, hy, mem⟩ := Law.mem_support_bind.1 mem
  simp only [Law.mem_support_prod, Law.mem_support_cond (Law.pr_fiber_pos view hy)] at mem
  exact ⟨mem.1.1, mem.2.1, mem.2.2.trans mem.1.2.symm⟩

/-- The probability of a given pair of twins. -/
theorem mass_twins {x x' : Ω} (mem : x ∈ μ.support) (same : view x' = view x) :
    (twins μ view).mass (x, x') = μ.mass x * μ.mass x' / μ.pr (view · = view x) := by
  have pos := Law.pr_fiber_pos view mem
  calc (twins μ view).mass (x, x')
      = μ.ex fun y => if view y = view x then
          μ.mass x / μ.pr (view · = view x) * (μ.mass x' / μ.pr (view · = view x)) else 0 := by
        rw [twins, Law.mass_bind]
        refine μ.ex_congr_support fun y hy => ?_
        simp only [Law.mass_prod, Law.mass_cond (Law.pr_fiber_pos view hy), same]
        by_cases eq : view y = view x
        · simp [eq]
        · simp [eq, Ne.symm eq]
    _ = _ := by
        rw [Law.ex_ite, mul_zero, add_zero]
        generalize μ.pr (view · = view x) = p at pos
        field_simp

end OneWayActions.Attack
