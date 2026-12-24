import EarlyWarning.Background.RandomLists
import EarlyWarning.Tests.Procedures

/-!
# One generation of a tree

The children of a generation are independent given their parents, and the child of a uniform list is a uniform list.
-/

noncomputable section
namespace EarlyWarning.Tests

/-- The numbers of errors grow from `v` on, and stay at most `t / √2`. -/
inductive Admissible : ℕ → List Generation → Prop
  | nil {v} : 2 * v ^ 2 ≤ t ^ 2 → Admissible v []
  | cons {v gen later} : v ≤ gen.errors → Admissible gen.errors later → Admissible v (gen :: later)

theorem Admissible.lt {v : ℕ} {generations : List Generation} (h : Admissible v generations) : v < t := by
  induction h with
  | @nil v short => exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le t) (by rw [t_eq] at short ⊢; omega)
  | cons le _ ih => exact le.trans_lt ih

theorem _root_.EarlyWarning.Plan.IsValid.admissible {plan : Plan} (h : plan.IsValid) : Admissible 0 plan.generations := by
  suffices ∀ (generations : List Generation) v, 2 * v ^ 2 ≤ t ^ 2 → (v :: generations.map (·.errors)).Pairwise (· < ·) →
      (∀ gen ∈ generations, 2 * gen.errors ^ 2 ≤ t ^ 2) → Admissible v generations from this _ 0 (by simp) h.increasing h.short
  intro generations
  induction generations with
  | nil => exact fun _ short _ _ => .nil short
  | cons gen later ih =>
    intro v _ increasing short
    rw [List.pairwise_cons] at increasing
    rw [List.forall_mem_cons] at short
    exact .cons (increasing.1 _ (by simp)).le (ih _ short.1 increasing.2 short.2)

/-! ## Lists of independent samples -/

section
variable {α β : Type} (f : α → Law β) (l : List α) (φ : β → ℝ)

theorem ex_mapM_prod : ((l.mapM f).ex fun ys => (ys.map φ).prod) = (l.map fun x => (f x).ex φ).prod := by
  induction l <;> simp [Law.ex_const_mul, Law.ex_mul_const, *]

theorem ex_mapM_sum : ((l.mapM f).ex fun ys => (ys.map φ).sum) = (l.map fun x => (f x).ex φ).sum := by
  induction l <;> simp [Law.ex_add, *]

theorem length_of_mem_support_mapM : ∀ ys ∈ (l.mapM f).support, ys.length = l.length := by
  induction l <;> aesop

end

/-! ## Children -/

variable {Ω Setup Input Output : Type}

open scoped Classical in
/-- The nodes that the attack solves. -/
def solvedAmong (P : Problem Ω Setup Input Output) (A : Input → Output) (ρ : Setup) (nodes : List (List Ω)) : List (List Ω) :=
  nodes.filter fun x => P.Solves A ρ x

variable [Finite Ω] [Nonempty Ω] (gen : Generation) (parents : List (List Ω)) (φ : List Ω → ℝ)

/-- One child of `x` in the generation `gen`. -/
def child (x : List Ω) : Law (List Ω) := (randomList Ω (gen.errors - x.length)).map (x ++ ·)

theorem ex_children_prod : ((gen.children parents).ex fun nodes => (nodes.map φ).prod) =
    (parents.map fun x => (child gen x).ex φ ^ gen.branching).prod := by
  refine (ex_mapM_prod (child gen) _ φ).trans ?_
  induction parents <;> simp [*]

theorem ex_children_sum : ((gen.children parents).ex fun nodes => (nodes.map φ).sum) =
    (parents.map fun x => gen.branching * (child gen x).ex φ).sum := by
  refine (ex_mapM_sum (child gen) _ φ).trans ?_
  induction parents <;> simp [*]

variable {gen parents} in
theorem length_children {nodes : List (List Ω)} (h : nodes ∈ (gen.children parents).support) :
    nodes.length = parents.length * gen.branching := by
  simpa using length_of_mem_support_mapM (child gen) _ nodes h

variable {gen} in
/-- Each node is distributed as a fresh instance. -/
theorem ex_ex_child {v : ℕ} (le : v ≤ gen.errors) :
    ((randomList Ω v).ex fun x => (child gen x).ex φ) = (randomList Ω gen.errors).ex φ := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le le
  rw [hb, randomList_add, Law.ex_bind]
  exact Law.ex_congr_support _ fun x hx => by rw [child, mem_support_randomList.1 hx, hb, Nat.add_sub_cancel_left]

/-! ## Growing a tree -/

variable (P : Problem Ω Setup Input Output) (A : Input → Output) (ρ : Setup) (later : List Generation)

/-- A generation takes one call for each of its nodes. Then the tree is marked, or it grows on from the solved nodes. -/
theorem counted_grow : (P.grow ρ (gen :: later) parents).counted A = (gen.children parents).bind fun nodes =>
    (if gen.threshold < (solvedAmong P A ρ nodes).length then .pure (true, 0)
      else (P.grow ρ later (solvedAmong P A ρ nodes)).counted A : Law (Bool × ℕ)).map fun r => (r.1, nodes.length + r.2) := by
  have tried (nodes : List (List Ω)) : (nodes.filterM (P.tryOn ρ)).counted A = .pure (solvedAmong P A ρ nodes, nodes.length) :=
    Procedure.counted_filterM A (fun _ => rfl) nodes
  rw [Problem.grow, Procedure.counted]
  refine Law.bind_congr _ fun nodes => ?_
  rw [Procedure.bind_eq, Procedure.counted_bind, tried, Law.pure_bind]
  split_ifs <;> rfl

/-- The probability that a tree gets marked. -/
theorem warns_grow : warns (P.grow ρ (gen :: later) parents) A = (gen.children parents).ex fun nodes =>
    if gen.threshold < (solvedAmong P A ρ nodes).length then 1 else warns (P.grow ρ later (solvedAmong P A ρ nodes)) A := by
  simp only [warns, Procedure.run_eq_counted, counted_grow, Law.pr_map, Law.pr_bind]
  exact Law.ex_congr _ fun nodes => by split_ifs <;> simp [Law.pr_pure]

@[simp] theorem warns_grow_nil : warns (P.grow ρ [] parents) A = 0 := by
  simp [warns, Problem.grow, Procedure.run, Law.pr_pure]

/-- The exponential moment of a tree's calls. -/
theorem moment_grow (θ : ℝ) : (P.grow ρ (gen :: later) parents).moment A θ =
    Real.exp (θ * (parents.length * gen.branching)) * (gen.children parents).ex fun nodes =>
      if gen.threshold < (solvedAmong P A ρ nodes).length then 1
      else (P.grow ρ later (solvedAmong P A ρ nodes)).moment A θ := by
  rw [← Law.ex_const_mul, Procedure.moment, counted_grow, Law.ex_bind]
  refine Law.ex_congr_support _ fun nodes h => ?_
  split_ifs <;> simp [Procedure.moment, length_children h, mul_add, Real.exp_add, Law.ex_const_mul]

end EarlyWarning.Tests
