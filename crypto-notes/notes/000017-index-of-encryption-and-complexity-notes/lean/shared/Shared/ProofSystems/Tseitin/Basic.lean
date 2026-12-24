import Shared.ProofSystems.Tseitin
/-!
# What a Tseitin formula says, and how large it is

The clauses express the parity conditions (`holds_formula`). They contradict each other if the total charge is odd
(`not_satisfiable`). On a graph of degree at most `d` there are at most `2 ^ d` clauses for each vertex, of width at most `d`.
-/
namespace ProofSystems.Tseitin
open Finset
variable {V E : Type} [Fintype E] {G : Multigraph V E} {charge : V → ZMod 2} {d : ℕ}

theorem mem_cut_singleton {u : V} {e : E} : e ∈ G.cut {u} ↔ (G.tail e = u ↔ G.head e ≠ u) := by
  simp [Multigraph.cut]

theorem card_cut_singleton_le (u : V) : (G.cut {u}).card ≤ G.degree u := by
  classical
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  have := mem_cut_singleton.1 he
  simp only [mem_union, mem_filter, mem_univ, true_and]
  grind

/-- Each edge is counted at both of its ends. -/
theorem sum_sum_cut [Fintype V] (G : Multigraph V E) (y : E → ZMod 2) : ∑ u, ∑ e ∈ G.cut {u}, y e = 0 := by
  classical
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  have ends (u : V) : ∑ e ∈ G.cut {u}, y e = ∑ e, ((if G.tail e = u then y e else 0) + if G.head e = u then y e else 0) := by
    rw [Multigraph.cut, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h₁ : G.tail e = u <;> by_cases h₂ : G.head e = u <;> simp [h₁, h₂, twice]
  rw [sum_congr rfl fun u _ => ends u, sum_comm]
  exact sum_eq_zero fun e _ => by simp [sum_add_distrib, twice]

variable [DecidableEq E]

theorem holds_clausesAt {u : V} {x : E → Bool} : (clausesAt G charge u).Holds x ↔ HoldsAt G charge u x := by
  have one (T : Finset E) (hT : T ⊆ G.cut {u}) :
      Clause.Holds ((G.cut {u}).toList.map fun e => (e, decide (e ∉ T))) x ↔ (G.cut {u}).filter (fun e => x e) ≠ T := by
    constructor
    · rintro ⟨l, hl, hx⟩ rfl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      simp [mem_toList.1 he] at hx
    · intro h
      by_contra none
      refine h (Finset.ext fun e => ?_)
      by_cases he : e ∈ G.cut {u}
      · have : x e ≠ decide (e ∉ T) := fun hx => none ⟨_, List.mem_map_of_mem (mem_toList.2 he), hx⟩
        by_cases heT : e ∈ T <;> simpa [he, heT] using this
      · simpa [he] using fun heT => he (hT heT)
  simp only [CNF.Holds, clausesAt, List.forall_mem_map, mem_toList, mem_filter, mem_powerset]
  constructor
  · intro h
    by_contra wrong
    exact (one _ (filter_subset _ _)).1 (h _ ⟨filter_subset _ _, wrong⟩) rfl
  · exact fun h T hT => (one T hT.1).2 fun e => hT.2 (e ▸ h)

/-- The variables of a clause at `u` are the edges at `u`, each listed once. -/
theorem map_fst_of_mem_clausesAt {u : V} {C : Clause E} (h : C ∈ clausesAt G charge u) :
    C.map Prod.fst = (G.cut {u}).toList := by
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 h
  simp [Function.comp_def]

variable [Fintype V]

theorem mem_formula {C : Clause E} : C ∈ formula G charge ↔ ∃ u, C ∈ clausesAt G charge u := by
  simp [formula]

theorem holds_formula {x : E → Bool} : (formula G charge).Holds x ↔ ∀ u, HoldsAt G charge u x :=
  ⟨fun h u => holds_clausesAt.1 fun C hC => h C (mem_formula.2 ⟨u, hC⟩),
    fun h C hC => (mem_formula.1 hC).elim fun u => holds_clausesAt.2 (h u) C⟩

/-- A Tseitin formula with odd total charge has no solution. -/
theorem not_satisfiable (odd : ∑ u, charge u = 1) : ¬(formula G charge).Satisfiable := by
  rintro ⟨x, hx⟩
  have local_sum (u : V) : charge u = ∑ e ∈ G.cut {u}, if x e then 1 else 0 := by
    rw [← holds_formula.1 hx u]; simp
  rw [sum_congr rfl fun u _ => local_sum u, sum_sum_cut] at odd
  exact absurd odd (by decide)

theorem widthAtMost_formula (hd : ∀ u, G.degree u ≤ d) : (formula G charge).WidthAtMost d := by
  intro C hC
  obtain ⟨u, hu⟩ := mem_formula.1 hC
  rw [← List.length_map Prod.fst, map_fst_of_mem_clausesAt hu, length_toList]
  exact (card_cut_singleton_le u).trans (hd u)

theorem length_formula_le (hd : ∀ u, G.degree u ≤ d) : (formula G charge).length ≤ Fintype.card V * 2 ^ d := by
  have one (u : V) : (clausesAt G charge u).length ≤ 2 ^ d := by
    rw [clausesAt, List.length_map, length_toList]
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((card_cut_singleton_le u).trans (hd u))
  rw [← card_univ, ← length_toList, formula]
  induction (univ : Finset V).toList with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := one u
    omega

end ProofSystems.Tseitin
