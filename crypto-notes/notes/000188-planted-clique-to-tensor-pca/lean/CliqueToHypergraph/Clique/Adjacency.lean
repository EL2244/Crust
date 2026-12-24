import CliqueToHypergraph.Circuits.Tactic

/-!
# Reading the graph

Pairs that have not been read yet are still independent signs, whatever has been computed from the others.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {N : ℕ}

/-- The sign of the pair `u, v`. A vertex counts as adjacent to itself. -/
def adjacent (G : Graph N) (u v : Fin N) : Bool := if h : u = v then true else G ⟨{u, v}, card_pair h⟩

theorem adjacent_comm (G : Graph N) (u v : Fin N) : adjacent G u v = adjacent G v u := by
  simp only [adjacent, eq_comm (a := u), pair_comm u]

/-- The simple graph that the bits describe. -/
def toSimpleGraph (G : Graph N) : SimpleGraph (Fin N) := .fromRel fun u v => adjacent G u v

theorem toSimpleGraph_adj {G : Graph N} {u v : Fin N} : (toSimpleGraph G).Adj u v ↔ u ≠ v ∧ adjacent G u v := by
  rw [toSimpleGraph, SimpleGraph.fromRel_adj, adjacent_comm G v, or_self]

theorem isClique_iff_adjacent {G : Graph N} {S : Finset (Fin N)} :
    (toSimpleGraph G).IsClique (S : Set (Fin N)) ↔ ∀ u ∈ S, ∀ v ∈ S, adjacent G u v := by
  have loop (u) : adjacent G u u := dite_eq_left rfl
  simp only [SimpleGraph.IsClique, Set.Pairwise, toSimpleGraph_adj, mem_coe]
  grind

@[fun_prop] theorem isProj_adjacent {X : Type} [Bits X] {G : X → Graph N} (h : IsProj G) (u v : Fin N) :
    IsProj fun x => adjacent (G x) u v := by
  unfold adjacent
  split_ifs
  exacts [.const _, (IsProj.apply _).comp h]

/-- Distinct pairs across a cut are independent signs. -/
theorem withClique_map_adjacent {ι : Type} [Fintype ι] (X : Finset (Fin N)) (a b : ι → Fin N)
    (across : ∀ i j, a i ≠ b j) (distinct : ∀ i j, a i = a j → b i = b j → i = j) :
    ((withClique X).map fun G i => adjacent G (a i) (b i)) = signs fun i => if a i ∈ X ∧ b i ∈ X then 1 else 0 := by
  have injective : Function.Injective fun i => (⟨{a i, b i}, card_pair (across i i)⟩ : Edge 2 N) := fun i j e => by
    have e : ({a i, b i} : Finset (Fin N)) ⊆ {a j, b j} := (congrArg Subtype.val e).le
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at e
    exact distinct i j (e.1.resolve_right (across i j)) (e.2.resolve_left (across j i).symm)
  simp only [adjacent, dite_eq_right (across _ _), withClique_eq, planted_map_comp _ _ injective, insert_subset_iff,
    singleton_subset_iff]
  exact planted_eq _ _

/-- The set `V G` lies inside `U`, and is chosen by reading only pairs inside `U`. -/
structure ChosenInside (U : Finset (Fin N)) (V : Graph N → Finset (Fin N)) : Prop where
  subset : ∀ G, V G ⊆ U
  reads : DependsOn V {e | e.1 ⊆ U}

theorem adjacent_congr {G G' : Graph N} {u v : Fin N} (h : ∀ e : Edge 2 N, e.1 = {u, v} → G e = G' e) :
    adjacent G u v = adjacent G' u v := by
  unfold adjacent
  split_ifs
  exacts [rfl, h _ rfl]

/-- For the row of a vertex outside `U`, a set that is chosen inside `U` is as good as a fixed set. -/
theorem ChosenInside.pr_row_le {U : Finset (Fin N)} {V : Graph N → Finset (Fin N)} (h : ChosenInside U V)
    (X : Finset (Fin N)) {u : Fin N} (fresh : u ∉ U) (bad : Finset (Fin N) → (Fin N → Bool) → Prop) {δ : ℝ}
    (fixed : ∀ V ⊆ U, ((withClique X).pr fun G => bad V (adjacent G u)) ≤ δ) :
    ((withClique X).pr fun G => bad (V G) (adjacent G u)) ≤ δ := by
  have resample : ((withClique X).bind fun G => (withClique X).map fun G' e => if u ∈ e.1 then G' e else G e)
      = withClique X := by
    rw [withClique_eq]; exact Law.pi_resample _ fun e : Edge 2 N => u ∈ e.1
  rw [← resample, Law.pr_bind]
  refine Law.ex_le_const _ fun G => (Law.pr_congr (withClique X) fun G' => ?_).trans_le (fixed (V G) (h.subset G))
  exact iff_of_eq <| congrArg₂ bad (h.reads fun e inside => ite_eq_right fun mem => fresh (inside mem)) <|
    funext fun v => adjacent_congr fun e pair => ite_eq_left (pair ▸ mem_insert_self _ _)

end CliqueToHypergraph
