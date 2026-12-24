import AverageThreeSum.Method.Listing
import AverageThreeSum.Method.Shearer

/-!
# Getting every clique out of the solver (Lemmas 7.6 and 7.7)

A piece of a graph already has the shape that the solver expects, so no sample is needed. But the solver has only
promised to find a random clique with random weights, so we disguise the clique that we are after. And it might always
fail on the rest of our graph, so we give it new chances by redrawing most of the weights.

The paper permutes the vertices within each part. Here they are numbered cyclically, and rotating them is enough.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles
open MerklePuzzles.Hypergraph (clique)
open scoped BigOperators Classical

variable {V : Type} [AddCommGroup V]

/-! ## Any zero can be disguised as a random one -/

section
variable {J C P : Type} [AddCommGroup J] [AddCommGroup P] (H : Hypergraph J C P)

/-- The position of the hyperedge `j` in the class `t`. For a clique, this is its edge between two given parts. -/
def positionOf (j : J) (t : C) : C × P := (t, H.place t j)

/-- Move every hyperedge by `ψ`, and add `γ t` to all the entries of the class `t`. -/
def disguised (ψ : J) (γ : C → V) (W : Table C P V) : Table C P V := fun e => W (e.1, e.2 - H.place e.1 ψ) + γ e.1

theorem disguised_plant (ψ j : J) (γ a : C → V) (W : Table C P V) :
    disguised H ψ γ (H.plant j a W) = H.plant (j + ψ) (a + γ) (disguised H ψ γ W) := by
  funext e
  by_cases on : e.2 = H.place e.1 j + H.place e.1 ψ <;>
    simp [disguised, Hypergraph.plant, H.place_add, sub_eq_iff_eq_add, on]

variable [Fintype C] [Finite P] [Finite V]

theorem law_disguised (ψ : J) (γ : C → V) : law (disguised H ψ γ) = unif (Table C P V) :=
  law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun W e => W (e.1, e.2 + H.place e.1 ψ) - γ e.1,
    fun _ => funext fun _ => by simp [disguised], fun _ => funext fun _ => by simp [disguised]⟩)

variable [Fintype J] (A : Table C P V × V → Law (Set J))

/-- Call the solver on a disguised table, in which every zero has the sum of the `γ t` as its target, and move its
answers back. -/
def askDisguised (W : Table C P V) : Law (Set J) :=
  (unif (J × (C → V))).bind fun ω => (A (disguised H ω.1 ω.2 W, ∑ t, ω.2 t)).map (Set.image (· - ω.1))

/-- Whatever the zero `j` and its entries `a` are, the solver has its usual chance to find it among uniform entries. -/
theorem askDisguised_lists (j : J) {a : C → V} (zero : ∑ t, a t = 0) :
    ((unif (Table C P V)).ex fun W => (askDisguised H A (H.plant j a W)).pr (j ∈ ·)) =
      𝔼 j', listsTarget (positionOf H) A j' := by
  have back (ψ : J) (S : Set J) : j ∈ (· - ψ) '' S ↔ j + ψ ∈ S := by simp [sub_eq_iff_eq_add]
  have target (j' : J) (γ : C → V) (W : Table C P V) : ∑ t, H.plant j' (a + γ) W (positionOf H j' t) = ∑ t, γ t := by
    simp [positionOf, Hypergraph.plant, Finset.sum_add_distrib, zero]
  simp only [askDisguised, Law.pr_bind, Law.pr_map, back, disguised_plant]
  -- The hyperedge `j + ψ` is uniform,
  rw [Law.ex_comm, ex_unif_pair, expect_eq_ex, ← ex_unif_comp (law_add_left j) (listsTarget (positionOf H) A)]
  refine Law.ex_congr _ fun ψ => Eq.symm ?_
  -- so are its entries `a + γ`,
  rw [listsTarget, H.ex_plant (j + ψ), ← ex_unif_comp (law_add_left a)]
  simp only [target]
  -- and so is the rest of the table.
  exact Law.ex_congr _ fun γ => (ex_unif_comp (law_disguised H ψ γ) _).symm

end

/-! ## Redrawing most of the weights -/

/-- Weights in `V` on the complete graph with `k` parts of `n` vertices, as a table. -/
abbrev GraphTable (k n : ℕ) (V : Type) : Type := Table (Pair k) (ZMod n × ZMod n) V

/-- Each vertex has drawn one of `m` lots, and is *selected* if it has drawn zero. -/
abbrev Lots (k n m : ℕ) : Type := Fin k × ZMod n → ZMod m

variable {k n m : ℕ}

/-- The edge `e` joins two selected vertices. -/
abbrev Kept (lot : Lots k n m) (e : Pair k × ZMod n × ZMod n) : Prop :=
  lot (e.1.val.1, e.2.1) = 0 ∧ lot (e.1.val.2, e.2.2) = 0

/-- Keep the weights between selected vertices, and replace all the others. -/
def redrawn (lot : Lots k n m) (W fresh : GraphTable k n V) : GraphTable k n V :=
  fun e => if Kept lot e then W e else fresh e

variable (A : GraphTable k n V → Law (Set (Fin k → ZMod n))) (j : Fin k → ZMod n)

/-- Select the vertices of the clique `j` as well. -/
private def selecting (lot : Lots k n m) : Lots k n m := Function.extend (fun p => (p, j p)) 0 lot

private theorem vertices_injective : Function.Injective fun p => (p, j p) := fun _ _ => congrArg Prod.fst

/-- An edge outside `j` has an end outside `j`, and is kept only if that vertex is selected. -/
private theorem exists_end_outside (e : Pair k × ZMod n × ZMod n) :
    ∃ x, ∀ lot : Lots k n m, Kept (selecting j lot) e ∧ e.2 ≠ (j e.1.val.1, j e.1.val.2) → lot x = 0 := by
  have outside {p : Fin k} {v : ZMod n} (other : v ≠ j p) (lot : Lots k n m) : lot (p, v) = selecting j lot (p, v) :=
    (Function.extend_apply' _ _ _ (by simpa using other.symm)).symm
  by_cases first : e.2.1 = j e.1.val.1
  · exact ⟨_, fun lot h => (outside (fun second => h.2 (Prod.ext first second)) lot).trans h.1.2⟩
  · exact ⟨_, fun lot h => (outside first lot).trans h.1.1⟩

variable [NeZero n] [NeZero m] [Finite V]

/-- All the vertices of `j` are selected with probability `m ^ (-k)`. -/
private theorem ex_selecting_le {φ : Lots k n m → ℝ} (nonneg : ∀ lot, 0 ≤ φ lot) :
    ((unif (Lots k n m)).ex fun lot => φ (selecting j lot)) ≤ m ^ k * (unif (Lots k n m)).ex φ := by
  rw [← div_le_iff₀' (pow_pos (Nat.cast_pos.2 (NeZero.pos m)) k), ← ex_unif_comp (law_extend (vertices_injective j)) φ,
    ex_unif_pair, ← Law.ex_div_const]
  refine Law.ex_mono _ fun lot => le_of_eq_of_le ?_ (Law.mass_mul_le_ex _ (fun _ => nonneg _) 0)
  simp [mass_unif, div_eq_inv_mul, selecting]

variable (m) in
/-- Select each vertex with probability `1 / m`, redraw the weights that are not kept, and run `A`. -/
def afterRedrawing (W : GraphTable k n V) : Law (Set (Fin k → ZMod n)) :=
  (unif (Lots k n m × GraphTable k n V)).bind fun ω => A (redrawn ω.1 W ω.2)

variable [Fact (2 ≤ k)] (weights : Pair k → V)

/-- The chance that a run with these lots lists `j`, if the graph has the `weights` on `j` and is `W` elsewhere. -/
private def chance (lot : Lots k n m) (W : GraphTable k n V) : ℝ :=
  (unif (GraphTable k n V)).ex fun fresh => (A (redrawn lot ((clique k n).plant j weights W) fresh)).pr (j ∈ ·)

omit [NeZero m] in
private theorem chance_nonneg (lot : Lots k n m) (W : GraphTable k n V) : 0 ≤ chance A j weights lot W :=
  Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

/-- A run that selects the vertices of `j` reads any other weight with probability at most `1 / m`. -/
private theorem chance_readsRarely :
    ReadsRarely (unif (Lots k n m)) (fun lot => chance A j weights (selecting j lot)) m := by
  refine ⟨fun _ _ => chance_nonneg .., fun _ _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..,
    fun lot => {e | Kept (selecting j lot) e ∧ e.2 ≠ (clique k n).place e.1 j}, fun e => ?_, fun lot W W' same => ?_⟩
  · obtain ⟨x, selected⟩ := exists_end_outside (m := m) j e
    rw [← le_div_iff₀' (Nat.cast_pos.2 (NeZero.pos m))]
    refine (Law.pr_mono _ selected).trans_eq ?_
    rw [pr_eq_of_unif (law_apply (K := fun _ => ZMod m) x) 0, ZMod.card]
  · refine Law.ex_congr _ fun fresh => congrArg (fun W => (A W).pr _) (funext fun e => ?_)
    unfold redrawn Hypergraph.plant
    split_ifs with kept on
    exacts [rfl, same e ⟨kept, on⟩, rfl]

omit [NeZero m] in
/-- In such a run, the graph that `A` sees has the same distribution as ours. -/
private theorem ex_chance (lot : Lots k n m) : (unif (GraphTable k n V)).ex (chance A j weights (selecting j lot)) =
    (unif (GraphTable k n V)).ex fun W => (A ((clique k n).plant j weights W)).pr (j ∈ ·) := by
  symm
  rw [← ex_unif_comp (law_piecewise (K := fun _ => V) (Kept (selecting j lot))), ex_unif_pair, Law.ex_comm]
  refine Law.ex_congr _ fun W => Law.ex_congr _ fun fresh => congrArg (fun W => (A W).pr _) (funext fun ⟨t, edge⟩ => ?_)
  by_cases on : edge = (clique k n).place t j
  · have kept : Kept (selecting j lot) (t, (clique k n).place t j) :=
      ⟨(vertices_injective j).extend_apply 0 lot _, (vertices_injective j).extend_apply 0 lot _⟩
    simp [redrawn, Hypergraph.plant, on, kept]
  · simp [redrawn, Hypergraph.plant, on]

/-- **Lemma 7.6.** Fix the weights on the clique `j`, and let `A` list `j` with probability `a / m` when the other
weights are uniform. Then `m ^ (k + 1)` runs on redrawn copies of one such graph all miss `j` with probability at most
`exp (-a / 2)`. -/
theorem redrawing_misses {a : ℝ}
    (success : a ≤ m * (unif (GraphTable k n V)).ex fun W => (A ((clique k n).plant j weights W)).pr (j ∈ ·)) :
    ((unif (GraphTable k n V)).ex fun W =>
      (1 - (afterRedrawing m A ((clique k n).plant j weights W)).pr (j ∈ ·)) ^ m ^ (k + 1)) ≤ Real.exp (-(a / 2)) := by
  refine (chance_readsRarely (m := m) A j weights).all_fail_le (fun _ => Law.pr_le_one ..) (fun W => ?_)
    (by simpa only [ex_chance, Law.ex_const] using success)
  rw [Nat.cast_pow, pow_succ', mul_assoc, afterRedrawing, Law.pr_bind, ex_unif_pair]
  exact mul_le_mul_of_nonneg_left (ex_selecting_le j (chance_nonneg A j weights · W)) m.cast_nonneg

/-- **Lemma 7.7.** With `m` about `a / p`, these runs miss a given clique of weight zero with probability at most
`exp (-a / 2)`. -/
theorem cliques_miss (A : GraphTable k n V × V → Law (Set (Fin k → ZMod n))) {a : ℝ}
    (success : a ≤ m * 𝔼 j, listsTarget (positionOf (clique k n)) A j) :
    MissesAtMost (clique k n)
      (fun W => collect fun _ : Fin (m ^ (k + 1)) => afterRedrawing m (askDisguised (clique k n) A) W)
      (Real.exp (-(a / 2))) :=
  missesAtMost_collect _ (Real.exp_pos _).le fun j weights zero =>
    redrawing_misses _ j weights (by rwa [askDisguised_lists _ A j zero])

end AverageThreeSum
