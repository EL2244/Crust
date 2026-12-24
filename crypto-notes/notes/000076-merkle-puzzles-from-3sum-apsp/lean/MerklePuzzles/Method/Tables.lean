import MerklePuzzles.Definitions.Construction.Function
import Shared.Probability.Basic
import Shared.Probability.Triangular

/-!
# Tables with given entries on one hyperedge

Whether a hyperedge is a false positive depends only on the entries on it. So the analysis fixes these entries, and
leaves all the others uniform.
-/

noncomputable section
namespace MerklePuzzles
namespace Hypergraph
variable {J C P V V' : Type} [AddCommGroup J] [AddCommGroup P] (H : Hypergraph J C P)

open Classical in
/-- The table with the entries `a` on the hyperedge `j`, and those of `W` elsewhere. -/
def plant (j : J) (a : C → V) (W : Table C P V) : Table C P V := fun e => if e.2 = H.place e.1 j then a e.1 else W e

@[simp] theorem sum_plant [Fintype C] [AddCommMonoid V] (j : J) (a : C → V) (W : Table C P V) :
    H.sum (H.plant j a W) j = ∑ t, a t := by
  simp [sum, plant]

variable [Finite C] [Finite P] [Finite V] [Nonempty V] [Finite V'] [Nonempty V']

/-- To draw a uniform table, one may draw the entries on `j` first. -/
theorem ex_plant (j : J) (φ : Table C P V → ℝ) :
    (unif (Table C P V)).ex φ = (unif (C → V)).ex fun a => (unif (Table C P V)).ex fun W => φ (H.plant j a W) := by
  let swap (p : (C → V) × Table C P V) : (C → V) × Table C P V := (fun t => p.2 (t, H.place t j), H.plant j p.1 p.2)
  have twice : Function.Involutive swap := fun p => by
    refine Prod.ext (funext fun t => by simp [swap, plant]) (funext fun ⟨t, z⟩ => ?_)
    by_cases h : z = H.place t j <;> simp [swap, plant, h]
  have := ex_unif_comp (law_bijective twice.bijective) fun p => φ p.2
  simpa only [ex_unif_pair, Law.ex_const] using this.symm

/-- A bijection at each position leaves the entries outside `j` uniform. -/
theorem ex_map_plant (j : J) (a : C → V) {f : C × P → V → V'} (hf : ∀ e, Function.Bijective (f e))
    (φ : Table C P V' → ℝ) :
    ((unif (Table C P V)).ex fun W => φ fun e => f e (H.plant j a W e)) =
      (unif (Table C P V')).ex fun W => φ (H.plant j (fun t => f (t, H.place t j) (a t)) W) := by
  rw [← ex_unif_comp (law_pi_unif (K := fun _ => V) (K' := fun _ => V') fun e => law_bijective (hf e))]
  refine Law.ex_congr _ fun W => congrArg φ (funext fun ⟨t, z⟩ => ?_)
  by_cases h : z = H.place t j <;> simp [plant, h]

end Hypergraph
end MerklePuzzles
