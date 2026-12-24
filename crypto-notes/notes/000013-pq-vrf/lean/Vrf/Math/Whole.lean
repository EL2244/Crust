import Common.Dist
import Shared.QueryTrees.Prog
import Common.Tools.Given
import Common.Tools.Mean
/-! # A random oracle on finitely many points is a table drawn whole -/
noncomputable section
namespace Vrf.Rewind
open Classical Common Finset Function
open scoped ENNReal
variable {Z V C α : Type} [Fintype Z] [Fintype V] [Nonempty V]

/-- `get` reads a part of an answer and `put` sets it. -/
structure Lens (get : V → C) (put : V → C → V) : Prop where
  get_put : ∀ v c, get (put v c) = c
  put_get : ∀ v, put v (get v) = v
  put_put : ∀ v c c', put (put v c) c' = put v c'
theorem Lens.mean [Fintype C] [Nonempty C] {get : V → C} {put : V → C → V} (h : Lens get put) (f : V → ℝ≥0∞) :
    mean (unif V) f = mean (unif V) fun v => mean (unif C) fun c => f (put v c) := by
  have inv : Involutive fun x : V × C => (put x.1 x.2, get x.1) := fun x => by simp [h.get_put, h.put_get, h.put_put]
  rw [← mean_unif_prod fun x : V × C => f (put x.1 x.2)]
  refine Eq.trans ?_ (mean_unif_equiv inv.toPerm fun x => f x.1).symm
  simp [mean_unif_prod]
omit [Fintype Z] [Fintype V] [Nonempty V] in
theorem lens_update (z : Z) : Lens (fun g : Z → V => g z) (fun g v => update g z v) := ⟨by simp, by simp, by simp⟩
theorem mean_update (z : Z) (f : (Z → V) → ℝ≥0∞) :
    mean (unif (Z → V)) f = mean (unif (Z → V)) fun g => mean (unif V) fun v => f (update g z v) := (lens_update z).mean f
theorem random_eq (p : Prog Z (fun _ => V) α) (T : Z → Option V) (φ : α → ℝ≥0∞) :
    mean (lawWith (Env.random fun _ => unif V).answer p T) (fun r => φ r.1) =
      mean (unif (Z → V)) fun g => mean (fixed (fun z => (T z).getD (g z)) p) φ := by
  induction p generalizing T with
  | ret x => simp [lawWith, fixed]
  | draw p k ih => simp only [lawWith, fixed, mean_bind, ih]; exact mean_comm ..
  | ask z k ih =>
    simp only [lawWith, fixed, mean_bind]
    refine (mean_congr _ fun r _ => ih r.1 r.2).trans ?_
    simp only [Env.random]
    cases h : T z with
    | some v => simp
    | none =>
      simp only [mean_map]
      conv_rhs => rw [mean_update z, mean_comm]
      congr 1; funext v; congr 1; funext g
      simp only [Option.getD_none, update_self]; congr 2; funext z'
      by_cases e : z' = z
      · subst e; simp [h]
      · simp [update_of_ne e]
end Vrf.Rewind
