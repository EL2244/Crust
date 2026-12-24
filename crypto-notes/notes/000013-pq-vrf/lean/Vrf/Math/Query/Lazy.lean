import Vrf.Math.Query.Redraw
import Common.Tools.OracleTable
/-! # An oracle that is drawn as it is asked is an oracle drawn whole -/
noncomputable section
namespace Vrf.Bounds
open Classical Common Function
open scoped ENNReal
variable {P α : Type} {Y : P → Type} [Fintype P] [∀ p, Fintype (Y p)] [∀ p, Nonempty (Y p)]

/-- The lazy oracle from the table `T`, with its last table. -/
theorem lawWith_random (p : Prog P Y α) (T : Table P Y) :
    lawWith (σ := Table P Y) (ro fun z => unif (Y z)) p T =
      (oracle P Y).bind fun H => (logged (T.onto H) p).map fun r => (r.1, T.union (Table.ofLog r.2)) := by
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map]
  induction p generalizing T with
  | ret a =>
    have : T.union (Table.ofLog []) = T := funext fun z => by rcases e : T z with _ | y <;> simp [Table.union, Table.ofLog, e]
    simp [lawWith, logged, this]
  | draw q k ih => simp only [lawWith, logged, mean_bind, ih]; exact mean_comm _ _ _
  | ask z k ih =>
    rcases e : T z with _ | y
    · have u (v : Y z) (V) : Table.union (update T z (some v)) (Table.ofLog V) = T.union (Table.ofLog (⟨z, v⟩ :: V)) :=
        funext fun x => by
          by_cases c : x = z
          · subst c; simp [Table.union, Table.ofLog, e]
          · simp [Table.union, Table.ofLog, c]
      have n := Table.not_has.2 e
      rw [mean_oracle_update z, mean_comm]
      simp only [lawWith, ro_none _ e, mean_bind, mean_map, logged, Table.onto_of_not_has n, update_self]
      congr 1; funext v
      have := ih v (update T z (some v))
      simp only [Table.onto_update _ _ n, u] at this
      exact this
    · have u (V) : T.union (Table.ofLog (⟨z, y⟩ :: V)) = T.union (Table.ofLog V) :=
        funext fun x => by
          by_cases c : x = z
          · subst c; simp [Table.union, e]
          · simp [Table.union, Table.ofLog, c]
      simp only [lawWith, ro_some _ e, PMF.pure_bind, logged, mean_map, Table.onto_of_some e, u]
      exact ih y T
theorem lazy_eq (p : Prog P Y α) (T : Table P Y) :
    lazy (fun z => unif (Y z)) p T = (oracle P Y).bind fun H => fixed (T.onto H) p := by
  refine (lazy_eq_lawWith _ p T).trans ((congrArg (PMF.map Prod.fst) (lawWith_random p T)).trans ?_)
  simp only [PMF.map_bind, PMF.map_comp, ← logged_fst]; rfl
/-- **Lazy is whole.** -/
theorem law_random (p : Prog P Y α) : (Env.random fun z => unif (Y z)).law p = (oracle P Y).bind fun H => fixed H p := by
  rw [Env.law_random, lazy_eq]; simp only [Table.onto_empty]
theorem pr_random (p : Prog P Y Prop) :
    (Env.random fun z => unif (Y z)).Pr p = chance ((oracle P Y).bind fun H => fixed H p) id := by
  rw [Env.Pr, law_random, chance_eq]; exact congrArg _ (mean_ind_true _).symm
end Vrf.Bounds
