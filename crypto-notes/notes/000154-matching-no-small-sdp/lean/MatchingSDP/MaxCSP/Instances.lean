import MatchingSDP.Definitions
import Shared.Probability.Fourier.Degree

/-!
# The value of an instance

The value is an average of indicator functions, each of which depends on three variables. An instance can be copied onto
other variables.
-/

noncomputable section

namespace MatchingSDP

open Finset Cube

variable {n v m : ℕ} (P : Predicate)

/-- The truth values of the three literals of a constraint. -/
def Constraint.literals (C : Constraint n) (x : Fin n → Bool) : Fin 3 → Bool := fun i => x (C.var i) == C.sign i

/-- A function of the literals of one constraint has degree at most three. -/
theorem Constraint.degreeLE (C : Constraint n) (g : (Fin 3 → Bool) → ℝ) : DegreeLE (fun x => g (C.literals x)) 3 :=
  degreeLE_of_dependsOn (J := univ.map C.var)
    (fun x y same => congrArg g (funext fun i => congrArg (· == _) (same _ (mem_map_of_mem _ (mem_univ i))))) (by simp)

/-- The indicator function of a predicate. -/
def Predicate.indicator (b : Fin 3 → Bool) : ℝ := if P b then 1 else 0

theorem value_ofFn (C : Fin m → Constraint n) (x : Fin n → Bool) :
    value P (List.ofFn C) x = (∑ j, P.indicator ((C j).literals x)) / m := by
  rw [value, List.length_ofFn]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, Nat.cast_add, ih, Fin.sum_univ_succ, add_comm]
    push_cast
    rfl

theorem value_nonneg (I : Instance n) (x : Fin n → Bool) : 0 ≤ value P I x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem degreeLE_value (I : Instance n) : DegreeLE (value P I) 3 := by
  rw [← List.ofFn_get I, funext (value_ofFn P I.get)]
  exact (DegreeLE.sum fun j _ => (I.get j).degreeLE P.indicator).div_const _

/-- The instance `I`, written on the variables `e 0, e 1, …`. -/
def Instance.rename (I : Instance v) (e : Fin v ↪ Fin n) : Instance n := I.map fun C => ⟨C.var.trans e, C.sign⟩

theorem Instance.rename_mem {I : Instance v} (h : I ∈ simpleInstances v) (e : Fin v ↪ Fin n) :
    I.rename e ∈ simpleInstances n :=
  ⟨fun empty => h.1 (List.map_eq_nil_iff.1 empty), List.pairwise_map.2 <| h.2.imp fun ne same =>
    ne (e.injective.image_injective (by rw [← Set.range_comp, ← Set.range_comp]; exact same))⟩

theorem value_rename (I : Instance v) (e : Fin v ↪ Fin n) (x : Fin n → Bool) :
    value P (I.rename e) x = value P I fun u => x (e u) := by
  simp only [value, Instance.rename, List.countP_map, List.length_map]
  rfl

end MatchingSDP
