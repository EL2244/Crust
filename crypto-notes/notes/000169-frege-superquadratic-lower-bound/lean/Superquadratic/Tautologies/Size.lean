import Superquadratic.Geometry
import Superquadratic.Parameters
import Superquadratic.Tautologies.Meaning
/-!
# The constraints are few and small, and each mentions three neighboring sites

A constraint nests at most 33 connectives and quantifiers, and each quantifier ranges over O(μ) values.
-/
namespace Superquadratic
open ProofSystems.Frege
variable [Parameters]

theorem length_constraints : constraints.length = (area + 1) * N := by
  simp [constraints, sites, indexTuples, strings, List.map_const', area, N_eq_two_pow, add_mul]

/-- The formula has at most (42μ + 9)^e symbols, and its variables belong only to sites in X. -/
structure Small (X : Set Site) (e : ℕ) (A : Formula Variable) : Prop where
  size_le : A.size ≤ (42 * μ + 9) ^ e
  site_mem : ∀ v ∈ A.vars, ∀ x, v.BelongsTo x → x ∈ X

namespace Small
variable {X : Set Site} {e : ℕ} {A B : Formula Variable} {α : Type} {l : List α} {f : α → Formula Variable}

private theorem base_pos (e : ℕ) : 0 < (42 * μ + 9) ^ e := by positivity

protected theorem var {v : Variable} (h : ∀ x, v.BelongsTo x → x ∈ X) : Small X e (.var v) :=
  ⟨base_pos e, by simpa [Formula.vars] using h⟩

protected theorem const {c : Bool} : Small X e (.const c) := ⟨base_pos e, by simp [Formula.vars]⟩

/-- One more level, made of at most 21μ + 4 parts. -/
theorem of_parts (parts : List (Formula Variable)) (small : ∀ B ∈ parts, Small X e B) (few : parts.length ≤ 21 * μ + 4)
    (size : A.size ≤ proofSize parts + parts.length + 1) (vars : A.vars = parts.flatMap Formula.vars) :
    Small X (e + 1) A where
  size_le := by
    have total := proofSize_le fun B h => (small B h).size_le
    have pos := base_pos e
    rw [pow_succ]
    generalize (42 * μ + 9) ^ e = n at total pos
    have := Nat.mul_le_mul_right n few
    have := Nat.le_mul_of_pos_right parts.length pos
    linarith
  site_mem v hv := by
    obtain ⟨B, hB, hv⟩ := List.mem_flatMap.1 (vars ▸ hv)
    exact (small B hB).site_mem v hv

protected theorem not (h : Small X e A) : Small X (e + 1) ∼A := by
  apply of_parts [A] <;> simp [h, Formula.size, Formula.vars]

protected theorem and (h : Small X e A) (h' : Small X e B) : Small X (e + 1) (A ⋏ B) := by
  apply of_parts [A, B] <;> simp [h, h', Formula.size, Formula.vars]

protected theorem or (h : Small X e A) (h' : Small X e B) : Small X (e + 1) (A ⋎ B) := ⟨(h.and h').1, (h.and h').2⟩
protected theorem imp (h : Small X e A) (h' : Small X e B) : Small X (e + 1) (A ⇒ B) := ⟨(h.and h').1, (h.and h').2⟩

protected theorem all (few : l.length ≤ 21 * μ + 4) (h : ∀ a, Small X e (f a)) : Small X (e + 1) (all l f) := by
  refine of_parts (l.map f) (by simp [h]) (by simpa using few) ?_ ?_ <;> unfold all <;>
    induction l.map f <;> simp_all [Formula.size, Formula.vars]
  omega

protected theorem any (few : l.length ≤ 21 * μ + 4) (h : ∀ a, Small X e (f a)) : Small X (e + 1) (any l f) := by
  refine of_parts (l.map f) (by simp [h]) (by simpa using few) ?_ ?_ <;> unfold any <;>
    induction l.map f <;> simp_all [Formula.size, Formula.vars]
  omega

protected theorem ite {p : Prop} [Decidable p] (h : Small X e A) (h' : Small X e B) : Small X e (if p then A else B) := by
  split <;> assumption

end Small

/-- Applies the rules above along the structure of a formula. -/
local macro "follow_structure" : tactic => `(tactic| repeat' first
  | with_reducible first
    | apply Small.not | apply Small.and | apply Small.or | apply Small.imp | apply Small.ite | exact Small.const
  | (with_reducible apply Small.all); (simp <;> omega)
  | (with_reducible apply Small.any); (simp <;> omega)
  | (with_reducible apply Small.var); simp [Variable.BelongsTo]
  | intro _)

open Condition in
theorem small_siteConstraint (x : Site) (a : Address) : Small {x, x.up, x.right} 33 (siteConstraint x a) := by
  simp only [siteConstraint, routing, up, side, sum, top, bottom, liesIn, someIn, everyIn, sameLabel, equal, plus, iff,
    address, tileAt, ite_apply, entryAt, constants]
  follow_structure

theorem small_tablesConstraint (j : Fin 7 → Index) : Small ∅ 33 (tablesConstraint j) := by
  have iff {e A B} (h : Small ∅ e A) (h' : Small ∅ e B) : Small ∅ (e + 3) (iff A B) := by
    have raise {A} (h : Small ∅ e A) : Small ∅ (e + 1) A := ⟨h.1.trans (Nat.pow_le_pow_right (by omega) e.le_succ), h.2⟩
    exact (h.not.or (raise h')).and (h'.not.or (raise h))
  have sum (k) (l : List (Fin 7)) :
      Small ∅ (4 * l.length) ((l.map fun t => .var (.table t (j t) k)).foldr plus (.const false)) := by
    induction l with
    | nil => exact .const
    | cons t l ih => exact (iff (.var (by simp [Variable.BelongsTo])) ih).not
  exact (Small.all (by simp) fun k => iff (e := 28) (by simpa using sum k (List.finRange 7)) .const).not

/-- Each constraint has size μ^O(1). -/
theorem size_constraint_le {C : Formula Variable} (h : C ∈ constraints) : C.size ≤ (42 * μ + 9) ^ 33 := by
  obtain ⟨x, a, rfl⟩ | ⟨j, rfl⟩ := mem_constraints.1 h
  exacts [(small_siteConstraint x a).size_le, (small_tablesConstraint j).size_le]

theorem site_of_mem_vars {x : Site} {a : Address} {v : Variable} (h : v ∈ (siteConstraint x a).vars) {y : Site}
    (hy : v.BelongsTo y) : y = x ∨ y = x.up ∨ y = x.right := (small_siteConstraint x a).site_mem v h y hy

theorem not_belongsTo_of_mem_vars {j : Fin 7 → Index} {v : Variable} (h : v ∈ (tablesConstraint j).vars) (y : Site) :
    ¬v.BelongsTo y := (small_tablesConstraint j).site_mem v h y

end Superquadratic
