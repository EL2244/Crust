import TractableCSP.PartialAssignments

/-!
# The test as a matrix equation

The system (1.1)–(1.3) has one unknown for each assignment to at most k variables. Here it is written as A x = b, which
is the form that Gaussian elimination takes.
-/

namespace TractableCSP
open Finset Matrix

namespace LinearSystem

/-- The equations (1.1), (1.2) and (1.3) are indexed by the pairs (y, v), the y and the y respectively. -/
abbrev Equation (k : ℕ) (V D : Type) [Fintype V] := (Small k V D × V) ⊕ Small k V D ⊕ Small k V D

variable {Λ V D : Type} [CommRing Λ] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {k : ℕ}
  (Z : Finset (Small k V D)) (z : Small k V D)

/-- The left sides of the equations. An index to which no equation applies gets the equation 0 = 0. -/
def left (μ : Partial V D → Λ) : Equation k V D → Λ
  | .inl (y, v) => if #(vars y.1) < k ∧ y.1 v = none then ∑ a, μ (assign y.1 v a) - μ y.1 else 0
  | .inr (.inl y) => if y ∈ Z then 0 else μ y.1
  | .inr (.inr y) => if vars y.1 = vars z.1 then μ y.1 else 0

/-- The right sides. All are 0, except in the equation μ(z) = 1. -/
def right (q : Equation k V D) : Λ := if q = .inr (.inr z) then 1 else 0

/-- The coefficient of the unknown u in the equation q. -/
def matrix : Matrix (Equation k V D) (Small k V D) Λ := .of fun q u => left Z z (fun y => if u.1 = y then 1 else 0) q

theorem solvesSystem_iff (μ : Partial V D → Λ) :
    SolvesSystem k (Subtype.val '' (Z : Set (Small k V D))) z.1 μ ↔ left Z z μ = right z := by
  constructor
  · intro ⟨marginal, support, one, others⟩
    funext q
    obtain ⟨y, v⟩ | y | y := q
    · simpa [left, right, sub_eq_zero] using marginal y v
    · simpa [left, right, y.2] using support y y.2
    · by_cases same : y = z
      · simp [left, right, same, one]
      · simpa [left, right, same] using fun h => others y h (Subtype.val_injective.ne same)
  · intro solves
    refine ⟨fun y v size free => ?_, fun y size outside => ?_, ?_, fun y same other => ?_⟩
    · simpa [left, right, size, free, sub_eq_zero] using congrFun solves (.inl (⟨y, size.le⟩, v))
    · have deleted : ⟨y, size⟩ ∉ Z := fun mem => outside ⟨_, mem, rfl⟩
      simpa [left, right, deleted] using congrFun solves (.inr (.inl ⟨y, size⟩))
    · simpa [left, right] using congrFun solves (.inr (.inr z))
    · simpa [left, right, same, Subtype.ext_iff, other] using congrFun solves (.inr (.inr ⟨y, same ▸ z.2⟩))

theorem matrix_mulVec (μ : Partial V D → Λ) : matrix Z z *ᵥ (fun u => μ u.1) = left Z z μ := by
  have pick {y : Partial V D} (size : #(vars y) ≤ k) : ∑ u : Small k V D, (if u.1 = y then 1 else 0) * μ u.1 = μ y :=
    (Fintype.sum_eq_single ⟨y, size⟩ fun u other => by rw [ite_eq_right fun h => other (Subtype.ext h), zero_mul]).trans (by simp)
  funext q
  obtain ⟨y, v⟩ | y | y := q <;> simp only [mulVec, dotProduct, matrix, of_apply, left]
  · split_ifs with applies
    · simp only [sub_mul, sum_sub_distrib, Finset.sum_mul]
      rw [sum_comm, pick y.2, sum_congr rfl fun a _ => pick (card_vars_assign applies.1 v a)]
    · simp
  · split_ifs
    · simp
    · exact pick y.2
  · split_ifs
    · exact pick y.2
    · simp

theorem extendable_iff :
    Extendable Λ k (Subtype.val '' (Z : Set (Small k V D))) z.1 ↔ ∃ x : Small k V D → Λ, matrix Z z *ᵥ x = right z := by
  simp only [Extendable, solvesSystem_iff, ← matrix_mulVec]
  refine ⟨fun ⟨μ, solves⟩ => ⟨_, solves⟩, fun ⟨x, solves⟩ => ⟨fun y => if size : #(vars y) ≤ k then x ⟨y, size⟩ else 0, ?_⟩⟩
  exact (congrArg _ (funext fun u => dite_eq_left u.2)).trans solves

end LinearSystem
end TractableCSP
