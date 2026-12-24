import QuantumEvenMansour.Majority.Query

/-! # Operators that act on one of two segments

The two segments play symmetric parts, so we describe a pair by the member `b` that concerns us and by the other one. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Finset
open scoped BigOperators
variable {Z : Type}

/-- The pair with `own` in position `b` and `other` in the other position. -/
def pair : Bool → (own other : Z) → Z × Z
  | false, own, other => (own, other)
  | true, own, other => (other, own)

theorem exists_pair (b : Bool) (z : Z × Z) : ∃ own other, z = pair b own other := by
  cases b
  exacts [⟨z.1, z.2, rfl⟩, ⟨z.2, z.1, rfl⟩]

theorem expect_pair [Fintype Z] (b : Bool) (f : Z × Z → ℝ) :
    𝔼 z : Z × Z, f z = 𝔼 own : Z, 𝔼 other : Z, f (pair b own other) := by
  cases b
  · exact expect_prod_type f
  · exact (expect_prod_type f).trans (expect_comm _ _ _)

/-- The operator `A`, acting on the variable in position `b`. -/
def onSegment : Bool → Operator Z → Operator (Z × Z)
  | false, A =>
    { toFun f z := A (fun y => f (y, z.2)) z.1
      map_add' f g := funext fun z => congrFun (A.map_add (fun y => f (y, z.2)) fun y => g (y, z.2)) z.1
      map_smul' a f := funext fun z => congrFun (A.map_smul a fun y => f (y, z.2)) z.1 }
  | true, A =>
    { toFun f z := A (fun y => f (z.1, y)) z.2
      map_add' f g := funext fun z => congrFun (A.map_add (fun y => f (z.1, y)) fun y => g (z.1, y)) z.2
      map_smul' a f := funext fun z => congrFun (A.map_smul a fun y => f (z.1, y)) z.2 }

theorem onSegment_own (b : Bool) (A : Operator Z) (f : Z × Z → ℝ) (own other : Z) :
    onSegment b A f (pair b own other) = A (fun y => f (pair b y other)) own := by cases b <;> rfl

theorem onSegment_other (b : Bool) (A : Operator Z) (f : Z × Z → ℝ) (own other : Z) :
    onSegment (!b) A f (pair b own other) = A (fun y => f (pair b own y)) other := by cases b <;> rfl

/-- Operators on different segments commute. -/
theorem onSegment_comm [Fintype Z] (A B : Operator Z) :
    onSegment true A * onSegment false B = onSegment false B * onSegment true A := by
  classical
  have matrix (A : Operator Z) : ∃ a : Z → Z → ℝ, ∀ f z, A f z = ∑ y, f y * a y z :=
    ⟨fun y => A fun j => if y = j then 1 else 0, fun f z => by
      rw [LinearMap.pi_apply_eq_sum_univ A f, Finset.sum_apply]; rfl⟩
  obtain ⟨a, ha⟩ := matrix A
  obtain ⟨b, hb⟩ := matrix B
  refine LinearMap.ext fun f => funext fun z => ?_
  change A (fun y => B (fun x => f (x, y)) z.1) z.2 = B (fun x => A (fun y => f (x, y)) z.2) z.1
  simp only [ha, hb, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {b : Bool} {u : Z × Z → ℝ} {v : Z → ℝ}

theorem commutatorWith_onSegment_own (h : ∀ own other, u (pair b own other) = v own) (A : Operator Z) (f : Z × Z → ℝ)
    (own other : Z) :
    commutatorWith (onSegment b A) u f (pair b own other) = commutatorWith A v (fun y => f (pair b y other)) own := by
  simp only [commutatorWith_apply, onSegment_own, h]

theorem commutatorWith_onSegment_other (h : ∀ own other, u (pair b own other) = v own) (A : Operator Z) (f : Z × Z → ℝ) :
    commutatorWith (onSegment (!b) A) u f = 0 := by
  funext z
  obtain ⟨own, other, rfl⟩ := exists_pair b z
  simp only [commutatorWith_apply, onSegment_other, h]
  exact sub_eq_zero.2 (congrFun (A.map_smul (v own) fun y => f (pair b own y)) other)

end QuantumEvenMansour.Majority
