import Shared.Algebra.Groups.ReducedWords
import Shared.Complexity.Computability.Rules

/-!
# Computing in a free group

An element of a free group is written as its reduced word. The group operations are then computable. This code is used only
inside proofs: the algorithms of the statements read and write plain lists of letters.
-/

noncomputable section

namespace TwoRelators

open Complexity FreeGroup

variable {ι X Z : Type} [Coded X] [DecidableEq X] [Coded Z] [DecidableEq Z] {e : ι → Complexity.Tree} {g h : ι → FreeGroup X}

scoped instance : Coded (FreeGroup X) := .comap toWord toWord_injective

@[computable] theorem ctime_toWord (hg : CTime e g) : CTime e fun i => (g i).toWord := hg

@[computable] theorem ctime_mk {w : ι → List (X × Bool)} (hw : CTime e w) : CTime e fun i => FreeGroup.mk (w i) := by
  have step (l : X × Bool) (w) : consReduce l w = if w.head? = some (l.1, !l.2) then w.tail else l :: w := by
    cases w <;> simp [consReduce]
  have fold (w : List (X × Bool)) : reduce w = w.foldr (fun l w => consReduce l w) [] := by
    induction w with
    | nil => rfl
    | cons l w ih => rw [reduce_cons, ih, List.foldr_cons]
  show CTime e fun i => reduce (w i)
  simp only [fold, step]
  computable

@[computable] theorem ctime_of {x : ι → X} (hx : CTime e x) : CTime e fun i => of (x i) := ctime_mk (by computable)

@[computable] theorem ctime_mul (hg : CTime e g) (hh : CTime e h) : CTime e fun i => g i * h i :=
  .congr (f := fun i => FreeGroup.mk ((g i).toWord ++ (h i).toWord)) (by computable) fun i => by
    rw [← mul_mk, mk_toWord, mk_toWord]

@[computable] theorem ctime_inv (hg : CTime e g) : CTime e fun i => (g i)⁻¹ :=
  .congr (f := fun i => FreeGroup.mk (invRev (g i).toWord)) (by unfold invRev; computable) fun i => by
    rw [← inv_mk, mk_toWord]

@[computable] theorem ctime_zpow {n : ι → ℤ} (hg : CTime e g) (hn : CTime e n) : CTime e fun i => g i ^ n i :=
  .congr (f := fun i => g i ^ (n i).toNat * (g i ^ (-n i).toNat)⁻¹) (by computable) fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub, Int.toNat_sub_toNat_neg]

/-- A homomorphism is computable if its values on the letters are. -/
theorem computable_lift {f : X → FreeGroup Z} (hf : TuringComputable f) : TuringComputable fun g => FreeGroup.lift f g :=
  .congr (f := fun g : FreeGroup X => evalWord f g.toWord) (by unfold evalWord; computable) fun g => by
    rw [← lift_mk_eq_evalWord, mk_toWord]

end TwoRelators
