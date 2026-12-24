import KeysThatCompose.Counting.Cars
import KeysThatCompose.Counting.RunningTime.Parking

/-! # The literals about symmetries, and the inferences between them, take polynomial time -/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Cryptography Derivations Finset

variable {α : Type} {e : α → Tree} {n : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)]
  {A : ∀ a, Finset (Fin (n a))} {w : ∀ a, Tuple (n a) (X a)} {i : ∀ a, Coordinate (n a)} {j q : ∀ a, Fin (n a)}
  {entry : ∀ a, Entry (n a)}

/-! ## The subgroups -/

@[ptime] theorem ptime_marked {t : ∀ a, Coordinate (n a) → ZMod 3} {d : ∀ a, Key (n a)} (hn : PTime e n)
    (ht : PTime e t) (hd : PTime e d) : PTime e fun a => marked (t a) (d a) := by
  unfold marked
  ptime

@[ptime] theorem papprox_markGroup {i : α → ℕ} (hn : PTime e n) (hi : PTime e i) (hA : PTime e A) :
    PApprox e fun a => uniformIn (markGroup (i a) (A a)) := by
  have three : PUniform e fun _ => ZMod 3 := PUniform.fin (.const 2)
  simp only [uniformIn_markGroup]
  exact .law ((three.arrow (by ptime)).prod (.perm hn)) (by unfold drawMask fixLetters; ptime)

theorem pdec_markGroup (hn : PTime e n) (hi : PTime e i) (hA : PTime e A) :
    PDec (ext e fun a => Tuple (n a) (Key (n a))) fun p => p.2 ∈ markGroup (i p.1) (A p.1) := by
  simp only [mem_markGroup_iff]
  ptime

/-! ## Literals and inferences -/

@[ptime] theorem ptime_markAndSwap (hn : PTime e n) (hi : PTime e i) (hj : PTime e j) (hq : PTime e q) :
    PTime e fun a => markAndSwap (i a) (j a) (q a) := by
  unfold markAndSwap
  ptime

@[ptime] theorem pliteral_symmetry (hn : PTime e n) (hi : PTime e i) (hj : PTime e j) (hq : PTime e q) :
    PLiteral e fun a => symmetry (i a) (j a) (q a) := by
  unfold symmetry
  ptime

@[ptime] theorem pinference_splitCases (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hw : PTime e w)
    (hi : PTime e i) (hj : PTime e j) : PInference e fun a => splitCases (w a) (i a) (j a) := by
  have mem := pdec_markGroup (A := fun a => Iic (j a)) hn hi (by ptime)
  unfold splitCases
  ptime

@[ptime] theorem pdeduction_driveOn (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hw : PTime e w)
    (hj : PTime e j) (hentry : PTime e entry) : PDeduction e fun a => driveOn (w a) (j a) (entry a) := by
  dsimp only [driveOn, nextLetter, Deduction.inOneRound, divide, conjugate, conjugating, conjugated]
  ptime

/-! ## The street -/

theorem pstreet (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hw : PTime e w) :
    PStreet e fun a => street (w a) := by
  constructor <;> dsimp only [street, rank, spots, spotColor, carColor, isMarked] <;> ptime

end KeysThatCompose.Counting
