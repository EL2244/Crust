import MALowerBound.Background.Fields
import MALowerBound.Background.Oracles
import Shared.Algebra.MvPolynomial.Functions

/-!
# The setting of the proof

The argument algebrizes, and so it is carried out only once, with oracles. Circuits have an oracle `A`, and verifiers
have an oracle `O` with which they can evaluate a low-degree extension of `A`. A reader who cares only for the ordinary
theorems may think of `World.plain` throughout, where both oracles are empty.
-/

noncomputable section

namespace MALowerBound

open Complexity

open Classical in
/-- The fields and the oracles. -/
structure World where
  𝔽 : BinaryFields
  /-- The oracle of the circuits and of the space-bounded machines. -/
  A : Lang
  /-- The oracle of the verifiers. -/
  O : Lang
  extension : ∀ κ j, (Fin j → 𝔽 κ) → 𝔽 κ
  agrees : ∀ κ j (x : Fin j → Bool), extension κ j (cubePoint x) = if List.ofFn x ∈ A then 1 else 0
  degree : ∃ c, ∀ κ j, HasDegreeLE (extension κ j) (c * j)
  fast : PTimeWith O enc fun q : Σ κ j, Fin j → 𝔽 κ => extension q.1 q.2.1 q.2.2

/-- A value of the extension is found by asking for each of its bits. -/
theorem LowDegreeExtension.ptimeWith_eval {𝔽 : BinaryFields} {A : Lang} (Ã : LowDegreeExtension 𝔽 A) :
    PTimeWith Ã.oracle enc fun q : Σ κ j, Fin j → 𝔽 κ => MvPolynomial.eval q.2.2 (Ã.polynomial q.1 q.2.1) := by
  classical
  have answers : PTimeWith Ã.oracle enc fun (q : Σ κ j, Fin j → 𝔽 κ) i =>
      decide (encode (⟨q.1, q.2.1, q.2.2, i⟩ : Σ κ j, (Fin j → 𝔽 κ) × Fin (κ + 1)) ∈ Ã.oracle) :=
    PTimeWith.table (by polytime) (OTime.ask (O := fun _ q => decide (q ∈ Ã.oracle)) (by polytime))
  exact (OTime.apply answers fun _ b => 𝔽.bits.symm b).congr fun q =>
    𝔽.bits.eq_symm_apply.2 (funext fun i => by simp [LowDegreeExtension.oracle])

namespace World

/-- The world without oracles. -/
def plain : World where
  𝔽 := BinaryFields.nonempty.some
  A := ∅
  O := ∅
  extension _ _ _ := 0
  agrees := by simp
  degree := ⟨0, fun _ _ => ⟨0, by simp⟩⟩
  fast := PTime.oTime (by ptime)

/-- The world of an oracle and a low-degree extension of it. -/
def ofExtension {𝔽 : BinaryFields} {A : Lang} (Ã : LowDegreeExtension 𝔽 A) : World where
  𝔽 := 𝔽
  A := A
  O := Ã.oracle
  extension κ j p := MvPolynomial.eval p (Ã.polynomial κ j)
  agrees := Ã.agrees
  degree := Ã.degree.imp fun c le κ j => ⟨Ã.polynomial κ j, (MvPolynomial.totalDegree_le_sum_degreeOf _).trans <|
    (Finset.sum_le_sum fun i _ => le κ j i).trans (by simp [mul_comm]), fun _ => rfl⟩
  fast := Ã.ptimeWith_eval

/-- A verifier can evaluate `A`, by asking about Boolean points. -/
theorem A_mem (W : World) : W.A ∈ PWith {W.O} := by
  have point : PTime enc fun x : List Bool => (⟨0, x.length, cubePoint x.get⟩ : Σ κ j, Fin j → W.𝔽 κ) := by polytime
  exact Robust.mem <| (PTimeWith.test (OTime.pull W.fast _ point) fun _ y => y ≠ 0).congr fun x => by simp [W.agrees]

end World

end MALowerBound
