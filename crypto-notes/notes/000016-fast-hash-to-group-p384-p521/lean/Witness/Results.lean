import Spec.Cost

/-! # Values of the definitions that read the results and the costs of the C programs -/
namespace HashToGroup.Code.Values
open Standards Isa NistP.Word Isa.Word
open NistP.Shell (val sub word)

/-- Elements of the field with 251 elements in two words of radix 16, each below 16 m at magnitude m. -/
def B : Build :=
  ⟨[none, none, none], ["p8_f_projective", "p8_f_affine", "fastp8_f_s"], "8", "s", 1, 2, 4, 3,
    fun m a => a.all (·.toNat < 16 * m), fun _ => True, fun _ => True⟩

/-- Function i returns the i-th list, whatever the input; the third returns the input. -/
def F (projective affine : List W) : Calls := ⟨fun i x => [projective, affine].getD i x, fun _ _ => True⟩

theorem readers : words [0xff, 1] = [255, 1] ∧ mask true = -1 ∧ mask false = 0 ∧
    B.at [1, 2, 3, 4, 5, 6, 7] 2 = [5, 6] ∧ B.at2 [1, 2, 3, 4, 5, 6, 7] 1 = [4, 5, 6] ∧ B.fe 251 [3, 17] = 24 ∧
    num 251 [3, 1] = 72 ∧ B.own (F [1] [2]) "f_affine" [3] = [2] ∧ B.lib (F [1] [2]) "f" [3] = [3] ∧
    B.run (F [1] [2]) "g" [0x80] = [128] := by decide +kernel

section
variable {p : ℕ} [NeZero p]
attribute [-instance] instFintypeVectorByte_spec
instance (m a) : Decidable (B.mag m a) := inferInstanceAs (Decidable (_ = true))
instance (m r) (v : GF p) : Decidable (B.Is m r v) := by unfold Build.Is; infer_instance
instance (w) (v : GF p) : Decidable (IsNum w v) := by unfold IsNum; infer_instance
instance (y j) (T : Triple p) : Decidable (B.Triple y j T) := by unfold Build.Triple; infer_instance
instance (T : Triple p) (P) : Decidable (Stands T P) := by unfold Stands; split <;> infer_instance
instance (y j) (P : Option (GF p × GF p)) : Decidable (B.Projective y j P) := by unfold Build.Projective; infer_instance
instance (y j) (P : Option (GF p × GF p)) : Decidable (B.Affine y j P) := by
  refine @decidable_of_iff' _ ?_ (by simp only [Build.Affine, exists_and_left, ← Option.mem_def]; exact Iff.rfl) ?_
  infer_instance
instance (G f b j) (P : Option (GF p × GF p)) : Decidable (B.Map G f b j P) := by unfold Build.Map; infer_instance
instance (C : Build) (l) : Decidable (C.Leaves l) := by unfold Build.Leaves; infer_instance
end

theorem elements : B.Is 2 [3, 17] (24 : GF 251) ∧ ¬B.Is 1 [3, 17] (24 : GF 251) ∧ ¬B.Is 2 [3, 17] (25 : GF 251) ∧
    IsNum [24] (24 : GF 251) ∧ ¬IsNum [275] (24 : GF 251) := by decide +kernel

set_option synthInstance.maxSize 512 in
/-- The second of two triples, at magnitude 8 and not 9. -/
theorem triples :
    let y : List W := [0, 0, 0, 0, 0, 0, 127, 0, 126, 0, 125, 0]
    B.Triple (p := 251) y 1 (127, 126, 125) ∧ ¬B.Triple (p := 251) y 1 (0, 126, 125) ∧
      ¬B.Triple (p := 251) y 1 (127, 0, 125) ∧ ¬B.Triple (p := 251) y 1 (127, 126, 0) ∧
      ¬B.Triple (p := 251) [128, 0, 0, 0, 0, 0] 0 (128, 0, 0) ∧ ¬B.Triple (p := 251) [0, 0, 128, 0, 0, 0] 0 (0, 128, 0) ∧
      ¬B.Triple (p := 251) [0, 0, 0, 0, 128, 0] 0 (0, 0, 128) := by decide +kernel

theorem stands : Stands (p := 251) (6, 10, 2) (some (3, 5)) ∧ ¬Stands (p := 251) (7, 10, 2) (some (3, 5)) ∧
    ¬Stands (p := 251) (6, 11, 2) (some (3, 5)) ∧ ¬Stands (p := 251) (0, 0, 0) (some (3, 5)) ∧
    Stands (p := 251) (0, 7, 0) none ∧ ¬Stands (p := 251) (1, 7, 0) none ∧ ¬Stands (p := 251) (0, 0, 0) none ∧
    ¬Stands (p := 251) (0, 7, 1) none := by decide +kernel

theorem projective : B.Projective (p := 7) [6, 0, 10, 0, 2, 0] 0 (some (3, 5)) ∧
    ¬B.Projective (p := 7) [6, 0, 10, 0, 2, 0] 0 (some (3, 6)) := by decide +kernel

theorem affines : B.Affine (p := 251) [9, 9, 3, 5] 1 (some (3, 5)) ∧ ¬B.Affine (p := 251) [9, 9, 4, 5] 1 (some (3, 5)) ∧
    ¬B.Affine (p := 251) [9, 9, 3, 4] 1 (some (3, 5)) ∧ B.Affine (p := 251) [0, 0, 7] 0 none ∧
    ¬B.Affine (p := 251) [0, 1] 0 none := by decide +kernel

theorem maps : B.Map (p := 7) (F [6, 0, 10, 0, 2, 0] [3, 5]) "f" [] 0 (some (3, 5)) ∧
    ¬B.Map (p := 7) (F [6, 0, 10, 0, 2, 0] [3, 6]) "f" [] 0 (some (3, 5)) ∧
    ¬B.Map (p := 7) (F [6, 0, 11, 0, 2, 0] [3, 5]) "f" [] 0 (some (3, 5)) := by decide +kernel

theorem leaves : B.Leaves ["fastp8_f_s", "p8_f_affine", "p8_f_projective"] ∧ ¬B.Leaves ["p8_f_affine"] ∧
    ¬{ B with names := ["a", "a", "b"] }.Leaves ["a", "a", "b"] ∧ ¬{ B with names := ["a"] }.Leaves ["a"] := by decide +kernel

theorem sums : (⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11⟩ + ⟨20, 40, 60, 80, 100, 120, 140, 160, 180, 200, 220⟩ : Cost) =
    ⟨21, 42, 63, 84, 105, 126, 147, 168, 189, 210, 231⟩ ∧ ({} : Cost) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by decide +kernel

theorem straight_lines : straight (.cat []) ∧ straight (.op .add (.n 0) (.n 0) (.n 0)) ∧ ¬straight (.sel (.n 0) []) ∧
    ¬straight (.op .mux (.n 0) (.n 0) (.n 0)) ∧ ¬straight (.op .tzcnt (.n 0) (.n 0) (.n 0)) ∧
    ¬straight (.op .lzcnt (.n 0) (.n 0) (.n 0)) := by decide +kernel

theorem data_in_counts : squarings 2 (.known 5) = { s := 10 } ∧ squarings 2 .chosen = { secret := 1 } ∧
    squarings 2 .data = { secret := 1 } ∧ fixed [.data, .known 1, .chosen, .data] 1 2 ∧
    ¬fixed [.data, .known 1, .chosen, .data] 1 3 := by decide +kernel

end HashToGroup.Code.Values
