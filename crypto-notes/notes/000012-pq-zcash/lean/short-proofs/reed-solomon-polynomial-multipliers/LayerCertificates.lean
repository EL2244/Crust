import PolyMultipliers.LevelCertificateRows
import RowCerts.Part0
import RowCerts.Part1
import RowCerts.Part2
import RowCerts.Part3
/-! Parameter rows. What a row claims: `Shape.Holds`. -/
set_option maxRecDepth 100000
namespace PolyMultLevels
def shapes : List Shape := List.flatten [r0_0, r0_1, r0_2, r0_3, r0_4, r0_5, r0_6, r0_7, r0_8, r0_9, r0_10, r0_11, r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6, r1_7, r1_8, r1_9, r1_10, r1_11, r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r3_0, r3_1, r3_2, r3_3, r3_4, r3_5, r3_6, r3_7, r3_8, r3_9, r3_10, r3_11]

/-- Every row meets its three targets. -/
theorem shapes_hold : shapes.length = 906 ∧ ∀ x ∈ shapes, x.Holds :=
  ⟨by decide +kernel, Shape.sound_all (by simp only [shapes, List.all_flatten, List.all_cons, List.all_nil, Bool.and_self, r0_0_ok, r0_1_ok, r0_2_ok, r0_3_ok, r0_4_ok, r0_5_ok, r0_6_ok, r0_7_ok, r0_8_ok, r0_9_ok, r0_10_ok, r0_11_ok, r1_0_ok, r1_1_ok, r1_2_ok, r1_3_ok, r1_4_ok, r1_5_ok, r1_6_ok, r1_7_ok, r1_8_ok, r1_9_ok, r1_10_ok, r1_11_ok, r2_0_ok, r2_1_ok, r2_2_ok, r2_3_ok, r2_4_ok, r2_5_ok, r2_6_ok, r2_7_ok, r2_8_ok, r2_9_ok, r2_10_ok, r2_11_ok, r3_0_ok, r3_1_ok, r3_2_ok, r3_3_ok, r3_4_ok, r3_5_ok, r3_6_ok, r3_7_ok, r3_8_ok, r3_9_ok, r3_10_ok, r3_11_ok])⟩

/-- So many rows have the form that `familyLast_row` needs. -/
theorem level_rows : (shapes.filter Shape.isLevel).length = 424 ∧
    ∀ x : Shape, x.isLevel → ∃ l H m t, x.IsLevel l H m t :=
  ⟨by decide +kernel, fun _ => Shape.isLevel_spec⟩
end PolyMultLevels
