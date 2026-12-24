import ProjectedQuotients.CheckerSoundness
import Certificates.RowGroupZero
import Certificates.RowGroupOne
import Certificates.RowGroupTwo
import Certificates.RowGroupThree
import Certificates.RowGroupFour
import Certificates.RunningExampleRows
import Certificates.AppendixRows
/-! The layers as certificate rows. `row_long`, `row_classes`, `row_one_set`, `row_points` turn `Row.Holds`
into the conclusions of the theorems. -/
namespace ProjQuotientTest
/-- Groups 1 to 4: the inequalities of the 137 parameter sets. -/
theorem instances_hold : ∀ x ∈ group1 ++ group2 ++ group3 ++ group4, x.Holds :=
  Row.sound_all (by simp only [List.all_append, group1_ok, group2_ok, group3_ok, group4_ok, Bool.and_self])

/-- The running example: 73 classes; one sample of degree 354, uniform and with powers. -/
theorem example_rows_hold : ∀ x ∈ group0, x.Holds := Row.sound_all group0_ok

/-- The running example with 95, 78 and 82 short samples. -/
theorem example_rows_more : ∀ x ∈ moreRows, x.Holds := Row.sound_all moreRows_ok

/-- The rows in `tableRows` hold at the targets written in them. -/
theorem table_rows_hold : ∀ x ∈ tableRows, x.Holds := Row.sound_all tableRows_ok

theorem group_sizes : [group1, group2, group3, group4].map List.length = [62, 13, 13, 49] := by decide +kernel

/-- Before grinding, each set asks at least 111 bits of the sample and of the projection, and 102 of the points. -/
theorem targets_small : (group1 ++ group2 ++ group3 ++ group4).all
    fun x => max (dy x.t₁) (dy x.tγ) ≤ dy (1, 111) ∧ dy x.tq ≤ dy (1, 102) := by decide +kernel

/-- The points of a set come from its domain of `n` points, or, when independent, from more values than that
(`row_points_refused`). -/
theorem points_fit : (group1 ++ group2 ++ group3 ++ group4 ++ tableRows).all fun x =>
    x.pts.size = x.n ∨ x.A ≤ x.n ∧ x.n < x.pts.size ∧ (x.pts matches .independent ..) := by decide +kernel

/-- Control: with one sample fewer (72 classes, or degree 353) the checker refuses the example rows,
except for uniform `ψ`, where degree 353 still passes. -/
theorem controls : group0.map (fun x => Row.check { x with
    c := if x.c = 4 then 4 else 353
    law := if x.c = 4 then .unpacked 72 211 (72 * (58835168 * 2 ^ 96)) ((58835168 * 2 ^ 96) ^ 72) else x.law }) =
    [false, true, false] := by decide +kernel
end ProjQuotientTest
