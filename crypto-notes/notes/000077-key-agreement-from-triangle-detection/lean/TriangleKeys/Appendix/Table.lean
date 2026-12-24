import TriangleKeys.Appendix.Distributions
import Shared.LinearAlgebra.Numerical

/-!
# Table 1

Each bound is Proposition A.3 at `q = 5` and a row of Table 2. The kernel evaluates the formula in interval arithmetic with
40 bits.
-/

noncomputable section
namespace TriangleKeys.Appendix

/-- A row of Table 2 lists `p 0, …, p 4` and `r` for each direction, in thousandths. -/
def row (first second third : List ℤ) : Parameters where
  q := 5
  p j u := ((cyclic 0 first second third j).getD u 0 : ℤ) / 1000
  r j := ((cyclic 0 first second third j).getD 5 0 : ℤ) / 1000
  q_pos := by decide

theorem lt_of_row {a b c w : ℝ} (first second third : List ℤ) (evaluation : (row first second third).bound a b c < w)
    (pos : 0 < a ∧ 0 < b ∧ 0 < c := by norm_num) : bilinearExponent a b c < w :=
  (Parameters.bilinearExponent_le_bound _ pos.1 pos.2.1 pos.2.2).trans_lt evaluation

/-! ## Square and flat products -/

theorem bound_1 : bilinearExponent 1 1 1 < 2.37598 :=
  lt_of_row [422, 890, 662, -1316, -4498, -3151] [422, 890, 662, -1316, -4498, -3152]
    [426, 888, 665, -1320, -4498, -3138] (by numerical 40)

theorem bound_2 : bilinearExponent 1 1 0.5 < 2.04730 :=
  lt_of_row [864, 1049, 689, -1684, -5242, -4276] [865, 1049, 689, -1685, -5242, -4270]
    [-852, 195, 397, -809, -2956, -2398] (by numerical 40)

/-! ## The products for triangles -/

theorem bound_3 : bilinearExponent 1 1 0.81 < 2.23209 :=
  lt_of_row [608, 996, 724, -1380, -4774, -3367] [608, 996, 724, -1381, -4774, -3364]
    [41, 686, 585, -1121, -4000, -2840] (by numerical 40)

theorem bound_4 : bilinearExponent 1.19 0.81 0.79 < 2.23223 :=
  lt_of_row [1026, 1179, 781, -1648, -5458, -4041] [28, 660, 544, -1200, -4101, -2879]
    [-42, 621, 526, -1174, -3995, -2826] (by numerical 40)

theorem bound_5 : bilinearExponent 1 0.81 0.395 < 1.83192 :=
  lt_of_row [610, 646, 315, -2126, -5487, -5868] [250, 580, 331, -1889, -5104, -4396]
    [-1313, -79, 271, -757, -2711, -2363] (by numerical 40)

/-! ## The products for 4-cliques -/

theorem bound_6 : bilinearExponent 1.65 1.06 1 < 2.97927 :=
  lt_of_row [1149, 1229, 805, -1709, -5601, -4240] [10, 653, 535, -1208, -4059, -2877]
    [-141, 575, 507, -1130, -3866, -2761] (by numerical 40)

theorem bound_7 : bilinearExponent 1.41 1.3 0.65 < 2.76300 :=
  lt_of_row [968, 1064, 681, -1808, -5297, -4606] [805, 1019, 667, -1687, -5174, -4291]
    [-916, 174, 389, -792, -2883, -2392] (by numerical 40)

theorem bound_8 : bilinearExponent 1 0.35 0.1 < 1.35050 :=
  lt_of_row [1802, 141, -715, -694, -4724, 662] [1233, 1344, 398, -2063, -4966, -3597]
    [-968, 583, 669, -925, -3007, -2492] (by numerical 40)

theorem bound_9 : bilinearExponent 1.27 1.06 0.35 < 2.33132 :=
  lt_of_row [1383, 929, 398, -2015, -4992, -5209] [1254, 1047, 561, -2080, -5026, -5157]
    [-1090, 154, 436, -600, -2555, -2500] (by numerical 40)

theorem bound_10 : bilinearExponent 1.06 0.69 0.65 < 1.92638 :=
  lt_of_row [1060, 1170, 766, -1731, -5591, -4175] [-40, 610, 509, -1231, -4089, -2869]
    [-192, 530, 481, -1151, -3888, -2746] (by numerical 40)

end TriangleKeys.Appendix
