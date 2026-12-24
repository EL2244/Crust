import Witness.Count
import Witness.Curves
import Proof.General

/-!
# Exact numbers of preimages and exact distances on small curves

The counts come from runs of the executable on all p^2 inputs. In a sum of multisets, m • {c} stands for m
points with c preimages each.
-/
namespace HashToGroup.Proof.Witness

/-! ## DERIVE -/

theorem census67 : sizes k67.mapMixed = {0} + 3 • {66} + 6 • {67} + 3 • {68} + 17 • {71} + 16 • {72} + 16 • {76} + {110} ∧
    fibre k67.mapMixed 0 = 0 ∧ fibre k67.mapMixed (k67.mapMixed (0, 0)) = 110 :=
  census (exec_bytesMixed k67 (eta := 19) (x0 := 46) rfl rfl) (by decide +kernel)

theorem census31 : sizes k31.mapMixed = {0} + 2 • {30} + 2 • {31} + 2 • {32} + 5 • {35} + 4 • {36} + 10 • {40} + {56} ∧
    fibre k31.mapMixed 0 = 0 ∧ fibre k31.mapMixed (k31.mapMixed (0, 0)) = 56 :=
  census (exec_bytesMixed k31.toConsts rfl rfl) (by decide +kernel)

theorem census103 :
    sizes k103.mapMixed = {0} + 26 • {88} + 25 • {95} + 24 • {96} + 12 • {102} + 10 • {103} + 12 • {104} + {140} ∧
    fibre k103.mapMixed 0 = 0 ∧ fibre k103.mapMixed (k103.mapMixed (0, 0)) = 140 :=
  census (exec_bytesMixed k103 (eta := 8) (x0 := 53) rfl rfl) (by decide +kernel)

theorem census127 :
    sizes k127.mapMixed = {0} + 26 • {112} + 37 • {119} + 36 • {120} + 8 • {126} + 18 • {127} + 8 • {128} + {176} ∧
    fibre k127.mapMixed 0 = 0 ∧ fibre k127.mapMixed (k127.mapMixed (0, 0)) = 176 :=
  census (exec_bytesMixed k127.toConsts rfl rfl) (by decide +kernel)

theorem census7 : sizes k7.mapMixed = {0} + 3 • {3} + 3 • {4} + 2 • {6} + 2 • {8} ∧
    fibre k7.mapMixed 0 = 0 ∧ fibre k7.mapMixed (k7.mapMixed (0, 0)) = 4 :=
  census (exec_bytesMixed k7 (eta := 1) (x0 := 6) rfl rfl) (by decide +kernel)

/-- The numbers lo and hi of preimages occur at finite points other than P0, and P0 has more than hi. -/
def Ends {C : HashToGroup.Proof.Curve} (k : Consts C) (lo hi : ℤ) : Prop :=
  (∃ P ≠ 0, ¬k.IsP0 P ∧ fibre k.mapMixed P = lo) ∧ (∃ P ≠ 0, ¬k.IsP0 P ∧ fibre k.mapMixed P = hi) ∧
    ∀ P ≠ 0, k.IsP0 P → hi < fibre k.mapMixed P

theorem ends_of_census {C : HashToGroup.Proof.Curve} {k : Consts C} {m : Multiset ℕ} {c : ℕ}
    (h : sizes k.mapMixed = m ∧ fibre k.mapMixed 0 = 0 ∧ fibre k.mapMixed (k.mapMixed (0, 0)) = c) (lo hi : ℕ)
    (run : lo ∈ m ∧ hi ∈ m ∧ 0 < lo ∧ lo < hi ∧ hi < c) : Ends k lo hi := by
  obtain ⟨rfl, h0, rfl⟩ := h
  have occurs {a} (ha : a ∈ sizes k.mapMixed) (l : lo ≤ a) (u : a ≤ hi) : ∃ P ≠ 0, ¬k.IsP0 P ∧ (fibre k.mapMixed P : ℤ) = a := by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 ha
    have hP : P ≠ 0 := by rintro rfl; omega
    exact ⟨P, hP, fun b => by rw [(k.isP0_iff_eq_mapMixed hP).1 b] at u; omega, rfl⟩
  refine ⟨occurs run.1 le_rfl (by omega), occurs run.2.1 (by omega) le_rfl, fun P hP b => ?_⟩
  rw [(k.isP0_iff_eq_mapMixed hP).1 b]; omega

/-- Positive trace: both ends of the range of count_bounds occur. -/
theorem ends_of_pos : Ends k67 (E67.p - 1) (E67.p - 1 + 2 * trace E67) ∧
    Ends k31.toConsts (E31.p - 1) (E31.p - 1 + 2 * trace E31) :=
  ⟨ends_of_census census67 66 76 (by decide +kernel), ends_of_census census31 30 40 (by decide +kernel)⟩

/-- Negative trace: both ends of the range of count_bounds occur. -/
theorem ends_of_neg : Ends k103 (E103.p - 1 + 2 * trace E103) (E103.p + 1) ∧
    Ends k127.toConsts (E127.p - 1 + 2 * trace E127) (E127.p + 1) :=
  ⟨ends_of_census census103 88 104 (by decide +kernel), ends_of_census census127 112 128 (by decide +kernel)⟩

/-- The counts at P0 are those of fibre_isP0. -/
theorem count_P0 : 2 * (fibre k67.mapMixed (k67.mapMixed (0, 0)) : ℤ) = 3 * E67.p - 1 + 4 * trace E67 ∧
    2 * (fibre k103.mapMixed (k103.mapMixed (0, 0)) : ℤ) = 3 * E103.p - 1 + 4 * trace E103 := by
  rw [census67.2.2, census103.2.2]; decide +kernel

/-- The distance is 0.0282; tv_mapCore_le gives 0.1026. -/
theorem tv67 : tv k67.mapMixed = 2659 / 94269 ∧
    |(trace E67 : ℝ)| / (2 * E67.p) + (trace E67 / E67.p) ^ 2 + 4 / E67.p = 921 / 8978 := by
  rw [tv_eq, census67.1, E67_shape.2.1, show E67.p = 67 from rfl, show E67.n = 63 from rfl]
  norm_num [Multiset.map_nsmul, Multiset.sum_nsmul, abs_of_pos, abs_of_neg]

/-- The distance is 0.0289; tv_mapCore_le gives 0.0774. -/
theorem tv103 : tv k103.mapMixed = 34075 / 1177599 ∧
    |(trace E103 : ℝ)| / (2 * E103.p) + (trace E103 / E103.p) ^ 2 + 4 / E103.p = 1643 / 21218 := by
  rw [tv_eq, census103.1, E103_shape.2.1, show E103.p = 103 from rfl, show E103.n = 111 from rfl]
  norm_num [Multiset.map_nsmul, Multiset.sum_nsmul, abs_of_pos, abs_of_neg]

/-! ## The fourth-root map -/

theorem census31_fourthRoot : sizes k31.mapFourth =
      {23, 24, 25, 26, 31, 32, 32, 33, 33, 34, 35, 36, 36, 37, 37, 37, 37, 38, 38, 39, 40, 41, 41, 42, 43, 45, 46} ∧
    fibre k31.mapFourth 0 = 37 ∧ fibre k31.mapFourth (k31.mapFourth (0, 0)) = 32 :=
  census (exec_bytesFourth k31 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by decide +kernel)

/-- The distance is 0.0661. -/
theorem tv31_fourthRoot : tv k31.mapFourth = 1715 / 25947 := by
  rw [tv_eq, census31_fourthRoot.1, show E31.p = 31 from rfl, show E31.n = 27 from rfl]
  norm_num [abs_of_pos, abs_of_neg]

end HashToGroup.Proof.Witness
