import LatticeGap.Gaussian.Basis
import LatticeGap.Statements
/-! # First facts about shortest vectors and closest points -/
noncomputable section
namespace LatticeGap
open Complexity

variable {n N : ℕ} {L : Submodule ℤ (Space N)} {u v : Space N}

@[simp] theorem toReal_apply (y : Fin N → Binary ℤ) (j : Fin N) : toReal y j = (y j).val := rfl

@[simp] theorem Target.position_apply (t : Target) (j : Fin t.basis.dim) : t.position j = (t.point j).val := rfl

theorem toReal_injective : Function.Injective (toReal (N := N)) := fun _ _ h =>
  funext fun j => Binary.ext (Int.cast_injective (α := ℝ) congr($h j))

theorem norm_toReal_sq (y : Fin N → Binary ℤ) : ‖toReal y‖ ^ 2 = ∑ j, ((y j).val : ℝ) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem minDist_le_dist (hu : u ∈ L) (hv : v ∈ L) (ne : u ≠ v) : minDist L ≤ dist u v :=
  Set.infsep_le_dist_of_mem hu hv ne

theorem minDist_le (hv : v ∈ L) (ne : v ≠ 0) : minDist L ≤ ‖v‖ :=
  (minDist_le_dist hv L.zero_mem ne).trans_eq (dist_zero_right v)

/-- The minimum distance is the length of a shortest nonzero vector. -/
theorem isShortest_iff : IsShortest L u ↔ u ∈ L ∧ u ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖u‖ ≤ ‖v‖ :=
  and_congr_right fun mem => and_congr_right fun ne => ⟨fun h _ hv hv0 => h.trans_le (minDist_le hv hv0), fun h =>
    (minDist_le mem ne).antisymm' <| Set.Nontrivial.le_infsep ⟨u, mem, 0, L.zero_mem, ne⟩ fun x hx y hy hxy =>
      (h _ (L.sub_mem hx hy) (sub_ne_zero.2 hxy)).trans_eq (dist_eq_norm x y).symm⟩

/-- A lattice point within half the minimum distance of the target is a closest one. -/
theorem Target.isClosest_of_le {t : Target} {y : Fin t.basis.dim → Binary ℤ} (mem : toReal y ∈ t.basis.lattice)
    (near : 2 * dist t.position (toReal y) ≤ minDist t.basis.lattice) : t.IsClosest y := by
  refine ⟨mem, fun v hv => ?_⟩
  obtain rfl | ne := eq_or_ne v (toReal y)
  · exact le_rfl
  · linarith [minDist_le_dist hv mem ne, dist_triangle_left v (toReal y) t.position]

/-- A lattice point within less than half the minimum distance of the target is the only closest one. -/
theorem Target.IsClosest.eq {t : Target} {y z : Fin t.basis.dim → Binary ℤ} (h : t.IsClosest y)
    (mem : toReal z ∈ t.basis.lattice) (near : 2 * dist t.position (toReal z) < minDist t.basis.lattice) : y = z :=
  toReal_injective <| by_contra fun ne => by
    linarith [h.2 _ mem, minDist_le_dist h.1 mem ne, dist_triangle_left (toReal y) (toReal z) t.position]

namespace IntBasis
variable (B : IntBasis)

/-- The lattice point with the coordinates `z`, written in binary. -/
def point (z : Fin B.rank → ℤ) (j : Fin B.dim) : Binary ℤ := ⟨∑ i, z i * (B.vector i j).val⟩

theorem toReal_point (z : Fin B.rank → ℤ) : toReal (B.point z) = ∑ i, (z i : ℝ) • toReal (B.vector i) := by
  ext j
  simp [point]

variable {B} in
theorem mem_lattice {v : Space B.dim} : v ∈ B.lattice ↔ ∃ z, toReal (B.point z) = v := by
  simp only [lattice, LatticeGap.mem_lattice, toReal_point, latticePoint]

theorem point_mem (z : Fin B.rank → ℤ) : toReal (B.point z) ∈ B.lattice := mem_lattice.2 ⟨z, rfl⟩

/-- Over the reals too, a vector determines its coordinates. -/
theorem eq_mul_of_point_eq_smul {y z : Fin B.rank → ℤ} {c : ℝ} (h : toReal (B.point y) = c • toReal (B.point z))
    (i : Fin B.rank) : y i = c * z i := by
  simp only [toReal_point, Finset.smul_sum, smul_smul] at h
  exact Fintype.linearIndependent_iffₛ.1 B.independent _ _ h i

theorem point_eq_smul {y z : Fin B.rank → ℤ} {c : ℝ} (h : ∀ i, y i = c * z i) :
    toReal (B.point y) = c • toReal (B.point z) := by
  simp only [toReal_point, Finset.smul_sum, smul_smul, h]

theorem point_eq_zero {z : Fin B.rank → ℤ} : toReal (B.point z) = 0 ↔ z = 0 :=
  ⟨fun h => funext fun i => by simpa using B.eq_mul_of_point_eq_smul (y := z) (z := z) (c := 0) (by simp [h]) i,
    fun h => by simp [h, toReal_point]⟩

theorem minDist_le_point {z : Fin B.rank → ℤ} (h : z ≠ 0) : minDist B.lattice ≤ ‖toReal (B.point z)‖ :=
  minDist_le (B.point_mem z) (mt B.point_eq_zero.1 h)

/-- The squared length of a lattice point. -/
def sqLength (z : Fin B.rank → ℤ) : ℕ := ∑ j, (B.point z j).val.natAbs ^ 2

theorem norm_point (z : Fin B.rank → ℤ) : ‖toReal (B.point z)‖ = √(B.sqLength z : ℝ) := by
  simp [EuclideanSpace.norm_eq, sqLength, Nat.cast_natAbs]

theorem one_le_norm_point {z : Fin B.rank → ℤ} (h : z ≠ 0) : 1 ≤ ‖toReal (B.point z)‖ := by
  have pos := norm_pos_iff.2 (mt B.point_eq_zero.1 h)
  rw [norm_point] at pos ⊢
  exact Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.cast_pos.1 (Real.sqrt_pos.1 pos)))

/-- The minimum distance is attained, since squared lengths are natural numbers. -/
theorem exists_shortest (pos : 0 < B.rank) : ∃ z ≠ 0, ‖toReal (B.point z)‖ = minDist B.lattice := by
  obtain ⟨z, hz, least⟩ := (InvImage.wf B.sqLength wellFounded_lt).has_min {z | z ≠ 0}
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, pos⟩)⟩
  refine ⟨z, hz, (isShortest_iff.2 ⟨B.point_mem z, mt B.point_eq_zero.1 hz, fun v mem ne => ?_⟩).2.2⟩
  obtain ⟨y, rfl⟩ := mem_lattice.1 mem
  rw [norm_point, norm_point]
  gcongr
  exact not_lt.1 (least y (mt B.point_eq_zero.2 ne))

theorem one_le_minDist (pos : 0 < B.rank) : 1 ≤ minDist B.lattice :=
  let ⟨_, hz, shortest⟩ := B.exists_shortest pos
  shortest ▸ B.one_le_norm_point hz

end IntBasis

theorem three_le_gap (hn : 1 ≤ n) : 3 ≤ gap n :=
  le_mul_of_one_le_right zero_le_three (Real.one_le_rpow (mod_cast hn) (by norm_num))

theorem gap_le (hn : 1 ≤ n) : gap n ≤ 3 * n := mul_le_mul_of_nonneg_left
  ((Real.rpow_le_rpow_of_exponent_le (mod_cast hn) (by norm_num)).trans_eq (Real.rpow_one _)) zero_le_three

/-- The gap `3.25 n ^ (3/4)` of Corollary 11.5. -/
def widerGap (n : ℕ) : ℝ := 13 / 12 * gap n

theorem two_le_widerGap (hn : 1 ≤ n) : 2 ≤ widerGap n := by
  rw [widerGap]
  linarith [three_le_gap hn]

theorem widerGap_le (hn : 1 ≤ n) : widerGap n ≤ 4 * n := by
  rw [widerGap]
  linarith [three_le_gap hn, gap_le hn]

end LatticeGap
