import LatticeGap.Problems.Basic
import Shared.Probability.Events
/-!
# Checks on the definitions of the lattice problems

Each problem has instances in every rank, and an instance of bounded-distance decoding has exactly one solution.
-/
noncomputable section
namespace LatticeGap
open Complexity

variable {n : ℕ}

/-- The basis whose vectors lie along the axes and have the lengths `a j + 1`. -/
private abbrev axes (a : Fin n → ℕ) : IntBasis where
  rank := n
  dim := n
  vector i j := ⟨if i = j then a j + 1 else 0⟩
  independent := Fintype.linearIndependent_iff.2 fun x h i => by
    simpa [Nat.cast_add_one_ne_zero] using congr($h i)

private theorem point_axes (a : Fin n → ℕ) (z : Fin n → ℤ) (j : Fin n) :
    toReal ((axes a).point z) j = z j * (a j + 1) := by
  simp [IntBasis.point]

/-- **The promise can be met.** Every point of every integer lattice of rank `n ≥ 1` is the solution of an instance of
`BDD(n, 3 n ^ (3/4))` whose target is not a lattice point. -/
theorem exists_bdd_on (B : IntBasis) (hn : 1 ≤ B.rank) (y : Fin B.dim → Binary ℤ) (hy : toReal y ∈ B.lattice) :
    ∃ (point : Fin B.dim → Binary ℚ) (d : ℚ), Target.IsBDD ⟨B, point⟩ d B.rank (gap B.rank) ∧
      Target.IsClosest ⟨B, point⟩ y ∧ Target.position ⟨B, point⟩ ∉ B.lattice := by
  obtain ⟨j, -⟩ := not_forall.1 (mt PiLp.ext (B.independent.ne_zero ⟨0, hn⟩))
  have three := three_le_gap hn
  obtain ⟨d, pos, small⟩ := exists_rat_btwn (one_div_pos.2 (three_pos.trans_le three))
  let point (i : Fin B.dim) : Binary ℚ := ⟨(y i).val + if i = j then d else 0⟩
  have distance : dist (Target.position ⟨B, point⟩) (toReal y) = d := by
    have shift : Target.position ⟨B, point⟩ = toReal y + EuclideanSpace.single j (d : ℝ) := PiLp.ext fun i => by
      by_cases h : i = j <;> simp [Target.position, point, h]
    rw [shift, dist_self_add_left, PiLp.norm_single, Real.norm_of_nonneg pos.le]
  have sparse := ((lt_div_iff₀' (by linarith)).1 small).le.trans (B.one_le_minDist hn)
  have closest : Target.IsClosest ⟨B, point⟩ y :=
    Target.isClosest_of_le hy (by linarith [mul_le_mul_of_nonneg_right three pos.le])
  refine ⟨point, d, ⟨le_rfl, mod_cast pos, ⟨_, hy, distance.le⟩, sparse⟩, closest, fun mem => pos.not_ge ?_⟩
  exact distance.ge.trans ((closest.2 _ mem).trans_eq (dist_self _))

/-- **There are instances of every rank.** -/
theorem exists_bdd (hn : 1 ≤ n) :
    ∃ (t : Target) (d : ℚ), t.basis.rank = n ∧ t.IsBDD d n (gap n) ∧ t.position ∉ t.basis.lattice :=
  let B := axes (n := n) 0
  let ⟨point, d, bdd, _, off⟩ := exists_bdd_on B hn _ (B.point_mem 0)
  ⟨⟨B, point⟩, d, rfl, bdd, off⟩

/-- **An instance has exactly one solution.** -/
theorem closest_is_unique {t : Target} {d : ℚ} (hn : 1 ≤ n) (bdd : t.IsBDD d n (gap n)) : ∃! y, t.IsClosest y := by
  obtain ⟨-, pos, ⟨_, mem, near⟩, sparse⟩ := bdd
  obtain ⟨z, rfl⟩ := IntBasis.mem_lattice.1 mem
  have pos : (0 : ℝ) < d := mod_cast pos
  have close : 2 * dist t.position (toReal (t.basis.point z)) < minDist t.basis.lattice := by
    linarith [mul_le_mul_of_nonneg_right (three_le_gap hn) pos.le]
  exact ⟨_, Target.isClosest_of_le mem close.le, fun y hy => hy.eq mem close⟩

/-- **The answer depends on the target.** On every lattice, a solver that does not look at the target fails on some
instance. -/
theorem exists_bdd_pr_lt (B : IntBasis) (hn : 1 ≤ B.rank) (μ : Law (Fin B.dim → Binary ℤ)) :
    ∃ (point : Fin B.dim → Binary ℚ) (d : ℚ), Target.IsBDD ⟨B, point⟩ d B.rank (gap B.rank) ∧
      μ.pr (Target.IsClosest ⟨B, point⟩) < 2 / 3 := by
  obtain ⟨p, d, bdd, closest, -⟩ := exists_bdd_on B hn _ (B.point_mem 0)
  obtain ⟨p', d', bdd', closest', -⟩ := exists_bdd_on B hn _ (B.point_mem 1)
  by_contra! likely
  have both := μ.le_pr_and (Target.IsClosest ⟨B, p⟩) (Target.IsClosest ⟨B, p'⟩)
  obtain ⟨y, hy, hy'⟩ := μ.exists_of_pr_pos (lt_of_lt_of_le (by linarith [likely p d bdd, likely p' d' bdd']) both)
  have same : B.point 1 = B.point 0 :=
    ((closest_is_unique hn bdd').unique closest' hy').trans ((closest_is_unique hn bdd).unique hy closest)
  have zero := B.point_eq_zero.1 ((congrArg toReal same).trans (B.point_eq_zero.2 rfl))
  exact one_ne_zero (congrFun zero ⟨0, hn⟩)

/-- **The unique shortest vector problem has instances,** in every rank and for every factor. -/
theorem exists_hasUniqueShortest (n : ℕ) (γ : ℝ) : ∃ B : IntBasis, B.rank = n + 1 ∧ HasUniqueShortest B.lattice γ := by
  obtain ⟨M, hM⟩ := exists_nat_gt γ
  let a (j : Fin (n + 1)) : ℕ := if j = 0 then 0 else M
  let u : Space (n + 1) := EuclideanSpace.single 0 1
  have mem : u ∈ (axes a).lattice := IntBasis.mem_lattice.2 ⟨Pi.single 0 1, PiLp.ext fun j => by
    rw [point_axes]
    by_cases h : j = 0 <;> simp [u, a, h]⟩
  have one : ‖u‖ = 1 := by simp [u]
  have ne : u ≠ 0 := norm_ne_zero_iff.1 (one ▸ one_ne_zero)
  refine ⟨axes a, rfl, u, ⟨mem, ne, (minDist_le mem ne).antisymm' (one.trans_le ((axes a).one_le_minDist n.succ_pos))⟩,
    fun v hv off => ?_⟩
  -- A vector that is not parallel to `u` has a nonzero coordinate along a long axis.
  obtain ⟨z, rfl⟩ := IntBasis.mem_lattice.1 hv
  obtain ⟨j, hj⟩ := not_forall.1 fun h => off (Submodule.mem_span_singleton.2 ⟨z 0, PiLp.ext h⟩)
  rw [point_axes] at hj
  have long : j ≠ 0 := by rintro rfl; simp [u, a] at hj
  have nonzero : (1 : ℝ) ≤ |(z j : ℝ)| := mod_cast Int.one_le_abs fun h => by simp [u, long, h] at hj
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ j)
  have pos : (0 : ℝ) < M + 1 := M.cast_add_one_pos
  rw [one, point_axes, show a j = M from ite_eq_right long, Real.norm_eq_abs, abs_mul, abs_of_pos pos]
  linarith [mul_le_mul_of_nonneg_right nonzero pos.le]

/-- **`GapSVP` has both answers,** on every lattice and for every factor. -/
theorem gapSVP_has_both_answers (B : IntBasis) (hn : 1 ≤ B.rank) {γ : ℝ} (hγ : 0 < γ) :
    (∃ d : ℚ, minDist B.lattice ≤ d) ∧ ∃ d : ℚ, 0 < d ∧ γ * d < minDist B.lattice :=
  let ⟨d, pos, small⟩ := exists_rat_btwn (one_div_pos.2 hγ)
  ⟨(exists_rat_gt _).imp fun _ => le_of_lt, d, mod_cast pos, ((lt_div_iff₀' hγ).1 small).trans_le (B.one_le_minDist hn)⟩

end LatticeGap
