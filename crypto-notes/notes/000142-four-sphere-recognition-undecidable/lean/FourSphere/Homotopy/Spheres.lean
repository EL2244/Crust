import FourSphere.Homotopy.Circle
import FourSphere.Homotopy.VanKampen
import FourSphere.Definitions.Complexes

/-!
# Spheres of dimension at least 2 are simply connected

For the boundary of a cube, the punctured space is the union of the complements of two opposite rays. For the boundary
of a simplex, the open stars of the vertices form a good cover in which any three sets meet.
-/
noncomputable section

namespace FourSphere

open Set

variable {n : ℕ} {A B : Set (R n)} {r : ℝ}

/-- From dimension 3 on, a line does not separate. -/
private theorem isPathConnected_off_axis : IsPathConnected {y : R (n + 3) | ∃ j ≠ 0, y j ≠ 0} := by
  have punctured := isPathConnected_compl_singleton_of_one_lt_rank (E := R (n + 2))
    (by rw [rank_fin_fun]; exact_mod_cast n.one_lt_succ_succ) 0
  convert (isPathConnected_univ.prod punctured).image (f := fun a : ℝ × _ => (Fin.cons a.1 a.2 : R (n + 3))) (by fun_prop)
  refine Set.ext fun y => ⟨fun ⟨j, hj, ne⟩ => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact ⟨(y 0, Fin.tail y), ⟨trivial, fun zero => ne (congrFun zero j)⟩, Fin.cons_self_tail y⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, ne⟩ := Function.ne_iff.1 ha.2
    exact ⟨j.succ, j.succ_ne_zero, ne⟩

theorem isSimplyConnected_ne_zero (h : 3 ≤ n) : IsSimplyConnected {y : R n | y ≠ 0} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  let U (s : ℝ) : Set (R (n + 3)) := {y | 0 < s * y 0} ∪ {y | ∃ j ≠ 0, y j ≠ 0}
  have isOpen (s) : IsOpenIn (U s) {y | y ≠ 0} := by
    refine .of_isOpen ((isOpen_lt continuous_const (by fun_prop)).union ?_) (by rintro _ hy rfl; simp [U] at hy)
    exact isOpen_iff_forall_mem_open.2 fun y ⟨j, hj, ne⟩ =>
      ⟨{y | y j ≠ 0}, fun _ h => ⟨j, hj, h⟩, isOpen_ne_fun (continuous_apply j) continuous_const, ne⟩
  have star {s : ℝ} (hs : s * s = 1) : IsSimplyConnected (U s) := by
    have centre : Pi.single 0 s ∈ U s := .inl (by simp [hs])
    refine ((starConvex_iff_forall_pos centre).2 ?_).isSimplyConnected ⟨_, centre⟩
    rintro y (hy | ⟨j, hj, ne⟩) u t hu pos -
    · left
      show 0 < s * (u * Pi.single (M := fun _ => ℝ) 0 s 0 + t * y 0)
      rw [Pi.single_eq_same, mul_add, mul_left_comm, hs, mul_left_comm s]
      linarith [mul_pos pos hy]
    · exact .inr ⟨j, hj, by simp [hj, ne, pos.ne']⟩
  refine IsSplitting.isSimplyConnected ⟨isOpen 1, isOpen (-1), fun y hy => ?_, fun y => ?_, isPathConnected_off_axis⟩
    (star (by norm_num)) (star (by norm_num))
  · obtain ⟨j, ne⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.1 hy
    simp only [U, mem_union, mem_ofPred_eq]
    grind
  · simp only [U, mem_union, mem_ofPred_eq]
    grind

theorem isSimplyConnected_unitSphere (h : 3 ≤ n) : IsSimplyConnected {u : R n | ‖u‖ = 1} :=
  (isShell_ne_zero one_pos).isPiOneIso.isSimplyConnected_iff.2 (isSimplyConnected_ne_zero h)

namespace IsShell

theorem isPiOneIso_of_subset (hA : IsShell A r) (hB : IsShell B r) (sub : A ⊆ B) (two : 2 ≤ n := by omega) :
    IsPiOneIso id A B :=
  hA.isPiOneIso.of_comp_right (.inclusion sub) hB.isPiOneIso

theorem isSimplyConnected (h : IsShell A r) (three : 3 ≤ n := by omega) : IsSimplyConnected A :=
  h.isPiOneIso.isSimplyConnected_iff.1 (isSimplyConnected_unitSphere three)

end IsShell

/-- The open star of a point of a simplicial complex is star-shaped. -/
theorem SimplicialComplex.isSimplyConnected_openStar {K : SimplicialComplex} {c : ℕ → ℝ} (hc : c ∈ K.space) :
    IsSimplyConnected {x | x ∈ K.space ∧ ∀ v, 0 < c v → 0 < x v} := by
  have centre : c ∈ {x | x ∈ K.space ∧ ∀ v, 0 < c v → 0 < x v} := ⟨hc, fun _ => id⟩
  refine ((starConvex_iff_forall_pos centre).2 ?_).isSimplyConnected ⟨c, centre⟩
  obtain ⟨τ, -, c₀, outside, sum⟩ := hc
  rintro x ⟨⟨σ, hσ, x₀, outside', sum'⟩, star⟩ s t pos' pos one
  have vanish (v) (hv : v ∉ σ) : c v = 0 := (not_lt.1 fun h => (star v h).ne' (outside' v hv)).antisymm (c₀ v)
  have total : ∑ v ∈ σ, c v = 1 := by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := τ)) fun v _ => vanish v,
      ← Finset.sum_subset Finset.subset_union_right fun v _ => outside v, sum]
  refine ⟨⟨σ, hσ, fun v => ?_, fun v hv => by simp [vanish v hv, outside' v hv], ?_⟩, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg pos'.le (c₀ v)) (mul_nonneg pos.le (x₀ v))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, total, sum', one]
  · exact add_pos (mul_pos pos' hv) (mul_pos pos (star v hv))

theorem isSimplyConnected_standardSphere (h : 2 ≤ n) : IsSimplyConnected (standardSphere n) := by
  let U (i : Fin (n + 2)) : Set (ℕ → ℝ) := {x | 0 < x i} ∩ standardSphere n
  let third (i : Fin (n + 2)) (v : ℕ) : ℝ := if v = i then 1 / 3 else 0
  let centre (i j k : Fin (n + 2)) (v : ℕ) : ℝ := third i v + third j v + third k v
  have support (i j k v) : 0 < centre i j k v ↔ v = i ∨ v = j ∨ v = k := by
    simp only [centre, third]; split_ifs <;> norm_num <;> tauto
  have mem (i j k) : centre i j k ∈ standardSphere n := by
    refine ⟨{i.1, j.1, k.1}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun v hv => ?_, ?_⟩, fun v => ?_, fun v hv =>
      ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hv ⊢; omega
    · exact Finset.card_le_three.trans (by omega)
    · simp only [centre, third]; split_ifs <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; simp [centre, third, hv]
    · simp [centre, third, Finset.sum_add_distrib]; norm_num
  have overlap (i j) : IsSimplyConnected (U i ∩ U j) := by
    refine (Set.ext fun x => ?_ : _ = U i ∩ U j) ▸ SimplicialComplex.isSimplyConnected_openStar (mem i j j)
    simp only [support, U, standardSphere, mem_inter_iff, mem_ofPred_eq]
    grind
  refine IsGoodCover.isSimplyConnected (U := U) ⟨fun i => ⟨_, isOpen_lt continuous_const (continuous_apply _), rfl⟩,
    fun x hx => ?_, fun i => inter_self (U i) ▸ overlap i i, fun i j _ => (overlap i j).isPathConnected⟩ 0
    fun i j => ⟨centre 0 i j, by simp [U, support, mem]⟩
  obtain ⟨σ, hσ, nonneg, -, sum⟩ := id hx
  obtain ⟨v, hv, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  exact ⟨⟨v, Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hσ).1 hv)⟩, (nonneg v).lt_of_ne' ne, hx⟩

end FourSphere
