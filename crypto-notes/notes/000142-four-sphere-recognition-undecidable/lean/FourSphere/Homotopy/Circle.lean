import FourSphere.Homotopy.Nerve
import FourSphere.Homotopy.Shells

/-!
# The winding number

Four half-planes cover the punctured plane, and their overlaps form a cycle. So its fundamental group is `ℤ`.
-/
noncomputable section

namespace FourSphere

open Set Holonomy Multiplicative

@[fun_prop] theorem continuous_circle : Continuous circle :=
  continuous_pi fun i => by fin_cases i <;> simp [circle, trapezoid] <;> fun_prop

theorem norm_plane (y : R 2) : ‖y‖ = max |y 0| |y 1| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by fin_cases i <;> simp)
    (max_le (norm_le_pi_norm y 0) (norm_le_pi_norm y 1))

@[simp] theorem norm_circle (t : ℝ) : ‖circle t‖ = 1 := by
  rw [norm_plane]
  show max |trapezoid _| |trapezoid _| = 1
  simp only [trapezoid, abs_eq_max_neg]
  grind (splits := 30)

@[simp] theorem circle_ne_zero (t : ℝ) : circle t ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq (norm_circle t).symm)

theorem circle_of_nonpos {t : ℝ} (h : t ≤ 0) : circle t = circle 0 := by
  simp only [circle, trapezoid, abs_eq_max_neg]
  congr 1
  · grind
  · congr 1; grind

theorem circle_of_one_le {t : ℝ} (h : 1 ≤ t) : circle t = circle 0 := by
  simp only [circle, trapezoid, abs_eq_max_neg]
  congr 1
  · grind
  · congr 1; grind

/-- The loop that goes once around the unit circle. -/
def circlePath : Path (⟨circle 0, norm_circle 0⟩ : {u : R 2 | ‖u‖ = 1}) ⟨circle 0, norm_circle 0⟩ :=
  (Path.ofLine continuous_circle.continuousOn rfl (circle_of_one_le le_rfl)).within fun t => norm_circle t

@[simp] theorem curve_circlePath : circlePath.curve = circle := by
  funext t
  rcases le_total t 0 with before | after
  · rw [Path.curve, Path.extend_of_le_zero _ before, circle_of_nonpos before]
  rcases le_total 1 t with late | early
  · rw [Path.curve, Path.extend_of_one_le _ late, circle_of_one_le late]
  · exact circlePath.curve_coe ⟨t, after, early⟩

theorem Holonomy.reads_circle {G : Type} [Group G] (m : Holonomy {u : R 2 | ‖u‖ = 1} G) : m.Reads circle (m.hol circlePath) :=
  ⟨_, circlePath, curve_circlePath, .refl _⟩

section
variable {t : ℝ}

theorem circle_bottom (h : t ∈ Icc (0 : ℝ) (1 / 4)) : circle t 1 < 0 := by
  show trapezoid _ < 0; simp only [trapezoid, abs_eq_max_neg, mem_Icc] at *; grind

theorem circle_right (h : t ∈ Icc (1 / 4 : ℝ) (1 / 2)) : 0 < circle t 0 := by
  show 0 < trapezoid _; simp only [trapezoid, abs_eq_max_neg, mem_Icc] at *; grind

theorem circle_top (h : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) : 0 < circle t 1 := by
  show 0 < trapezoid _; simp only [trapezoid, abs_eq_max_neg, mem_Icc] at *; grind

theorem circle_left (h : t ∈ Icc (3 / 4 : ℝ) 1) : circle t 0 < 0 := by
  show trapezoid _ < 0; simp only [trapezoid, abs_eq_max_neg, mem_Icc] at *; grind

end

/-- The half-planes that contain the four sides of the circle. -/
private def halfPlane (i : Fin 4) : Set (R 2) := {y | 0 < ![-y 1, y 0, y 1, -y 0] i}

private theorem halfPlane_meet {i j : Fin 4} : (halfPlane i ∩ halfPlane j).Nonempty ↔ j ≠ i + 2 := by
  constructor
  · rintro ⟨y, hi, hj⟩ rfl
    fin_cases i <;> simp [halfPlane] at hi hj <;> linarith
  · let v : Fin 4 → R 2 := ![![0, -1], ![1, 0], ![0, 1], ![-1, 0]]
    refine fun h => ⟨v i + v j, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [halfPlane, v]

private theorem isGoodCover_halfPlane : IsGoodCover {y : R 2 | y ≠ 0} halfPlane := by
  refine .of_convex (fun i => isOpen_lt continuous_const ?_) (fun i x hx y hy s t hs ht sum => ?_)
    (fun i => (halfPlane_meet (i := i) (j := i)).2 (by omega) |>.mono inter_subset_left) fun y => ?_
  · fin_cases i <;> simp <;> fun_prop
  · refine (mem_Ioi.1 (convex_Ioi 0 hx hy hs ht sum)).trans_eq ?_
    fin_cases i <;> simp <;> ring
  · simp [halfPlane, funext_iff, Fin.forall_fin_two, Fin.exists_fin_succ]
    grind

/-- Passing from the last half-plane to the first counts 1. -/
private def crossing (i j : Fin 4) : ℤ := if i = 3 ∧ j = 0 then 1 else if i = 0 ∧ j = 3 then -1 else 0

theorem exists_winding : ∃ m : Marking {y : R 2 | y ≠ 0} (Multiplicative ℤ), m.Reads circle (ofAdd 1) := by
  have cocycle : ∀ i j k : Fin 4, j ≠ i + 2 → k ≠ j + 2 → k ≠ i + 2 →
    crossing i j + crossing j k = crossing i k := by decide
  obtain ⟨m, a, hm, ha⟩ := isGoodCover_halfPlane.exists_isMarking (root := 0) (parent := ![0, 0, 1, 2])
    (g := fun i j => ofAdd (crossing i j)) ⟨by simp only [halfPlane_meet]; decide, rfl, 3, by decide⟩
    (fun i j k x hi hj hk => congrArg ofAdd
      (cocycle i j k (halfPlane_meet.1 ⟨x, hi, hj⟩) (halfPlane_meet.1 ⟨x, hj, hk⟩) (halfPlane_meet.1 ⟨x, hi, hk⟩)))
    (fun i => by fin_cases i <;> rfl)
    (fun S h c => by simpa [crossing, ← ofAdd_zsmul] using S.zpow_mem (h 3 0 (halfPlane_meet.2 (by decide))) c.toAdd)
    fun H _ h hh tree => ⟨zpowersHom H (h 3 0), fun i j ⟨x, hi, hj⟩ => by
      have diagonal : h i i = 1 := by simpa using hh i i i x hi hi hi
      have inverse : h i j = (h j i)⁻¹ := eq_inv_of_mul_eq_one_left ((hh i j i x hi hj hi).trans diagonal)
      have ne := halfPlane_meet.1 ⟨x, hi, hj⟩
      have tree : h 0 1 = 1 ∧ h 1 2 = 1 ∧ h 2 3 = 1 := ⟨tree 1, tree 2, tree 3⟩
      fin_cases i <;> fin_cases j <;> first
        | exact (ne rfl).elim
        | simpa [crossing, tree] using diagonal
        | simpa [crossing, tree] using inverse⟩
  exact ⟨hm.toMarking, ha.reads (circlePath.restrict fun t => circle_ne_zero t) curve_circlePath
    (i := 0) (j := 1) (k := 2) (l := 3)
    (fun t h => show 0 < -circle t 1 from neg_pos.2 (circle_bottom h)) (fun _ => circle_right) (fun _ => circle_top)
    fun t h => show 0 < -circle t 0 from neg_pos.2 (circle_left h)⟩

/-- **The winding number** identifies the fundamental group of the punctured plane with `ℤ`. -/
def winding : Marking {y : R 2 | y ≠ 0} (Multiplicative ℤ) := exists_winding.choose

theorem isPathConnected_circle : IsPathConnected {u : R 2 | ‖u‖ = 1} := isPathConnected_unitSphere le_rfl

/-- The winding number also marks the circle, and the loop `circle` generates. -/
theorem exists_marking_circle : ∃ m : Marking {u : R 2 | ‖u‖ = 1} (Multiplicative ℤ), m.hol circlePath = ofAdd 1 := by
  have iso : IsPiOneIso id {u : R 2 | ‖u‖ = 1} {y | y ≠ 0} :=
    ((isShell_ne_zero one_pos).isPiOneIso le_rfl).congr (by simp)
  exact ⟨(iso.isMarking_comap.2 winding.isMarking).toMarking,
    isConj_iff_eq.1 (((induces_comap _ iso.isMap).reads (reads_circle _)).isConj exists_winding.choose_spec)⟩

variable {E G : Type} [TopologicalSpace E] [Group G] {X : Set E}

/-- Every loop in the circle reads as a power of the basic one. -/
theorem Holonomy.exists_zpow (m : Holonomy {u : R 2 | ‖u‖ = 1} G)
    (p : Path (⟨circle 0, norm_circle 0⟩ : {u : R 2 | ‖u‖ = 1}) ⟨circle 0, norm_circle 0⟩) :
    ∃ n : ℤ, m.hol p = m.hol circlePath ^ n := by
  obtain ⟨w, one⟩ := exists_marking_circle
  obtain ⟨f, hf⟩ := w.isMarking.exists_hom m ⟨_, norm_circle 0⟩
  exact ⟨(w.hol p).toAdd, by simp [hf, one, ← map_zpow, ← ofAdd_zsmul]⟩

/-- Freely homotopic maps of the circle read the same. -/
theorem Holonomy.Reads.homotopy {m : Holonomy X G} {g : G} {K : ℝ × R 2 → E} (hK : IsMap K (Icc 0 1 ×ˢ {u | ‖u‖ = 1}) X)
    (h : m.Reads (fun t => K (0, circle t)) g) : m.Reads (fun t => K (1, circle t)) g :=
  have start := induces_comap m (hK.comp (.inr unitInterval.zero_mem))
  ((start.homotopic (φ' := fun u => K (1, u)) (hK.mapsHomotopic fun _ _ => ⟨rfl, rfl⟩)).reads (reads_circle _)).conj
    ((start.reads (reads_circle _)).isConj h)

theorem reads_winding {r : ℝ} (pos : 0 < r) : winding.Reads (fun t => r • circle t) (ofAdd 1) := by
  have start : winding.Reads circle (ofAdd 1) := exists_winding.choose_spec
  simpa using Reads.homotopy (m := winding.toHolonomy) (g := ofAdd 1) (K := fun a => (1 + a.1 * (r - 1)) • a.2)
    (.of_continuous (by fun_prop) fun a ha => smul_ne_zero
      (mem_Ioi.1 ((convex_Ioi (0 : ℝ)).add_smul_sub_mem (mem_Ioi.2 one_pos) (mem_Ioi.2 pos) ha.1)).ne'
      (norm_ne_zero_iff.1 (ha.2.trans_ne one_ne_zero))) (by simpa using start)

end FourSphere
