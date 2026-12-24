import LatticeGap.Problems.Coordinates
import Shared.Cryptography.Efficient
/-! # Making several attempts and keeping the best result -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Finset Matrix

variable {α : Type} {e : α → Tree} {I Y : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Nonempty (I a)]
  [∀ a, Coded (Y a)]

/-- The cheapest valid result of several attempts is optimal, unless all the attempts fail. -/
theorem exists_psample_best {attempt : ∀ a, I a → Law (Y a)} {valid optimal : ∀ a, Y a → Prop} (cost : ∀ a, Y a → ℚ)
    (optimal_iff : ∀ a y, optimal a y ↔ valid a y ∧ ∀ z, valid a z → cost a y ≤ cost a z) (hI : Listed e I)
    (hattempt : PSample (ext e I) fun p => attempt p.1 p.2) (hvalid : PDec (ext e Y) fun p => valid p.1 p.2)
    (hcost : BTime (ext e Y) fun p => cost p.1 p.2) :
    ∃ best : ∀ a, Law (Y a), PSample e best ∧
      ∀ a, 1 - (best a).pr (optimal a) ≤ ∏ i, (1 - (attempt a i).pr (optimal a)) := by
  classical
  obtain ⟨pick, hpick, cheapest⟩ := PDec.exists_ptime (e := ext e fun a => I a → Y a) (ι := fun p => I p.1)
    (p := fun p i => ∀ j, valid p.1 (p.2 j) → valid p.1 (p.2 i) ∧ cost p.1 (p.2 i) ≤ cost p.1 (p.2 j))
    (by ptime) (by polytime) fun ⟨a, y⟩ => by
      by_cases some : ({j | valid a (y j)} : Finset (I a)).Nonempty
      · obtain ⟨i, hi, least⟩ := exists_min_image _ (fun j => cost a (y j)) some
        exact ⟨i, fun j hj => ⟨(mem_filter.1 hi).2, least j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩⟩
      · exact ⟨Classical.arbitrary (I a), fun j hj => (some ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩).elim⟩
  refine ⟨fun a => (Law.pi (attempt a)).map fun y => y (pick ⟨a, y⟩),
    (PSample.pi hI hattempt).map (PTime.app (fun p : Σ a, I a → Y a => p.2) pick .var hpick), fun a => ?_⟩
  simp only [← Law.pr_not]
  rw [← Law.pr_pi_forall (attempt a) fun _ y => ¬optimal a y, Law.pr_map]
  refine Law.pr_mono _ fun y fails i hi => fails ?_
  rw [optimal_iff] at hi ⊢
  obtain ⟨ok, le⟩ := cheapest ⟨a, y⟩ i hi.1
  exact ⟨ok, fun z hz => le.trans (hi.2 z hz)⟩

/-- Keeping the best result is at least as good as any one attempt. -/
theorem pr_le_of_le_prod {ι X : Type} [Fintype ι] {attempt : ι → Law X} {E : X → Prop} {p : ℝ}
    (h : 1 - p ≤ ∏ i, (1 - (attempt i).pr E)) (i : ι) : (attempt i).pr E ≤ p := by
  simp only [← Law.pr_not] at h
  rw [← Law.pr_pi_forall attempt fun _ y => ¬E y] at h
  have := h.trans ((Law.pr_mono _ fun y fails => fails i).trans_eq (Law.pr_pi_apply attempt i fun y => ¬E y))
  linarith [(attempt i).pr_not E]

/-- The squared distance from the target to an integer point. -/
def Target.sqDist (t : Target) (y : Fin t.basis.dim → Binary ℤ) : ℚ := ∑ j, ((t.point j).val - (y j).val) ^ 2

theorem Target.dist_toReal (t : Target) (y : Fin t.basis.dim → Binary ℤ) :
    dist t.position (toReal y) = √(t.sqDist y : ℝ) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq, sqDist]

theorem Target.dist_le_iff (t : Target) (y z : Fin t.basis.dim → Binary ℤ) :
    dist t.position (toReal y) ≤ dist t.position (toReal z) ↔ t.sqDist y ≤ t.sqDist z := by
  have nonneg : 0 ≤ t.sqDist z := sum_nonneg fun _ _ => sq_nonneg _
  rw [dist_toReal, dist_toReal, Real.sqrt_le_sqrt_iff (Rat.cast_nonneg.2 nonneg), Rat.cast_le]

/-- Of several attempts to decode, one can keep the closest lattice point that is returned. -/
theorem exists_psample_closest {t : α → Target} (attempt : ∀ a, I a → Law (Fin (t a).basis.dim → Binary ℤ))
    (ht : PTime e t) (hI : Listed e I) (hattempt : PSample (ext e I) fun p => attempt p.1 p.2) :
    ∃ best : ∀ a, Law (Fin (t a).basis.dim → Binary ℤ), PSample e best ∧
      ∀ a, 1 - (best a).pr (t a).IsClosest ≤ ∏ i, (1 - (attempt a i).pr (t a).IsClosest) := by
  refine exists_psample_best (valid := fun a y => toReal y ∈ (t a).basis.lattice) (fun a => (t a).sqDist)
    (fun a y => and_congr_right' ⟨fun h z hz => ((t a).dist_le_iff y z).1 (h _ hz), fun h v hv => ?_⟩) hI hattempt
    (pdec_mem_lattice (B := fun p : Σ a, Fin (t a).basis.dim → Binary ℤ => (t p.1).basis) (by polytime) .var)
    (by polytime)
  obtain ⟨z, rfl⟩ := IntBasis.mem_lattice.1 hv
  exact ((t a).dist_le_iff _ _).2 (h _ hv)

end LatticeGap
