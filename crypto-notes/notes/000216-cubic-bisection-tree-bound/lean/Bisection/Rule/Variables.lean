import Bisection.Background.Gaussians
import Bisection.Background.Tree

/-! # The variables of a branch (Section 7.2)

All branches look alike, so one type names the sites of each of them. Since the tree has no cycles, different names
stand for different sites, and the two branches of an edge share none. So their variables are independent. -/

open Function MeasureTheory
open scoped ENNReal

namespace Bisection

/-- The sites of a branch: its vertices, and the arcs that leave them. -/
inductive BranchSite
  /-- The top vertex. -/
  | top
  /-- The arc that leaves the branch. -/
  | up
  /-- The arc from the top vertex to one of its two children. -/
  | down (b : Bool)
  /-- A site in one of the two branches behind the top vertex. -/
  | child (b : Bool) (s : BranchSite)
  deriving DecidableEq

/-- The variables of one of the two branches behind the top vertex. -/
def behind (ω : BranchSite → ℝ) (b : Bool) : BranchSite → ℝ := fun s => ω (.child b s)

/-- The two letters other than `i`. -/
def otherLetter (i : Fin 3) : Bool → Fin 3
  | false => i + 1
  | true => i + 2

/-- Where the sites of the branch of the arc `(u, i)` lie in the tree. -/
def BranchSite.place (u : Vertex) (i : Fin 3) : BranchSite → Site
  | top => .vertex u
  | up => .out u i
  | down b => .out u (otherLetter i b)
  | child b s => s.place (u.step (otherLetter i b)) (otherLetter i b)

/-- The variables of the branch of the arc `(u, i)`. -/
def branchVariables (Z : Site → ℝ) (u : Vertex) (i : Fin 3) : BranchSite → ℝ := fun s => Z (s.place u i)

theorem otherLetter_ne : ∀ (i : Fin 3) (b : Bool), i ≠ otherLetter i b := by decide

theorem otherLetter_inj : ∀ (i : Fin 3) (b b' : Bool), otherLetter i b = otherLetter i b' ↔ b = b' := by decide

/-! ## The sites are distinct -/

/-- The vertex `w` lies in the branch of the arc `(u, i)`: it is closer to the tail of the arc than to its head. -/
def InBranch (w u : Vertex) (i : Fin 3) : Prop := tree.dist u w < tree.dist (u.step i) w

theorem InBranch.not_reverse {w u : Vertex} {i : Fin 3} (h : InBranch w u i) : ¬InBranch w (u.step i) i := by
  rw [InBranch, Vertex.step_step]
  exact Nat.lt_asymm h

theorem InBranch.parent {w u : Vertex} {i j : Fin 3} (h : InBranch w (u.step j) j) (ne : i ≠ j) : InBranch w u i := by
  rw [InBranch, Vertex.step_step] at h
  obtain ⟨k, -, further⟩ := Vertex.exists_step_towards (v := u) (w := w) fun same => by simp [same] at h
  obtain rfl : j = k := by_contra fun other => by have := further j other; omega
  exact (Nat.lt_succ_self _).trans_eq (further i ne).symm

namespace BranchSite

theorem inBranch_place (s : BranchSite) (u : Vertex) (i : Fin 3) : InBranch (s.place u i).owner u i := by
  induction s generalizing u i with
  | child b s ih => exact (ih _ _).parent (otherLetter_ne i b)
  | _ => simp [InBranch, place, Vertex.step_dist]

theorem place_ne_place_reverse (u : Vertex) (i : Fin 3) (s t : BranchSite) : s.place u i ≠ t.place (u.step i) i :=
  fun same => (s.inBranch_place u i).not_reverse (same ▸ t.inBranch_place _ i)

theorem place_injective (u : Vertex) (i : Fin 3) : Injective (place u i) := by
  have below (s : BranchSite) (u : Vertex) (j : Fin 3) {t : Site} (same : s.place (u.step j) j = t) : t.owner ≠ u :=
    fun owns => (top.inBranch_place u j).not_reverse (by simpa [same, owns, place] using s.inBranch_place (u.step j) j)
  intro s t same
  induction s generalizing t u i <;> cases t <;> simp only [place] at same
  case child.child b s ih b' t =>
    obtain rfl : b' = b := by_contra fun ne =>
      ((s.inBranch_place _ _).parent (mt (otherLetter_inj i b' b).1 ne)).not_reverse (same ▸ t.inBranch_place _ _)
    rw [ih _ _ same]
  case child.top | child.up | child.down => exact (below _ _ _ same rfl).elim
  case top.child | up.child | down.child => exact (below _ _ _ same.symm rfl).elim
  all_goals simpa [otherLetter_inj, otherLetter_ne, (otherLetter_ne _ _).symm] using same

theorem child_injective (b : Bool) : Injective (child b) := fun _ _ same => (child.inj same).2

end BranchSite

/-! ## The variables are independent -/

@[fun_prop] theorem measurable_behind (b : Bool) : Measurable fun ω => behind ω b := measurable_comp_right _

@[fun_prop] theorem measurable_branchVariables (u : Vertex) (i : Fin 3) : Measurable fun Z => branchVariables Z u i :=
  measurable_comp_right _

@[simp] theorem behind_update {s : BranchSite} (h : ∀ b t, BranchSite.child b t ≠ s) (ω : BranchSite → ℝ) (z : ℝ)
    (b : Bool) : behind (update ω s z) b = behind ω b :=
  funext fun t => by simp [behind, h]

/-- The two branches of an edge are independent. -/
theorem lintegral_both_branches (u : Vertex) (i : Fin 3) {F : (BranchSite → ℝ) → (BranchSite → ℝ) → ℝ≥0∞}
    (hF : Measurable fun p : (BranchSite → ℝ) × (BranchSite → ℝ) => F p.1 p.2) :
    ∫⁻ Z, F (branchVariables Z u i) (branchVariables Z (u.step i) i) ∂gaussians Site =
      ∫⁻ ω, ∫⁻ ω', F ω ω' ∂gaussians _ ∂gaussians _ := by
  have independent := gaussians_map_comp_prod (BranchSite.place_injective u i) (BranchSite.place_injective _ i)
    (BranchSite.place_ne_place_reverse u i)
  refine .trans ?_ (lintegral_prod _ hF.aemeasurable)
  rw [← independent, lintegral_map hF ((measurable_comp_right _).prodMk (measurable_comp_right _))]
  rfl

/-- The two branches behind the top vertex, the variable at that vertex and those on the arcs to its children are all
independent. -/
theorem lintegral_split_branch {F : (BranchSite → ℝ) → (BranchSite → ℝ) → ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable fun p : (BranchSite → ℝ) × (BranchSite → ℝ) × ℝ × ℝ × ℝ =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    ∫⁻ ω, F (behind ω false) (behind ω true) (ω .top) (ω (.down false)) (ω (.down true)) ∂gaussians BranchSite =
      ∫⁻ ω', ∫⁻ ω'', ∫⁻ z, ∫⁻ z', ∫⁻ z'', F ω' ω'' z z' z''
        ∂stdNormal ∂stdNormal ∂stdNormal ∂gaussians _ ∂gaussians _ := by
  have independent := gaussians_map_comp_prod (BranchSite.child_injective false) (BranchSite.child_injective true)
    (by simp)
  calc _ = ∫⁻ ω, ∫⁻ z, ∫⁻ z', ∫⁻ z'', F (behind ω false) (behind ω true) z z' z''
        ∂stdNormal ∂stdNormal ∂stdNormal ∂gaussians _ := by
        rw [lintegral_gaussians_update (BranchSite.down true) (by fun_prop),
          lintegral_gaussians_update (BranchSite.down false) (by fun_prop),
          lintegral_gaussians_update BranchSite.top (by fun_prop)]
        simp
    _ = ∫⁻ p, ∫⁻ z, ∫⁻ z', ∫⁻ z'', F p.1 p.2 z z' z''
        ∂stdNormal ∂stdNormal ∂stdNormal ∂(gaussians BranchSite).prod (gaussians BranchSite) := by
        rw [← independent, lintegral_map (by fun_prop) ((measurable_comp_right _).prodMk (measurable_comp_right _))]
        rfl
    _ = _ := lintegral_prod _ (Measurable.aemeasurable (by fun_prop))

end Bisection
