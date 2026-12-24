import HyperbolicNonsofic.Topology.Simplices

/-!
# A complex that can be dismantled is contractible

Suppose that the vertices are ranked, that each but the root has a parent of lower rank, and that the top vertex of any
face can slide to its parent while the face stays in the complex. Then let all the vertices slide down to the root,
those of high rank first. Each face stays within a face throughout, so the motion extends linearly to a contraction of
the whole space.
-/

noncomputable section

namespace AbstractSimplicialComplex

open Finset

variable {V : Type} [DecidableEq V] {X : AbstractSimplicialComplex V}

/-- Each face but the root has just one vertex of highest rank, and spans a face with the parent of that vertex. -/
structure Dismantling (X : AbstractSimplicialComplex V) where
  root : V
  parent : V → V
  rank : V → ℕ
  rank_parent : ∀ {v}, v ≠ root → rank (parent v) < rank v
  exists_top : ∀ s ∈ X.faces, s ≠ {root} →
    ∃ v ∈ s, v ≠ root ∧ insert (parent v) s ∈ X.faces ∧ ∀ w ∈ s, w ≠ v → rank w < rank v

namespace Dismantling

/-- How far a vertex of rank `n` has got towards its parent at time `t`. It sets out at time `1 / 2ⁿ` and arrives at
time `2 / 2ⁿ`, so there need be no highest rank. -/
def progress (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (2 ^ n * t - 1))

theorem progress_eq_zero {m n : ℕ} {t : ℝ} (h : progress n t ≠ 1) (lt : m < n) : progress m t = 0 := by
  have early : 2 ^ n * t < 2 := by unfold progress at h; grind
  have : (2 : ℝ) ^ m * 2 ≤ 2 ^ n := pow_succ (2 : ℝ) m ▸ pow_le_pow_right₀ one_le_two lt
  exact max_eq_left (min_le_of_right_le (by nlinarith [pow_pos (two_pos (α := ℝ)) m]))

variable (D : X.Dismantling)

/-- The place of the vertex `v` at time `t`. -/
def slide (t : ℝ) (v : V) : V → ℝ :=
  if _h : v = D.root then Pi.single v 1
  else (1 - progress (D.rank v) t) • Pi.single v 1 + progress (D.rank v) t • slide t (D.parent v)
termination_by D.rank v
decreasing_by exact D.rank_parent _h

theorem slide_eq_single {t : ℝ} {v : V} (h : progress (D.rank v) t = 0) : D.slide t v = Pi.single v 1 := by
  rw [slide]; simp [h]

theorem slide_eq_parent {t : ℝ} {v : V} (ne : v ≠ D.root) (h : progress (D.rank v) t = 1) :
    D.slide t v = D.slide t (D.parent v) := by
  rw [slide]; simp [h, ne]

theorem slide_one (v : V) : D.slide 1 v = Pi.single D.root 1 := by
  induction v using slide.induct D with
  | case1 => rw [slide, dite_eq_left rfl]
  | case2 v ne ih =>
    have : (2 : ℝ) ≤ 2 ^ D.rank v := le_self_pow₀ one_le_two (Nat.ne_zero_of_lt (D.rank_parent ne))
    rw [D.slide_eq_parent ne (by unfold progress; grind), ih]

theorem continuous_slide (v : V) : Continuous (D.slide · v) := by
  induction v using slide.induct D with
  | case1 => unfold slide; simpa using continuous_const
  | case2 v ne ih => unfold slide; simp only [dite_eq_right ne, progress]; fun_prop

/-- At any time, the places to which the vertices of a face have slid lie in one simplex. -/
theorem exists_face (t : ℝ) (n : ℕ) {s : Finset V} (hs : s ∈ X.faces) (low : ∀ v ∈ s, D.rank v < n) :
    ∃ s' ∈ X.faces, ∀ v ∈ s, D.slide t v ∈ simplex s' := by
  induction n using Nat.strong_induction_on generalizing s with | _ n ih
  obtain rfl | ne := eq_or_ne s {D.root}
  · exact ⟨_, hs, fun v hv => by rw [slide, dite_eq_left (mem_singleton.1 hv)]; exact single_mem_simplex hv⟩
  obtain ⟨v, hv, ne, face, top⟩ := D.exists_top s hs ne
  have lower := D.rank_parent ne
  by_cases arrived : progress (D.rank v) t = 1
  · -- The top vertex has joined its parent, and can be replaced by it.
    have parent : D.parent v ∈ (insert (D.parent v) s).erase v := by grind
    obtain ⟨s', hs', mem⟩ := ih _ (low v hv) (X.isRelLowerSet_faces.mem_of_le face (erase_subset v _) ⟨_, parent⟩)
      (by grind)
    refine ⟨s', hs', fun w hw => ?_⟩
    obtain rfl | other := eq_or_ne w v
    exacts [D.slide_eq_parent ne arrived ▸ mem _ parent, mem w (by simp [hw, other])]
  · -- The top vertex is on its way, and the others have not started.
    refine ⟨_, face, fun w hw => ?_⟩
    have start : Pi.single w 1 ∈ simplex (insert (D.parent v) s) := single_mem_simplex (mem_insert_of_mem hw)
    obtain rfl | other := eq_or_ne w v
    · rw [slide, dite_eq_right ne, D.slide_eq_single (progress_eq_zero arrived lower)]
      exact convex_simplex _ start (single_mem_simplex (mem_insert_self ..)) (by simp [progress]) (le_max_left ..)
        (sub_add_cancel ..)
    · rwa [D.slide_eq_single (progress_eq_zero arrived (top w hw other))]

include D in
/-- **A locally finite complex that can be dismantled is contractible.** -/
theorem contractibleSpace (locallyFinite : ∀ v, {w | {v, w} ∈ X.faces}.Finite) : ContractibleSpace X.realization := by
  let F (x : unitInterval × X.realization) : V → ℝ := ∑ᶠ v, x.2.1 v • D.slide x.1 v
  have sum (t) {p : X.realization} {s} (hp : p.1 ∈ simplex s) : F (t, p) = ∑ v ∈ s, p.1 v • D.slide t v :=
    finsum_eq_sum_of_support_subset _ fun v hv => mem_of_weight_ne_zero hp (left_ne_zero_of_smul hv)
  have mem : ∀ x, F x ∈ X.realization := fun (t, p) => by
    obtain ⟨s, hs, hp⟩ := mem_realization.1 p.2
    obtain ⟨s', hs', mem⟩ := D.exists_face t _ hs fun _ hv => Nat.lt_succ_of_le (le_sup hv)
    obtain ⟨nonneg, one, -⟩ := mem_simplex.1 hp
    exact simplex_subset hs' (sum t hp ▸ (convex_simplex s').sum_mem (fun v _ => nonneg v) one mem)
  have continuous : Continuous F := by
    refine continuous_finsum (fun v => (continuous_weight v).snd'.smul ((D.continuous_slide v).comp (by fun_prop)))
      fun (t, p) => ?_
    obtain ⟨v, hv⟩ := exists_weight_ne_zero p
    exact ⟨_, (eventually_weight_ne_zero hv).prod_inr_nhds t, (locallyFinite v).subset
      fun w ⟨x, hw, hv⟩ => pair_mem_of_weight_ne_zero x.2 hv (left_ne_zero_of_smul hw)⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨X.vertexPoint D.root,
    ⟨⟨⟨fun x => ⟨F x, mem x⟩, continuous.subtype_mk _⟩, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩⟩
  all_goals obtain ⟨s, -, hp⟩ := mem_realization.1 p.2; refine (sum _ hp).trans ?_
  · simpa [D.slide_eq_single, progress] using sum_smul_single (mem_simplex.1 hp).2.2
  · simp [slide_one, ← sum_smul, (mem_simplex.1 hp).2.1, vertexPoint]

end Dismantling

end AbstractSimplicialComplex
