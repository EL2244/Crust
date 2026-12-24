import RelationGap.Background.Topology.Convex

/-!
# Discs and spheres

As in Mathlib's CW complexes, the norm on ℝⁿ is the maximum norm, so that the n-disc is the cube [−1, 1]ⁿ.

The boundary of the (n+1)-cube is a box together with its lid: the lid is one face, an n-cube, and
the box is the union of the others. The box is a retract of the cube. This is how facts about spheres are proved by
induction on the dimension.
-/

noncomputable section

open Set

/-- The closed unit disc in ℝⁿ. For n = 0 it is a point, whose boundary is empty. -/
abbrev RelationGap.Disc (n : ℕ) : Type := Metric.closedBall (0 : Fin n → ℝ) 1

namespace RelationGap.Disc

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

theorem norm_le (x : Disc n) : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2

theorem mem_iff_coord {v : Fin n → ℝ} : v ∈ Metric.closedBall 0 1 ↔ ∀ i, -1 ≤ v i ∧ v i ≤ 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le]

@[fun_prop] theorem continuous_coord (i : Fin n) : Continuous fun x : Disc n => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

instance : TopologicalConvexSpace (Disc n) := .ofConvex (convex_closedBall 0 1)

theorem coe_affine (v : Fin (k + 1) → Disc n) (x : Δ k) (j : Fin n) : (affine v x).1 j = ∑ i, x i * (v i).1 j :=
  (congrFun (coe_affine_of_convex (convex_closedBall 0 1) v x) j).trans (Finset.sum_apply ..)

variable (n) in
/-- The boundary of the n-disc, a sphere of dimension n − 1. -/
def sphere : Set (Disc n) := {x | ‖x.1‖ = 1}

theorem notMem_sphere {x : Disc n} : x ∉ sphere n ↔ ‖x.1‖ < 1 := (norm_le x).lt_iff_ne.symm

theorem isClosed_sphere : IsClosed (sphere n) := isClosed_eq (by fun_prop) continuous_const

protected theorem isPathConnected_sphere (n : ℕ) : IsPathConnected (sphere (n + 2)) := by
  have := isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : Fin (n + 2) → ℝ) zero_le_one
  simpa only [sphere, preimage, mem_sphere_zero_iff_norm] using this.preimage_coe Metric.sphere_subset_closedBall

/-! ## Pushing outwards -/

private theorem norm_shrink (v : Fin n → ℝ) {c : ℝ} (hc : 0 < c) : ‖(max c ‖v‖)⁻¹ • v‖ = ‖v‖ / max c ‖v‖ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left hc.le), inv_mul_eq_div]

private theorem norm_shrink_le (v : Fin n → ℝ) {c : ℝ} (hc : 0 < c) : ‖(max c ‖v‖)⁻¹ • v‖ ≤ 1 := by
  rw [norm_shrink v hc, div_le_one (lt_max_of_lt_left hc)]
  exact le_max_right _ _

private theorem norm_shrink_eq {v : Fin n → ℝ} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖v‖) : ‖(max c ‖v‖)⁻¹ • v‖ = 1 := by
  rw [norm_shrink v hc, max_eq_right h, div_self (hc.trans_le h).ne']

private theorem one_add_pos (t : I) : 0 < 1 + t.1 := by linarith [t.2.1]

/-- The homotopy that enlarges the disc by a factor of up to two, and stops each point at the boundary. -/
def expand : C(I × Disc n, Disc n) where
  toFun p :=
    ⟨(max (1 + p.1.1)⁻¹ ‖p.2.1‖)⁻¹ • p.2.1, mem_closedBall_zero_iff.2 (norm_shrink_le _ (inv_pos.2 (one_add_pos _)))⟩
  continuous_toFun := by
    have h₁ : Continuous fun p : I × Disc n => (1 + p.1.1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => (one_add_pos _).ne'
    have h₂ : Continuous fun p : I × Disc n => (max (1 + p.1.1)⁻¹ ‖p.2.1‖)⁻¹ :=
      (h₁.max (by fun_prop)).inv₀ fun p => (lt_max_of_lt_left (inv_pos.2 (one_add_pos _))).ne'
    exact Continuous.subtype_mk (by exact h₂.smul (continuous_subtype_val.comp continuous_snd)) _

@[simp] theorem expand_zero (x : Disc n) : expand (0, x) = x := Subtype.ext (by simp [expand, norm_le x])

theorem expand_of_mem_sphere (t : I) {x : Disc n} (h : x ∈ sphere n) : expand (t, x) = x := by
  have : (1 + t.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right t.2.1)
  exact Subtype.ext (by simp [expand, show ‖x.1‖ = 1 from h, this])

theorem expand_one_mem_sphere {x : Disc n} (h : 1 / 2 ≤ ‖x.1‖) : expand (1, x) ∈ sphere n :=
  norm_shrink_eq (inv_pos.2 (one_add_pos 1)) (le_trans (by norm_num) h)

/-! ## The box and its lid -/

private theorem norm_eq_max (v : Fin (n + 1) → ℝ) : ‖v‖ = max |v 0| ‖Fin.tail v‖ :=
  le_antisymm
    (pi_norm_le_iff_of_nonempty _ |>.2 <| Fin.forall_fin_succ.2
      ⟨le_max_left _ _, fun i => le_max_of_le_right (norm_le_pi_norm (Fin.tail v) i)⟩)
    (max_le (norm_le_pi_norm v 0) ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => norm_le_pi_norm v i.succ))

/-- The face of the cube on which the first coordinate is 1. -/
def lid : C(Disc n, Disc (n + 1)) where
  toFun x := ⟨Fin.cons 1 x.1, by simp [norm_eq_max, norm_le x]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    exact Fin.forall_fin_succ.2 ⟨continuous_const, continuous_coord⟩

theorem coe_lid (x : Disc n) : (lid x).1 = Fin.cons 1 x.1 := rfl

variable (n) in
/-- The union of the other faces. -/
def box : Set (Disc (n + 1)) := {x | x.1 0 = -1 ∨ ‖Fin.tail x.1‖ = 1}

private theorem continuous_tail : Continuous fun x : Disc (n + 1) => Fin.tail x.1 :=
  continuous_pi fun i => continuous_coord i.succ

private theorem norm_tail_le (x : Disc (n + 1)) : ‖Fin.tail x.1‖ ≤ 1 :=
  (le_max_right _ _).trans ((norm_eq_max x.1).ge.trans (norm_le x))

theorem isClosed_box : IsClosed (box n) :=
  (isClosed_eq (continuous_coord 0) continuous_const).union (isClosed_eq continuous_tail.norm continuous_const)

theorem sphere_succ : sphere (n + 1) = box n ∪ range lid := by
  ext x
  have h₀ : |x.1 0| ≤ 1 := abs_le.2 (mem_iff_coord.1 x.2 0)
  show ‖x.1‖ = 1 ↔ _
  rw [norm_eq_max]
  constructor
  · intro h
    rcases max_choice |x.1 0| ‖Fin.tail x.1‖ with e | e <;> rw [e] at h
    · rcases (abs_eq zero_le_one).1 h with h | h
      · exact .inr ⟨⟨_, mem_closedBall_zero_iff.2 (norm_tail_le x)⟩,
          Subtype.ext (by simpa [coe_lid, h] using Fin.cons_self_tail x.1)⟩
      · exact .inl (.inl h)
    · exact .inl (.inr h)
  · rintro ((h | h) | ⟨y, rfl⟩)
    · simp [h, norm_tail_le]
    · simp [h, h₀]
    · simp [coe_lid, norm_le y]

theorem lid_mem_box {x : Disc n} : lid x ∈ box n ↔ x ∈ sphere n := by norm_num [box, sphere, coe_lid]

theorem lid_comp_affine (v : Fin (k + 1) → Disc n) : lid.comp (affine v) = affine fun i => lid (v i) := by
  ext x j
  induction j using Fin.cases <;> simp [coe_lid, coe_affine]

variable (n) in
/-- Projection from the point (3, 0, …, 0) above the lid retracts the cube onto the box. -/
theorem exists_retraction : ∃ r : C(Disc (n + 1), Disc (n + 1)), (∀ x, r x ∈ box n) ∧ ∀ x ∈ box n, r x = x := by
  let m (x : Disc (n + 1)) : ℝ := max ((3 - x.1 0) / 4) ‖Fin.tail x.1‖
  have h₀ (x : Disc (n + 1)) := mem_iff_coord.1 x.2 0
  have hc (x : Disc (n + 1)) : 0 < (3 - x.1 0) / 4 := by linarith [(h₀ x).2]
  have hpos (x) : 0 < m x := lt_max_of_lt_left (hc x)
  have hle (x) : m x ≤ 1 := max_le (by linarith [(h₀ x).1]) (norm_tail_le x)
  have hm : Continuous m := Continuous.max (by fun_prop) continuous_tail.norm
  refine ⟨⟨fun x => ⟨Fin.cons (3 - (3 - x.1 0) / m x) ((m x)⁻¹ • Fin.tail x.1), ?_⟩, ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · have h₁ : 2 ≤ (3 - x.1 0) / m x := (le_div_iff₀ (hpos x)).2 (by linarith [hle x, (h₀ x).2])
    have h₂ : (3 - x.1 0) / m x ≤ 4 := (div_le_iff₀ (hpos x)).2 (by linarith [show _ ≤ m x from le_max_left _ _])
    rw [mem_closedBall_zero_iff, norm_eq_max, Fin.cons_zero, Fin.tail_cons]
    exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (norm_shrink_le _ (hc x))
  · refine (continuous_pi (Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩)).subtype_mk _
    · exact continuous_const.sub ((continuous_const.sub (continuous_coord 0)).div hm fun x => (hpos x).ne')
    · exact (hm.inv₀ fun x => (hpos x).ne').mul (continuous_coord i.succ)
  · rcases le_total ((3 - x.1 0) / 4) ‖Fin.tail x.1‖ with h | h
    · exact .inr (norm_shrink_eq (hc x) h)
    · have : (3 - x.1 0) / m x = 4 := (div_eq_iff (hpos x).ne').2 (by linarith [show m x = _ from max_eq_left h])
      exact .inl (show 3 - (3 - x.1 0) / m x = -1 by linarith)
  · have : m x = 1 := (hle x).antisymm <|
      hx.elim (fun h => le_max_of_le_left (by linarith)) fun h => le_max_of_le_right h.ge
    exact Subtype.ext (by simp [this])

/-! ## Dimensions one and two -/

def left : Disc 1 := ⟨![-1], mem_iff_coord.2 (by simp)⟩

def right : Disc 1 := ⟨![1], mem_iff_coord.2 (by simp)⟩

/-- The corners of the square, in cyclic order. The side from corner 0 to corner 1 is the lid. -/
def corner (i : Fin 4) : Disc 2 :=
  ⟨![![1, -1], ![1, 1], ![-1, 1], ![-1, -1]] i, mem_iff_coord.2 (by fin_cases i <;> simp [Fin.forall_fin_two])⟩

/-- The singular edge that runs along a 1-cell. -/
def along (f : C(Disc 1, X)) : C(Δ 1, X) := edge f left right

/-- The four singular edges that run round a 2-cell. -/
def side (f : C(Disc 2, X)) (i : Fin 4) : C(Δ 1, X) := edge f (corner i) (corner (i + 1))

theorem sphere_zero : sphere 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ => notMem_sphere.2 ((pi_norm_lt_iff one_pos).2 finZeroElim)

theorem sphere_one : sphere 1 = {left, right} := by
  ext x
  simp [sphere, norm_eq_max, Subsingleton.elim (Fin.tail x.1) 0, abs_eq, left, right, Subtype.ext_iff, funext_iff,
    Fin.forall_fin_one, or_comm, -Matrix.zero_empty]

theorem left_mem_box : left ∈ box 0 := .inl rfl

theorem lid_eq_right (x : Disc 0) : lid x = right := Subtype.ext (funext (Fin.forall_fin_one.2 rfl))

theorem lid_left : lid left = corner 0 := rfl

theorem lid_right : lid right = corner 1 := rfl

theorem side_zero (f : C(Disc 2, X)) : side f 0 = along (f.comp lid) := by
  rw [along, edge, ContinuousMap.comp_assoc, lid_comp_affine]
  exact congrArg (fun v => f.comp (affine v)) (funext (Fin.forall_fin_two.2 ⟨lid_left.symm, lid_right.symm⟩))

theorem side_mem_box {i : Fin 4} (h : i ≠ 0) (x : Δ 1) : side (.id _) i x ∈ box 1 := by
  have key (j : Fin 2) (c : ℝ) (h₀ : (corner i).1 j = c) (h₁ : (corner (i + 1)).1 j = c) : (side (.id _) i x).1 j = c := by
    simp [side, edge, coe_affine, h₀, h₁, ← add_mul, stdSimplex.add_eq_one x]
  have wall {y : Disc 2} (hy : |y.1 1| = 1) : y ∈ box 1 :=
    .inr ((norm_tail_le y).antisymm (hy.ge.trans (norm_le_pi_norm (Fin.tail y.1) 0)))
  fin_cases i
  · exact (h rfl).elim
  · exact wall (by rw [key 1 1 rfl rfl, abs_one])
  · exact .inl (key 0 (-1) rfl rfl)
  · exact wall (by rw [key 1 (-1) rfl rfl, abs_neg, abs_one])

theorem side_mem_sphere (i : Fin 4) (x : Δ 1) : side (.id _) i x ∈ sphere 2 := by
  rw [sphere_succ]
  rcases eq_or_ne i 0 with rfl | h
  · exact .inr (side_zero (.id _) ▸ ⟨_, rfl⟩)
  · exact .inl (side_mem_box h x)

end RelationGap.Disc
