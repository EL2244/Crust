import Shared.Algebra.QuadraticSpaces.Isometries

/-! # Witt's theorem

An isometry between two subspaces extends to the whole space, if `2 ≠ 0`. One explicit family of isometries moves a
vector to any other that it cannot be told from, and everything else follows by doing this one vector at a time. -/

noncomputable section
open Module Submodule

namespace QuadraticSpace

variable {K U V : Type} [Field K] [NeZero (2 : K)] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [QuadraticSpace K V] [FiniteDimensional K V]

/-- An isometry that moves every vector within its coset of the span of `d` and `v`, where `d` is isotropic. -/
theorem exists_isometry_of_isotropic {d v : V} {a b : K} (hd : form d d = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : form d v = a - b) : ∃ g : Orthogonal K V, ∀ z,
      g z = z - (form v z / a + form v v / (2 * a * b) * form d z) • d + (form d z / b) • v := by
  have two : (2 : K) ≠ 0 := NeZero.ne 2
  refine ⟨.of (.id - (a⁻¹ • form v + (form v v / (2 * a * b)) • form d).smulRight d + (b⁻¹ • form d).smulRight v)
    fun x y => ?_, fun z => by simp [div_eq_inv_mul]⟩
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, map_add, map_sub, map_smul, form_comm x d, form_comm x v, form_comm v d, hd, hv]
  field_simp
  ring

/-- The Eichler transformation. On the vectors orthogonal to `f` it is `z ↦ z + ⟨v, z⟩ f`. -/
theorem exists_eichler {f v : V} (hf : form f f = 0) (hv : form f v = 0) :
    ∃ g : Orthogonal K V, ∀ z, g z = z + (form v z - form v v / 2 * form f z) • f - form f z • v := by
  obtain ⟨g, hg⟩ := exists_isometry_of_isotropic (v := v) (a := -1) (b := -1) hf (by simp) (by simp) (by simpa)
  refine ⟨g, fun z => ?_⟩
  simp only [hg, div_neg, div_one, mul_neg, mul_one, neg_neg, add_smul, sub_smul, neg_smul]
  abel

/-- Two vectors outside `X` with the same length and the same products with `X` differ by an isometry that fixes `X`. -/
theorem exists_isometry_fixing {X : Submodule K V} {x y : V} (hx : x ∉ X) (hy : y ∉ X) (length : form x x = form y y)
    (same : ∀ z ∈ X, form x z = form y z) : ∃ g : Orthogonal K V, (∀ z ∈ X, g z = z) ∧ g x = y := by
  have two : (2 : K) ≠ 0 := NeZero.ne 2
  obtain ⟨d, rfl⟩ : ∃ d, y = x - d := ⟨x - y, by simp⟩
  have fixed (z) (hz : z ∈ X) : form d z = 0 := by simpa using (same z hz).symm
  have half : form d d = 2 * form d x := by
    simp only [map_sub, LinearMap.sub_apply, form_comm x d] at length
    linear_combination -length
  by_cases hd : form d d = 0
  · obtain ⟨v, hv, ha, hb⟩ : ∃ v ∈ X.ortho, form x v ≠ 0 ∧ form (x - d) v ≠ 0 := by
      obtain ⟨u, hu, xu⟩ := exists_mem_ortho_form_eq_one hx
      obtain ⟨v, hv, yv⟩ := exists_mem_ortho_form_eq_one hy
      by_cases yu : form (x - d) u = 0
      · by_cases xv : form x v = 0
        · exact ⟨u + v, add_mem hu hv, by simp [xu, xv], by rw [map_add, yu, yv]; simp⟩
        · exact ⟨v, hv, xv, yv ▸ one_ne_zero⟩
      · exact ⟨u, hu, xu ▸ one_ne_zero, yu⟩
    obtain ⟨g, hg⟩ := exists_isometry_of_isotropic (v := v) hd ha hb (by simp)
    have dx : form d x = 0 := (mul_eq_zero.1 (half.symm.trans hd)).resolve_left two
    exact ⟨g, fun z hz => by simp [hg, fixed z hz, mem_ortho'.1 hv z hz], by simp [hg, dx, form_comm v x, ha]⟩
  · refine ⟨.of (.id - ((2 / form d d) • form d).smulRight d) fun u v => ?_, fun z hz => by simp [fixed z hz], ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
        map_sub, map_smul, form_comm u d]
      field_simp
      ring
    · simp [div_mul_eq_mul_div, ← half, hd]

/-- **Witt's theorem.** Two embeddings that induce the same form differ by an isometry. -/
theorem witt {e e' : U →ₗ[K] V} (he : Function.Injective e) (he' : Function.Injective e')
    (same : ∀ x y, form (e x) (e y) = form (e' x) (e' y)) : ∃ g : Orthogonal K V, ∀ x, g (e x) = e' x := by
  have part (s : Finset U) : ∃ g : Orthogonal K V, ∀ x ∈ span K (s : Set U), g (e x) = e' x := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert u s _ ih =>
      obtain ⟨g, hg⟩ := ih
      rw [Finset.coe_insert]
      by_cases hu : u ∈ span K (s : Set U)
      · exact ⟨g, by rwa [span_insert_eq_span hu]⟩
      obtain ⟨h, fixed, moved⟩ := exists_isometry_fixing (X := (span K (s : Set U)).map e') (x := g (e u)) (y := e' u)
        (fun ⟨z, hz, eq⟩ => hu (he (g.injective ((hg z hz).trans eq)) ▸ hz)) (fun ⟨z, hz, eq⟩ => hu (he' eq ▸ hz))
        (by simp [same]) (by rintro _ ⟨z, hz, rfl⟩; rw [← same, ← hg z hz, g.form_map])
      refine ⟨h * g, fun x hx => ?_⟩
      obtain ⟨c, z, hz, rfl⟩ := mem_span_insert.1 hx
      simp [moved, hg z hz, fixed _ (mem_map_of_mem hz)]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := U)
  exact (part s).imp fun g hg x => hg x (hs ▸ mem_top)

/-- A linear bijection between two self-orthogonal subspaces extends to an isometry. -/
theorem exists_isometry_extending {X Y : Submodule K V} (hX : X ≤ X.ortho) (hY : Y ≤ Y.ortho) (e : X ≃ₗ[K] Y) :
    ∃ g : Orthogonal K V, ∀ x : X, g x = e x :=
  witt (e := X.subtype) (e' := Y.subtype.comp e.toLinearMap) Subtype.val_injective
    (Subtype.val_injective.comp e.injective) fun x y => (hX y.2 x x.2).trans (hY (e y).2 _ (e x).2).symm

/-- To move `X` to `Y` inside a class `P` of subspaces, it is enough that the intersection can always be enlarged. -/
theorem exists_smul_eq_of_step {M Y : Submodule K V} (P : Submodule K V → Prop)
    (step : ∀ X, P X → X ≠ Y → ∃ g : Orthogonal K V, (∀ z ∈ M, g z = z) ∧ P (g • X) ∧ X ⊓ Y < g • X ⊓ Y)
    (X : Submodule K V) (hX : P X) : ∃ g : Orthogonal K V, (∀ z ∈ M, g z = z) ∧ g • X = Y := by
  by_cases eq : X = Y
  · exact ⟨1, by simp, by simpa⟩
  obtain ⟨g, fixed, hg, lt⟩ := step X hX eq
  have := finrank_lt_finrank_of_lt lt
  have := (g • X ⊓ Y).finrank_le
  obtain ⟨h, fixed', eq⟩ := exists_smul_eq_of_step P step (g • X) hg
  exact ⟨h * g, fun z hz => by simp [fixed z hz, fixed' z hz], by rw [mul_smul, eq]⟩
termination_by finrank K V - finrank K ↥(X ⊓ Y)

/-- The step: move a vector of `X` into `Y`, and fix `M` and the intersection. -/
theorem exists_inf_lt {M X Y : Submodule K V} (hX : X ≤ X.ortho) (hY : Y ≤ Y.ortho) (meet : X ⊓ M = Y ⊓ M) {x y : V}
    (hx : x ∈ X) (hx' : x ∉ Y) (hy : y ∈ Y) (hy' : y ∉ X) (same : ∀ z ∈ M, form x z = form y z) :
    ∃ g : Orthogonal K V, (∀ z ∈ M, g z = z) ∧ g • X ⊓ M = Y ⊓ M ∧ X ⊓ Y < g • X ⊓ Y := by
  have outside {X Y : Submodule K V} (meet : X ⊓ M = Y ⊓ M) {x} (hx : x ∈ X) (hx' : x ∉ Y) : x ∉ M ⊔ X ⊓ Y := by
    intro h
    obtain ⟨m, hm, z, hz, rfl⟩ := mem_sup.1 h
    exact hx' (add_mem (meet.le ⟨(X.add_mem_iff_left hz.1).1 hx, hm⟩).1 hz.2)
  obtain ⟨g, fixed, rfl⟩ := exists_isometry_fixing (outside meet hx hx') (inf_comm X Y ▸ outside meet.symm hy hy')
    ((hX hx x hx).trans (hY hy y hy).symm) fun z hz => by
      obtain ⟨m, hm, u, hu, rfl⟩ := mem_sup.1 hz
      simp [same m hm, hX hu.1 x hx, hY hu.2 y hy]
  have mem {z} (hz : z ∈ M ⊔ X ⊓ Y) : z ∈ g • X ↔ z ∈ X := by rw [← g.apply_mem_smul z (X := X), fixed z hz]
  exact ⟨g, fun z hz => fixed z (mem_sup_left hz),
    meet ▸ Submodule.ext fun z => and_congr_left fun hz => mem (mem_sup_left hz),
    lt_of_le_not_ge (fun z hz => ⟨(mem (mem_sup_right hz)).2 hz.1, hz.2⟩) fun h => hy' (h ⟨by simpa, hy⟩).1⟩

/-- The isometries that fix `M` are transitive on the self-orthogonal subspaces of one dimension that contain `M`. -/
theorem exists_smul_eq_of_le {M X Y : Submodule K V} (hX : X ≤ X.ortho) (hY : Y ≤ Y.ortho) (hMX : M ≤ X) (hMY : M ≤ Y)
    (dim : finrank K X = finrank K Y) : ∃ g : Orthogonal K V, (∀ z ∈ M, g z = z) ∧ g • X = Y := by
  refine exists_smul_eq_of_step (fun X => X ≤ X.ortho ∧ M ≤ X ∧ finrank K X = finrank K Y) ?_ X ⟨hX, hMX, dim⟩
  rintro X ⟨hX, hMX, dim⟩ ne
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 fun le => ne (eq_of_le_of_finrank_eq le dim)
  obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun le => ne (eq_of_le_of_finrank_eq le dim.symm).symm
  obtain ⟨g, fixed, meet, lt⟩ := exists_inf_lt hX hY ((inf_eq_right.2 hMX).trans (inf_eq_right.2 hMY).symm)
    hx hx' hy hy' fun z hz => (hX (hMX hz) x hx).trans (hY (hMY hz) y hy).symm
  exact ⟨g, fixed, ⟨by simpa, inf_eq_right.1 (meet.trans (inf_eq_right.2 hMY)), (g.finrank_smul X).trans dim⟩, lt⟩

/-- The isometries are transitive on the self-orthogonal subspaces of one dimension. -/
theorem exists_smul_eq {X Y : Submodule K V} (hX : X ≤ X.ortho) (hY : Y ≤ Y.ortho) (dim : finrank K X = finrank K Y) :
    ∃ g : Orthogonal K V, g • X = Y :=
  (exists_smul_eq_of_le hX hY bot_le bot_le dim).imp fun _ h => h.2

/-- Two self-dual subspaces that meet `M` in the same subspace differ by an isometry that fixes `M`. -/
theorem exists_smul_eq_of_inf_eq {M X Y : Submodule K V} (hX : X.SelfDual) (hY : Y.SelfDual) (meet : X ⊓ M = Y ⊓ M) :
    ∃ g : Orthogonal K V, (∀ z ∈ M, g z = z) ∧ g • X = Y := by
  refine exists_smul_eq_of_step (fun X => X.SelfDual ∧ X ⊓ M = Y ⊓ M) ?_ X ⟨hX, meet⟩
  rintro X ⟨hX, meet⟩ ne
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 fun le : X ≤ Y =>
    ne (le_antisymm le (hY.le.trans ((ortho_anti le).trans (Eq.le hX))))
  obtain ⟨y, hy, hy', diff⟩ : ∃ y ∈ Y, y ∉ X ∧ x - y ∈ M.ortho := by
    have : x ∈ (Y ⊓ M).ortho := meet ▸ ortho_anti inf_le_left (hX.le hx)
    rw [ortho_inf, hY] at this
    obtain ⟨y, hy, u, hu, rfl⟩ := mem_sup.1 this
    by_cases hy' : y ∈ X
    · obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.1 fun le : Y ⊓ M.ortho ≤ X ⊓ M.ortho => by
        have dims := And.intro (hX.finrank_inf M)
          (And.intro (hY.finrank_inf M) (hX.finrank_eq.trans hY.finrank_eq.symm))
        rw [meet] at dims
        exact hx' (add_mem hy ((eq_of_le_of_finrank_eq le (by omega)).ge ⟨(X.add_mem_iff_right hy').1 hx, hu⟩).1)
      exact ⟨y + v, add_mem hy hv.1, fun h => hv' ⟨(X.add_mem_iff_right hy').1 h, hv.2⟩, by simpa using sub_mem hu hv.2⟩
    · exact ⟨y, hy, hy', by simpa⟩
  obtain ⟨g, fixed, meet, lt⟩ := exists_inf_lt hX.le hY.le meet hx hx' hy hy' fun z hz => by
    simpa [sub_eq_zero] using mem_ortho'.1 diff z hz
  exact ⟨g, fixed, ⟨by simpa, meet⟩, lt⟩

end QuadraticSpace
