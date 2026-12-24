import FourSphere.Triangulation.Realization
import FourSphere.Homotopy.Punctured

/-!
# The suspension of a complex

The two poles are the vertices 0 and 1, and the old vertices move up by two. Suspension respects PL homeomorphisms and
takes each standard sphere to the next. If a suspension is a topological manifold, with or without boundary, then its equator is
simply connected.
-/
noncomputable section

namespace FourSphere

open Set

/-- The point with the weights `a` and `b` at the poles, and the weights `y` at the old vertices. -/
def withPoles (a b : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | v + 2 => y v

@[fun_prop] theorem continuous_withPoles {T : Type} [TopologicalSpace T] {a b : T → ℝ} {y : T → ℕ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hy : Continuous y) : Continuous fun t => withPoles (a t) (b t) (y t) :=
  continuous_pi fun | 0 => ha | 1 => hb | v + 2 => (continuous_apply v).comp hy

/-- The weights of the old vertices. -/
def withoutPoles : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ := .funLeft ℝ ℝ (· + 2)

/-- The point of the equator that lies on the same meridian. -/
def toEquator (x : ℕ → ℝ) : ℕ → ℝ := (1 - x 0 - x 1)⁻¹ • withoutPoles x

theorem toEquator_withPoles {a b : ℝ} (ne : 1 - a - b ≠ 0) (y : ℕ → ℝ) :
    toEquator (withPoles a b ((1 - a - b) • y)) = y := inv_smul_smul₀ ne y

namespace SimplicialComplex

variable {K L : SimplicialComplex} {n : ℕ}

/-- The old vertices of a face of the suspension. -/
def oldVertices (σ : Finset ℕ) : Finset ℕ := (σ.filter (2 ≤ ·)).image (· - 2)

@[simp] theorem mem_oldVertices {σ : Finset ℕ} {v : ℕ} : v ∈ oldVertices σ ↔ v + 2 ∈ σ := by
  simp only [oldVertices, Finset.mem_image, Finset.mem_filter]
  exact ⟨by grind, fun h => ⟨v + 2, by simpa⟩⟩

theorem sum_eq_poles_add {M : Type} [AddCommMonoid M] (σ : Finset ℕ) (f : ℕ → M) :
    ∑ v ∈ σ, f v = (if 0 ∈ σ then f 0 else 0) + (if 1 ∈ σ then f 1 else 0) + ∑ v ∈ oldVertices σ, f (v + 2) := by
  induction σ using Finset.induction with
  | empty => simp [oldVertices]
  | insert v σ new ih =>
    obtain _ | _ | v := v
    · simp_all [show oldVertices (insert 0 σ) = oldVertices σ by ext; simp, add_assoc]
    · simp_all [show oldVertices (insert 1 σ) = oldVertices σ by ext; simp, add_assoc, add_left_comm]
    · simp_all [show oldVertices (insert (v + 2) σ) = insert v (oldVertices σ) by ext; simp, add_assoc, add_left_comm]

/-- The faces of the suspension: an old face with at most one pole. -/
def suspensionFaces (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  let old := F.image fun σ => σ.image (· + 2)
  old ∪ (old.image (insert 0 ·) ∪ old.image (insert 1 ·))

theorem mem_suspensionFaces {F : Finset (Finset ℕ)} {σ : Finset ℕ} :
    σ ∈ suspensionFaces F ↔ oldVertices σ ∈ F ∧ (0 ∉ σ ∨ 1 ∉ σ) := by
  simp only [suspensionFaces, Finset.mem_union, Finset.image_image, Finset.mem_image, Function.comp_apply, ← exists_or,
    ← and_or_left]
  constructor
  · rintro ⟨τ, mem, rfl | rfl | rfl⟩ <;> exact ⟨by convert mem; ext; simp, by simp⟩
  · refine fun ⟨mem, poles⟩ => ⟨_, mem, ?_⟩
    by_cases north : 0 ∈ σ
    · exact .inr (.inl (by ext (_ | _ | v) <;> simp_all))
    by_cases south : 1 ∈ σ
    · exact .inr (.inr (by ext (_ | _ | v) <;> simp_all))
    · exact .inl (by ext (_ | _ | v) <;> simp_all)

/-- The suspension of a complex. -/
def suspension (K : SimplicialComplex) : SimplicialComplex where
  faces := suspensionFaces K.faces
  down_closed σ mem τ sub := by
    rw [mem_suspensionFaces] at mem ⊢
    exact ⟨K.down_closed _ mem.1 _ fun v => by simpa using @sub _, mem.2.imp (mt (@sub _)) (mt (@sub _))⟩

/-- The cone from a pole over an old face. -/
theorem exists_cone {τ : Finset ℕ} (mem : τ ∈ K.faces) {pole : ℕ} (h : pole < 2) :
    ∃ σ ∈ K.suspension.faces, oldVertices σ = τ ∧ (0 ∈ σ ↔ pole = 0) ∧ (1 ∈ σ ↔ pole = 1) := by
  have old : oldVertices (insert pole (τ.image (· + 2))) = τ := by ext v; simp [show v + 2 ≠ pole by omega]
  exact ⟨_, mem_suspensionFaces.2 ⟨old.symm ▸ mem, by simp; omega⟩, old, by simp [eq_comm]⟩

theorem HasDimension.suspension (h : K.HasDimension n) : K.suspension.HasDimension (n + 1) := by
  have card (σ : Finset ℕ) := sum_eq_poles_add σ fun _ => 1
  simp only [← Finset.card_eq_sum_ones] at card
  obtain ⟨small, τ, mem, eq⟩ := h
  obtain ⟨σ, mem, old, poles⟩ := exists_cone mem two_pos
  refine ⟨fun σ mem => ?_, σ, mem, by rw [card, old, eq]; simp [poles, add_comm]⟩
  obtain ⟨mem, poles⟩ := mem_suspensionFaces.1 mem
  have := small _ mem
  rw [card]
  clear * - this poles
  grind

/-- The suspension consists of the segments from the two poles to the old points. -/
theorem mem_suspension (ne : K.space.Nonempty) {x : ℕ → ℝ} : x ∈ K.suspension.space ↔ ∃ a b, ∃ y ∈ K.space,
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1 - a - b ∧ (a = 0 ∨ b = 0)) ∧ withPoles a b ((1 - a - b) • y) = x := by
  have total {x : ℕ → ℝ} {σ : Finset ℕ} (zero : ∀ v ∉ σ, x v = 0) :
      ∑ v ∈ σ, x v = x 0 + x 1 + ∑ v ∈ oldVertices σ, x (v + 2) := by
    rw [sum_eq_poles_add, ite_eq_left_iff.2 fun h => (zero 0 h).symm, ite_eq_left_iff.2 fun h => (zero 1 h).symm]
  constructor
  · rintro ⟨σ, mem, nonneg, zero, one⟩
    obtain ⟨mem, poles⟩ := mem_suspensionFaces.1 mem
    have rest : ∑ v ∈ oldVertices σ, x (v + 2) = 1 - x 0 - x 1 := by linarith [total zero]
    have le : 0 ≤ 1 - x 0 - x 1 := rest ▸ Finset.sum_nonneg fun _ _ => nonneg _
    obtain ⟨y, hy, eq⟩ : ∃ y ∈ K.space, (1 - x 0 - x 1) • y = withoutPoles x := by
      by_cases pole : 1 - x 0 - x 1 = 0
      · refine ne.imp fun y hy => ⟨hy, funext fun v => ?_⟩
        have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => nonneg _).1 (rest.trans pole) v
        by_cases h : v + 2 ∈ σ <;> simp [pole, withoutPoles, this, zero, h]
      · exact ⟨toEquator x, ⟨_, mem, fun v => mul_nonneg (inv_nonneg.2 le) (nonneg _),
          fun v h => mul_eq_zero_of_right _ (zero _ (by simpa using h)),
          (Finset.mul_sum ..).symm.trans (rest ▸ inv_mul_cancel₀ (rest ▸ pole))⟩, smul_inv_smul₀ pole _⟩
    exact ⟨x 0, x 1, y, hy, ⟨nonneg 0, nonneg 1, le, poles.imp (zero 0) (zero 1)⟩,
      eq ▸ funext fun | 0 | 1 | _ + 2 => rfl⟩
  · rintro ⟨a, b, y, ⟨τ, mem, nonneg, zero, one⟩, ⟨ha, hb, le, poles⟩, rfl⟩
    obtain ⟨σ, face, rfl, north, south⟩ := exists_cone mem (pole := if a = 0 then 1 else 0) (by grind)
    have zero : ∀ v ∉ σ, withPoles a b ((1 - a - b) • y) v = 0 := fun
      | 0, h => show a = 0 by grind
      | 1, h => show b = 0 by grind
      | v + 2, h => mul_eq_zero_of_right _ (zero v (by simpa))
    refine ⟨σ, face, fun | 0 => ha | 1 => hb | v + 2 => mul_nonneg le (nonneg v), zero, ?_⟩
    rw [total zero]
    simp only [withPoles, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one]
    ring

/-! ## Suspending a PL homeomorphism -/

/-- The suspension of a map. -/
def suspendMap (f : (ℕ → ℝ) → ℕ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ := withPoles (x 0) (x 1) ((1 - x 0 - x 1) • f (toEquator x))

theorem suspendMap_withPoles (f : (ℕ → ℝ) → ℕ → ℝ) (a b : ℝ) (y : ℕ → ℝ) :
    suspendMap f (withPoles a b ((1 - a - b) • y)) = withPoles a b ((1 - a - b) • f y) := by
  show withPoles a b ((1 - a - b) • _) = _
  by_cases pole : 1 - a - b = 0
  · simp [pole]
  · rw [toEquator_withPoles pole]

/-- An affine map on the equator extends to one that fades to zero at the poles. -/
theorem exists_fading {F : Type} [AddCommGroup F] [Module ℝ F] (A : (ℕ → ℝ) →ᵃ[ℝ] F) :
    ∃ B : (ℕ → ℝ) →ᵃ[ℝ] F, ∀ a b y, B (withPoles a b ((1 - a - b) • y)) = (1 - a - b) • A y := by
  let poles : (ℕ → ℝ) →ₗ[ℝ] ℝ := .proj 0 + .proj 1
  refine ⟨A.comp withoutPoles.toAffineMap - (poles.smulRight (A 0)).toAffineMap, fun a b y => ?_⟩
  have decomp (x) : A x = A.linear x + A 0 := congrFun A.decomp x
  show A ((1 - a - b) • y) - (a + b) • A 0 = _
  rw [decomp y, decomp (_ • y), map_smul]
  module

/-- The pieces of the suspended map are the double cones over the old pieces. -/
theorem isPLOn_suspendMap {f : (ℕ → ℝ) → ℕ → ℝ} (ne : K.space.Nonempty) (h : IsPLOn f K.space) :
    IsPLOn (suspendMap f) K.suspension.space := by
  classical
  obtain ⟨pieces, cover, affine⟩ := h
  have (P) (mem : P ∈ pieces) : ∃ Q, IsConvexPolyhedron Q ∧ ∀ a b y, 0 ≤ 1 - a - b →
      (withPoles a b ((1 - a - b) • y) ∈ Q ↔ 1 - a - b = 0 ∨ y ∈ P) := by
    obtain ⟨s, rfl⟩ := (affine P mem).1
    choose fade eq using exists_fading (F := ℝ)
    refine ⟨_, isConvexPolyhedron_of_finset s fade, fun a b y le => ?_⟩
    simp only [mem_ofPred_eq, eq]
    obtain pole | pos := le.eq_or_lt
    · simp [← pole]
    · simp only [pos.ne', false_or, smul_nonpos_iff_nonpos_of_pos_left pos]
  choose! cone polyhedron mem_cone using this
  refine ⟨pieces.image cone, fun x hx => ?_, Finset.forall_mem_image.2 fun P mem => ⟨polyhedron P mem, ?_⟩⟩
  · obtain ⟨a, b, y, hy, ⟨-, -, le, -⟩, rfl⟩ := (mem_suspension ne).1 hx
    obtain ⟨P, mem, inside⟩ := cover y hy
    exact ⟨_, Finset.mem_image_of_mem _ mem, (mem_cone P mem a b y le).2 (.inr inside)⟩
  obtain ⟨A, eq⟩ := (affine P mem).2
  obtain ⟨B, fades⟩ := exists_fading A
  let weight (v : ℕ) : (ℕ → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj v).toAffineMap
  refine ⟨.pi fun | 0 => weight 0 | 1 => weight 1 | v + 2 => (weight v).comp B, fun x ⟨hx, inside⟩ => ?_⟩
  obtain ⟨a, b, y, hy, ⟨-, -, le, -⟩, rfl⟩ := (mem_suspension ne).1 hx
  have : (1 - a - b) • f y = (1 - a - b) • A y := by
    obtain pole | inside := (mem_cone P mem a b y le).1 inside
    exacts [by simp [pole], by rw [eq ⟨hy, inside⟩]]
  rw [suspendMap_withPoles, this, ← fades]
  ext (_ | _ | v) <;> rfl

theorem plHomeomorphic_suspension (ne : K.space.Nonempty) (h : PLHomeomorphic K.space L.space) :
    PLHomeomorphic K.suspension.space L.suspension.space := by
  obtain ⟨f, g, hf, hg, maps, maps', left, right⟩ := h
  have ne' : L.space.Nonempty := ne.elim fun _ h => ⟨_, maps h⟩
  have half {K L : SimplicialComplex} {f g} (ne : K.space.Nonempty) (maps : MapsTo f K.space L.space)
      (inverse : LeftInvOn g f K.space) ⦃x⦄ (hx : x ∈ K.suspension.space) :
      suspendMap f x ∈ L.suspension.space ∧ suspendMap g (suspendMap f x) = x := by
    obtain ⟨a, b, y, hy, weights, rfl⟩ := (mem_suspension ne).1 hx
    rw [suspendMap_withPoles, suspendMap_withPoles, inverse hy]
    exact ⟨(mem_suspension ⟨_, maps hy⟩).2 ⟨a, b, _, maps hy, weights, rfl⟩, rfl⟩
  exact ⟨_, _, isPLOn_suspendMap ne hf, isPLOn_suspendMap ne' hg, fun _ h => (half ne maps left h).1,
    fun _ h => (half ne' maps' right h).1, fun _ h => (half ne maps left h).2, fun _ h => (half ne' maps' right h).2⟩

/-! ## A pole that is a manifold point -/

open unitInterval Topology in
/-- Close to a pole there is a copy of the equator inside a punctured neighbourhood, which lies in turn inside the open
cone. So the identity of the equator factors through a simply connected space. -/
theorem isSimplyConnected_of_suspension (connected : IsPathConnected K.space) {H : Type} [TopologicalSpace H]
    (model : PuncturedSimplyConnected H) [ChartedSpace H K.suspension.space] : IsSimplyConnected K.space := by
  obtain ⟨y₀⟩ := connected.nonempty.to_subtype
  let level (t : I) (y : K.space) : K.suspension.space := ⟨withPoles (1 - t) 0 ((t : ℝ) • y.1),
    (mem_suspension connected.nonempty).2 ⟨1 - t, 0, y, y.2, by simpa using And.symm t.2, by simp⟩⟩
  have cont : Continuous fun a : I × K.space => level a.1 a.2 := by fun_prop
  have top (y) : level 0 y = level 0 y₀ := by simp [level]
  -- A chart at the pole, and a neighbourhood in it that lies in the northern cone.
  let e := chartAt H (level 0 y₀)
  have pole : level 0 y₀ ∈ e.source := mem_chart_source _ _
  obtain ⟨V, hV, north, simple⟩ := model (e (level 0 y₀)) _ <|
    (e.isOpen_inter_preimage_symm (s := {x | 0 < x.1 0})
      (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val))).mem_nhds
      ⟨e.map_source pole, by rw [mem_preimage, e.left_inv pole]; simp [level, withPoles]⟩
  let Shell : Set H := V \ {e (level 0 y₀)}
  -- The punctured neighbourhood projects to the equator.
  let χ (z : H) : ℕ → ℝ := e.symm z
  have hχ : ContinuousOn χ Shell := continuous_subtype_val.comp_continuousOn <|
    e.continuousOn_symm.mono fun z hz => (north hz.1).1
  have below {z} (hz : z ∈ Shell) : 1 - χ z 0 - χ z 1 ≠ 0 ∧ toEquator (χ z) ∈ K.space := by
    obtain ⟨target, up : 0 < χ z 0⟩ := north hz.1
    obtain ⟨a, b, y, hy, ⟨-, -, -, poles⟩, eq⟩ := (mem_suspension connected.nonempty (x := χ z)).1 (e.symm z).2
    rw [← eq] at up ⊢
    obtain rfl : b = 0 := poles.resolve_left (ne_of_gt up)
    have ne : 1 - a - 0 ≠ 0 := fun h => by
      obtain rfl : a = 1 := by linarith
      have : e.symm z = level 0 y₀ := Subtype.ext (eq.symm.trans (by simp [level]))
      exact hz.2 (by rw [← this, e.right_inv target]; rfl)
    exact ⟨ne, by rwa [toEquator_withPoles ne]⟩
  have weight := continuousOn_pi.1 hχ
  have down : IsMap (fun z => toEquator (χ z)) Shell K.space :=
    ⟨(((continuousOn_const.sub (weight 0)).sub (weight 1)).inv₀ fun _ h => (below h).1).smul
      (continuousOn_pi.2 fun v => weight (v + 2)), fun _ h => (below h).2⟩
  -- By compactness, a level near the pole lies in the neighbourhood.
  obtain ⟨t, t_pos, inside⟩ : ∃ t > 0, ∀ y ∈ univ, level t y ∈ e.source ∩ e ⁻¹' V := by
    have := isCompact_iff_compactSpace.1 K.isCompact_space
    have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    exact Filter.Eventually.exists_gt <| isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      cont.continuousAt.eventually_mem <| top y ▸ Filter.inter_mem (e.open_source.mem_nhds pole) (e.continuousAt pole hV)
  have mem (y) : e (level t y) ∈ Shell := by
    refine ⟨(inside y trivial).2, fun zero => ?_⟩
    simpa [level, withPoles, t_pos.ne'] using congrArg (·.1 0) (e.injOn (inside y trivial).1 pole zero)
  let up : C(K.space, Shell) := ⟨fun y => ⟨_, mem y⟩,
    (e.continuousOn.comp_continuous (cont.comp (.prodMk_right t)) fun y => (inside y trivial).1).subtype_mk _⟩
  have same : down.toContinuousMap.comp up = .id _ := ContinuousMap.ext fun y => Subtype.ext <| by
    show toEquator (e.symm (e (level t y))) = y
    rw [e.left_inv (inside y trivial).1]
    simpa [level] using toEquator_withPoles (a := 1 - t) (b := 0) (by simpa using t_pos.ne') y
  refine .of_homotopic connected fun p q => ?_
  have undo {f : C(K.space, K.space)} (eq : f = .id _) (h : (p.map f.continuous).Homotopic (q.map f.continuous)) :
    p.Homotopic q := by subst eq; exact h
  exact undo same ((simple.homotopic (p.map up.continuous) (q.map up.continuous)).map down.toContinuousMap)

end SimplicialComplex

end FourSphere
