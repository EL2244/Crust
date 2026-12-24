import AESIndependence.Angles.Projection

/-!
# Representations, and the average over a subgroup

Representations are real and orthogonal. `ρ.avg X` is the paper's `P_X`: the average of the elements of the subgroup
`X`, which is the orthogonal projection onto the vectors that `X` fixes.
-/

noncomputable section
namespace AESIndependence
open Subgroup (normalizer)
open scoped RealInnerProductSpace

/-- An orthogonal representation of `G` on a real space `E` of finite dimension. -/
structure OrthRep (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The action of a group element, written `ρ g`. -/
  act : Representation ℝ G E
  inner_map_map : ∀ g f f', ⟪act g f, act g f'⟫ = ⟪f, f'⟫
  finite : FiniteDimensional ℝ E

namespace OrthRep

variable {G H E : Type} [Group G] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance : CoeFun (OrthRep G E) fun _ => G → E →ₗ[ℝ] E := ⟨fun ρ => ρ.act⟩

attribute [simp] inner_map_map

variable (ρ : OrthRep G E) {X Y : Subgroup G} {f f' : E} {g : G}

theorem one_apply (f : E) : ρ 1 f = f := by simp

theorem mul_apply (g h : G) (f : E) : ρ (g * h) f = ρ g (ρ h f) := by simp

theorem apply_inv_apply (g : G) (f : E) : ρ g (ρ g⁻¹ f) = f := ρ.act.self_inv_apply g f

theorem inv_apply_apply (g : G) (f : E) : ρ g⁻¹ (ρ g f) = f := ρ.act.inv_self_apply g f

@[simp] theorem norm_map (g : G) (f : E) : ‖ρ g f‖ = ‖f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), inner_map_map, ← norm_eq_sqrt_re_inner]

theorem inner_map_left (g : G) (f f' : E) : ⟪ρ g f, f'⟫ = ⟪f, ρ g⁻¹ f'⟫ := by
  rw [← ρ.inner_map_map g f, apply_inv_apply]

theorem inner_map_right (g : G) (f f' : E) : ⟪f, ρ g f'⟫ = ⟪ρ g⁻¹ f, f'⟫ := by rw [inner_map_left, inv_inv]

/-- The restriction of a representation along a homomorphism. -/
def comp (φ : H →* G) : OrthRep H E := ⟨ρ.act.comp φ, fun h => ρ.inner_map_map (φ h), ρ.finite⟩

@[simp] theorem comp_apply (φ : H →* G) (h : H) : ρ.comp φ h = ρ (φ h) := rfl

/-! ## Fixed vectors -/

/-- The elements that fix `f`. -/
def stabilizer (f : E) : Subgroup G where
  carrier := {g | ρ g f = f}
  one_mem' := ρ.one_apply f
  mul_mem' {g h} (hg : ρ g f = f) (hh : ρ h f = f) := show ρ (g * h) f = f by rw [mul_apply, hh, hg]
  inv_mem' {g} (hg : ρ g f = f) := show ρ g⁻¹ f = f by simpa only [hg] using ρ.inv_apply_apply g f

/-- Every element of `X` fixes `f`. -/
def Fixed (X : Subgroup G) (f : E) : Prop := ∀ g ∈ X, ρ g f = f

variable {ρ}

theorem fixed_iff_le : ρ.Fixed X f ↔ X ≤ ρ.stabilizer f := ⟨fun h _ hg => h _ hg, fun h _ hg => h hg⟩

theorem Fixed.mono (h : ρ.Fixed Y f) (hXY : X ≤ Y) : ρ.Fixed X f := fun g hg => h g (hXY hg)

theorem fixed_sup : ρ.Fixed (X ⊔ Y) f ↔ ρ.Fixed X f ∧ ρ.Fixed Y f := by simp only [fixed_iff_le, sup_le_iff]

theorem fixed_iSup {ι : Sort*} {X : ι → Subgroup G} : ρ.Fixed (⨆ i, X i) f ↔ ∀ i, ρ.Fixed (X i) f := by
  simp only [fixed_iff_le, iSup_le_iff]

theorem fixed_comp {φ : H →* G} {X : Subgroup H} : (ρ.comp φ).Fixed X f ↔ ρ.Fixed (X.map φ) f := by
  simp [Fixed]

theorem Fixed.add (h : ρ.Fixed X f) (h' : ρ.Fixed X f') : ρ.Fixed X (f + f') := fun g hg => by
  rw [map_add, h g hg, h' g hg]

theorem Fixed.sub (h : ρ.Fixed X f) (h' : ρ.Fixed X f') : ρ.Fixed X (f - f') := fun g hg => by
  rw [map_sub, h g hg, h' g hg]

theorem Fixed.smul (h : ρ.Fixed X f) (c : ℝ) : ρ.Fixed X (c • f) := fun g hg => by rw [map_smul, h g hg]

theorem Fixed.map (h : ρ.Fixed X f) (conj : ∀ y ∈ Y, g⁻¹ * y * g ∈ X) : ρ.Fixed Y (ρ g f) := fun y hy => by
  simpa [mul_apply] using congrArg (ρ g) (h _ (conj y hy))

/-! ## Averages -/

variable (ρ) [Finite G]

/-- The average of the elements of `X`. -/
def avg (X : Subgroup G) : E →ₗ[ℝ] E :=
  letI := Fintype.ofFinite X
  Representation.averageMap (ρ.act.comp X.subtype)

theorem avg_apply (X : Subgroup G) [inst : Fintype X] (f : E) :
    ρ.avg X f = (Fintype.card X : ℝ)⁻¹ • ∑ g : X, ρ g f := by
  obtain rfl : inst = Fintype.ofFinite X := Subsingleton.elim _ _
  simp [avg, GroupAlgebra.average]

theorem fixed_avg (X : Subgroup G) (f : E) : ρ.Fixed X (ρ.avg X f) := fun g hg =>
  letI := Fintype.ofFinite X
  Representation.averageMap_invariant (ρ.act.comp X.subtype) f ⟨g, hg⟩

attribute [irreducible] avg

variable {ρ} in
theorem Fixed.inner_map (h : ρ.Fixed X f') (hg : g ∈ X) (f : E) : ⟪ρ g f, f'⟫ = ⟪f, f'⟫ := by
  rw [inner_map_left, h _ (X.inv_mem hg)]

variable {ρ} in
theorem Fixed.inner_avg (h : ρ.Fixed X f') (f : E) : ⟪ρ.avg X f, f'⟫ = ⟪f, f'⟫ := by
  let _ := Fintype.ofFinite X
  rw [avg_apply, real_inner_smul_left, sum_inner, Finset.sum_congr rfl fun (g : X) _ => h.inner_map g.2 f]
  simp

/-- The average of `f` is the only fixed vector that has the same inner products as `f` with all fixed vectors. -/
theorem avg_eq (fixed : ρ.Fixed X f') (h : ∀ v, ρ.Fixed X v → ⟪f', v⟫ = ⟪f, v⟫) : ρ.avg X f = f' := by
  have hv := (ρ.fixed_avg X f).sub fixed
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, hv.inner_avg, h _ hv, sub_self]

variable {ρ} in
theorem Fixed.avg_eq (h : ρ.Fixed X f) : ρ.avg X f = f := ρ.avg_eq h fun _ _ => rfl

theorem avg_eq_self_iff : ρ.avg X f = f ↔ ρ.Fixed X f := ⟨fun h => h ▸ ρ.fixed_avg X f, Fixed.avg_eq⟩

theorem avg_eq_zero_iff : ρ.avg X f = 0 ↔ ∀ v, ρ.Fixed X v → ⟪f, v⟫ = 0 :=
  ⟨fun h v hv => by rw [← hv.inner_avg, h, inner_zero_left],
    fun h => ρ.avg_eq (fun _ _ => map_zero _) fun v hv => by rw [h v hv, inner_zero_left]⟩

theorem isProjection (X : Subgroup G) : (ρ.avg X).IsSymmetricProjection where
  isIdempotentElem := LinearMap.ext fun f => (ρ.fixed_avg X f).avg_eq
  isSymmetric f g := by
    rw [real_inner_comm, ← (ρ.fixed_avg X f).inner_avg, real_inner_comm, (ρ.fixed_avg X g).inner_avg]

@[simp] theorem avg_idem (X : Subgroup G) (f : E) : ρ.avg X (ρ.avg X f) = ρ.avg X f := (ρ.isProjection X).idem f

/-- The average may be taken over any family of elements of `X` whose sum is fixed. -/
theorem avg_eq_mean {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → G) (mem : ∀ i, x i ∈ X)
    (fixed : ρ.Fixed X (∑ i, ρ (x i) f)) : ρ.avg X f = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ρ (x i) f :=
  ρ.avg_eq (fixed.smul _) fun v hv => by
    rw [real_inner_smul_left, sum_inner, Finset.sum_congr rfl fun i _ => hv.inner_map (mem i) f]
    simp

theorem avg_range [Fintype H] (φ : H →* G) (f : E) :
    ρ.avg φ.range f = (Fintype.card H : ℝ)⁻¹ • ∑ h, ρ (φ h) f := by
  refine ρ.avg_eq_mean φ (fun h => ⟨h, rfl⟩) ?_
  rintro _ ⟨g, rfl⟩
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_apply]

theorem avg_comp [Finite H] (φ : H →* G) (X : Subgroup H) : (ρ.comp φ).avg X = ρ.avg (X.map φ) :=
  LinearMap.ext fun f => avg_eq _ (fixed_comp.2 (ρ.fixed_avg _ f)) fun _ hv => (fixed_comp.1 hv).inner_avg f

@[simp] theorem avg_bot (f : E) : ρ.avg ⊥ f = f := (fixed_iff_le.2 bot_le).avg_eq

theorem avg_map (hg : g ∈ X) (f : E) : ρ.avg X (ρ g f) = ρ.avg X f :=
  ρ.avg_eq (ρ.fixed_avg X f) fun _ hv => by rw [hv.inner_avg, hv.inner_map hg]

/-! ## Two subgroups, one inside the other -/

theorem avg_avg_of_le (h : X ≤ Y) (f : E) : ρ.avg X (ρ.avg Y f) = ρ.avg Y f := ((ρ.fixed_avg Y f).mono h).avg_eq

theorem avg_avg_of_ge (h : X ≤ Y) (f : E) : ρ.avg Y (ρ.avg X f) = ρ.avg Y f :=
  ρ.avg_eq (ρ.fixed_avg Y f) fun _ hv => by rw [hv.inner_avg, (hv.mono h).inner_avg]

theorem norm_avg_anti (h : X ≤ Y) (f : E) : ‖ρ.avg Y f‖ ≤ ‖ρ.avg X f‖ :=
  ρ.avg_avg_of_ge h f ▸ (ρ.isProjection Y).norm_le _

theorem sq_norm_avg_anti (h : X ≤ Y) (f : E) : ‖ρ.avg Y f‖ ^ 2 ≤ ‖ρ.avg X f‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (ρ.norm_avg_anti h f) 2

/-! ## Conjugate subgroups -/

/-- If `Y = g X g⁻¹`, then `g` turns the average over `X` into that over `Y`. -/
theorem avg_conj (conj : ∀ x, x ∈ X ↔ g * x * g⁻¹ ∈ Y) (f : E) : ρ.avg Y (ρ g f) = ρ g (ρ.avg X f) := by
  refine ρ.avg_eq ((ρ.fixed_avg X f).map fun y hy => (conj _).2 (by simpa [mul_assoc] using hy)) fun v hv => ?_
  rw [inner_map_left, inner_map_left]
  exact (hv.map fun x hx => by simpa using (conj x).1 hx).inner_avg f

theorem avg_map_comm (hg : g ∈ normalizer X) (f : E) : ρ.avg X (ρ g f) = ρ g (ρ.avg X f) := ρ.avg_conj hg f

/-- A linear map that commutes with the elements of `X` commutes with their average. -/
theorem map_avg {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (ρ' : OrthRep G E') (L : E →ₗ[ℝ] E')
    (h : ∀ g ∈ X, ∀ f, L (ρ g f) = ρ' g (L f)) (f : E) : L (ρ.avg X f) = ρ'.avg X (L f) := by
  let _ := Fintype.ofFinite X
  rw [avg_apply, avg_apply, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => h g g.2 f)

theorem avg_comm (h : Y ≤ normalizer X) (f : E) : ρ.avg X (ρ.avg Y f) = ρ.avg Y (ρ.avg X f) :=
  ρ.map_avg ρ _ (fun _ hg => ρ.avg_map_comm (h hg)) f

theorem avg_sup (h : Y ≤ normalizer X) (f : E) : ρ.avg (X ⊔ Y) f = ρ.avg X (ρ.avg Y f) :=
  ρ.avg_eq (fixed_sup.2 ⟨ρ.fixed_avg X _, ρ.avg_comm h f ▸ ρ.fixed_avg Y _⟩) fun _ hv => by
    rw [(fixed_sup.1 hv).1.inner_avg, (fixed_sup.1 hv).2.inner_avg]

variable {ρ} in
theorem Fixed.avg (hf : ρ.Fixed Y f) (h : Y ≤ normalizer X) : ρ.Fixed Y (ρ.avg X f) := fun g hg => by
  rw [← ρ.avg_map_comm (h hg), hf g hg]

end OrthRep
end AESIndependence
