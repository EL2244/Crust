import Shared.Algebra.Groups.PermCounting
import Shared.Complexity.PermGroups.Cosets

/-!
# Isomorphisms of disjoint unions

Two structures are each a disjoint union of components. If they are isomorphic, then every isomorphism between some of
their components extends to one more. So components can be matched greedily.
-/

noncomputable section

namespace PermGroups

open Equiv Pointwise

variable {V : Type} [DecidableEq V] {iso : Finset V → Finset V → Set (Perm V)} {P P' : Finset (Finset V)}

/-- `iso c c'` behaves like the set of the permutations that restrict to an isomorphism from the component `c` of one
structure to the component `c'` of another. -/
structure IsLocal (iso : Finset V → Finset V → Set (Perm V)) : Prop where
  smul_eq {c c' g} : g ∈ iso c c' → g • c = c'
  congr {c c' g h} : g ∈ iso c c' → (∀ v ∈ c, (h : Perm V) v = g v) → h ∈ iso c c'
  trans {c d c' d' f g h} : f ∈ iso d c' → g ∈ iso d d' → h ∈ iso c d' → f * g⁻¹ * h ∈ iso c c'

/-- The permutations that map each component in `P` isomorphically to a component in `P'`. -/
def componentwise (P P' : Finset (Finset V)) (iso : Finset V → Finset V → Set (Perm V)) : Set (Perm V) :=
  {g | ∀ c ∈ P, ∃ c' ∈ P', g ∈ iso c c'}

/-- The permutations that map `c` onto `c'`, and take the colors `χ` of the tuples over `c` to the colors `χ'`. -/
def tupleIsos {L : Type} (χ χ' : List V → L) (c c' : Finset V) : Set (Perm V) :=
  {g | g • c = c' ∧ ∀ u : List V, (∀ v ∈ u, v ∈ c) → χ' (u.map g) = χ u}

theorem isLocal_tupleIsos {L : Type} (χ χ' : List V → L) : IsLocal (tupleIsos χ χ') where
  smul_eq h := h.1
  congr {c _ g h} hg same := ⟨Eq.trans (Finset.image_congr (f := h) (g := g) fun v hv => same v hv) hg.1,
    fun u hu => by rw [List.map_congr_left fun v hv => same v (hu v hv), hg.2 u hu]⟩
  trans {c d _ _ f g h} hf hg hh := by
    have onto : (g⁻¹ * h) • c = d := by rw [mul_smul, hh.1, ← hg.1, inv_smul_smul]
    refine ⟨by rw [mul_assoc, mul_smul, onto, hf.1], fun u hu => ?_⟩
    have mem : ∀ v ∈ u.map ⇑(g⁻¹ * h), v ∈ d := List.forall_mem_map.2 fun v hv =>
      onto ▸ (Finset.smul_mem_smul_finset_iff (g⁻¹ * h)).2 (hu v hv)
    have := (hf.2 _ mem).trans (hg.2 _ mem).symm
    rw [List.map_map, List.map_map, ← Perm.coe_mul, ← Perm.coe_mul, mul_inv_cancel_left, ← mul_assoc] at this
    exact this.trans (hh.2 u hu)

theorem IsLocal.isCoset (h : IsLocal iso) (c c' : Finset V) : IsCoset (iso c c') :=
  fun _ hf _ hg _ hh => h.trans hf hg hh

theorem IsLocal.apply_mem_iff (h : IsLocal iso) {c c' : Finset V} {f : Perm V} (hf : f ∈ iso c c') {v : V} :
    f v ∈ c' ↔ v ∈ c := h.smul_eq hf ▸ Finset.smul_mem_smul_finset_iff f

theorem IsLocal.isCoset_componentwise (h : IsLocal iso) (cover : ∀ v, ∃ c ∈ P, v ∈ c)
    (disjoint : ∀ c ∈ P', ∀ d ∈ P', ∀ v ∈ c, v ∈ d → c = d) : IsCoset (componentwise P P' iso) := by
  intro x hx y hy z hz c hc
  obtain ⟨d', hd', hzc⟩ := hz c hc
  obtain ⟨d, hd, hyd⟩ : ∃ d ∈ P, y ∈ iso d d' := by
    obtain rfl | ⟨v, hv⟩ := c.eq_empty_or_nonempty
    · obtain ⟨b, _, hyc⟩ := hy _ hc
      obtain rfl : b = d' := by simp [← h.smul_eq hyc, ← h.smul_eq hzc, Finset.smul_finset_def]
      exact ⟨_, hc, hyc⟩
    · obtain ⟨d, hd, mem⟩ := cover (y⁻¹ (z v))
      obtain ⟨b, hb, hyd⟩ := hy d hd
      obtain rfl := disjoint b hb d' hd' (z v) (by simpa using (h.apply_mem_iff hyd).2 mem) ((h.apply_mem_iff hzc).2 hv)
      exact ⟨d, hd, hyd⟩
  obtain ⟨c', hc', hxd⟩ := hx d hd
  exact ⟨c', hc', h.trans hxd hyd hzc⟩

/-- The isomorphisms of one component that extend to an element of a coset `D` form a coset. -/
theorem IsLocal.isCoset_extending (h : IsLocal iso) {D : Set (Perm V)} (hD : IsCoset D) (c c' : Finset V) :
    IsCoset {g | g ∈ iso c c' ∧ ∃ d ∈ D, ∀ v ∈ c, d v = g v} := by
  rintro x ⟨hx, x', hx', ex⟩ y ⟨hy, y', hy', ey⟩ z ⟨hz, z', hz', ez⟩
  refine ⟨h.trans hx hy hz, _, hD hx' hy' hz', fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := y.surjective (z v)
  have mem : w ∈ c := (h.apply_mem_iff hy).1 (hw ▸ (h.apply_mem_iff hz).2 hv)
  calc (x' * y'⁻¹ * z') v = x' w := by simp [ez v hv, ← hw, ← ey w mem]
    _ = (x * y⁻¹ * z) v := by simp [ex w mem, ← hw]

/-- Some component that is isomorphic to `c` is still free. Starting from a full isomorphism `m`, apply `m g⁻¹` until
the image of `c` is not taken. This must happen, or we would come round to `g` itself. -/
theorem IsLocal.exists_free [Finite V] (h : IsLocal iso) {m g : Perm V} {D : Finset (Finset V)} {c : Finset V}
    (hm : m ∈ componentwise P P' iso) (hg : g ∈ componentwise D P' iso) (sub : D ⊆ P) (hc : c ∈ P) (new : c ∉ D) :
    ∃ f, ∃ c' ∈ P', f ∈ iso c c' ∧ ∀ d ∈ D, g • d ≠ c' := by
  by_contra taken
  push Not at taken
  have next (f : {f // ∃ c' ∈ P', f ∈ iso c c'}) : ∃ c' ∈ P', m * g⁻¹ * f.1 ∈ iso c c' := by
    obtain ⟨c', hc', hf⟩ := f.2
    obtain ⟨d, hd, rfl⟩ := taken _ c' hc' hf
    obtain ⟨d', hd', hmd⟩ := hm d (sub hd)
    obtain ⟨_, _, hgd⟩ := hg d hd
    exact ⟨d', hd', h.trans hmd hgd (h.smul_eq hgd ▸ hf)⟩
  obtain ⟨⟨f, c', hc', hf⟩, eq⟩ := Finite.surjective_of_injective (f := fun f => ⟨_, next f⟩)
    (fun _ _ eq => Subtype.ext (mul_left_cancel (congrArg Subtype.val eq))) ⟨m, hm c hc⟩
  obtain rfl : g = f := by simpa [mul_assoc, inv_mul_eq_one] using congrArg Subtype.val eq
  obtain ⟨d, hd, same⟩ := taken g c' hc' hf
  exact new (MulAction.injective g (same.trans (h.smul_eq hf).symm) ▸ hd)

/-- An isomorphism on the components in `D` extends to a further component. -/
theorem IsLocal.exists_extension [Finite V] (h : IsLocal iso) (disjoint : ∀ c ∈ P', ∀ d ∈ P', ∀ v ∈ c, v ∈ d → c = d)
    {m g : Perm V} {D : Finset (Finset V)} {c : Finset V} (hm : m ∈ componentwise P P' iso)
    (hg : g ∈ componentwise D P' iso) (sub : D ⊆ P) (hc : c ∈ P) (new : c ∉ D) :
    ∃ c' ∈ P', ∃ f ∈ iso c c', ∀ d ∈ D, ∀ v ∈ d, f v = g v := by
  have maps {f c c' v} (hf : f ∈ iso c c') (hv : v ∈ c) : f v ∈ c' := (h.apply_mem_iff hf).2 hv
  have outside {d v} (hd : d ∈ D) (hv : v ∈ d) : v ∉ c := fun hv' => by
    obtain ⟨c', hc', hmc⟩ := hm c hc
    obtain ⟨d', hd', hmd⟩ := hm d (sub hd)
    obtain rfl := disjoint c' hc' d' hd' _ (maps hmc hv') (maps hmd hv)
    exact new (MulAction.injective m ((h.smul_eq hmd).trans (h.smul_eq hmc).symm) ▸ hd)
  obtain ⟨f, c', hc', hf, free⟩ := h.exists_free hm hg sub hc new
  have apart {u v} (hu : u ∈ c) (hv : v ∈ c ∪ D.biUnion id) (out : v ∉ c) : f u ≠ g v := fun eq => by
    obtain ⟨d, hd, hv⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 hv).resolve_left out)
    obtain ⟨d', hd', hgd⟩ := hg d hd
    exact free d hd ((h.smul_eq hgd).trans (disjoint d' hd' c' hc' _ (maps hgd hv) (eq ▸ maps hf hu)))
  obtain ⟨σ, glued⟩ := Perm.exists_forall_apply_eq (c ∪ D.biUnion id) (x := fun v => v)
    (y := fun v => if v ∈ c then f v else g v) fun u hu v hv => ⟨fun eq => by rw [eq], fun eq => by
      by_cases uc : u ∈ c <;> by_cases vc : v ∈ c <;> simp only [uc, vc, ↓reduceIte] at eq
      exacts [f.injective eq, absurd eq (apart uc hv vc), absurd eq.symm (apart vc hu uc), g.injective eq]⟩
  exact ⟨c', hc', σ, h.congr hf fun v hv => (glued v (Finset.mem_union_left _ hv)).trans (ite_eq_left hv), fun d hd v hv =>
    (glued v (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, hv⟩))).trans (ite_eq_right (outside hd hv))⟩

end PermGroups
