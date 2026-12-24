import RelationGap.Group.FiniteGroups
import RelationGap.RelationModule.Relations
import RelationGap.Background.Groups.Labellings

/-!
# G is glued together from two finite groups

Proposition 6.2 describes G as the fundamental group of a graph of groups, with vertex groups A = ⟨a, b⟩ and B = ⟨u, v⟩. We
prove the one consequence of Bass–Serre theory that we need: a subgroup that meets every conjugate of A and of B trivially
is free.
-/

noncomputable section

namespace RelationGap.G

open Subgroup

abbrev a : G := F.a
abbrev b : G := F.b
abbrev u : G := F.u
abbrev v : G := F.v
abbrev t : G := F.t

theorem relations : FourRelations a b u v t := fourRelations_quotient firstFour_mem_R

theorem a_sq : a ^ 2 = 1 := (QuotientGroup.eq_one_iff _).2 (relator_mem_R 4)

theorem u_cube : u ^ 3 = 1 := by rw [relations.u_eq, relations.ab.plait, a_sq, commutatorElement_one_left]

variable {Γ : Type} [Group Γ]

theorem exists_hom {a' b' u' v' t' : Γ} (four : FourRelations a' b' u' v' t') (fifth : a' ^ 2 = 1) :
    ∃ f : G →* Γ, f a = a' ∧ f b = b' ∧ f u = u' ∧ f v = v' ∧ f t = t' := by
  let f : F →* Γ := FreeGroup.lift fun | .a => a' | .b => b' | .u => u' | .v => v' | .t => t'
  have hf : f F.a = a' ∧ f F.b = b' ∧ f F.u = u' ∧ f F.v = v' ∧ f F.t = t' := by simp [f, F.a, F.b, F.u, F.v, F.t]
  exact ⟨QuotientGroup.lift R f (R_le ((fourRelations_iff f).1 (by simpa [hf])) (by simpa [relator, hf])), hf⟩

theorem hom_ext {f g : G →* Γ} (ha : f a = g a) (hb : f b = g b) (hu : f u = g u) (hv : f v = g v) (ht : f t = g t) :
    f = g :=
  QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun | .a => ha | .b => hb | .u => hu | .v => hv | .t => ht)

/-! ## The vertex groups -/

def A : Subgroup G := closure {a, b}
def B : Subgroup G := closure {u, v}

def ofS₃ : S₃ →* G := (S₃.presentation relations.ab a_sq).2.choose
def ofSL : SL₂₃ →* G := (SL₂₃.presentation relations.uv u_cube).2.choose

@[simp] theorem ofS₃_a : ofS₃ S₃.a = a := (S₃.presentation relations.ab a_sq).2.choose_spec.1
@[simp] theorem ofS₃_b : ofS₃ S₃.b = b := (S₃.presentation relations.ab a_sq).2.choose_spec.2
@[simp] theorem ofSL_u : ofSL SL₂₃.u = u := (SL₂₃.presentation relations.uv u_cube).2.choose_spec.1
@[simp] theorem ofSL_v : ofSL SL₂₃.v = v := (SL₂₃.presentation relations.uv u_cube).2.choose_spec.2

theorem range_ofS₃ : ofS₃.range = A := by
  simp [MonoidHom.range_eq_map, ← S₃.generators, MonoidHom.map_closure, Set.image_insert_eq, A]

theorem range_ofSL : ofSL.range = B := by
  simp [MonoidHom.range_eq_map, ← SL₂₃.generators, MonoidHom.map_closure, Set.image_insert_eq, B]

/-- Every element is a product of factors a, t, t⁻¹ and elements of B. -/
@[elab_as_elim] theorem induction {P : G → Prop} (a : P a) (matrix : ∀ x, P (ofSL x)) (t : P t) (t_inv : P G.t⁻¹)
    (mul : ∀ g h, P g → P h → P (g * h)) (g : G) : P g := by
  let K : Subgroup G :=
    { carrier := {g | P g ∧ P g⁻¹}
      one_mem' := by simpa using matrix 1
      mul_mem' := fun hg hh => ⟨mul _ _ hg.1 hh.1, by simpa using mul _ _ hh.2 hg.2⟩
      inv_mem' := fun hg => by simpa using hg.symm }
  have ha : G.a ∈ K := ⟨a, eq_inv_of_mul_eq_one_left (pow_two G.a ▸ a_sq) ▸ a⟩
  have hB (x) : ofSL x ∈ K := ⟨matrix x, map_inv ofSL x ▸ matrix x⁻¹⟩
  have hu : u ∈ K := ofSL_u ▸ hB _
  have hv : v ∈ K := ofSL_v ▸ hB _
  have hb : b ∈ K := by simpa [relations.u_eq] using K.mul_mem (K.inv_mem hu) ha
  exact (PresentedGroup.generated_by _ K (fun | .a => ha | .b => hb | .u => hu | .v => hv | .t => ⟨t, t_inv⟩) g).1

/-! ## Free subgroups

Labellings and their differences are defined in `Background/Groups/Labellings.lean`. -/

section
variable {Ω E Q : Type} [MulAction G Ω] [Group E] [Group Q]

/-- When two labellings by differences agree on an element. -/
private theorem differences_eq_iff (α β : Ω → Q) (x : G) :
    differences β x = differences α x ↔ ∀ ω, (α ω)⁻¹ * β ω = (α (x⁻¹ • ω))⁻¹ * β (x⁻¹ • ω) := by
  simp [SemidirectProduct.ext_iff, funext_iff, mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_assoc]

/-- When an edge with labels τ conjugates one such labelling to another. -/
private theorem conj_differences_iff (α β τ : Ω → Q) (g x : G) :
    ⟨τ, g⟩ * differences α x * (⟨τ, g⟩ : WreathProduct Q G Ω)⁻¹ = differences β (g * x * g⁻¹) ↔
      differences (fun ω => τ ω * α (g⁻¹ • ω)) (g * x * g⁻¹) = differences β (g * x * g⁻¹) := by
  refine Eq.congr_left (mul_inv_eq_iff_eq_mul.2 ?_)
  ext <;> simp [-map_mul, mul_smul, mul_assoc]

/-- If A and B act freely, then every labelling lifts along every surjection. For on A and on B it consists of the
differences of functions α and β, and each of the two gluing relations says only that some function is invariant under the
edge group. Such a function can be lifted value by value. -/
theorem exists_lift_labelling (freeA : ∀ x ∈ A, ∀ ω : Ω, x • ω = ω → x = 1) (freeB : ∀ x ∈ B, ∀ ω : Ω, x • ω = ω → x = 1)
    {p : E →* Q} (hp : Function.Surjective p) {s : G →* WreathProduct Q G Ω} (hs : IsLabelling s) :
    ∃ s' : G →* WreathProduct E G Ω, (relabel p).comp s' = s := by
  obtain ⟨α, hα⟩ := hs.exists_differences freeA
  obtain ⟨β, hβ⟩ := hs.exists_differences freeB
  have ha := hα a (subset_closure (.inl rfl))
  have hb := hα b (subset_closure (.inr rfl))
  have hu := hβ u (subset_closure (.inl rfl))
  have hv := hβ v (subset_closure (.inr rfl))
  obtain ⟨τ, ht⟩ : ∃ τ, s t = ⟨τ, t⟩ := ⟨_, SemidirectProduct.ext rfl (hs t)⟩
  have first := (differences_eq_iff α β u).1 (by rw [← hu, relations.u_eq]; simp only [map_mul, map_inv, ha, hb])
  have second := (differences_eq_iff _ _ _).1 <| (conj_differences_iff α β τ t a).1 <| by
    rw [← ht, ← ha, ← map_inv, ← map_mul, ← map_mul, relations.conj_a]
    simp only [map_pow, map_mul, hu, hv]
  choose σ hσ using hp
  let α' ω := σ (α ω)
  let β' ω := α' ω * σ ((α ω)⁻¹ * β ω)
  let τ' ω := β' ω * σ ((β ω)⁻¹ * (τ ω * α (t⁻¹ • ω))) * (α' (t⁻¹ • ω))⁻¹
  have four : FourRelations (differences α' a) (differences α' b) (differences β' u) (differences β' v) ⟨τ', t⟩ := by
    refine ⟨relations.ab.map _, relations.uv.map _, ?_, ?_⟩
    · rw [← map_inv, ← map_mul, ← relations.u_eq, differences_eq_iff]
      exact fun ω => by simpa only [β', inv_mul_cancel_left] using congrArg σ (first ω)
    · rw [← map_mul, ← map_pow, ← relations.conj_a, conj_differences_iff, differences_eq_iff]
      exact fun ω => by simpa only [τ', inv_mul_cancel_right, inv_mul_cancel_left] using congrArg σ (second ω)
  obtain ⟨s', hs'⟩ := exists_hom four (by rw [← map_pow, a_sq, map_one])
  refine ⟨s', hom_ext ?_ ?_ ?_ ?_ ?_⟩ <;> ext <;> simp [hs', ha, hb, hu, hv, ht, α', β', τ', hσ]

end

/-- **A subgroup of G that meets every conjugate of A and of B trivially is free.** Schreier's labelling lifts to the free
group on the elements of the subgroup, and reading the lifted labels embeds the subgroup in that free group. So it is free
by the Nielsen–Schreier theorem. -/
theorem isFreeGroup {H : Subgroup G} (h : ∀ x, x ∈ A ∨ x ∈ B → ∀ g : G, g⁻¹ * (x * g) ∈ H → x = 1) : IsFreeGroup H := by
  have free (x) (hx : x ∈ A ∨ x ∈ B) : ∀ ω : G ⧸ H, x • ω = ω → x = 1 :=
    QuotientGroup.mk_surjective.forall.2 fun g fixed => h x hx g (QuotientGroup.eq.1 fixed.symm)
  let p : FreeGroup H →* H := FreeGroup.lift id
  obtain ⟨s, hs⟩ := exists_lift_labelling (fun x hx => free x (.inl hx)) (fun x hx => free x (.inr hx)) (p := p)
    (fun x => ⟨.of x, FreeGroup.lift_apply_of⟩) (s := schreier H) fun _ => rfl
  have labelling : IsLabelling s := fun g => congrArg (fun s => (s g).right) hs
  have injective := schreier_injective H
  rw [← hs] at injective
  exact .ofMulEquiv (MonoidHom.ofInjective (f := labelling.loops) (.of_comp (f := p) injective)).symm

end RelationGap.G
