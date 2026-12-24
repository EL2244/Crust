import MappingClasses.Cover.Lifts
import MappingClasses.Pieces.Region

/-!
# Classes and closed paths of a piece

A lift that takes one region to another induces a lift between the pieces. The deck group of a piece is the stabilizer
of its region, and the loops around its ends are the curves of the system and the loops around the punctures.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' Y Y' : Triangulation} {R R' : Set (Perm Cusp)} {c c' : Cusp → Cusp} {φ g γ γ' δ δ' : Perm Cusp}
  {x y z y' : Cusp}

theorem Induces.apply_ne (hg : Induces c c φ g) (free : ∀ y, g y ≠ y) (x : Cusp) : φ x ≠ x := fun fixed =>
  free _ ((hg x).symm.trans (congrArg c fixed))

theorem Induces.fibre_apply (hg : Induces c c' φ g) : c' ⁻¹' {g y} = φ '' (c ⁻¹' {y}) :=
  Set.ext (φ.surjective.forall.2 fun _ => hg.eq_iff.trans (φ.injective.mem_set_image (s := c ⁻¹' {y})).symm)

theorem Induces.fibre_side (hg : Induces c c' φ g) (hφ : PreservesOrder φ) (side : c ⁻¹' {y} = leftOf γ) :
    c' ⁻¹' {g y} = leftOf (φ * γ * φ⁻¹) := by
  rw [hg.fibre_apply, side, leftOf_conj hφ]

namespace Triangulation

/-- The empty system has the whole surface as its piece. -/
theorem isPiece_id : T.IsPiece ∅ T id where
  system := isCurveSystem_empty
  surjective := Function.surjective_id
  ccw := id
  fibre y := .inl ⟨y, rfl⟩
  side _ := False.elim
  mem_deck δ := ⟨fun mem => ⟨δ, mem, fun _ => rfl⟩, fun ⟨γ, mem, same⟩ => (Equiv.ext same : γ = δ) ▸ mem⟩

namespace IsPiece

/-! ## Restricting lifts -/

/-- A class pulls pieces back to pieces. -/
theorem comp_lift (h : T'.IsPiece R' Y c) (hφ : IsLift T T' φ) (hR : Carries φ R R') : T.IsPiece R Y (c ∘ φ) where
  system := carries_iff.1 hR.inv ▸ h.system.conj hφ.inv
  surjective := h.surjective.comp φ.surjective
  ccw o := hφ.ccw_iff.1 (h.ccw o)
  fibre y := by
    rw [Set.preimage_comp]
    obtain ⟨x, eq⟩ | ⟨γ, mem, eq⟩ := h.fibre y <;> rw [eq]
    · exact .inl ⟨φ⁻¹ x, Set.ext fun _ => φ.eq_symm_apply.symm⟩
    · exact .inr ⟨_, (hR.inv γ).2 mem, Set.ext fun _ => (mem_leftOf_conj hφ.inv.preservesOrder).symm⟩
  side γ mem := by
    have pull {γ y} (small : leftOf (φ * γ * φ⁻¹) ⊆ c ⁻¹' {y}) : leftOf γ ⊆ (c ∘ φ) ⁻¹' {y} := fun x hx =>
      small ((apply_mem_leftOf_conj hφ.preservesOrder).2 hx)
    exact (h.side _ ((hR γ).2 mem)).imp fun y => .imp pull fun small => pull (by simpa [mul_assoc] using small)
  mem_deck δ := by
    have change : Induces (c ∘ φ) c φ 1 := fun _ => rfl
    refine (h.mem_deck δ).trans ⟨fun ⟨γ, mem, i⟩ => ?_, fun ⟨γ, mem, i⟩ => ?_⟩
    · exact ⟨_, hφ.inv_conj_mem mem, by simpa using change.inv.conj i⟩
    · exact ⟨_, hφ.conj_mem mem, by simpa using change.conj i⟩

theorem comp_deck (h : T.IsPiece R Y c) (hδ : δ ∈ T.deck) : T.IsPiece R Y (c ∘ δ) :=
  h.comp_lift (.of_mem hδ) (h.system.preserves hδ)

/-- A piece may be given any triangulation. -/
theorem lift_comp (h : T.IsPiece R Y c) (hg : IsLift Y Y' g) : T.IsPiece R Y' (g ∘ c) := by
  have same (y) : (g ∘ c) ⁻¹' {g y} = c ⁻¹' {y} := Set.ext fun _ => g.injective.eq_iff
  have change : Induces c (g ∘ c) 1 g := fun _ => rfl
  refine ⟨h.system, g.surjective.comp h.surjective, fun o => h.ccw (hg.ccw_iff.1 o),
    g.surjective.forall.2 fun y => same y ▸ h.fibre y,
    fun γ mem => (h.side γ mem).elim fun y small => ⟨g y, same y ▸ small⟩, fun δ => ?_⟩
  rw [← hg.inv.conj_mem_iff, h.mem_deck]
  exact exists_congr fun γ => and_congr_right fun _ =>
    ⟨fun i => by simpa [mul_assoc] using change.conj i, fun i => by simpa using change.inv.conj i⟩

theorem mem_deck_of_induces (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (i : Induces c c γ δ) : δ ∈ Y.deck :=
  (h.mem_deck δ).2 ⟨γ, hγ, i⟩

/-- What a class induces on a piece is a class. -/
theorem isLift (h : T.IsPiece R Y c) (h' : T'.IsPiece R' Y' c') (hφ : IsLift T T' φ) (hg : Induces c c' φ g) :
    IsLift Y Y' g := by
  refine ⟨fun o => h.reflectsOrder.preservesOrder h'.reflectsOrder h.surjective hφ.preservesOrder hg o,
    fun δ => ⟨fun mem => ?_, fun mem => ?_⟩⟩
  · obtain ⟨γ, mem, i⟩ := (h'.mem_deck _).1 mem
    simpa [mul_assoc] using h.mem_deck_of_induces (hφ.inv.conj_mem mem) (hg.inv.conj i)
  · obtain ⟨γ, mem, i⟩ := (h.mem_deck _).1 mem
    exact h'.mem_deck_of_induces (hφ.conj_mem mem) (hg.conj i)

/-- A lift that takes the centre of a triangle from one region to another takes the whole region there. -/
theorem exists_induces (h : T.IsPiece R Y c) (h' : T'.IsPiece R' Y' c') (hφ : IsLift T T' φ) (hR : Carries φ R R')
    (o : Ccw (c x) (c y) (c z)) (o' : Ccw (c' (φ x)) (c' (φ y)) (c' (φ z))) : ∃ g, Induces c c' φ g := by
  rw [h.exists_induces_iff h' hφ.preservesOrder hR, h.regionOf_eq_regionAmid o, h'.regionOf_eq_regionAmid o',
    conjSet_regionAmid hφ.preservesOrder, carries_iff.1 hR]

/-- So does a lift that takes an end of the one to an end of the other. -/
theorem exists_induces_of_fibre (h : T.IsPiece R Y c) (h' : T'.IsPiece R' Y' c') (hφ : IsLift T T' φ)
    (hR : Carries φ R R') (same : ∀ x, c' (φ x) = y' ↔ c x = y) : ∃ g, Induces c c' φ g ∧ g y = y' := by
  have back := h'.comp_lift hφ hR
  have fibre : (c' ∘ φ) ⁻¹' {y'} = c ⁻¹' {y} := Set.ext same
  have region : regionOf R c = regionOf R (c' ∘ φ) := by
    obtain ⟨x, cusp⟩ | ⟨γ, mem, side⟩ := h.fibre y
    · obtain rfl : c x = y := cusp.symm.subset rfl
      obtain rfl := (same x).2 rfl
      rw [h.regionOf_eq_regionAt_iff.2 cusp, back.regionOf_eq_regionAt_iff.2 (fibre.trans cusp)]
    · rw [(h.regionOf_eq_regionRight_iff mem).2 ⟨y, side⟩,
        (back.regionOf_eq_regionRight_iff mem).2 ⟨y', fibre.trans side⟩]
  obtain ⟨g, hg⟩ := h.exists_induces_of_subset back region.subset
  obtain ⟨x, rfl⟩ := h.surjective y
  exact ⟨g, hg, (hg x).symm.trans ((same x).2 rfl)⟩

/-- A lift that keeps an end of a region acts on the region. -/
theorem exists_induces_of_keeps (h : T.IsPiece R Y c) (hφ : IsLift T T φ) (hR : Preserves φ R) {s : Set Cusp}
    (fibre : c ⁻¹' {y} = s) (keeps : ∀ x, φ x ∈ s ↔ x ∈ s) : ∃ g, Induces c c φ g ∧ g y = y :=
  h.exists_induces_of_fibre h hφ hR (by subst fibre; exact keeps)

/-! ## The fundamental group of a piece -/

/-- The stabilizer of a region acts faithfully on its ends. -/
theorem eq_one_of_induces (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (i : Induces c c γ 1) : γ = 1 :=
  let ⟨_, _, _, t, o⟩ := h.exists_fareyTriangle
  h.reflectsOrder.eq_one t o (deck_le_modular hγ) i

/-- A deck transformation is determined by what it does to a region. -/
theorem eq_of_induces (h : T.IsPiece R Y c') (hγ : γ ∈ T.deck) (hγ' : γ' ∈ T.deck) (i : Induces c c' (γ * φ) g)
    (i' : Induces c c' (γ' * φ) g) : γ = γ' :=
  mul_inv_eq_one.1 (h.eq_one_of_induces (mul_mem hγ (inv_mem hγ')) (by simpa [mul_assoc] using i.mul i'.inv))

theorem embed_mem (h : T.IsPiece R Y c) (hδ : δ ∈ Y.deck) : T.embed c δ ∈ T.deck :=
  (Classical.epsilon_spec ((h.mem_deck δ).1 hδ)).1

theorem induces_embed (h : T.IsPiece R Y c) (hδ : δ ∈ Y.deck) : Induces c c (T.embed c δ) δ :=
  (Classical.epsilon_spec ((h.mem_deck δ).1 hδ)).2

theorem embed_eq (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (i : Induces c c γ δ) : T.embed c δ = γ :=
  have hδ := h.mem_deck_of_induces hγ i
  h.eq_of_induces (φ := 1) (h.embed_mem hδ) hγ (h.induces_embed hδ) i

theorem embed_one (h : T.IsPiece R Y c) : T.embed c 1 = 1 := h.embed_eq (one_mem _) .one

theorem embed_mul (h : T.IsPiece R Y c) (hδ : δ ∈ Y.deck) (hδ' : δ' ∈ Y.deck) :
    T.embed c (δ * δ') = T.embed c δ * T.embed c δ' :=
  h.embed_eq (mul_mem (h.embed_mem hδ) (h.embed_mem hδ')) ((h.induces_embed hδ).mul (h.induces_embed hδ'))

theorem embed_inv (h : T.IsPiece R Y c) (hδ : δ ∈ Y.deck) : T.embed c δ⁻¹ = (T.embed c δ)⁻¹ :=
  h.embed_eq (inv_mem (h.embed_mem hδ)) (h.induces_embed hδ).inv

/-- The embedding of the fundamental group of a piece commutes with the action of classes. -/
theorem embed_conj (h : T.IsPiece R Y c) (h' : T'.IsPiece R' Y' c') (hφ : IsLift T T' φ) (hg : Induces c c' φ g)
    (hδ : δ ∈ Y.deck) : T'.embed c' (g * δ * g⁻¹) = φ * T.embed c δ * φ⁻¹ :=
  h'.embed_eq (hφ.conj_mem (h.embed_mem hδ)) (hg.conj (h.induces_embed hδ))

/-- The loop around an end is the generator of its stabilizer that moves all other cusps counterclockwise. -/
private theorem induces_loop (h : T.IsPiece R Y c) {s : Set Cusp} (fibre : c ⁻¹' {y} = s) (hγ : γ ∈ T.deck)
    (keeps : ∀ x, γ x ∈ s ↔ x ∈ s) (ccw : ∀ a ∈ s, ∀ x ∉ s, Ccw a x (γ x))
    (generates : ∀ δ ∈ T.deck, (∀ x, δ x ∈ s ↔ x ∈ s) → ∃ k : ℤ, δ = γ ^ k) : Induces c c γ (Y.loop y) := by
  obtain ⟨g, i, fixed⟩ := h.exists_induces_of_keeps (.of_mem hγ) (h.system.preserves hγ) fibre keeps
  have mem := h.mem_deck_of_induces hγ i
  subst fibre
  suffices Y.IsLoop y g from this.loop_eq ▸ i
  refine ⟨mem, fixed, h.surjective.forall.2 fun x ne => ?_, fun δ hδ still => ?_⟩
  · obtain ⟨a, rfl⟩ := h.surjective y
    have o := ccw a rfl x ne
    refine i x ▸ h.ccw_of_ne o ne.symm (fun eq => o.ne₂₃ ?_) (mt (keeps x).1 ne)
    rw [h.eq_one_of_induces hγ (eq_one_of_mem_deck mem ne ((i x).symm.trans eq.symm) fixed ▸ i)]
    rfl
  · have j := h.induces_embed hδ
    obtain ⟨k, eq⟩ := generates _ (h.embed_mem hδ) fun x => by simpa [still] using j.eq_iff (x := x) (y := y)
    exact ⟨k, j.unique h.surjective (eq ▸ i.zpow k)⟩

/-- The loop around the side of a curve is that curve. -/
theorem induces_loop_of_side (h : T.IsPiece R Y c) (hγ : γ ∈ R) (side : c ⁻¹' {y} = leftOf γ) :
    Induces c c γ (Y.loop y) :=
  have curve := h.system.isCurve γ hγ
  h.induces_loop side curve.mem (fun _ => curve.isHyperbolic.apply_mem_leftOf)
    (fun _ ha _ => curve.isHyperbolic.ccw_right ha) fun _ => curve.exists_zpow

/-- The loop around a puncture of the surface is the same in the piece. -/
theorem induces_loop_of_cusp (h : T.IsPiece R Y c) (cusp : c ⁻¹' {y} = {x}) : Induces c c (T.loop x) (Y.loop y) :=
  h.induces_loop cusp (T.loop_mem x) (fun _ => (T.loop x).injective.eq_iff' (T.loop_apply_self x))
    (fun _ ha _ ne => ha ▸ T.ccw_loop (ha ▸ ne)) fun _ mem keeps => exists_eq_zpow_loop mem ((keeps x).2 rfl)

end IsPiece

end Triangulation

end MappingClasses
