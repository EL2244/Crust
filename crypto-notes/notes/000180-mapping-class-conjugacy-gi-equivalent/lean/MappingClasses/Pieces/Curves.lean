import MappingClasses.Pieces.Existence

/-!
# The curves of a piece

The curves of the pieces are the curves of the surface that do not cross the system and do not belong to it. Two of them
cross in the surface exactly when they lie in the same piece and cross there. A curve that does cross the system leaves
simple arcs in the pieces.

Throughout, `γ` is a closed path of the surface that lies in the piece, and `β` is the same path as seen from the piece:
`Induces c c γ β`. The hypothesis that `β` fixes no cusp says that it is not peripheral there.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T Y Y' : Triangulation} {R R' : Set (Perm Cusp)} {c c' : Cusp → Cusp} {γ γ' β β' δ : Perm Cusp}
  {x y y' : Cusp}

namespace Triangulation

namespace IsPiece

/-- Let `R'` refine `R`. Unless each of two regions lies beyond one end of the other, the second lies in the first. (A
smaller region lies on the right of more axes.) -/
theorem regionOf_subset (h : T.IsPiece R Y c) (h' : T.IsPiece R' Y' c') (le : R ⊆ R')
    (meet : ∀ u v, ∃ x, c x ≠ u ∧ c' x ≠ v) : regionOf R c ⊆ regionOf R' c' := by
  rintro γ ⟨mem, u, small⟩
  refine ⟨le mem, (h'.side γ (le mem)).imp fun v either => either.resolve_right fun small' => ?_⟩
  obtain ⟨x, hu, hv⟩ := meet u v
  exact hv (small' ((h.system.isHyperbolic mem).mem_leftOf_inv.2 fun hx => hu (small hx)))

/-- So a closed path that is not the loop around an end tells us in which region we are. -/
theorem regionOf_subset_of_induces (h : T.IsPiece R Y c) (h' : T.IsPiece R' Y' c') (le : R ⊆ R') (hγ : γ ∈ T.deck)
    (i : Induces c c γ β) (i' : Induces c' c' γ β') (free : ∀ y, β y ≠ y) : regionOf R c ⊆ regionOf R' c' := by
  obtain ⟨x, moves⟩ : ∃ x, β' (c' x) ≠ c' x := by
    by_contra! still
    obtain rfl := h'.eq_one_of_induces hγ fun x => (i' x).trans (still x)
    exact free _ (i ⊤).symm
  have twice := mt (apply_eq_of_pow_apply_eq (h.mem_deck_of_induces hγ i) two_pos) (free (c x))
  have twice' := mt (apply_eq_of_pow_apply_eq (h'.mem_deck_of_induces hγ i') two_pos) moves
  -- Both collapses keep `x`, `γ x` and `γ (γ x)` apart, so one end of each cannot cover all three.
  refine h.regionOf_subset h' le fun u v => ?_
  by_contra! cover
  have h₀ := cover x
  have h₁ := cover (γ x)
  have h₂ := cover (γ (γ x))
  simp only [i _, i' _, pow_two, Perm.mul_apply] at h₁ h₂ twice twice'
  have := β'.injective.ne moves
  have := free (c x)
  have := free (β (c x))
  clear cover free
  by_cases c x = u <;> by_cases β (c x) = u <;> grind

/-- Paths of a piece that are conjugate in the surface, and are not loops around ends, are conjugate in the piece. -/
theorem exists_induces_of_conj (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) (i : Induces c c γ β)
    (i' : Induces c c (δ * γ * δ⁻¹) β') (free : ∀ y, β y ≠ y) : ∃ g, Induces c c δ g :=
  h.exists_induces_of_subset (h.comp_deck hδ) <|
    h.regionOf_subset_of_induces (β' := β') (h.comp_deck hδ) (fun _ => id) hγ i (fun x => by simpa using i' (δ x)) free

/-- The collapse respects the two sides of an axis. -/
theorem leftOf_eq (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (i : Induces c c γ β) (free : ∀ y, β y ≠ y) :
    leftOf γ = c ⁻¹' leftOf β := by
  refine Set.ext fun x => ⟨fun (left : Ccw (γ x) x (γ⁻¹ x)) => ?_, fun left => h.ccw (by rwa [i, i.inv])⟩
  by_contra right
  have : Ccw (γ⁻¹ x) x (γ x) := h.ccw <| by
    rw [i, i.inv]
    exact (isHyperbolic (h.mem_deck_of_induces hγ i) free).mem_leftOf_inv.2 right
  by_picture [left, this]

/-- Two axes in a region cross in the piece exactly if they cross in the surface. -/
theorem crosses_iff (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (hγ' : γ' ∈ T.deck) (i : Induces c c γ β)
    (i' : Induces c c γ' β') (free : ∀ y, β y ≠ y) (free' : ∀ y, β' y ≠ y) : Crosses γ γ' ↔ Crosses β β' := by
  rw [(isHyperbolic hγ (i.apply_ne free)).crosses_iff (isHyperbolic hγ' (i'.apply_ne free')),
    (isHyperbolic (h.mem_deck_of_induces hγ i) free).crosses_iff (isHyperbolic (h.mem_deck_of_induces hγ' i') free'),
    h.leftOf_eq hγ i free, h.leftOf_eq hγ' i' free', iff_comm]
  exact h.surjective.exists.and (h.surjective.exists.and (h.surjective.exists.and h.surjective.exists))

/-- Closed paths of different regions do not cross. -/
theorem regionOf_subset_of_crosses (h : T.IsPiece R Y c) (h' : T.IsPiece R Y' c') (hγ : γ ∈ T.deck) (hγ' : γ' ∈ T.deck)
    (i : Induces c c γ β) (i' : Induces c' c' γ' β') (free : ∀ y, β y ≠ y) (free' : ∀ y, β' y ≠ y)
    (cross : Crosses γ γ') :
    regionOf R c ⊆ regionOf R c' := by
  rw [(isHyperbolic hγ (i.apply_ne free)).crosses_iff (isHyperbolic hγ' (i'.apply_ne free')), h.leftOf_eq hγ i free,
    h'.leftOf_eq hγ' i' free'] at cross
  simp only [Set.mem_preimage] at cross
  refine h.regionOf_subset h' (fun _ => id) fun u v => ?_
  by_cases u ∈ leftOf β <;> by_cases v ∈ leftOf β' <;> grind

/-- A lift that moves one axis of a region across another takes the region to itself. -/
theorem exists_induces_of_crosses_conj {φ : Perm Cusp} (h : T.IsPiece R Y c) (hφ : IsLift T T φ) (hR : Preserves φ R)
    (hγ : γ ∈ T.deck) (hγ' : γ' ∈ T.deck) (i : Induces c c γ β) (i' : Induces c c γ' β') (free : ∀ y, β y ≠ y)
    (free' : ∀ y, β' y ≠ y) (cross : Crosses γ (φ * γ' * φ⁻¹)) : ∃ g, Induces c c φ g := by
  have h' := h.comp_lift hφ hR
  refine h.exists_induces_of_subset h' (h.regionOf_subset_of_crosses h' hγ' (hφ.inv_conj_mem hγ) i'
    (fun x => by simpa using i (φ x)) free' free ((crosses_conj hφ.preservesOrder).1 ?_))
  simpa [mul_assoc] using cross.symm

/-- A closed path of a piece crosses no curve of the system. -/
theorem not_crosses (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (i : Induces c c γ β) (hδ : δ ∈ R) : ¬ Crosses γ δ :=
  fun cross => (h.system.exists_conjSet_eq_iff hγ).1
    ⟨_, h.isRegion, (h.exists_induces_iff h (preservesOrder_of_mem hγ) (h.system.preserves hγ)).1
      ⟨β, i⟩⟩ δ hδ cross.symm

/-- **The curves of a piece** are the curves of the surface that lie in it and are not on its boundary. -/
theorem isCurve_iff (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (i : Induces c c γ β) :
    Y.IsCurve β ↔ T.IsCurve γ ∧ γ ∉ R := by
  constructor
  · intro hβ
    have free := hβ.apply_ne
    -- A root of `γ`, or a deck transformation that moves `γ` across itself, would keep the region. And a curve of `R`
    -- would fix the end that contains one of its sides.
    refine ⟨⟨hγ, i.apply_ne free, ?_, fun δ hδ cross => ?_⟩, fun mem => ?_⟩
    · rintro δ hδ n rfl
      obtain ⟨g, j⟩ :=
        h.exists_induces_of_conj (β' := β) hγ hδ i (by rwa [← pow_succ', pow_succ, mul_inv_cancel_right]) free
      exact hβ.primitive g (h.mem_deck_of_induces hδ j) n ((j.pow n).unique h.surjective i)
    · obtain ⟨g, j⟩ := h.exists_induces_of_crosses_conj (.of_mem hδ) (h.system.preserves hδ) hγ hγ i i free free cross
      have mem := h.mem_deck_of_induces hδ j
      exact hβ.simple g mem ((h.crosses_iff hγ ((IsLift.of_mem hδ).conj_mem hγ) i (j.conj i) free
        (hβ.conj (.of_mem mem)).apply_ne).1 cross)
    · have large {α y} (axis : IsHyperbolic α) (keeps : ∀ x ∈ leftOf α, γ x ∈ leftOf α) : ¬ leftOf α ⊆ c ⁻¹' {y} :=
        fun small => axis.exists_left.elim fun x hx =>
          free _ ((i x).symm.trans ((small (keeps x hx)).trans (small hx).symm))
      have axis := h.system.isHyperbolic mem
      obtain ⟨y, small | small⟩ := h.side γ mem
      · exact large axis (fun _ => axis.apply_mem_leftOf.2) small
      · exact large axis.inv (by simp [axis.mem_leftOf_inv, axis.apply_mem_leftOf]) small
  · rintro ⟨curve, new⟩
    -- If `γ` fixed an end, it would fix a cusp or be a curve of `R`.
    have free (y) : β y ≠ y := fun fixed => by
      have keeps (x) : γ x ∈ c ⁻¹' {y} ↔ x ∈ c ⁻¹' {y} := by simpa [fixed] using i.eq_iff (x := x) (y := y)
      obtain ⟨x, cusp⟩ | ⟨α, mem, side⟩ := h.fibre y
      · rw [cusp] at keeps
        exact curve.apply_ne x ((keeps x).2 rfl)
      · obtain ⟨k, eq⟩ := (h.system.isCurve α mem).exists_zpow hγ (side ▸ keeps)
        obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := curve.eq_of_zpow_eq (h.system.isCurve α mem) one_ne_zero ((zpow_one γ).trans eq)
        exacts [new mem, new (h.system.inv_mem α mem)]
    have hβ := h.mem_deck_of_induces hγ i
    refine ⟨hβ, free, fun δ hδ n eq => curve.primitive _ (h.embed_mem hδ) n ?_, fun δ hδ cross => ?_⟩
    · rw [← h.embed_eq (pow_mem (h.embed_mem hδ) n) ((h.induces_embed hδ).pow n), eq, h.embed_eq hγ i]
    · exact curve.simple _ (h.embed_mem hδ) ((h.crosses_iff hγ ((IsLift.of_mem (h.embed_mem hδ)).conj_mem hγ) i
        ((h.induces_embed hδ).conj i) free fun y eq => free (δ⁻¹ y) (δ.eq_symm_apply.2 eq)).2 cross)

theorem isCurve_embed (h : T.IsPiece R Y c) (hβ : Y.IsCurve β) : T.IsCurve (T.embed c β) ∧ T.embed c β ∉ R :=
  (h.isCurve_iff (h.embed_mem hβ.mem) (h.induces_embed hβ.mem)).1 hβ

/-- A curve that enters a region through one end and leaves it through another runs along a simple arc. -/
theorem isArc_of_crosses (h : T.IsPiece R Y c) (hδ : T.IsCurve δ) (ne : y ≠ y') (small : leftOf γ ⊆ c ⁻¹' {y})
    (small' : leftOf γ' ⊆ c ⁻¹' {y'}) (cross : Crosses γ δ) (cross' : Crosses γ' δ) : Y.IsArc (y, y') := by
  have axis := hδ.isHyperbolic
  -- Each of the two ends has cusps on both sides of `δ`. So if the arc crossed a translate, then `δ` would too.
  let Splits (α : Perm Cusp) (y : Cusp) := ∃ a b, c a = y ∧ c b = y ∧ a ∈ leftOf α ∧ b ∉ leftOf α
  have splits {γ y} (small : leftOf γ ⊆ c ⁻¹' {y}) (cross : Crosses γ δ) : Splits δ y :=
    let ⟨a, ha, left⟩ := cross γ (by simp) δ (by simp)
    let ⟨b, hb, right⟩ := cross γ (by simp) δ⁻¹ (by simp)
    ⟨a, b, small ha, small hb, left, axis.mem_leftOf_inv.1 right⟩
  have opposite {x x'} (linked : Linked y y' (c x) (c x')) : x ∈ leftOf δ ↔ x' ∉ leftOf δ := by
    obtain ⟨⟨a, b, ha, hb, l, r⟩, a', b', ha', hb', l', r'⟩ := And.intro (splits small cross) (splits small' cross')
    refine ⟨fun hx hx' => axis.not_linked hx hx' r r' (h.reflectsOrder.linked (by rwa [hb, hb'])).symm, fun hx' => ?_⟩
    by_contra hx
    exact axis.not_linked l l' hx hx' (h.reflectsOrder.linked (by rwa [ha, ha']))
  refine ⟨ne, fun β hβ (linked : Linked y y' (β y) (β y')) => ?_⟩
  obtain ⟨α, hα, i⟩ := (h.mem_deck β).1 hβ
  have moved {y} : Splits δ y → Splits (α * δ * α⁻¹) (β y) := fun ⟨a, b, ha, hb, sides⟩ =>
    ⟨α a, α b, ha ▸ i a, hb ▸ i b, by simpa only [apply_mem_leftOf_conj (preservesOrder_of_mem hα)] using sides⟩
  obtain ⟨a, b, ha, hb, l, r⟩ := moved (splits small cross)
  obtain ⟨a', b', ha', hb', l', r'⟩ := moved (splits small' cross')
  have lefts := opposite (x := a) (x' := a') (by rwa [ha, ha'])
  have rights := opposite (x := b) (x' := b') (by rwa [hb, hb'])
  refine hδ.simple α hα ((axis.crosses_iff (hδ.conj (.of_mem hα)).isHyperbolic).2 ?_)
  clear opposite moved splits small small'
  grind

end IsPiece

/-- A curve that does not cross the system belongs to it or to one of its pieces. -/
theorem IsCurveSystem.exists_piece_curve (hR : T.IsCurveSystem R) (hγ : T.IsCurve γ) (new : γ ∉ R)
    (apart : ∀ δ ∈ R, ¬ Crosses γ δ) : ∃ Y c β, T.IsPiece R Y c ∧ Y.IsCurve β ∧ Induces c c γ β := by
  obtain ⟨V, hV, keeps⟩ := (hR.exists_conjSet_eq_iff hγ.mem).2 fun δ hδ cross => apart δ hδ cross.symm
  obtain ⟨Y, c, h, -, rfl⟩ := hR.exists_piece_region hV
  obtain ⟨β, i⟩ := (h.exists_induces_iff h (preservesOrder_of_mem hγ.mem) (hR.preserves hγ.mem)).2 keeps
  exact ⟨Y, c, β, h, (h.isCurve_iff hγ.mem i).2 ⟨hγ, new⟩, i⟩

end Triangulation

end MappingClasses
