import MappingClasses.Cover.Lifts
import MappingClasses.Cover.Weight

/-!
# Every tessellation is the Farey tessellation

Given a tessellation of any circle by ideal triangles, we develop the Farey tessellation over it. The image is
everything, because on the way to a point that is missed we would cross infinitely many edges. If a group acts freely on
the tessellation, with finitely many orbits of edges, then these orbits are the edges of a triangulated surface. This is
how we obtain the pieces and covers of a surface, and its other triangulations.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α : Type*} [LinearOrder α] {Edge : α → α → Prop} {a b : α}

open Triangulation

/-- The chords in `Edge` do not cross, each has a triangle on either side, and any chord crosses finitely many. -/
structure IsTessellation (Edge : α → α → Prop) : Prop where
  symm : ∀ {x y}, Edge x y → Edge y x
  not_linked : ∀ {x y u v}, Edge x y → Edge u v → ¬ Linked x y u v
  exists_apex : ∀ {x y}, Edge x y → ∃ z, Ccw x y z ∧ Edge y z ∧ Edge z x
  finite : ∀ a b, {E : α × α | Edge E.1 E.2 ∧ Linked a b E.1 E.2}.Finite

/-- A tessellation is a copy of the Farey tessellation, with any edge as `∞ → 0`. -/
theorem IsTessellation.exists_equiv (h : IsTessellation Edge) (edge : Edge a b) :
    ∃ φ : Cusp ≃ α, PreservesOrder φ ∧ φ ⊤ = a ∧ φ 0 = b ∧ ∀ x y, Edge (φ x) (φ y) ↔ Farey x y := by
  choose! third spec using fun x y => h.exists_apex (x := x) (y := y)
  obtain ⟨φ, ha, hb, develops⟩ := farey_base.exists_develop (third := third) edge h.symm (fun e => (spec _ _ e).2.1)
    fun e => by
      have t := spec _ _ e
      have t' := spec _ _ t.2.1
      by_picture [t.1, t'.1, h.not_linked e t'.2.1, h.not_linked t.2.2 t'.2.2]
  have edges {x y : Cusp} (e : Farey x y) : Edge (φ x) (φ y) := (develops _ _ _ e.triangle).1
  have order : PreservesOrder φ :=
    preservesOrder_of_triangles fun x y z t => (develops x y z t).2 ▸ (spec _ _ (edges t.1)).1
  have onto := order.surjective_of_finite fun u v =>
    ((h.finite u v).preimage (order.injective.prodMap order.injective).injOn).subset fun _ k => ⟨edges k.1, k.2⟩
  refine ⟨.ofBijective φ ⟨order.injective, onto⟩, order, ha, hb, fun x y => ⟨fun e => ?_, edges⟩⟩
  exact farey_of_forall_not_linked (ne_of_apply_ne φ (spec _ _ e).1.ne₁₂) fun _ _ e' l =>
    h.not_linked e (edges e') (order.linked l)

/-- Suppose that the edges carry finitely many labels, and that the label of an edge determines, and differs from, those
of its reverse and of the next side. Then the labels are the edges of a triangulated surface. -/
theorem exists_under_eq_iff {X : Type*} (label : Cusp → Cusp → X) (fin : {l | ∃ x y, Farey x y ∧ label x y = l}.Finite)
    (congr : ∀ {x y z u v w}, FareyTriangle x y z → FareyTriangle u v w → label x y = label u v →
      label y x = label v u ∧ label y z = label v w)
    (ne : ∀ {x y z}, FareyTriangle x y z → label y x ≠ label x y ∧ label y z ≠ label x y) :
    ∃ T : Triangulation, T.size = {l | ∃ x y, Farey x y ∧ label x y = l}.ncard ∧
      ∀ {x y u v}, Farey x y → Farey u v → (T.under x y = T.under u v ↔ label x y = label u v) := by
  classical
  generalize hs : {l | ∃ x y, Farey x y ∧ label x y = l} = s at fin
  -- Number the labels, beginning with that of `∞ → 0`.
  obtain ⟨ℓ, zero, same, onto⟩ : ∃ ℓ : Cusp → Cusp → Fin (Nat.card s), (ℓ ⊤ 0).val = 0 ∧
      (∀ {x y u v}, Farey x y → Farey u v → (ℓ x y = ℓ u v ↔ label x y = label u v)) ∧
      ∀ e, ∃ x y, Farey x y ∧ ℓ x y = e := by
    have := fin.to_subtype
    have mem {x y : Cusp} (e : Farey x y) : label x y ∈ s := hs ▸ ⟨x, y, e, rfl⟩
    let first := Finite.equivFin s ⟨_, mem farey_base⟩
    let σ := (Finite.equivFin s).trans (swap first ⟨0, first.pos⟩)
    have zero : σ ⟨_, mem farey_base⟩ = ⟨0, first.pos⟩ := swap_apply_left first _
    refine ⟨fun x y => if e : Farey x y then σ ⟨_, mem e⟩ else first,
      by simp only [dite_eq_left farey_base, zero],
      fun e e' => by simp only [dite_eq_left e, dite_eq_left e', σ.injective.eq_iff, Subtype.mk.injEq], fun e => ?_⟩
    obtain ⟨⟨l, hl⟩, rfl⟩ := σ.surjective e
    obtain ⟨x, y, e, rfl⟩ := hs.symm ▸ hl
    exact ⟨x, y, e, dite_eq_left e⟩
  -- Reversing an edge and passing to the next side descend to the numbers.
  choose x y edge lies using onto
  obtain ⟨rev, next, hrev, hnext⟩ : ∃ rev next : Fin (Nat.card s) → Fin (Nat.card s),
      (∀ {u v}, Farey u v → rev (ℓ u v) = ℓ v u) ∧ ∀ {u v w}, FareyTriangle u v w → next (ℓ u v) = ℓ v w :=
    ⟨fun e => ℓ (y e) (x e), fun e => ℓ (y e) (apex (x e) (y e)),
      fun e => (same (edge _).symm e.symm).2 (congr (edge _).triangle e.triangle ((same (edge _) e).1 (lies _))).1,
      fun t => (same (edge _).triangle.2.1 t.2.1).2 (congr (edge _).triangle t ((same (edge _) t.1).1 (lies _))).2⟩
  have all {P : Fin (Nat.card s) → Prop} (h : ∀ u v w, FareyTriangle u v w → P (ℓ u v)) (e) : P e :=
    lies e ▸ h _ _ _ (edge e).triangle
  have rev_rev : ∀ e, rev (rev e) = e := all fun _ _ _ t => by rw [hrev t.1, hrev t.1.symm]
  have next₃ : ∀ e, next (next (next e)) = e := all fun _ _ _ t => by
    rw [hnext t, hnext t.rotate, hnext t.rotate.rotate]
  let T : Triangulation :=
    { size := Nat.card s
      rev := Function.Involutive.toPerm rev rev_rev
      next := ⟨next, fun e => next (next e), next₃, next₃⟩
      size_pos := (ℓ ⊤ 0).pos
      rev_rev
      rev_ne := all fun _ _ _ t eq => (ne t).1 ((same t.1.symm t.1).1 ((hrev t.1).symm.trans eq))
      next_next_next := next₃
      next_ne := all fun _ _ _ t eq => (ne t).2 ((same t.2.1 t.1).1 ((hnext t).symm.trans eq))
      connected := all fun u v _ t => all fun _ _ _ t' =>
        t.1.induction (P := fun x y => Relation.ReflTransGen _ (ℓ u v) (ℓ x y)) .refl
          (fun _ _ e k => k.tail (.inl (hrev e).symm)) (fun _ _ _ t k => k.tail (.inr (hnext t).symm)) t'.1 }
  have under {u v : Cusp} (e : Farey u v) : T.under u v = ℓ u v := Over.under_eq <|
    farey_base.induction (P := fun u v => T.Over u v (ℓ u v)) ((Fin.ext zero : ℓ ⊤ 0 = ⟨0, T.size_pos⟩) ▸ Over.base)
      (fun _ _ e k => hrev e ▸ k.rev) (fun _ _ _ t k => hnext t ▸ k.next t) e
  exact ⟨T, Nat.card_coe_set_eq s, fun e e' => by rw [under e, under e']; exact same e e'⟩

/-- A subgroup of the modular group that has no element of order two or three, and finitely many orbits of edges, is a
deck group. -/
theorem exists_deck_eq {G : Subgroup (Perm Cusp)} (le : G ≤ modular) (free : ∀ γ ∈ G, γ ^ 6 = 1 → γ = 1)
    (cofinite : ∃ s : Set (Cusp × Cusp), s.Finite ∧ ∀ x y, Farey x y → ∃ γ ∈ G, (γ x, γ y) ∈ s) :
    ∃ T : Triangulation, T.deck = G := by
  obtain ⟨s, fin, covers⟩ := cofinite
  let orbit (x y : Cusp) := MulAction.orbit G (x, y)
  have same {x y u v : Cusp} : orbit u v = orbit x y ↔ ∃ γ ∈ G, γ x = u ∧ γ y = v := by
    simp [orbit, MulAction.orbit_eq_iff, MulAction.mem_orbit_iff, and_left_comm]
  obtain ⟨T, -, under⟩ := exists_under_eq_iff orbit
    ((fin.image fun E => orbit E.1 E.2).subset fun _ ⟨x, y, e, eq⟩ =>
      let ⟨γ, hγ, mem⟩ := covers x y e
      ⟨_, mem, (same.2 ⟨γ, hγ, rfl, rfl⟩).trans eq⟩)
    (fun t t' eq => by
      obtain ⟨γ, hγ, rfl, rfl⟩ := same.1 eq
      exact ⟨same.2 ⟨γ, hγ, rfl, rfl⟩, same.2 ⟨γ, hγ, rfl, (t'.map (le hγ)).unique t⟩⟩)
    (fun {x y z} t => by
      -- A symmetry that reverses an edge has order two, and one that rotates a triangle has order three.
      have stays {γ : Perm Cusp} (hγ : γ ∈ G) (k : (γ ^ 6) x = x ∧ (γ ^ 6) y = y) : γ x ≠ y :=
        free γ hγ (modular.eq_one (pow_mem (le hγ) 6) t.1.ne k.1 k.2) ▸ t.1.ne
      constructor <;> intro eq <;> obtain ⟨γ, hγ, hx, hy⟩ := same.1 eq
      · exact stays hγ (by simp [pow_succ, hx, hy]) hx
      · have hz : γ z = x := (t.map (le hγ)).unique (by rw [hx, hy]; exact t.rotate)
        exact stays hγ (by simp [pow_succ, hx, hy, hz]) hx)
  refine ⟨T, Subgroup.ext fun γ => (mem_deck_iff farey_base).trans ⟨fun ⟨hγ, eq⟩ => ?_, fun hγ => ⟨le hγ, ?_⟩⟩⟩
  · obtain ⟨δ, hδ, h₁, h₂⟩ := same.1 ((under (farey_base.map hγ) farey_base).1 eq)
    exact modular.ext (le hδ) hγ farey_base.ne h₁ h₂ ▸ hδ
  · exact (under (farey_base.map (le hγ)) farey_base).2 (same.2 ⟨γ, hγ, rfl, rfl⟩)

/-- The quotient of any tessellation by such a group `G` is a triangulated surface. The map `φ` identifies the universal
cover of this surface with the tessellation, and its deck group with `G`. -/
theorem IsTessellation.exists_triangulation (h : IsTessellation Edge) (edge : Edge a b) {G : Subgroup (Perm α)}
    (order : ∀ γ ∈ G, PreservesOrder γ) (edges : ∀ γ ∈ G, ∀ x y, Edge x y → Edge (γ x) (γ y))
    (free : ∀ γ ∈ G, γ ^ 6 = 1 → γ = 1)
    (cofinite : ∃ s : Set (α × α), s.Finite ∧ ∀ x y, Edge x y → ∃ γ ∈ G, (γ x, γ y) ∈ s) :
    ∃ (T : Triangulation) (φ : Cusp ≃ α), PreservesOrder φ ∧ φ ⊤ = a ∧ φ 0 = b ∧ (∀ x y, Edge (φ x) (φ y) ↔ Farey x y) ∧
      ∀ δ, δ ∈ T.deck ↔ ∃ γ ∈ G, ∀ x, φ (δ x) = γ (φ x) := by
  obtain ⟨φ, keeps, ha, hb, iff⟩ := h.exists_equiv edge
  obtain ⟨s, fin, covers⟩ := cofinite
  let pull : Perm α →* Perm Cusp := φ.symm.permCongrHom
  have comm (γ : Perm α) (x : Cusp) : φ (pull γ x) = γ (φ x) := φ.apply_symm_apply _
  have inj : Function.Injective pull := φ.symm.permCongrHom.injective
  obtain ⟨T, deck⟩ := exists_deck_eq (G := G.map pull)
    (by
      rintro _ ⟨γ, hγ, rfl⟩
      exact mem_modular (fun _ _ _ k => keeps.ccw_iff.1 (by simpa only [comm] using order γ hγ (keeps k)))
        fun x y e => (iff _ _).1 (by simpa only [comm] using edges γ hγ _ _ ((iff x y).2 e)))
    (by
      rintro _ ⟨γ, hγ, rfl⟩ pow
      rw [free γ hγ (inj (by rw [map_pow, pow, map_one])), map_one])
    ⟨_, fin.preimage (φ.injective.prodMap φ.injective).injOn, fun x y e =>
      let ⟨γ, hγ, mem⟩ := covers _ _ ((iff x y).2 e)
      ⟨pull γ, ⟨γ, hγ, rfl⟩, by simpa [comm] using mem⟩⟩
  refine ⟨T, φ, keeps, ha, hb, iff, fun δ => ?_⟩
  simp only [deck, Subgroup.mem_map, ← comm, φ.injective.eq_iff, Equiv.ext_iff, eq_comm]

/-- A tessellation of the cusps that the deck group preserves, with finitely many orbits of edges, is another
triangulation of the same surface. -/
theorem IsTessellation.exists_isLift {Edge : Cusp → Cusp → Prop} {a b : Cusp} (h : IsTessellation Edge)
    (edge : Edge a b) {T : Triangulation} (edges : ∀ γ ∈ T.deck, ∀ x y, Edge x y → Edge (γ x) (γ y))
    (cofinite : ∃ s : Set (Cusp × Cusp), s.Finite ∧ ∀ x y, Edge x y → ∃ γ ∈ T.deck, (γ x, γ y) ∈ s) :
    ∃ T' φ, IsLift T' T φ ∧ φ ⊤ = a ∧ φ 0 = b ∧ ∀ x y, Edge (φ x) (φ y) ↔ Farey x y := by
  obtain ⟨T', (φ : Perm Cusp), keeps, ha, hb, iff, deck⟩ :=
    h.exists_triangulation edge (fun _ => preservesOrder_of_mem) edges
    (fun _ hγ => eq_one_of_pow_eq_one hγ (by decide)) cofinite
  refine ⟨T', φ, ⟨(keeps ·), fun δ => Iff.trans ⟨fun mem => ⟨_, mem, by simp⟩, ?_⟩ (deck δ).symm⟩, ha, hb, iff⟩
  rintro ⟨γ, mem, eq⟩
  rwa [show φ * δ = γ * φ from Equiv.ext eq, mul_inv_cancel_right]

end MappingClasses
