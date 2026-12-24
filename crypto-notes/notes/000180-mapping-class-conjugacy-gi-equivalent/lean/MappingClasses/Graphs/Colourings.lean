import MappingClasses.Graphs.Iso
import MappingClasses.Graphs.Structures

/-!
# Writing the symmetries of the pieces into a structure

This is the main idea of Section 7.4. A bijection `ω` in `Iso(Y₀, Y)` colours the pairs of ends of a pseudo-Anosov piece
`Y` by the orbits of pairs of ends of `Y₀`. The colouring determines the coset of `ω`, because cyclic groups are
2-closed. So a permutation of the ends is allowed on the pseudo-Anosov pieces exactly when it takes colourings to
colourings.

The paper chooses one reference piece `Y₀` in each conjugacy class, and forms one structure for each of the two classes.
It is shorter to let every piece be a reference, and to form one structure for both classes, in which we mark either the
first or the second.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Diagram

variable (Δ : Diagram)

/-- An ordered pair of ends. -/
abbrev Pair : Type := Fin Δ.size × Fin Δ.size

open Classical in
/-- The colouring that `ω` defines, with the piece of `y` as the reference. It contains `(p, q)` if the pair `q` has the
colour of the reference pair `p`. -/
def colouring (y : Fin Δ.size) (ω : Fin Δ.size → Fin Δ.size) : Finset (Δ.Pair × Δ.Pair) :=
  Finset.univ.filter fun c => Δ.piece c.1.1 = Δ.piece y ∧ Δ.piece c.1.2 = Δ.piece y ∧ Δ.SameOrbit (ω c.1.1, ω c.1.2) c.2

/-- The distinct colourings of the pseudo-Anosov pieces. Each listed coset gives one. -/
def colourings : Finset (Finset (Δ.Pair × Δ.Pair)) :=
  (Finset.univ.filter fun y => Δ.type y = none).biUnion fun y => ((Δ.cosets y).map (Δ.colouring y)).toFinset

/-- What else the structure records about a pair of ends, if the first or the second class is marked. -/
def label (marked : Bool) (q : Δ.Pair) : Bool × Bool × Bool × Bool × Binary ℚ × Option EndType :=
  (Δ.first q.1 = marked, Δ.act q.1 = q.2, Δ.opp q.1 = q.2, Δ.piece q.1 = Δ.piece q.2, Δ.screw q.1, Δ.type q.1)

/-- The elements of the structure are the ends and the colourings. -/
abbrev Element : Type := Fin Δ.size ⊕ {C // C ∈ Δ.colourings}

/-- The structure has a relation with three places for each pair `p`. The first two entries are ends, and form a pair
that looks like `p`: it has the same label if the third entry is an end, and has the colour of `p` if the third is a
colouring. -/
def Relation (marked : Bool) (p : Δ.Pair) (t : Fin 3 → Δ.Element) : Prop :=
  ∃ x y, t 0 = .inl x ∧ t 1 = .inl y ∧
    match t 2 with
    | .inl _ => Δ.label marked (x, y) = Δ.label true p
    | .inr C => (p, x, y) ∈ C.1

/-- `η` takes each colouring to a colouring. -/
def KeepsColourings (η : Fin Δ.size → Fin Δ.size) : Prop :=
  ∀ C ∈ Δ.colourings, ∃ C' ∈ Δ.colourings, ∀ p x y, (p, η x, η y) ∈ C' ↔ (p, x, y) ∈ C

variable {Δ} {y : Fin Δ.size} {ω : Fin Δ.size → Fin Δ.size} {η : Perm (Fin Δ.size)}

theorem mem_colouring {p q : Δ.Pair} :
    (p, q) ∈ Δ.colouring y ω ↔ p.1 ∈ Δ.ends y ∧ p.2 ∈ Δ.ends y ∧ Δ.SameOrbit (ω p.1, ω p.2) q := by
  simp [colouring]

/-- The two structures are isomorphic exactly if some permutation of the ends keeps labels and colourings. -/
theorem exists_relation_iff : (∃ ψ : Perm Δ.Element, ∀ p t, Δ.Relation false p (ψ ∘ t) ↔ Δ.Relation true p t) ↔
    ∃ η : Perm (Fin Δ.size), (∀ x y, Δ.label false (η x, η y) = Δ.label true (x, y)) ∧ Δ.KeepsColourings η := by
  refine ⟨fun ⟨ψ, keeps⟩ => ?_, fun ⟨η, labels, colourings⟩ => ?_⟩
  · have triple (p : Δ.Pair) (x y : Fin Δ.size) (u : Δ.Element) :=
      keeps p fun i => if i = 0 then .inl x else if i = 1 then .inl y else u
    obtain ⟨η, eq⟩ := exists_perm_of_forall_exists (j := Sum.inl) Sum.inl_injective ψ.injective fun x =>
      let ⟨x', _, eq, _⟩ := (triple (x, x) x x (.inl x)).2 ⟨x, x, rfl, rfl, rfl⟩
      ⟨x', eq⟩
    refine ⟨η, fun x y => by simpa [Relation, eq] using triple (x, y) x y (.inl x), fun C mem => ?_⟩
    rcases e : ψ (.inr ⟨C, mem⟩) with x | C'
    · cases ψ.injective (e.trans (by simpa using (eq (η.symm x)).symm))
    · exact ⟨C'.1, C'.2, fun p x y => by simpa [Relation, eq, e] using triple p x y (.inr ⟨C, mem⟩)⟩
  · choose image mem moved using fun C : {C // C ∈ Δ.colourings} => colourings C.1 C.2
    have injective : Function.Injective fun C => (⟨image C, mem C⟩ : {C // C ∈ Δ.colourings}) := fun C C' e =>
      Subtype.ext <| Finset.ext fun (p, x, y) => by rw [← moved, ← moved C', Subtype.mk.inj e]
    refine ⟨.sumCongr η (.ofBijective _ injective.bijective_of_finite), fun p t => ?_⟩
    simp only [Relation, Function.comp_apply]
    obtain x | _ := t 0 <;> obtain y | _ := t 1 <;> obtain _ | C := t 2 <;> simp [labels, moved]

namespace Valid

variable (h : Δ.Valid)
include h

/-- The whole of a coset gives the same colouring, so every member of `Iso` gives one of the listed colourings. -/
theorem mem_colourings {C : Finset (Δ.Pair × Δ.Pair)} :
    C ∈ Δ.colourings ↔ ∃ y, Δ.type y = none ∧ ∃ ω, Δ.Iso y ω ∧ Δ.colouring y ω = C := by
  simp only [colourings, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map]
  refine exists_congr fun y => and_congr_right fun rigid => ⟨fun ⟨σ, mem, eq⟩ => ⟨σ, h.iso_of_mem rigid mem, eq⟩, ?_⟩
  rintro ⟨ω, iso, rfl⟩
  obtain ⟨σ, mem, t, eq⟩ := iso.coset rigid
  refine ⟨σ, mem, Finset.ext fun (p, q) => ?_⟩
  rw [mem_colouring, mem_colouring]
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  have turn {x} (hx : x ∈ Δ.ends y) := ((eq x hx).trans (h.map_iterate_ret (h.iso_of_mem rigid mem) hx t)).symm
  have same : Δ.SameOrbit (σ p.1, σ p.2) (ω p.1, ω p.2) := ⟨t, turn h₁, turn h₂⟩
  exact ⟨(h.sameOrbit_symm same).trans, same.trans⟩

/-- **Pseudo-Anosov pieces are described by pairs** (Section 3.2). A permutation of the ends takes colourings to
colourings if and only if it lies in `Iso` on every pseudo-Anosov piece. -/
theorem keepsColourings_iff : Δ.KeepsColourings η ↔ ∀ y, Δ.type y = none → Δ.Iso y η := by
  refine ⟨fun keeps y rigid => ?_, fun allowed C mem => ?_⟩
  · -- `η` takes the colouring of the identity to that of some `ω`.
    obtain ⟨_, mem, moved⟩ := keeps _ (h.mem_colourings.2 ⟨y, rigid, id, h.iso_id y, rfl⟩)
    obtain ⟨y', -, ω, iso, rfl⟩ := h.mem_colourings.1 mem
    have pairs {x z} (hx : x ∈ Δ.ends y) (hz : z ∈ Δ.ends y) :=
      mem_colouring.1 ((moved (x, z) x z).2 (mem_colouring.2 ⟨hx, hz, .refl _⟩))
    replace iso : Δ.Iso y ω := h.iso_of_piece_eq (pairs rfl rfl).1 iso
    -- So `η ω⁻¹` is a power of the first-return map on every pair, and hence on the whole piece.
    obtain ⟨ω', -, inverse⟩ := h.iso_inv iso
    obtain ⟨t, power⟩ := h.exists_iterate_ret (ω := η ∘ ω') iso.bijOn.mapsTo.image_subset <| by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
      simpa only [Function.comp_apply, inverse x hx, inverse z hz] using (pairs hx hz).2.2
    exact h.iso_congr (h.iso_comp iso (h.iso_iterate_ret _ t)) fun x hx =>
      (power _ ⟨x, hx, rfl⟩).trans (congrArg η (inverse x hx))
  · obtain ⟨y, rigid, ω, iso, rfl⟩ := h.mem_colourings.1 mem
    have next := allowed (ω y) ((iso.type y rfl).trans rigid)
    refine ⟨_, h.mem_colourings.2 ⟨y, rigid, _, h.iso_comp iso next, rfl⟩, fun p x z => ?_⟩
    rw [mem_colouring, mem_colouring]
    refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
    simp only [SameOrbit, Function.comp_apply, ← h.map_iterate_ret next (iso.bijOn.mapsTo h₁),
      ← h.map_iterate_ret next (iso.bijOn.mapsTo h₂), η.apply_eq_iff_eq]

/-- The two classes match if and only if the two structures are isomorphic. -/
theorem matches_iff_relation :
    Δ.Matches ↔ ∃ ψ : Perm Δ.Element, ∀ p t, Δ.Relation false p (ψ ∘ t) ↔ Δ.Relation true p t := by
  rw [h.matches_iff, exists_relation_iff]
  refine exists_congr fun η => ?_
  simp only [h.keepsColourings_iff, label, Prod.mk.injEq, decide_eq_decide]
  refine ⟨fun all => ⟨fun x y => ?_, fun y _ => (all y).2.iso⟩, fun ⟨labels, rigid⟩ x => ?_⟩
  · obtain ⟨first, act, opp, screw, iso⟩ := all x
    have bij := (all y).2.iso.bijOn
    refine ⟨by simp [first], by rw [← act, η.apply_eq_iff_eq], by rw [← opp, η.apply_eq_iff_eq],
      ⟨fun same => ?_, fun same => bij.mapsTo same⟩, screw, iso.type x rfl⟩
    obtain ⟨z, hz, eq⟩ := bij.surjOn same
    exact η.injective eq ▸ hz
  · -- A periodic piece allows all that the labels allow.
    choose first act opp piece screw type using labels
    replace act (x) := ((act x _).2 rfl).symm
    refine ⟨by have := first x x; grind, act x, ((opp x _).2 rfl).symm, screw x x,
      ⟨fun z => (piece z x).2, η.injective.injOn, fun z hz => ?_⟩, fun z _ => type z z,
      fun z _ => h.map_ret act piece z, fun none => (rigid x none).coset none⟩
    obtain ⟨z, rfl⟩ := η.surjective z
    exact ⟨z, (piece z x).1 hz, rfl⟩

end Valid

end Diagram

end MappingClasses
