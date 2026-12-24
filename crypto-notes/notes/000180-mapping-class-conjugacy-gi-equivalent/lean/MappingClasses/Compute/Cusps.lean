import MappingClasses.Compute.Transversal
import MappingClasses.Compute.Triangulations
import MappingClasses.Cover.Loops

/-!
# Computing in the cover of a surface

The edge of the surface under an edge of the tessellation is found by running the triangulation, as an automaton, along
a compressed word. Conversely, a search finds a short word that leads to each edge.

With this we find the puncture under a cusp, and decide whether two chords are lifts of the same arc.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Compressed

/-- What the two generators of the modular group do to the oriented edges of a surface. -/
def Compressed.move (T : Triangulation) (i : Fin T.size) (g : Bool) : Fin T.size := if g then T.rev i else T.next i

theorem Compressed.under_mul_generator (T : Triangulation) {γ : Perm Cusp} (h : γ ∈ modular) (g : Bool) :
    T.under ((γ * generator g) ⊤) ((γ * generator g) 0) = move T (T.under (γ ⊤) (γ 0)) g := by
  cases g
  · simpa [generator, move] using T.under_next (fareyTriangle_base.map h)
  · simpa [generator, move] using T.under_rev (farey_base.map h)

/-- If each generator changes a state as an automaton does, then so does each word. -/
theorem Compressed.foldl_spell {σ : Type} {state : Perm Cusp → σ} {step : σ → Bool → σ}
    (h : ∀ γ ∈ modular, ∀ g, state (γ * generator g) = step (state γ) g) {γ : Perm Cusp} (hγ : γ ∈ modular)
    (l : List Bool) : state (γ * spell l) = l.foldl step (state γ) := by
  induction l generalizing γ with
  | nil => rfl
  | cons g l ih => rw [spell_cons, ← mul_assoc, ih (mul_mem hγ (generator_mem g)), h γ hγ, List.foldl_cons]

/-- Two Farey edges over the same edge of the surface differ by a deck transformation. -/
theorem Triangulation.colors (T : Triangulation) : Colors T.deck T.size fun E => (T.under E.1 E.2).val :=
  ⟨fun _ => Fin.is_lt _, fun γ hγ δ hδ eq =>
    (T.mem_deck_iff (farey_base.map hδ)).2 ⟨mul_mem hγ (inv_mem hδ), by simpa using Fin.ext eq⟩⟩

variable {A : Type} {e : A → Tree} {T : A → Triangulation} {x y z : A → Cusp}

/-- The edge of the surface under a Farey edge can be found. -/
@[ptime] theorem ptime_under (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => (T a).under (x a) (y a) := by
  obtain ⟨w, hw, eq⟩ := Spelled.ofEdge hx hy
  refine .congr (f := fun a => (w a).foldl (move (T a)) ⟨0, (T a).size_pos⟩) (by polytime) fun a => ?_
  have := foldl_spell (state := fun γ => (T a).under (γ ⊤) (γ 0)) (fun _ => under_mul_generator _) (one_mem _)
    (w a).toList
  simp only [one_mul, Perm.one_apply, Triangulation.under_base, ← eq] at this
  refine .trans ?_ this
  by_cases h : Farey (x a) (y a)
  · rw [h.ofEdge_top, h.ofEdge_zero]
  · rw [ofEdge, dite_eq_right h, Triangulation.under_of_not_farey h]
    exact Triangulation.under_base.symm

@[ptime] theorem pdec_over {i : ∀ a, Fin (T a).size} (hT : PTime e T) (hx : PTime e x) (hy : PTime e y)
    (hi : PTime e i) : PDec e fun a => (T a).Over (x a) (y a) (i a) :=
  ((pdec_farey hx hy).and (.eq (ptime_under hT hx hy) hi)).congr fun _ => Triangulation.over_iff

/-- The puncture under a cusp can be found. -/
@[ptime] theorem ptime_puncture (hT : PTime e T) (hx : PTime e x) : PTime e fun a => (T a).puncture (x a) := by
  obtain ⟨i, hi, cycle⟩ : ∃ i : ∀ a, Fin (T a).size, PTime e i ∧
      ∀ a j, (∃ y, (T a).Over (x a) y j) ↔ ((T a).next * (T a).rev).SameCycle (i a) j := by
    obtain ⟨γ, hγ, top⟩ := exists_spelled hx
    exact ⟨_, ptime_under hT hx (hγ.apply (.const 0)), fun a _ =>
      ((T a).over_under (top a ▸ farey_base.map (hγ.mem a))).exists_over_iff⟩
  refine .of_pdec_le (.congr (p := fun p => ∃ j, ((T p.1).next * (T p.1).rev).SameCycle (i p.1) j ∧ j.val ≤ p.2)
    (by polytime) fun ⟨a, n⟩ => ?_) (PBound.of_le (n := fun a => (T a).size) (by polytime)
      fun a => ((T a).puncture_lt _).le)
  obtain ⟨⟨y, j, lies, eq⟩, least⟩ := (T a).isLeast_puncture (x a)
  simp only [← cycle]
  exact ⟨fun le => ⟨j, ⟨y, lies⟩, eq ▸ le⟩, fun ⟨j, ⟨y, lies⟩, le⟩ => (least ⟨y, j, lies, rfl⟩).trans le⟩

theorem Compressed.Spelled.pdec_mem_deck {γ : A → Perm Cusp} (hT : PTime e T) (hγ : Spelled e γ) :
    PDec e fun a => γ a ∈ (T a).deck :=
  .congr (by polytime [Spelled.apply]) fun a => ((T a).mem_deck_iff farey_base).trans (and_iff_right (hγ.mem a))

/-- At most one member of the modular group takes one arc to another, so we test whether it is a deck transformation. -/
@[ptime] theorem pdec_sameArc {c d : A → Chord} (hT : PTime e T) (hc : PTime e c) (hd : PTime e d) :
    PDec e fun a => (T a).SameArc (c a) (d a) := by
  refine .congr (p := fun a =>
    if (c a).1 = (c a).2 then (d a).1 = (d a).2 ∧ (T a).puncture (c a).1 = (T a).puncture (d a).1
    else carry (c a) (d a) ∈ (T a).deck ∧ carry (c a) (d a) (c a).1 = (d a).1 ∧ carry (c a) (d a) (c a).2 = (d a).2)
    (by polytime [Spelled.apply, Spelled.pdec_mem_deck]) fun a => ?_
  split
  next h =>
    rw [Triangulation.puncture_eq_iff, Triangulation.SameArc, h]
    exact ⟨fun ⟨γ, hγ, h₁, h₂⟩ => ⟨h₁.symm.trans h₂, γ, hγ, h₁⟩, fun ⟨eq, γ, hγ, h₁⟩ => ⟨γ, hγ, h₁, h₁.trans eq⟩⟩
  next h =>
    refine ⟨fun ⟨γ, hγ, h₁, h₂⟩ => ?_, fun h => ⟨_, h⟩⟩
    rw [carry_eq (Triangulation.deck_le_modular hγ) h h₁ h₂]
    exact ⟨hγ, h₁, h₂⟩

/-- Over every oriented edge one can find an edge of the Farey tessellation. -/
theorem canFind_edge : CanFind (fun p : Triangulation × ℕ => p.2 < p.1.size)
    fun p (c : Chord) => ∀ h, p.1.Over c.1 c.2 ⟨p.2, h⟩ := by
  let c (T : Triangulation) (u : List Bool) : ℕ := (T.under (spell u ⊤) (spell u 0)).val
  refine ⟨fun p => edgeOf (spell ((([] :: transversal (fun u v => c p.1 u = c p.1 v) p.1.size).find?
    fun u => c p.1 u = p.2).getD [])), by polytime [Spelled.apply], fun ⟨T, i⟩ _ lt => ?_⟩
  obtain ⟨x, y, lies⟩ := T.exists_over ⟨i, lt⟩
  obtain ⟨u, listed, mem⟩ := exists_representative (fresh_transversal (c := c T) (fun _ => Fin.is_lt _) fun _ _ => id)
    (fun u v => T.colors.mem _ (spell_mem u) _ (spell_mem v)) (ofEdge_mem x y)
  have found : c T u = i := by
    simp [c, ← T.under_apply mem (spell u ⊤), lies.farey.ofEdge_top, lies.farey.ofEdge_zero, lies.under_eq]
  dsimp only
  cases h : List.find? _ _ with
  | none => exact absurd (decide_eq_true found) (List.find?_eq_none.1 h u listed)
  | some v => exact T.over_iff.2 ⟨farey_base.map (spell_mem _), Fin.ext (by simpa using List.find?_some h)⟩

/-- An edge of the Farey tessellation that lies over the oriented edge `i`. Unlike `liftEdge`, it can be computed. -/
def Triangulation.edge (T : Triangulation) (i : ℕ) : Chord := canFind_edge.run (T, i)

theorem Triangulation.over_edge (T : Triangulation) (i : Fin T.size) : T.Over (T.edge i).1 (T.edge i).2 i :=
  canFind_edge.spec (T, i) i.2 i.2

/-- One lift of each oriented edge. -/
def Triangulation.edges (T : Triangulation) : List Chord := (List.range T.size).map T.edge

end MappingClasses
