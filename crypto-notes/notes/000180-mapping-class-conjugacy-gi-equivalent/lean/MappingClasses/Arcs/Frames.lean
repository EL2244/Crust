import MappingClasses.Arcs.Surgery
import MappingClasses.Cover.Recognition
import MappingClasses.Curves.Axes

/-!
# Every arc system lies in a triangulation

A *frame* of `T` is another triangulation of the same surface. It is given by a lift `φ` from some `T'` to `T`, and its
edges are the images under `φ` of the edges of the tessellation.

We show that a maximal arc system is the set of edges of a frame. Its lifts join all cusps, since otherwise a shortest
chord between two components could be added. Here we measure chords by their λ-lengths, so that Ptolemy's relation
applies. It follows that no arc is followed by itself around a region, and so every corner can be cut off. Hence all
regions are triangles.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The lifts of the edges of a frame. -/
def frameEdges (φ : Perm Cusp) : Set Chord := {a | Farey (φ⁻¹ a.1) (φ⁻¹ a.2)}

/-- The two cusps are joined by a path of chords of `E`. -/
def Joined (E : Set Chord) : Cusp → Cusp → Prop := Relation.ReflTransGen fun x y => (x, y) ∈ E

variable {T T' : Triangulation} {φ γ : Perm Cusp} {a : Chord} {A E : Set Chord} {p q r x y z : Cusp}

/-- The edges of a frame form an arc system. -/
theorem IsLift.isLiftedSystem (h : IsLift T' T φ) : T.IsLiftedSystem (frameEdges φ) where
  ne edge eq := Farey.ne edge (congrArg _ eq)
  swap_mem := Farey.symm
  apply_mem hγ edge := by simpa [frameEdges] using Farey.map edge (Triangulation.deck_le_modular (h.inv_conj_mem hγ))
  not_linked edge edge' linked := Farey.not_linked edge edge' (h.inv.linked_iff.2 linked)

/-- A chord that crosses no edge of a frame is one of its edges. -/
theorem IsLift.mem_frameEdges (h : IsLift T' T φ) (ne : x ≠ y) (misses : Misses (frameEdges φ) x y) :
    (x, y) ∈ frameEdges φ :=
  farey_of_forall_not_linked (φ⁻¹.injective.ne ne) fun u v edge linked =>
    misses (u := φ u) (v := φ v) (by simpa [frameEdges] using edge) (by simpa using h.linked_iff.2 linked)

/-! ## Systems that join all cusps -/

theorem Joined.single (h : (x, y) ∈ E) : Joined E x y := Relation.ReflTransGen.single h

theorem Joined.trans (h : Joined E x y) (h' : Joined E y z) : Joined E x z := Relation.ReflTransGen.trans h h'

theorem Joined.symm (h : Joined E x y) (hE : T.IsLiftedSystem E) : Joined E y x :=
  (@Relation.ReflTransGen.stdSymm _ _ ⟨fun _ _ => hE.swap_mem⟩).symm _ _ h

theorem Joined.deck (h : Joined E x y) (hE : T.IsLiftedSystem E) (hγ : γ ∈ T.deck) : Joined E (γ x) (γ y) :=
  Relation.ReflTransGen.lift γ (fun _ _ => hE.apply_mem hγ) _ _ h

namespace Triangulation

/-- Induction on the number of chords that lie between `x` and a fixed cusp `y`. -/
theorem IsLiftedSystem.induction_towards (h : T.IsLiftedSystem E) (y : Cusp) {P : Cusp → Prop}
    (last : ∀ x, Misses E x y → P x) (step : ∀ x b c, IsFirstCrossed E x y b c → P b → P x) (x : Cusp) : P x := by
  induction count : {w ∈ E | Linked x y w.1 w.2}.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases misses : Misses E x y
    · exact last x misses
    obtain ⟨b, c, first⟩ := h.exists_isFirstCrossed misses
    refine step x b c first (ih _ (count ▸ Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, ?_⟩, fun sub => ?_⟩
      (h.finite_linked x y)) b rfl)
    · by_picture [first.right, first.left, hw.2, h.not_linked (u := w.1) (v := w.2) first.mem hw.1]
    · by_picture [(@sub (b, c) ⟨first.mem, .inl ⟨first.right, first.left⟩⟩).2]

/-- If a system does not join all cusps, then it can be extended by an arc between two of its components. -/
theorem IsLiftedSystem.exists_insert_not_joined (h : T.IsLiftedSystem E) (apart : ¬ Joined E p q) :
    ∃ x y, ¬ Joined E x y ∧ T.IsArcSystem (insert (x, y) E) := by
  -- Some chord between two components crosses no chord of the system.
  have nonempty : {w : Chord | ¬ Joined E w.1 w.2 ∧ Misses E w.1 w.2}.Nonempty := by
    by_contra none
    have all {x y} (misses : Misses E x y) : Joined E x y := not_not.1 fun k => none ⟨(x, y), k, misses⟩
    exact apart (h.induction_towards q (P := (Joined E · q)) (fun _ => all)
      (fun _ _ _ first => (all first.misses_right).trans) p)
  obtain ⟨⟨x, y⟩, ⟨(apart : ¬ Joined E x y), (misses : Misses E x y)⟩, shortest⟩ :=
    (measure fun w : Chord => (Cusp.det w.1 w.2).natAbs).wf.has_min _ nonempty
  have ne : x ≠ y := fun eq => apart (eq ▸ .refl)
  refine ⟨x, y, apart, h.insert_of_misses ⟨ne, fun γ hγ (linked : Linked x y (γ x) (γ y)) => ?_⟩ misses⟩
  -- A shortest such chord is simple. Otherwise, by Ptolemy's theorem, one of any two opposite sides of the
  -- quadrilateral around a crossing would be shorter, and so would join two cusps of one component.
  have sides {u v} (linked : Linked x y u v) (misses' : Misses E u v) (same : |Cusp.det u v| = |Cusp.det x y|) :
      Joined E x u ∨ Joined E y v := by
    by_contra! neither
    have long {s t} (k : ¬ Joined E s t) (m : Misses E s t) : |Cusp.det x y| ≤ |Cusp.det s t| := by
      have : ¬ (Cusp.det s t).natAbs < (Cusp.det x y).natAbs := shortest (s, t) ⟨k, m⟩
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega
    have h₁ := long neither.1 fun mem => by by_picture [linked, misses mem, misses' mem]
    have h₂ := long neither.2 fun mem => by by_picture [linked, misses mem, misses' mem]
    have pos : 0 < |Cusp.det x v| * |Cusp.det y u| := by
      refine mul_pos (Cusp.abs_det_pos ?_) (Cusp.abs_det_pos ?_) <;> by_picture [linked]
    have := linked.ptolemy
    rw [same] at this
    linarith [mul_le_mul h₁ h₂ (abs_nonneg _) (abs_nonneg _)]
  have same : |Cusp.det (γ x) (γ y)| = |Cusp.det x y| := modular.abs_det_apply (deck_le_modular hγ) x y
  have apart' : ¬ Joined E (γ x) (γ y) := fun k => apart (by simpa using k.deck h (inv_mem hγ))
  rcases sides linked (Misses.deck misses h hγ) same with h₁ | h₁ <;>
    rcases sides linked.swap_right (Misses.symm (Misses.deck misses h hγ)) (by rwa [Cusp.abs_det_comm]) with h₂ | h₂
  exacts [apart' ((h₁.symm h).trans h₂), apart (h₁.trans (h₂.symm h)), apart (h₂.trans (h₁.symm h)),
    apart' ((h₂.symm h).trans h₁)]

/-- If a system joins all cusps, then the two sides of a corner are different oriented arcs, so its ear can be added. -/
theorem IsLiftedSystem.not_sameArc_of_joined (h : T.IsLiftedSystem E) (joined : ∀ x y, Joined E x y)
    (corner : IsCorner E p q r) : ¬ T.SameArc (p, q) (q, r) := by
  rintro ⟨γ, hγ, (hp : γ p = q), (hq : γ q = r)⟩
  have forward (z : Cusp) : Ccw q r (γ z) ↔ Ccw p q z := by rw [← ccw_apply_iff hγ (x := p), hp, hq]
  -- No path can leave the chain of translates of `p q` to the left. So every cusp lies on the chain or to its right.
  have right (z : Cusp) : ∃ k : ℤ, ¬ Ccw p q ((γ ^ k) z) := by
    induction joined p z with
    | refl => exact ⟨0, by simp⟩
    | @tail u v _ mem ih =>
      obtain ⟨k, hu⟩ := ih
      by_contra! left
      have mem := h.apply_mem (zpow_mem hγ k) mem
      have before : Ccw q r ((γ ^ k) v) := by simpa [zpow_add] using (forward _).2 (left (-1 + k))
      have after : Ccw p q (γ ((γ ^ k) v)) := by simpa [zpow_add] using left (1 + k)
      have now := left k
      generalize (γ ^ k) u = u, (γ ^ k) v = v at hu mem before after now
      have h₁ : u = q → ¬ Ccw r v p := fun eq => corner.empty (eq ▸ mem)
      have h₂ : u = p → ¬ Ccw r (γ v) p := fun eq => corner.empty (by simpa [eq, hp] using h.apply_mem hγ mem)
      by_picture [corner.ccw, now, before, hu, h.not_linked corner.first mem, h₁, h₂, after, (forward v).2 now]
  -- Then `γ` moves every cusp counterclockwise, as no deck transformation does.
  have moves (z : Cusp) : Ccw z (γ z) (γ (γ z)) := by
    obtain ⟨k, hz⟩ := right z
    have comm (w) : (γ ^ k) (γ w) = γ ((γ ^ k) w) := Perm.ext_iff.1 (Commute.zpow_self γ k).eq w
    rw [← ccw_apply_iff (zpow_mem hγ k), comm, comm, comm]
    generalize (γ ^ k) z = z at hz
    have h₁ := mt (forward z).1 hz
    have h₂ : ¬ Ccw r (γ r) (γ (γ z)) := by simpa only [hq] using mt (ccw_apply_iff hγ).1 h₁
    have next := corner.deck h hγ
    rw [hp, hq] at next
    have ends : (γ z = q ↔ z = p) ∧ (γ z = r ↔ z = q) ∧ (γ (γ z) = r ↔ z = p) ∧ (γ (γ z) = γ r ↔ z = q) := by
      simp [← hq, ← hp]
    by_picture [corner.ccw, next.ccw, h.not_linked corner.first next.second, hz, h₁, h₂, ends]
  obtain ⟨z, left⟩ := (isHyperbolic hγ fun z => (moves z).ne₁₂.symm).exists_left
  by_picture [show Ccw (γ z) z (γ⁻¹ z) from left, show Ccw (γ⁻¹ z) z (γ z) by simpa using moves (γ⁻¹ z)]

/-! ## Frames -/

/-- A non-empty system with a triangle on each side of each arc is a frame. -/
theorem IsLiftedSystem.exists_frame_eq (h : T.IsLiftedSystem E) (nonempty : E.Nonempty)
    (triangles : ∀ p q r, IsCorner E p q r → (p, r) ∈ E) : ∃ T' φ, IsLift T' T φ ∧ frameEdges φ = E := by
  obtain ⟨⟨p, q⟩, mem⟩ := nonempty
  have apex {p q} (mem : (p, q) ∈ E) : ∃ r, Ccw p q r ∧ (q, r) ∈ E ∧ (r, p) ∈ E :=
    (h.exists_isCorner mem).imp fun r corner => ⟨corner.ccw, corner.second, h.swap_mem (triangles _ _ _ corner)⟩
  have tessellation : IsTessellation fun x y => (x, y) ∈ E := ⟨h.swap_mem, h.not_linked, apex, h.finite_linked⟩
  obtain ⟨s, -, -, -, all⟩ := h.isArcSystem.exists_representatives
  obtain ⟨T', φ, lift, -, -, edges⟩ := tessellation.exists_isLift mem (fun _ hγ _ _ => h.apply_mem hγ)
    ⟨s, s.finite_toSet, fun x y mem => by
      obtain ⟨b, hb, same⟩ := all _ mem
      obtain ⟨γ, hγ, rfl⟩ := sameArc_iff.1 same
      exact ⟨γ, hγ, hb⟩⟩
  exact ⟨T', φ, lift, Set.ext fun a => by simp [frameEdges, ← edges]⟩

/-- **Every arc system is part of a frame.** -/
theorem IsArcSystem.exists_frame (h : T.IsArcSystem A) : ∃ T' φ, IsLift T' T φ ∧ A ⊆ frameEdges φ := by
  obtain ⟨E, ⟨lifted, sub⟩, largest⟩ := (measure fun E => T.size - T.arcCount E).wf.has_min
    {E | T.IsLiftedSystem E ∧ A ⊆ E} ⟨_, h.lifted, subset_arcs⟩
  have maximal {a : Chord} (k : T.IsArcSystem (insert a E)) : a ∈ E := by
    by_contra new
    have sub' : E ⊆ T.arcs (insert a E) := fun _ mem => subset_arcs (.inr mem)
    have le := k.lifted.isArcSystem.arcCount_le
    have lt := k.lifted.isArcSystem.arcCount_lt sub' (subset_arcs (.inl rfl))
      fun b hb same => new (lifted.mem_of_sameArc same hb)
    exact largest _ ⟨k.lifted, sub.trans sub'⟩ (show T.size - _ < T.size - _ by omega)
  have joined (p q : Cusp) : Joined E p q := not_not.1 fun apart =>
    let ⟨_, _, apart, system⟩ := lifted.exists_insert_not_joined apart
    apart (.single (maximal system))
  have nonempty : E.Nonempty := (Relation.ReflTransGen.cases_head (joined ⊤ 0)).elim (farey_base.ne · |>.elim)
    fun ⟨_, mem, _⟩ => ⟨_, mem⟩
  obtain ⟨T', φ, lift, rfl⟩ := lifted.exists_frame_eq nonempty fun p q r corner =>
    maximal (lifted.insert_ear corner (lifted.not_sameArc_of_joined joined corner))
  exact ⟨T', φ, lift, sub⟩

/-- Every simple arc is an edge of a frame. -/
theorem IsArc.exists_frame (h : T.IsArc a) : ∃ T' φ, IsLift T' T φ ∧ a ∈ frameEdges φ := by
  simpa using h.isArcSystem.exists_frame

end Triangulation

end MappingClasses
