import MappingClasses.Tracing.Exchange
import MappingClasses.Tracing.Positions
import MappingClasses.Compute.Chords
import MappingClasses.Compute.Lifts

/-!
# Following a strand

The normal coordinates of disjoint arcs or curves define an interval exchange, with an interval for each oriented edge
and two bands that leave it, one for each way to turn. The itinerary of a position is the sequence of turns that its
strand makes. So a strand can be followed through the Farey tessellation in polynomial time, until it ends or has gone
once around its curve (`follow_spec`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

open Strand

variable (T : Triangulation) (code : SystemCode)

/-- The normal coordinates of a family of strands. -/
def strandCode (F : Set (Cusp → ℤ)) : SystemCode :=
  List.ofFn fun e => ⟨(across F (T.liftEdge e).1 (T.liftEdge e).2).ncard⟩

/-- The number of strands that cross the edge `e`, which is the coordinate there. -/
def edgeLoad (e : Fin T.size) : ℕ := (code.getD e ⟨0⟩).val

/-- The number of strands in the corner on the left of the beginning of `e`. -/
def cornerLoad (e : Fin T.size) : ℕ :=
  min (min (T.edgeLoad code e) (T.edgeLoad code (T.next (T.next e))))
    ((T.edgeLoad code e + T.edgeLoad code (T.next (T.next e)) - T.edgeLoad code (T.next e)) / 2)

/-- The strands that cross `e` and then turn left (`true`) or right. -/
def band (e : Fin T.size) : Bool → Band Bool
  | true => ⟨e, 0, T.rev (T.next (T.next e)), 0, T.cornerLoad code e, true⟩
  | false => ⟨e, T.edgeLoad code e - T.cornerLoad code (T.next e), T.rev (T.next e),
      T.edgeLoad code (T.next e) - T.cornerLoad code (T.next e), T.cornerLoad code (T.next e), false⟩

/-- The interval exchange that is given by normal coordinates. -/
def bands : List (Band Bool) := (List.finRange T.size).flatMap fun e => [T.band code e true, T.band code e false]

/-- The edge that the `k`-th strand on `E` has reached when it ends or has closed up. -/
def follow (E : Chord) (k : ℕ) : Chord := walkWord E (canFind_itinerary.run (T.bands code, T.under E.1 E.2, ⟨k⟩))

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {code : A → SystemCode}

@[ptime] theorem btime_cornerLoad {d : ∀ a, Fin (T a).size} (hT : PTime e T) (hc : PTime e code) (hd : PTime e d) :
    BTime e fun a => (T a).cornerLoad (code a) (d a) := by
  unfold cornerLoad
  polytime

@[ptime] theorem ptime_follow {E : A → Chord} {k : A → ℕ} (hT : PTime e T) (hc : PTime e code) (hE : PTime e E)
    (hk : BTime e k) : PTime e fun a => (T a).follow (code a) (E a) (k a) := by
  have : PTime e fun a => (T a).bands (code a) := by polytime
  unfold follow
  polytime
end

variable {T code} {F : Set (Cusp → ℤ)} {s : Cusp → ℤ} {x y z : Cusp} {E : Chord} {e : Fin T.size} {w : List Bool}

theorem follow_apply {γ : Perm Cusp} (hγ : γ ∈ T.deck) (edge : Farey x y) (k : ℕ) :
    T.follow code (γ x, γ y) k = (γ (T.follow code (x, y) k).1, γ (T.follow code (x, y) k).2) := by
  rw [follow, follow, walkWord_eq (E := (x, y)) edge, walkWord_eq (E := (γ x, γ y)) (edge.map (deck_le_modular hγ)),
    under_apply hγ]
  exact walkEdge_map (E := (x, y)) (deck_le_modular hγ) edge _

theorem mem_bands {b : Band Bool} : b ∈ T.bands code ↔ ∃ e t, b = T.band code e t := by
  simp [bands, or_comm]

/-- The bands do not overlap, whatever the coordinates are. -/
theorem isExchange_bands : IsExchange (T.bands code) := by
  have fit (e : Fin T.size) : T.cornerLoad code e + T.cornerLoad code (T.next e) ≤ T.edgeLoad code e := by
    simp only [cornerLoad, T.next_next_next]
    omega
  intro b hb b' hb'
  obtain ⟨e, t, rfl⟩ := mem_bands.1 hb
  obtain ⟨e', t', rfl⟩ := mem_bands.1 hb'
  rintro _ _ _ _ ⟨k, lt, rfl, rfl⟩ ⟨k', lt', rfl, rfl⟩
  have := And.intro (And.intro (fit e) (fit (T.next e))) (And.intro (fit e') (fit (T.next e')))
  have three := T.next_next_next
  clear fit hb hb'
  cases t <;> cases t' <;>
    simp only [band, Prod.mk.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq] at lt lt' ⊢ <;>
    constructor <;> rintro ⟨rfl, _⟩ <;> (try simp only [three] at *) <;>
    first | exact ⟨trivial, by omega⟩ | exact ⟨rfl, by omega⟩ | omega

/-- The point of the interval exchange at which the strand `s` crosses the edge `E`. -/
def strandPoint (T : Triangulation) (F : Set (Cusp → ℤ)) (s : Cusp → ℤ) (E : Chord) : ℕ × ℕ :=
  (T.under E.1 E.2, position F s E.1 E.2)

namespace IsSideFamily

variable (h : T.IsSideFamily F)
include h

theorem edgeLoad_eq (edge : Farey x y) : T.edgeLoad (T.strandCode F) (T.under x y) = (across F x y).ncard := by
  obtain ⟨γ, hγ, hx, hy⟩ := (T.over_under edge).exists_deck (T.over_liftEdge _)
  simp [edgeLoad, strandCode, ← hx, ← hy, h.ncard_across_apply hγ]

theorem cornerLoad_eq (t : FareyTriangle x y z) : T.cornerLoad (T.strandCode F) (T.under x y) = corner F x y z := by
  rw [cornerLoad, ← under_next t, ← under_next t.rotate, h.edgeLoad_eq t.farey, h.edgeLoad_eq t.rotate.farey,
    h.edgeLoad_eq t.rotate.rotate.farey, h.corner_eq]

/-- The bands do what the strands do. -/
theorem takes_iff (edge : Farey E.1 E.2) (hs : s ∈ across F E.1 E.2) (t : Bool) (p : ℕ × ℕ) :
    (T.band (T.strandCode F) (T.under E.1 E.2) t).Takes (T.strandPoint F s E) p ↔
      s ∈ across F (turnEdge E t).1 (turnEdge E t).2 ∧ p = T.strandPoint F s (turnEdge E t) := by
  obtain ⟨x, y⟩ := E
  have triangle := edge.triangle
  dsimp only at *
  cases t <;> simp only [band, Band.Takes, strandPoint, turnEdge] <;> generalize apex x y = z at * <;>
    simp only [← under_next triangle, ← under_next triangle.rotate, ← under_rev triangle.rotate.farey,
      ← under_rev triangle.rotate.rotate.farey, h.edgeLoad_eq edge, h.edgeLoad_eq triangle.rotate.farey,
      h.cornerLoad_eq triangle, h.cornerLoad_eq triangle.rotate, Prod.mk.injEq, true_and]
  · have back := h.neg_mem_across.2 hs
    have iff := h.position_lt_corner_iff (z := z) back
    rw [show corner F y x z = corner F y z x from congrArg Set.ncard (Set.ext fun t => by simp only [across]; grind),
      Pi.neg_apply, neg_inj] at iff
    have total := h.position_add_position_neg hs
    have next (turns : s z = 1) := And.intro (h.position_turn (z := z) back (by simp [turns]))
      ((h.position_add_position_neg ⟨hs.1, turns, hs.2.2⟩).trans (h.ncard_across_comm z y))
    have := And.intro (h.ncard_across_eq x y z) (h.ncard_across_eq y z x)
    constructor
    · rintro ⟨k, lt, eq, rfl⟩
      have turns := iff.1 (by omega)
      exact ⟨⟨hs.1, turns, hs.2.2⟩, congrArg _ (by have := next turns; omega)⟩
    · rintro ⟨⟨-, turns, -⟩, rfl⟩
      have := And.intro (next turns) (iff.2 turns)
      exact ⟨corner F y z x - 1 - position F (-s) y x, by omega, by omega, congrArg _ (by omega)⟩
  · simp only [Nat.zero_add]
    constructor
    · rintro ⟨_, lt, rfl, rfl⟩
      have turns := (h.position_lt_corner_iff hs).1 lt
      exact ⟨⟨hs.1, hs.2.1, turns⟩, by rw [h.position_turn hs turns]⟩
    · rintro ⟨⟨-, -, turns⟩, rfl⟩
      exact ⟨_, (h.position_lt_corner_iff hs).2 turns, rfl, by rw [h.position_turn hs turns]⟩

/-- The turns of an itinerary lead along the strand, and do not come back to the same position before the end. -/
theorem of_travels (edge : Farey E.1 E.2) (hs : s ∈ across F E.1 E.2) {p : ℕ × ℕ}
    (travels : Travels (T.bands (T.strandCode F)) (T.strandPoint F s E) w p) :
    (s ∈ across F (walkEdge E w).1 (walkEdge E w).2 ∧ p = T.strandPoint F s (walkEdge E w)) ∧
      ∀ u, u <+: w → T.strandPoint F s (walkEdge E u) = T.strandPoint F s E → u = [] ∨ u = w := by
  induction travels with
  | nil => exact ⟨⟨hs, rfl⟩, fun u sub _ => .inl (List.prefix_nil.1 sub)⟩
  | @snoc w p q b _ fresh mem takes ih =>
    obtain ⟨⟨hw, rfl⟩, first⟩ := ih
    obtain ⟨e, t, rfl⟩ := mem_bands.1 mem
    obtain rfl : T.under (walkEdge E w).1 (walkEdge E w).2 = e := by
      obtain ⟨k, -, eq, -⟩ := takes
      cases t <;> exact Fin.ext (congrArg Prod.fst eq)
    rw [show (T.band _ _ t).letter = t by cases t <;> rfl, walkEdge_append]
    refine ⟨(h.takes_iff (farey_walkEdge edge w) hw t q).1 takes, fun u sub same => ?_⟩
    refine (List.prefix_concat_iff.1 sub).symm.imp_left fun sub => ?_
    obtain rfl | rfl := first u sub same
    exacts [rfl, fresh same]

/-- A strand is followed either to its end, or once around: up to the first deck transformation that preserves it. -/
theorem follow_spec (edge : Farey x y) (hs : s ∈ across F x y)
    (eq : T.follow (T.strandCode F) (x, y) (position F s x y) = E) :
    Farey E.1 E.2 ∧ Beyond x y E.1 E.2 ∧ (s (apex E.1 E.2) = 0 ∨ ∃ γ ∈ T.deck, s ∘ γ = s ∧ γ ≠ 1 ∧ E = (γ x, γ y) ∧
      ∀ δ ∈ T.deck, s ∘ δ = s → Beyond x y (δ x) (δ y) → Beyond (δ x) (δ y) (γ x) (γ y) → δ = 1 ∨ δ = γ) := by
  obtain ⟨p, travels, stop⟩ := canFind_itinerary.spec (T.bands (T.strandCode F), T.under x y, ⟨position F s x y⟩)
    isExchange_bands
  rw [follow, walkWord_eq (E := (x, y)) edge] at eq
  dsimp only at travels stop eq
  generalize Word.toList (β := Bool) _ = w at travels stop eq
  obtain ⟨⟨hw, rfl⟩, first⟩ := h.of_travels (E := (x, y)) edge hs travels
  have last := farey_walkEdge (E := (x, y)) edge w
  have beyond := beyond_walkEdge (E := (x, y)) edge w
  rw [eq] at hw stop last beyond
  refine ⟨last, beyond, stop.symm.imp (fun dead => ?_) fun ⟨same, ne⟩ => ?_⟩
  · have (t : Bool) (turns) := dead _ (mem_bands.2 ⟨_, t, rfl⟩) _ ((h.takes_iff last hw t _).2 ⟨turns, rfl⟩)
    exact ((h.range s hs.1 _).resolve_left fun right => this false ⟨hs.1, right, hw.2.2⟩).resolve_right
      fun left => this true ⟨hs.1, hw.2.1, left⟩
  obtain ⟨under, same⟩ := Prod.mk.inj same
  obtain ⟨γ, hγ, hx, hy⟩ := (T.over_under edge).exists_deck (Fin.ext under ▸ T.over_under last)
  obtain rfl : (γ x, γ y) = E := Prod.ext hx hy
  refine ⟨γ, hγ, h.position_injOn x y ((h.comp_mem_across hγ).2 hw) hs ((h.position_apply hγ).symm.trans same),
    fun one => ne (walkEdge_injective (E := (x, y)) edge (by simp [eq, one])), rfl, fun δ hδ keeps after before => ?_⟩
  have middle := edge.map (deck_le_modular hδ)
  obtain ⟨u, hu⟩ := exists_walkEdge (E := (x, y)) (F := (δ x, δ y)) edge middle after
  obtain ⟨v, hv⟩ := exists_walkEdge (E := (δ x, δ y)) (F := (γ x, γ y)) middle last before
  refine (first u ⟨v, walkEdge_injective (E := (x, y)) edge (by rw [walkEdge_append, hu, hv, eq])⟩
    (by simp only [hu, strandPoint, under_apply hδ, h.position_apply hδ, keeps])).imp ?_ ?_ <;> rintro rfl
  · exact eq_one_of_mem_deck hδ edge.ne (congrArg Prod.fst hu.symm) (congrArg Prod.snd hu.symm)
  · exact deck_ext hδ hγ edge.ne (congrArg Prod.fst (hu.symm.trans eq)) (congrArg Prod.snd (hu.symm.trans eq))

end IsSideFamily

end Triangulation

end MappingClasses
