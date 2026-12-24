import MappingClasses.Tracing.Ends
import MappingClasses.Tracing.Count
import MappingClasses.Tracing.Small
import MappingClasses.Arcs.Coordinates

/-!
# Arcs and their coordinates

One can pass in polynomial time from a simple arc, given by two cusps, to its normal coordinates, and back. Going there
and back *tidies* the arc: it gives a standard lift, whose code is short if the weight of the arc has few digits. This
is the convention, at the end of Section 6.4, of storing intermediate results by their coordinates, after which only
their weights have to be bounded.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {A : Type} {e : A → Tree}

namespace Triangulation

section
variable {T : Triangulation} {a b : Cusp} {d : Fin T.size}

private theorem begins_iff : T.Begins a b d ↔ a ≠ b ∧ T.Over a (cornerOf a b) d :=
  ⟨fun ⟨_, _, lies, t, inside⟩ => ⟨by by_picture [t.ccw, inside], t.cornerOf_eq inside ▸ lies⟩,
    fun ⟨ne, lies⟩ => ⟨_, _, lies, lies.farey.triangle, (cornerOf_spec ne).2⟩⟩

/-- If the two ends lie in one corner, then the deck transformation that shows this takes one first edge to the
other. -/
private theorem endsNearer_iff : T.EndsNearer a b d ↔ T.Over a (cornerOf a b) d ∧ T.Over b (cornerOf b a) d ∧
    Ccw (cornerOf a b) b (apex a (cornerOf a b)) ∧
    Ccw (cornerOf a b) (carry (b, cornerOf b a) (a, cornerOf a b) a) b := by
  constructor
  · rintro ⟨y, z, lies, t, inside, γ, hγ, back, nearer⟩
    have corner : γ (cornerOf b a) = y := by
      rw [← modular.cornerOf_apply (deck_le_modular hγ), back, t.cornerOf_eq (.inr (nearer.trans inside))]
    have ne : b ≠ a := by by_picture [t.ccw, inside]
    rw [t.cornerOf_eq (.inr inside), carry_eq (deck_le_modular hγ) (cornerOf_spec ne).1.ne back corner]
    refine ⟨lies, ?_, t.apex_eq ▸ inside, nearer⟩
    have : T.Over (γ b) (γ (cornerOf b a)) d := by rwa [back, corner]
    simpa using this.map (inv_mem hγ)
  · rintro ⟨lies, lies', inside, nearer⟩
    obtain ⟨γ, hγ, back, corner⟩ := lies'.exists_deck lies
    rw [carry_eq (deck_le_modular hγ) lies'.farey.ne back corner] at nearer
    exact ⟨_, _, lies, lies.farey.triangle, inside, γ, hγ, back, nearer⟩
end

/-- The coordinates of an arc, simple or not, can be computed. -/
@[ptime] theorem ptime_arcCode {T : A → Triangulation} {a b : A → Cusp} (hT : PTime e T) (ha : PTime e a)
    (hb : PTime e b) : PTime e fun i => (T i).arcCode (a i) (b i) := by
  have : PDec (Complexity.ext e fun i => Fin (T i).size) fun p => (T p.1).Begins (a p.1) (b p.1) p.2 := by
    simp only [begins_iff]
    polytime
  have : PDec (Complexity.ext e fun i => Fin (T i).size) fun p => (T p.1).EndsNearer (a p.1) (b p.1) p.2 := by
    simp only [endsNearer_iff]
    polytime
  unfold arcCode
  polytime

/-- **Tracing.** A simple arc can be found from its coordinates. -/
theorem exists_traceArc : ∃ trace : Triangulation × ArcCode → Chord, PolyTime trace ∧
    ∀ (T : Triangulation) a, T.IsArc a → T.SameArc a (trace (T, T.arcCode a.1 a.2)) := by
  refine ⟨fun (T, code) => ((T.arcCandidates (code.map (·.1))).find? fun c => T.arcCode c.1 c.2 = code).getD (⊤, 0),
    by polytime, fun T a arc => ?_⟩
  obtain ⟨simple, c, mem, same⟩ := arc.arcCandidates_spec (code := (T.arcCode a.1 a.2).map (·.1)) List.map_ofFn
  dsimp only
  cases found : List.find? _ (T.arcCandidates _) with
  | none => exact (List.find?_eq_none.1 found c mem (decide_eq_true same.arcCode_eq.symm)).elim
  | some b =>
    exact (arcCode_eq_iff arc (simple b (List.mem_of_find?_eq_some found))).1
      (of_decide_eq_true (List.find?_some found :)).symm

variable (T : Triangulation) {a b : Chord}

/-- The simple arc with the given coordinates. -/
@[irreducible] def traceArc (code : ArcCode) : Chord := exists_traceArc.choose (T, code)

/-- Another lift of the same simple arc. It is computed from the coordinates alone, so its code is short however `a` was
obtained. -/
def tidyArc (a : Chord) : Chord := T.traceArc (T.arcCode a.1 a.2)

variable {T}

@[ptime] theorem ptime_traceArc {T : A → Triangulation} {code : A → ArcCode} (hT : PTime e T) (hc : PTime e code) :
    PTime e fun i => (T i).traceArc (code i) := by
  unfold traceArc
  exact exists_traceArc.choose_spec.1.call (by polytime)

@[ptime] theorem ptime_tidyArc {T : A → Triangulation} {a : A → Chord} (hT : PTime e T) (ha : PTime e a) :
    PTime e fun i => (T i).tidyArc (a i) := by
  unfold tidyArc
  polytime

/-- Tidying does not change the arc. -/
theorem IsArc.sameArc_tidyArc (h : T.IsArc a) : T.SameArc a (T.tidyArc a) := by
  unfold tidyArc traceArc
  exact exists_traceArc.choose_spec.2 T a h

/-- All lifts of an arc are tidied to the same one. -/
theorem SameArc.tidyArc_eq (h : T.SameArc a b) : T.tidyArc a = T.tidyArc b := congrArg T.traceArc h.arcCode_eq

theorem smallIf_arcCode {m H : A → ℕ} (hm : PBound e m) (hH : PBound e H) : SmallIf e fun i (code : ArcCode) =>
    ∃ (T : Triangulation) (x y : Cusp), T.size ≤ m i ∧ weight x y < 2 ^ H i ∧ code = T.arcCode x y := by
  refine (((SmallIf.lt_two_pow (hH.add (.const 1))).prod
    (.of_bounded (P := fun _ _ => True) (.const (Bool × Bool)))).list hm).mono ?_
  rintro i _ ⟨T, x, y, size, lt, rfl⟩
  refine ⟨by simpa [arcCode] using size, fun _ mem => ?_⟩
  obtain ⟨d, rfl⟩ := List.mem_ofFn.1 mem
  have := (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ d)).trans_eq (T.sum_crossings x y)
  exact ⟨by dsimp only; omega, trivial⟩

private theorem smallIf_tidyArc_of_size_le {m H : A → ℕ} (hm : PBound e m) (hH : PBound e H) :
    SmallIf e fun i (b : Chord) =>
      ∃ (T : Triangulation) (a : Chord), T.size ≤ m i ∧ weight a.1 a.2 < 2 ^ H i ∧ b = T.tidyArc a :=
  (smallIf_image ((smallIf_size_le hm).prod (smallIf_arcCode hm hH)) (f := fun p => p.1.traceArc p.2)
    (by polytime)).mono fun _ _ ⟨T, a, size, lt, eq⟩ => ⟨(T, _), ⟨size, T, a.1, a.2, size, lt, rfl⟩, eq⟩

/-- A tidied arc has a code of length polynomial in the size of the surface and the logarithm of its weight. -/
theorem smallIf_tidyArc {T : A → Triangulation} {H : A → ℕ} (hT : PTime e T) (hH : PBound e H) :
    SmallIf e fun i (b : Chord) => ∃ a : Chord, weight a.1 a.2 < 2 ^ H i ∧ b = (T i).tidyArc a :=
  (smallIf_tidyArc_of_size_le (m := fun i => (T i).size) (PTime.pbound (by polytime)) hH).mono
    fun i _ ⟨a, h⟩ => ⟨T i, a, le_rfl, h⟩

/-- The same bound, written out. -/
theorem exists_codeLength_tidyArc_le : ∃ c, ∀ (T : Triangulation) (a : Chord) (H : ℕ), weight a.1 a.2 < 2 ^ H →
    codeLength (T.tidyArc a) ≤ (T.size + H + 2) ^ c :=
  (exists_exponent_of_smallIf (smallIf_tidyArc_of_size_le pbound_unary pbound_unary)).imp fun _ le T a _ lt =>
    le _ _ ⟨T, a, Nat.le_add_right .., lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)), rfl⟩

end Triangulation

end MappingClasses
