import MappingClasses.Cutting.Main
import MappingClasses.Gluing.Main
import MappingClasses.Closed.Conjugates
import MappingClasses.Closed.Pieces.Main
import MappingClasses.Closed.Singular.Main
import MappingClasses.Closed.Periodic.Main
import MappingClasses.Closed.Pushing.Bridge

/-!
# From two classes to two dissections

All three parts of Theorem 1.1 begin alike. We read the two classes from their coordinates and cut them into pieces.
Then they are conjugate exactly if the pieces match. The only classes that do not fall into punctured pieces are the
periodic and pseudo-Anosov classes of closed surfaces, and for these we decide conjugacy outright (Section 8.5).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

/-- Comparing two classes gives an answer, or two dissections that remain to be matched. -/
abbrev Outcome : Type := Bool ⊕ Dissection × Dissection

/-- The outcome is equivalent to the proposition `conjugate`. The graph of the first class has at most `g` independent
cycles, and has none if the class is `whole`, that is, periodic or pseudo-Anosov. -/
def Outcome.Settles (conjugate : Prop) (g : ℕ) (whole : Prop) : Outcome → Prop
  | .inl answer => answer ↔ conjugate
  | .inr (D, D') =>
    (conjugate ↔ D.Matches D') ∧ D.IsCanonical g ∧ (whole → D.IsCanonical 0) ∧ ∃ g', D'.IsCanonical g'

theorem Outcome.Settles.mono {p q whole whole' : Prop} {g : ℕ} {outcome : Outcome} (h : outcome.Settles p g whole)
    (iff : p ↔ q) (imp : whole' → whole) : outcome.Settles q g whole' := by
  obtain _ | _ := outcome
  exacts [Iff.trans h iff, ⟨iff.symm.trans h.1, h.2.1, h.2.2.1 ∘ imp, h.2.2.2⟩]

/-- If nothing has been cut, then no two ends are joined. -/
theorem Dissection.Dissects.opp_eq_self {D : Dissection} {T : Triangulation} {f : Perm Cusp} {c}
    (h : D.Dissects T ∅ f c) (x : Fin D.ends) : D.opp x = x := by
  obtain ⟨p, fibre⟩ | ⟨_, none, _⟩ := (h.isPiece (D.pieceOf x)).fibre (D.cusp x)
  exacts [(h.of_cusp x p fibre).1, none.elim]

/-- On punctured surfaces we dissect both classes, and Lemma 7.7 does the rest. -/
def comparePunctured (T : Triangulation) (f : Lift) (T' : Triangulation) (f' : Lift) : Outcome :=
  .inr (canFind_dissection.run (T, f), canFind_dissection.run (T', f'))

/-- On closed surfaces we first find the types of the classes. -/
def compareClosed (T : Triangulation) (f : Lift) (T' : Triangulation) (f' : Lift) : Outcome :=
  if canFind_closedPeriodic.run (T, f) then .inl (canFind_closedConjugates_of_periodic.run (T, f, T', f'))
  else if canFind_closedPeriodic.run (T', f') then .inl false
  else match canFind_closedReducing.run (T, f), canFind_closedReducing.run (T', f') with
    | none, _ => .inl (canFind_closedConjugators.run (T, f, T', f') ≠ [])
    | some _, none => .inl false
    | some γ, some γ' => .inr (canFind_closedDissections.run ((T, f, γ), (T', f', γ')))

/-- The comparison of two classes that are given by their coordinates. -/
def compareInputs : Input × Input → Outcome
  | ((T, closed, code), (T', closed', code')) =>
    if closed ≠ closed' then .inl false
    else if closed then compareClosed T (traceClass T T code) T' (traceClass T' T' code')
    else comparePunctured T (traceClass T T code) T' (traceClass T' T' code')

@[polytime] theorem polyTime_compareInputs : PolyTime compareInputs := by polytime

section
variable {T T' : Triangulation} {f f' : Lift} (hf : IsLift T T f.1) (hf' : IsLift T' T' f'.1)
include hf hf'

theorem comparePunctured_settles : (comparePunctured T f T' f').Settles (∃ ψ, Conjugates T T' ψ f.1 f'.1) T.genus
    (T.IsPeriodic f.1 ∨ T.IsPseudoAnosov f.1) := by
  obtain ⟨c, h⟩ := canFind_dissection.spec (T, f) hf
  obtain ⟨c', h'⟩ := canFind_dissection.spec (T', f') hf'
  refine ⟨exists_conjugates_iff_matches h h', h.isCanonical, fun whole => ⟨h.valid, h.isCanonical.types, ?_⟩, _,
    h'.isCanonical⟩
  have := h.valid.count_pos
  rw [(Triangulation.crs_eq_empty_iff hf).2 whole] at h
  rw [Finset.filter_false_of_mem fun x _ => not_not.2 (h.opp_eq_self x), Finset.card_empty]
  omega

theorem compareClosed_settles [closed : T.IsClosed] [closed' : T'.IsClosed] :
    (compareClosed T f T' f').Settles (∃ ψ, ClosedConjugates T T' ψ f.1 f'.1) T.genus
      (T.ClosedPeriodic f.1 ∨ T.ClosedPseudoAnosov f.1) := by
  have test := canFind_closedPeriodic.spec (T, f) ⟨closed, hf⟩
  have test' := canFind_closedPeriodic.spec (T', f') ⟨closed', hf'⟩
  unfold compareClosed
  split_ifs with periodic periodic'
  · exact canFind_closedConjugates_of_periodic.spec (T, f, T', f') ⟨closed, closed', hf, hf', test.1 periodic⟩
  · exact iff_of_false nofun fun ⟨_, h⟩ => periodic (test.2 ((h.symm hf hf').closedPeriodic hf' hf (test'.1 periodic')))
  obtain ⟨reduces, rigid⟩ := canFind_closedReducing.spec (T, f) ⟨closed, hf, mt test.2 periodic⟩
  obtain ⟨reduces', rigid'⟩ := canFind_closedReducing.spec (T', f') ⟨closed', hf', mt test'.2 periodic'⟩
  split
  next none =>
    obtain ⟨sound, complete⟩ := canFind_closedConjugators.spec (T, f, T', f') ⟨closed, hf, hf', rigid none⟩
    refine decide_eq_true_iff.trans ⟨fun ne => ⟨_, sound _ (List.head_mem ne)⟩, fun ⟨ψ, h⟩ => ?_⟩
    exact List.ne_nil_of_mem (complete ψ h).choose_spec.1
  next γ some none' =>
    exact iff_of_false nofun fun ⟨_, h⟩ =>
      (h.symm hf hf').not_closedFiniteOrbit hf' hf (rigid' none') _ (reduces γ some).finite
  next γ γ' some some' =>
    have h := reduces γ some
    obtain ⟨canonical, canonical', iff⟩ := canFind_closedDissections.spec ((T, f, γ), T', f', γ') ⟨h, reduces' γ' some'⟩
    exact ⟨iff, canonical, fun whole => (whole.elim h.infinite fun rigid => rigid.2 _ h.finite).elim, _, canonical'⟩

end

/-- The lift that is read from the coordinates of a class represents that class. -/
theorem MappingClass.exists_traced (f : MappingClass) : ∃ g : Lift,
    traceClass f.S.T f.S.T (classCode f.S.T f.S.T f.lift) = g ∧ IsLift f.S.T f.S.T g.1 ∧
      g.1 * f.lift⁻¹ ∈ f.S.T.deck ∧ f.lift * g.1⁻¹ ∈ f.S.T.deck :=
  let ⟨δ, mem, eq⟩ := f.isLift.traceClass_eq
  ⟨_, rfl, eq ▸ f.isLift.deck_mul mem, by simpa [eq] using mem, by simpa [eq] using mem⟩

/-- The comparison is correct. -/
theorem compareInputs_settles (f f' : MappingClass) :
    (compareInputs (f.input, f'.input)).Settles (Conjugate f f') f.S.T.genus (f.IsPeriodic ∨ f.IsPseudoAnosov) := by
  obtain ⟨g, eq, hg, there, back⟩ := f.exists_traced
  obtain ⟨g', eq', hg', there', back'⟩ := f'.exists_traced
  simp only [compareInputs, MappingClass.input, eq, eq']
  split_ifs with different closed
  · exact iff_of_false nofun fun h => different h.1
  · have same := not_not.1 different
    have := f.S.isClosed closed
    have := f'.S.isClosed (same ▸ closed)
    refine (compareClosed_settles hg hg').mono ?_ ?_
    · simp only [Conjugate, and_iff_right same, MappingClass.isConjugator_iff_closed (same ▸ closed)]
      exact exists_congr fun _ => ⟨(·.congr hg hg' back back'), (·.congr f.isLift f'.isLift there there')⟩
    · rw [f.isPeriodic_iff_closed closed, f.isPseudoAnosov_iff_closed closed]
      simp only [ClosedPseudoAnosov, ClosedPeriodic, ClosedFiniteOrbit, (act_eq_act_iff hg f.isLift).2 there, imp_self]
  · have same := not_not.1 different
    have punctured := Bool.eq_false_iff.2 closed
    refine (comparePunctured_settles hg hg').mono ?_ ?_
    · simp only [Conjugate, and_iff_right same, isConjugator_of_punctured (same ▸ punctured)]
      exact exists_congr fun _ => ⟨(·.congr back back'), (·.congr there there')⟩
    · have equal : Conjugates f.S.T f.S.T 1 f.lift g.1 := ⟨.one _, by simpa using back⟩
      rw [f.isPeriodic_of_punctured punctured, f.isPseudoAnosov_of_punctured punctured]
      exact .imp (equal.isPeriodic_iff f.isLift).2 (·.conj f.isLift equal)

end MappingClasses
