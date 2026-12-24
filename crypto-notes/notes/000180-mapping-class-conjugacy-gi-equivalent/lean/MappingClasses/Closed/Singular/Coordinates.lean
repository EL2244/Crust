import MappingClasses.Closed.Singular.Main
import MappingClasses.Closed.Conjugates
import MappingClasses.Closed.Periodic.Periodicity
import MappingClasses.Closed.Periodic.Shorten
import MappingClasses.Closed.Pushing.Bridge
import MappingClasses.Tracing.Classes
import MappingClasses.Tracing.Curves
import MappingClasses.Statements

/-!
# Theorem 4.1, in coordinates

This file brings the algorithms of `Closed/Singular/Main` into the form of `Statements`. We read the classes from their
coordinates, run the algorithms, and write down the coordinates of the results. For part (a) we first test whether the
class is periodic, and finish with the step from one curve to the canonical system (`Closed/Pieces/FindCanonical`).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

/-- The lift that is read from the coordinates of a class acts on the circle as that class does. -/
theorem IsLift.act_traceClass {T : Triangulation} [T.IsClosed] {f : Perm Cusp} (hf : IsLift T T f) :
    IsLift T T (traceClass T T (classCode T T f)).1 ∧ T.act (traceClass T T (classCode T T f)).1 = T.act f := by
  obtain ⟨δ, hδ, eq⟩ := hf.traceClass_eq
  rw [eq]
  exact ⟨hf.deck_mul hδ, act_deck_mul hδ hf⟩

/-- Under a periodic class every curve has a finite orbit, so none is canonical. -/
theorem Triangulation.ClosedPeriodic.closedCrs_eq_empty {T : Triangulation} [T.IsClosed] {f : Perm Cusp}
    (h : T.ClosedPeriodic f) : T.closedCrs f = ∅ := Set.eq_empty_of_forall_notMem fun x canonical => by
  obtain ⟨_, -, pos⟩ := Lines.exists_probe_inter_pos x
  obtain ⟨-, y, hy, -⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  exact canonical.2 y (h.imp fun _ h => ⟨h.1, _, h.2, rfl⟩) (.inl hy.2)

/-- One can decide whether a class is periodic and whether it is pseudo-Anosov, and find its canonical curves. -/
theorem canFind_closedDecomposition :
    CanFind (fun ((T, f) : Triangulation × Lift) => T.IsClosed ∧ IsLift T T f.1)
      fun (T, f) (out : Bool × Bool × List Lift) =>
        (out.1 ↔ T.ClosedPeriodic f.1) ∧ (out.2.1 ↔ T.ClosedPseudoAnosov f.1) ∧
        T.IsCurveSystem (T.curves out.2.2) ∧ T.axis '' T.curves out.2.2 = T.closedCrs f.1 ∧
        ∀ γ ∈ T.curves out.2.2, ∀ β ∈ T.curves out.2.2, (T.axis γ).SameCurve (T.axis β) → T.SameCurve γ β := by
  refine ⟨fun (T, f) => if canFind_closedPeriodic.run (T, f) then (true, false, []) else
    match canFind_closedReducing.run (T, f) with
    | none => (false, true, [])
    | some γ => (false, false, canFind_closedCrs.run (T, f, γ)), by polytime, fun (T, f) ⟨closed, hf⟩ => ?_⟩
  have test := canFind_closedPeriodic.spec (T, f) ⟨closed, hf⟩
  dsimp only at test ⊢
  by_cases periodic : T.ClosedPeriodic f.1
  · rw [ite_eq_left (test.2 periodic)]
    simp [periodic, ClosedPseudoAnosov, isCurveSystem_empty, periodic.closedCrs_eq_empty]
  rw [ite_eq_right (mt test.1 periodic)]
  obtain ⟨reduces, pA⟩ := canFind_closedReducing.spec (T, f) ⟨closed, hf, periodic⟩
  split
  next none => simp [periodic, pA none, isCurveSystem_empty, closedCrs, (pA none).2]
  next γ found =>
    exact ⟨by simpa using periodic, iff_of_false nofun fun pA => pA.2 _ (reduces γ found).finite,
      canFind_closedCrs.spec (T, f, γ) (reduces γ found)⟩

/-- **Theorem 4.1(a).** The type and the canonical reduction system can be found in polynomial time. -/
theorem decomposing_closed : Decomposing true := by
  have find := canFind_closedDecomposition
  refine ⟨fun (T, _, code) => let out := find.run (T, traceClass T T code)
    (out.1, out.2.1, canFind_systemCode.run (T, out.2.2)), by polytime, fun f closed => ?_⟩
  have := Surface.isClosed closed
  obtain ⟨lift, same⟩ := f.isLift.act_traceClass
  obtain ⟨periodic, pA, system, curves, once⟩ := find.spec (f.S.T, _) ⟨this, lift⟩
  replace curves := curves.trans (show _ = f.S.T.closedCrs f.lift by simp only [closedCrs, ClosedFiniteOrbit, same])
  refine ⟨periodic.trans ?_, pA.trans ?_, _, system, canFind_systemCode.spec (f.S.T, _) system, fun γ hγ => ?_,
    fun γ hγ => ?_, fun γ hγ β hβ h =>
      once γ hγ β hβ ((Surface.homotopic_iff_axis closed (system.isCurve γ hγ) (system.isCurve β hβ)).1 h)⟩
  · simp only [MappingClass.isPeriodic_iff_closed closed, ClosedPeriodic, same]
  · simp only [MappingClass.isPseudoAnosov_iff_closed closed, ClosedPseudoAnosov, ClosedPeriodic,
      ClosedFiniteOrbit, same]
  · exact (MappingClass.mem_crs_iff_closed closed).2 ⟨system.isCurve γ hγ, curves.subset ⟨γ, hγ, rfl⟩⟩
  · obtain ⟨curve, canonical⟩ := (MappingClass.mem_crs_iff_closed closed).1 hγ
    obtain ⟨β, hβ, eq⟩ := curves.symm.subset canonical
    exact ⟨β, hβ, (Surface.homotopic_iff_axis closed curve (system.isCurve β hβ)).2 ⟨1, one_mem _, eq⟩⟩

/-- **Theorem 4.1(b).** The conjugators between pseudo-Anosov classes can be listed in polynomial time. -/
theorem conjugatingPseudoAnosov_closed : ConjugatingPseudoAnosov true := by
  refine ⟨fun ((T, _, code), (T', _, code')) =>
    (canFind_closedConjugators.run (T, traceClass T T code, T', traceClass T' T' code')).map (codeOfClass T T'),
    by polytime, fun f f' closed closed' pA _ => ?_⟩
  have := Surface.isClosed closed
  have := Surface.isClosed closed'
  obtain ⟨hg, same⟩ := f.isLift.act_traceClass
  obtain ⟨hg', same'⟩ := f'.isLift.act_traceClass
  simp only [MappingClass.input, MappingClass.isConjugator_iff_closed closed']
  generalize traceClass f.S.T f.S.T _ = g at hg same ⊢
  generalize traceClass f'.S.T f'.S.T _ = g' at hg' same' ⊢
  have conjugates {ψ} : ClosedConjugates f.S.T f'.S.T ψ g.1 g'.1 ↔ ClosedConjugates f.S.T f'.S.T ψ f.lift f'.lift :=
    ⟨fun h => h.congr hg hg' ((act_eq_act_iff f.isLift hg).1 same.symm) ((act_eq_act_iff f'.isLift hg').1 same'.symm),
      fun h => h.congr f.isLift f'.isLift ((act_eq_act_iff hg f.isLift).1 same)
        ((act_eq_act_iff hg' f'.isLift).1 same')⟩
  obtain ⟨sound, complete⟩ := canFind_closedConjugators.spec (f.S.T, g, f'.S.T, g') ⟨‹_›, hg, hg', by
    simpa only [MappingClass.isPseudoAnosov_iff_closed closed, ClosedPseudoAnosov, ClosedPeriodic,
      ClosedFiniteOrbit, same] using pA⟩
  generalize canFind_closedConjugators.run (f.S.T, g, f'.S.T, g') = L at sound complete ⊢
  refine ⟨L.map (·.1), ?_, List.forall_mem_map.2 fun φ mem => conjugates.1 (sound φ mem), fun ψ hψ => ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun φ mem => (sound φ mem).isLift.codeOfClass_eq
  obtain ⟨φ, mem, t, power⟩ := complete ψ (conjugates.2 hψ)
  have hφ := (sound φ mem).isLift
  refine ⟨φ.1, List.mem_map_of_mem mem, t, ?_⟩
  have lift := hψ.isLift.mul (hφ.mul (f.isLift.zpow t)).inv
  have powers := (act_eq_act_iff (f.isLift.zpow (-t)) (hg.zpow (-t))).1 (by rw [act_zpow hg, act_zpow f.isLift, same])
  rwa [Surface.isotopic_iff_act_mem closed' lift, (act_eq_act_iff lift (hψ.isLift.mul (hφ.mul (hg.zpow t)).inv)).2
    (by simpa [mul_assoc] using hψ.isLift.conj_mem powers)]

end MappingClasses
