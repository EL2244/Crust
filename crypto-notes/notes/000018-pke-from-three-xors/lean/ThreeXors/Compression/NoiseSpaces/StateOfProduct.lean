import ThreeXors.Compression.NoiseSpaces.StateAfterMove
import ThreeXors.Compression.NoiseSpaces.WindowsOfHelpers

/-! # The induced terms have carriers

Proposition 24.53, for the sake of which states were introduced. An induced term multiplies a table planted in one main
cofactor by one of the four tables of the other noise factor. The intersection of their windows contains a state, of the
frame pair that stands in front of the term (`inducedState_spec`). So some noise product can cancel it. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X}

namespace Sys

variable {N : Sys w} {d d' : Leg w.p Nd C} {o : WIdx w.p Nd C}

/-- The set btw(d, d') lies inside the window of `d`. -/
private theorem meet_between_subset_leg (e : d'.lane = (d.y.plane, !d.a)) :
    w.meet (N.between d d') ⊆ N.cofactorWindow d :=
  (meet_between_subset e).trans (inter_subset_left.trans half_inter_subset_cofactorWindow)

/-- For the table t, the state is the base term, cut down to the half and the tag of `d`. -/
private theorem inducedState_base (h : N.IsLeg d) {β} (hβ : w.ground.IsBase N.me (Lane.sort N.me (d.y.plane, !d.a)) β) :
    N.IsState (Sym.B.slot N.me (d.y.plane, !d.a)) (N.inducedState d (.base β)) ∧
      N.stateSet (N.inducedState d (.base β)) ⊆ w.ground.ztermSet (true, β) ∩ N.cofactorWindow d := by
  refine ⟨Datum.isState_base hβ (real_inside h) fun a => ?_, ?_⟩
  · rw [Sym.slot, Function.update_apply]
    split_ifs <;> exact Lane.avoids_sort _ _ _
  · rw [inducedState, Datum.stateSet_plain]
    exact subset_inter (Ground.ztermSet_antitone subset_union_left)
      (Ground.ztermSet_subset_meet.trans ((Ground.meet_antitone subset_union_right).trans meet_inside_subset))

/-- For the main cofactor, the state is the common carrier if the names are equal, and lies between the two halves
otherwise. -/
private theorem inducedState_cofactor (h : N.IsLeg d) (h' : N.IsLeg d') (e : d'.lane = (d.y.plane, !d.a)) :
    N.IsState d.y.plane.slot (N.inducedState d (.leg d')) ∧
      N.stateSet (N.inducedState d (.leg d')) ⊆ N.cofactorWindow d' ∩ N.cofactorWindow d := by
  have hπ := congrArg Prod.fst e
  rw [inducedState]
  split_ifs with hy
  · refine ⟨h.isState_pair h' hπ, subset_inter ?_ (Datum.stateSet_prestate_subset_leg (mem_insert_self _ _))⟩
    rw [← hy]
    exact Datum.stateSet_prestate_subset_leg (by simp)
  · refine ⟨Datum.isState_real (real_between h h' e hy) _, ?_⟩
    rw [Datum.stateSet_plain]
    exact Ground.ztermSet_subset_meet.trans (subset_inter ((meet_between_subset e).trans
      (inter_subset_right.trans half_inter_subset_cofactorWindow)) (meet_between_subset_leg e))

/-- If a factor content has the same name as `d`, then its move can be made from the carrier with both tags. The result
lies inside both windows, and its old part inside that of the factor content. -/
private theorem move_subset {c : LCont w.p Nd C} (h : N.IsLeg d) (hc : N.IsFactorContent c)
    (e : c.lane = (d.y.plane, !d.a)) (hy : c.d.y = d.y) :
    N.moveSet (d.y.x.prestate {.grid d.ϑ, .grid c.d.ϑ}) (!d.a) c.ς ⊆ N.contentWindow c ∩ N.cofactorWindow d ∧
      w.ground.ztermSet (N.oldPart (d.y.x.prestate {.grid d.ϑ, .grid c.d.ϑ}) (!d.a) c.ς) ⊆
        w.ground.ztermSet (N.oldOf c) := by
  have hς := hc.opt
  rw [e] at hς
  have sub : N.moveSet _ (!d.a) c.ς ⊆ N.cofactorWindow d :=
    (Datum.moveSet_subset (h.isState_pair hc.leg (congrArg Prod.fst e)) hς).trans
      (inter_subset_left.trans (Datum.stateSet_prestate_subset_leg (mem_insert_self _ _)))
  have ha : c.d.a = !d.a := congrArg Prod.snd e
  rw [subset_inter_iff, and_iff_left sub, ← hy, ← ha]
  exact (Datum.move_prestate_antitone c.d.y.x (subset_insert _ _) c.d.a c.ς).imp_left (·.trans subset_union_left)

/-- For a table q with the same name as `d`, the state results from that move, with a new binding in the half H₁
(Lemma 24.35). For another name it lies between the two halves. -/
private theorem inducedState_helper (h : N.IsLeg d) {v} (hv : N.IsHelperIndex v) (e : v.lane = (d.y.plane, !d.a)) :
    N.IsState ((Sym.Q v.e).slot N.me (d.y.plane, !d.a)) (N.inducedState d (.helper true v)) ∧
      N.stateSet (N.inducedState d (.helper true v)) ⊆ N.helperWindow v true ∩ N.cofactorWindow d := by
  have hπ := congrArg Prod.fst e
  have hD := contentWindow_subset_helperWindow (N := N) v true
  rw [inducedState]
  split_ifs with hy
  -- Equal names. The old and the kept part lie in the set of the move, and so in both windows.
  · obtain ⟨hC, hO⟩ := move_subset h hv.cont e hy
    replace hC := hC.trans (inter_subset_inter_right hD)
    refine ⟨?_, Datum.stateSet_subset (Datum.oldPart_subset_moveSet.trans hC) fun a => ?_⟩
    -- With the new binding they form a state, by Lemma 24.35.
    · have hς := hv.cont.opt
      have ht := hv.tag
      rw [show v.c.lane = _ from e] at hς
      rw [HName.helper, e] at ht ⊢
      exact Datum.isState_child (h.isState_pair hv.cont.leg hπ) hς rfl (Lane.avoids_sort _ (d.y.plane, !d.a)) ht
        (real_inside h) hv.cont.feasible_old hO
    -- The new binding lies in the half H₁, in the helper tag and in ins(d).
    · simp only [Datum.child]
      split_ifs
      · intro x hx
        obtain ⟨hx, hx'⟩ := mem_inter.1 hx
        rw [Ground.meet_union, mem_inter] at hx'
        have low : x ∈ w.ground.zone false := (mem_inter.1 (mem_inter.1 hx).1).1
        exact mem_inter.2
          ⟨mem_union_right _ (mem_inter.2 ⟨named_subset_helperHalf v hx, (Ground.mem_winPairSet low).2 hx'.1⟩),
            meet_inside_subset hx'.2⟩
      · exact Datum.keptPart_subset_moveSet.trans hC
  -- Different names. The set btw(d, d'), cut by the coarse window of the option, lies in the factor content.
  · refine ⟨Datum.isState_real_cut (real_between h hv.cont.leg e hy) hv.cont.opt.isWin _, ?_⟩
    rw [Datum.stateSet_plain]
    intro x hx
    obtain ⟨hz, hx⟩ := Ground.mem_ztermSet.1 hx
    obtain ⟨hx, hW⟩ := mem_inter.1 (Ground.meet_union.subset hx)
    exact mem_inter.2 ⟨hD (mem_union_right _ (mem_inter.2 ⟨(mem_inter.1 (meet_between_subset e hx)).2,
      Ground.mem_ztermSet.2 ⟨hz, hW⟩⟩)), meet_between_subset_leg e hx⟩

/-- **Proposition 24.53.** For a cofactor index `d` and a window index `o` of a table of the other noise factor,
St(d, o) is a state of the frame pair σ(V), and it lies inside both windows. -/
theorem inducedState_spec (h : N.IsLeg d) {V : Sym} (ho : N.IsIdx (V.spc (d.y.plane, !d.a)) o) :
    N.IsState (V.slot N.me (d.y.plane, !d.a)) (N.inducedState d o) ∧
      N.stateSet (N.inducedState d o) ⊆ N.indexWindow o ∩ N.cofactorWindow d := by
  cases V <;> cases o <;> try exact ho.elim
  · exact inducedState_base h ho
  · obtain ⟨rfl, hv, e, rfl⟩ := ho
    exact inducedState_helper h hv e
  · simpa [Sym.slot, Sym.frame, Lane.frame, indexWindow] using inducedState_cofactor h ho.1 ho.2

end Sys

end Pke.IndependentFactors.Noise
