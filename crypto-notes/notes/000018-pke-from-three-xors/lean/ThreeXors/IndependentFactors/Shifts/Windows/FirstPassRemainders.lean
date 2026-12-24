import ThreeXors.IndependentFactors.Shifts.Reduction.TagsOfWires
import ThreeXors.IndependentFactors.Shifts.Windows.CriteriaForCancelling
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderWindowsAndClasses

/-! # The remainder of pass 0

The case i = 0 of Lemma 26.64. Pass 0 makes the two frames equal, by moving a copy of the dropped frame into the known
part of the remainder. Each root of this copy becomes the open vertex of an unknown term of pass 1, and the remainder is
its datum (`cancellable_after_pass_zero`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- Lemma 24.48(a): every window of a frame contains a coarse window. -/
theorem _root_.Pke.IndependentFactors.Noise.Sys.exists_isWin {Nd : Type} {C : Codes} {X : Type} [Fintype X]
    [DecidableEq X] {w : World Nd C X} {N : Sys w} {g o} (h : N.IsIdx (.M g) o) :
    ∃ W, N.IsWin g W ∧ w.ground.winPairSet W ⊆ N.indexWindow o := by
  cases o with
  | atom φ => exact ⟨_, .final g φ h, ((Ground.winPairSet_const _).trans Ground.meet_singleton).le⟩
  | helper a v =>
    obtain ⟨rfl, hv, rfl⟩ := h
    exact ⟨_, hv.isWin, Sys.winOf_subset_helperWindow v⟩
  | _ => exact h.elim

namespace Engine
variable {S : Engine} {u : S.Us}

/-- Of two different frames, the one that is dropped is not g_*. -/
theorem dropped_ne_none {σ : Slot} (ne : σ false ≠ σ true) : dropped σ ≠ none := by
  rw [dropped]
  split_ifs with e
  exacts [e ▸ ne, e]

/-- The remainder literals of pass 0 are not late, so they are entry literals for the copy of a frame at pass 1. -/
private theorem remainderLit_le_entryLiteral (zero : u.1.pass = 0) {u' : Use S.toSetting} (chain : u'.chain = u.1.chain)
    (pass : u'.pass = 1) (node : u'.kind.TN = [(.copy u.1.chain, [])]) :
    S.RemainderLit u.1 0 ≤ S.IsEntryLiteral u' := by
  rw [← chain] at node
  rintro l (above | ⟨col, early⟩ | ⟨i, -, e, -⟩)
  · exact .inl (chain ▸ above.2)
  · rw [← chain] at col early
    refine .inr ⟨pass, by rwa [zero] at col, fun o ho at₁ hit => early zero ⟨o, ho, .inl at₁, hit⟩,
      fun c hc hit => early zero ⟨_, ?_, .inr rfl, List.mem_singleton.1 (node ▸ hc) ▸ hit⟩⟩
    exact Option.ne_none_iff_exists'.2
      ⟨_, Owner.holderColor_cls_eq_some.2 ⟨trivial, getElem?_colorsFrom_eq_some.2 ⟨S.one_le_R, rfl⟩⟩⟩
  · omega

/-- **Lemma 26.64 at pass 0.** An admitted polynomial on a reduced triple, times the copy of the dropped frame, is
cancellable at pass 1. -/
theorem cancellable_after_pass_zero (zero : u.1.pass = 0) {π} (hπ : S.NextUnknown u.1 π) {F G t}
    (h : S.ReducedTriple u.1 F G t) {f : S.P} (hf : f ∈ S.F.symbols.Mon F G {t}) (adm : f ∈ S.admitted u.1.next) :
    f * S.copyOf u.1.chain (dropped u.1.slot) ∈ S.cancellable (S.nextBin u π) := by
  -- At pass 0, the remainder grid x is a filter and the new term θ has no marks.
  obtain ⟨⟨Z, K, x, θ, g, μ, g', hull, hg, hθ, hg', hμ, hF, hG⟩, tidy⟩ := h
  obtain rfl : g = 0 := by omega
  have one : u.1.pass + 1 = 1 := by omega
  have lt : u.1.pass < S.R := zero ▸ S.one_le_R
  have cut := hull.valid.cut ((hull.early (by omega)).mono (Nat.le_succ _))
  have inside : x.set S.σ ⊆ K := Grid.set_subset_drop.trans hull.cut
  -- Take one root of the copy, and a coarse window W inside its window.
  rw [copyOf, mul_sum]
  refine sum_mem fun o _ => ?_
  obtain ⟨W, hW, window⟩ := Sys.exists_isWin o.2
  -- The carrier is formed from the new term, the filter, the tags of the unknown and W.
  let Y : Triple S.w.At := .plain (ZTerm.cut
    (true, Atom.ofTerm θ ∪ {.grid x, .grid (S.unknownTag π false), .grid (S.unknownTag π true)}) W)
  have near : Fresh (S.L.Near S.me u.1.chain) S.p.nS θ := by
    refine hθ.mono ?_ (one.symm ▸ S.good.graded.short)
    rintro l (⟨-, f, q, above, col⟩ | ⟨col, -⟩ | ⟨i, -, e, -⟩)
    exacts [⟨f, q, .inr above, col⟩, ⟨_, _, .inl rfl, col⟩, by omega]
  have set : S.A.stateSet Y ⊆ S.σ.meet θ ∩ (x.set S.σ ∩ S.unknownWin π) ∩ S.A.indexWindow o.1 := by
    rw [Datum.stateSet_plain, Ground.ztermSet_cut]
    refine inter_subset_inter (Ground.ztermSet_subset_meet.trans ?_) window
    rw [World.ground_meet, World.meet_union, World.meet_ofTerm, World.meet_insert, World.meet_pair]
    exact inter_subset_inter_left (inter_subset_inter_left (S.unknownTag_inter_subset hπ.pay))
  -- It is a state by Corollary 24.37(a), and the other hypotheses of Lemma 26.52 hold as well.
  have first : S.EntrySite (S.nextBin u π) Y x θ μ (.copy u.1.chain (dropped u.1.slot) o.1) :=
    { stage := u.2.stage
      pass := one.le
      slot := iff_of_false (Nat.succ_ne_zero _) (not_not.2 rfl)
      pay := hπ.pay
      state := Datum.isState_tags_cut near (cut.mono le_rfl (S.good.graded.wD_le_wt _ (by omega))) one.le
        (S.tagOf_unknownTag hπ.pay false) (S.tagOf_unknownTag hπ.pay true) hull.fits.2 (hπ.tagged false).1.2
        (hπ.tagged true).1.2 hW _
      payWin := set.trans (inter_subset_left.trans (inter_subset_right.trans inter_subset_right))
      cut := cut
      fits := ⟨_, _, hull.fits, hπ.tagged, fun q => (u.2.kind.dep q).2⟩
      mu := ⟨g', by rwa [one] at hg', hμ⟩
      be := hθ.mono (remainderLit_le_entryLiteral zero rfl one rfl) le_rfl
      entry := trivial
      zero := nofun
      base := ⟨u.2.stage.ne_item, dropped_ne_none (u.2.slot.1 zero), o.2⟩
      admits := rfl
      win := set.trans inter_subset_right }
  -- The polynomial lies on the windows of this header.
  have be : x.set S.σ ∩ S.σ.meet θ ⊆ F := (inter_subset_inter_right inside).trans (subset_union_right.trans hF)
  have sub : S.A.stateSet Y ∪ x.set S.σ ∩ S.σ.meet θ ⊆ F := union_subset (set.trans (inter_subset_left.trans
    ((subset_inter (inter_subset_right.trans inter_subset_left) inter_subset_left).trans be))) be
  have mem : f ∈ S.F.symbols.Mon (S.A.stateSet Y ∪ x.set S.σ ∩ S.σ.meet θ) (x.set S.σ ∩ S.σ.meet μ) {t} :=
    Symbols.Mon_mono sub (union_subset (sub.trans subset_union_left) ((inter_subset_inter_right inside).trans hG))
      subset_rfl hf
  -- Its multidegree is regular, and so it is postponed at pass 1.
  refine cancellable_of_entrySite first mem (mem_admitted_congr adm rfl rfl rfl) ?_
  rintro _ rfl
  have next := (tidy lt).next
  exact ⟨(tidy lt).antichain, (tidy lt).card_le, fun c hc => by have := (next c hc).col lt; rwa [zero] at this,
    fun c hc => (next c hc).zero zero, nofun⟩

end Engine

end Pke.IndependentFactors.Shift
