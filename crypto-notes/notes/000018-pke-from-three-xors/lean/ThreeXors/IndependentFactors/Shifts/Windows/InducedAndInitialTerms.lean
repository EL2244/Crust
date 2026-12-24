import ThreeXors.Compression.NoiseSpaces.StateOfProduct
import ThreeXors.IndependentFactors.Shifts.Reduction.WindowsOfPlantedTables
import ThreeXors.IndependentFactors.Shifts.Windows.UnknownValuesInWires

/-! # Induced and initial terms are cancellable

Lemmas 26.66 and 26.67. An induced term multiplies a planted table by a table of the other noise factor. These are the
terms that could have made the windows shrink forever, but Proposition 24.53 has found a state to act as the carrier of
each (`induced_terms_cancellable`). The initial terms come from the shift and from the links of the primed factors,
whose windows contain plain states (`initial_terms_cancellable`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

attribute [local irreducible] Symbols.Mon

namespace Engine
variable {S : Engine}

namespace Pl
variable (x : S.Pl)

/-- The term β in the header of the induced terms of a planting. At a gate it is the term ζ inside the planting's half,
and at the inputs it is empty. -/
private noncomputable def entryTerm : S.LitSet :=
  if x.1.1.chain = .inp then ∅ else S.w.zeta S.me x.leg.y.plane (S.A.enc₂ x.leg.y) x.leg.a x.leg.K

/-- This term consists of a few entry literals, since it comes from a track above. -/
private theorem fresh_entryTerm {u : Use S.toSetting}
    (chain : u.chain = (below x.1.1.chain x.1.1.level x.1.1.pass).1) (i) :
    Fresh (S.IsEntryLiteral u) (S.wB i) x.entryTerm := by
  unfold entryTerm
  split_ifs with ne
  · exact .empty
  · exact (World.fresh_zeta x.isLeg.name.plane.pass x.isLeg.core).mono
      (fun _ e => .inl ⟨_, _, chain ▸ x.1.2.stage.above_below ne _, e⟩)
      ((Nat.succ_le_succ (Nat.le_add_right ..)).trans (S.good.graded.nC_lt_wB i))

/-- The known factor of a planting is admitted one level down, by (Key roots). -/
private theorem factor_mem_admitted {u : Use S.toSetting}
    (e : below x.1.1.chain x.1.1.level x.1.1.pass = (u.chain, u.level)) : x.factor ∈ S.admitted u := by
  obtain ⟨u', ty, y, a, K⟩ := x
  simp only [factor]
  split_ifs with ne
  · exact S.C_mem_admitted u 1
  · have base : S.IsBase (S.key u' ty y a K.1 0) := ⟨isPlane_plane u' ty, isName_name ty y.2, K.2, .inl rfl⟩
    exact S.ex_mem_admitted (ν := (_, [])) (base.before _) (Or.inr ⟨ne, e⟩) _

/-- The known factor of a planting is blind to the window of its cofactor index and to its entry term. Its multidegrees
are postponed, because the planted root has been expanded down to the color of pass 2 on the next track. -/
private theorem factor_mem_Mon {Z ka : Finset S.X} (hZ : Z ⊆ S.A.cofactorWindow x.leg) (i V a) :
    x.factor ∈ S.F.symbols.Mon (Z ∪ ka ∩ S.σ.meet x.entryTerm) univ {t | S.IsPostponed
      (below x.1.1.chain x.1.1.level x.1.1.pass).1 i (.cell V a (below x.1.1.chain x.1.1.level x.1.1.pass).1) t} := by
  obtain ⟨u, ty, y, a, K⟩ := x
  simp only [factor, entryTerm]
  split_ifs with ne
  -- At the inputs the factor is 1.
  · exact Symbols.Mon_mono subset_rfl subset_rfl (by rintro _ rfl; exact Ledger.isPostponed_zero)
      (Symbols.C_mem_Mon one_mem_Bl)
  -- At a gate it is an expansion of the planted root, whose window contains both sets.
  have wing : S.A.untaggedWindow (leg ⟨u, ty, y, a, K⟩) ⊆ S.win (S.key u ty y a K.1 0, []) := subset_union_left
  refine Symbols.Mon_mono (.trans (union_subset (hZ.trans Sys.cofactorWindow_subset_untagged)
    (inter_subset_right.trans Sys.meet_zeta_subset_untagged)) wing)
    (subset_univ _ |>.trans subset_union_right) ?_ (S.ex_mem _ _)
  -- Its multidegrees are small antichains below the class of that root.
  rintro t ⟨-, anti, card, below⟩
  have cls {c} (hc : c ∈ t) : c.1 = .rek u.1.chain u.1.pass a (Shift.below u.1.chain u.1.level u.1.pass).1 :=
    (below c hc).1.trans (ite_eq_right ne)
  refine ⟨anti, card.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans
    (S.good.graded.sN_zero.trans (S.good.graded.sN_mono i.zero_le))), fun c hc => ?_, fun c hc => by simp [cls hc],
    fun _ c hc => by simp [cls hc]⟩
  -- They lie just deep enough to have the color of pass 2 on the next track, as in Lemma 26.6(c).
  have len : c.2.length = S.R - max u.1.pass 1 := by simpa [Node.cl] using (below c hc).2.2
  have : 33 ≤ S.R := S.p.le_R
  have := u.2.pass
  refine Owner.holderColor_cls_eq_some.2 ⟨cls hc ▸ ⟨u.2.pass, u.2.stage.ne_below _⟩, ?_⟩
  rw [classColor, cls hc, len, RC.run, getElem?_colorsFrom_append, getElem?_colorsFrom_eq_some,
    show S.R - max u.1.pass 1 - (S.R + 1 - (max u.1.pass 1 + 1)) = 0 by omega]
  exact .inr ⟨by omega, by omega, rfl⟩

/-- The hypotheses of Lemma 26.52 for an induced term. Its carrier is the state of Proposition 24.53, and its open root
is the summand of the other noise factor's table with the window index `o`. -/
private theorem entrySite_induced {g π} (hg : x.wire = some g)
    (feeds : S.Feeds (below x.1.1.chain x.1.1.level x.1.1.pass).1 g π) {V o} (ho : S.A.IsIdx (V.spc x.other) o) :
    S.EntrySite (S.birthBin x.other V π) (S.A.inducedState x.leg o) (S.wireFilter g) x.entryTerm ∅
      (.cell x.other V o) := by
  -- The state lies inside the window of the root and that of the cofactor index, which lies inside the wire's.
  obtain ⟨state, sub⟩ := Sys.inducedState_spec x.isLeg ho
  obtain ⟨owed, level⟩ := x.wire_inducedOn hg
  have win : S.A.cofactorWindow x.leg ⊆ S.wireWin g := by simpa [hg] using x.legSet_subset
  have pass : (S.birthBin x.other V π).pass ≤ 1 := by
    simp only [birthBin]
    split_ifs <;> omega
  exact
    { stage := x.1.2.stage.below _
      pass := pass
      slot := by simp [birthBin]
      pay := by have := feeds.pay (S.birthBin x.other V π).pass; rwa [level] at this
      state := state
      payWin := sub.trans (inter_subset_right.trans (win.trans feeds.win))
      cut := (cut_wireFilter (x.isWire hg) owed _).mono le_rfl
        ((by omega : _ ≤ S.p.nC + S.law.size + 1).trans (S.good.graded.nC_lt_wD ..))
      fits := feeds.fits
      mu := ⟨0, .inl rfl, .empty⟩
      be := x.fresh_entryTerm rfl _
      entry := trivial
      zero := nofun
      base := ⟨x.isLeg.name.plane, ho⟩
      admits := rfl
      win := sub.trans inter_subset_left }

end Pl

/-- An entry root whose window contains a state is cancellable at the inputs in pass 1, with the datum 1 and any junta
of one bit. -/
private theorem sym_mem_cancellable {g s Y r} (hs : S.IsSel s 1) (state : S.A.IsState (fun _ => g) Y)
    (entry : r.cls.Entry) (base : S.IsBase r) (admits : S.Admits (Bin.use ⟨.inp, 0, 1, fun _ => g, .sel s⟩) r)
    (win : S.A.stateSet Y ⊆ S.rootWin r) : S.sym (r, []) ∈ S.cancellable ⟨.inp, 0, 1, fun _ => g, .sel s⟩ := by
  obtain ⟨id, fits⟩ := exists_fits_empty (S := S)
  have first : S.EntrySite ⟨.inp, 0, 1, fun _ => g, .sel s⟩ Y .empty ∅ ∅ r :=
    ⟨rfl, le_rfl, by simp, ⟨rfl, hs.mono Nat.one_le_two_pow⟩, state, subset_univ _, Palette.cut_empty,
      ⟨id, 0, fits, fun _ => ⟨fits, .inl rfl⟩, fun _ => Nat.zero_le _⟩, ⟨0, .inl rfl, .empty⟩, .empty, entry, nofun,
      base, admits, win⟩
  have := cancellable_of_entrySite first (Symbols.C_mem_Mon one_mem_Bl) (S.C_mem_admitted _ 1)
    (by rintro _ rfl; exact Ledger.isPostponed_zero)
  rwa [C_1, one_mul] at this

variable (S)

/-- **Lemma 26.66.** If the public tables are blind to their windows, then the induced terms of every category are
cancellable in it. -/
theorem induced_terms_cancellable (Γ : S.Circ) {δ : S.Data} (hδ : ∀ q j, δ q j ∈ Bl (S.leafWin q.1.1)) (b) :
    S.birth Γ δ b ∈ S.cancellable b := by
  -- Take one planting x whose wire g contains the unknown, and one table V of the other noise factor.
  refine sum_mem fun x _ => sum_mem fun V hV => ?_
  rcases hg : x.wire with _ | g
  · exact zero_mem _
  obtain zero | ne := eq_or_ne (S.spread Γ δ g b.pay) 0
  · simp [zero]
  obtain ⟨owed, -⟩ := x.wire_inducedOn hg
  -- That table is a sum of roots, one for each window index o, and each root is the open vertex of an unknown term.
  rw [Option.elim_some, ← mul_assoc, cells, mul_sum]
  refine sum_mem fun o _ => ?_
  have first := x.entrySite_induced hg (feeds_of_spread Γ (x.isWire hg) owed ne) o.2
  -- The datum is the coefficient of the unknown times the known factor of the planting. Both are blind to the carrier.
  have sub := (Sys.inducedState_spec x.isLeg o.2).2.trans inter_subset_right
  have coef := spread_mem Γ hδ (x.isWire hg) owed (sub.trans (by simpa [hg] using x.legSet_subset)) b.pay
  generalize S.spread Γ δ g b.pay = a at coef
  rw [← (mem_filter.1 hV).2]
  refine cancellable_of_entrySite first (Symbols.Mon_mono (subset_inter subset_rfl subset_rfl) ?_ subset_rfl
    (Symbols.mul_mem_Mon (Symbols.C_mem_Mon (G := (S.wireFilter g).set S.σ) (Bl.mono coef (by grind)))
      (x.factor_mem_Mon sub (S.birthBin x.other V b.pay).pass V x.other.2)))
    (mul_mem_admitted (S.C_mem_admitted _ a) (x.factor_mem_admitted rfl)) ?_
  · grind
  · rintro _ ⟨_, rfl, t, ht, rfl⟩
    simp only [zero_add]
    exact ht

/-- **Lemma 26.67.** The initial terms are cancellable. Their carriers are the plain states of
Corollary 24.37(c),(d). -/
theorem initial_terms_cancellable (O : Owed S.toSetting) (b) : S.start O b ∈ S.cancellable b := by
  refine add_mem ?_ (sum_mem fun r hr => ?_)
  -- The roots of the shift have the windows of the space P.
  · split_ifs with e
    · refine e ▸ sum_mem fun ⟨o, ho⟩ _ => ?_
      cases o <;> try exact ho.elim
      exact sym_mem_cancellable (Ledger.isSel_bit _) (Datum.isState_of_mem ho _) trivial ho rfl
        ((Datum.stateSet_plain _).subset.trans Ground.ztermSet_subset_meet)
    · exact zero_mem _
  -- The window of a link contains a coarse window of a helper of the other sheet.
  · obtain ⟨s, hs, rfl⟩ := (mem_filter.1 hr).2
    have state := Datum.isState_coarse (p := S.A.toDatum) (S.good.graded.other ▸ (O.isCell r).core)
      (S.B.enc₃ (O.cell r).toHName (BiasedNoise.r₀ S.C)) fun _ => O.frame r
    rw [← S.good.graded.other] at state
    exact sym_mem_cancellable (O.small r s hs) state trivial (O.isCell r) rfl ((Datum.stateSet_plain _).subset.trans
      ((Ground.ztermSet_subset_winPairSet (S.B.winOf (O.cell r)) true).trans (Sys.winOf_subset_helperWindow _)))

end Engine

end Pke.IndependentFactors.Shift
