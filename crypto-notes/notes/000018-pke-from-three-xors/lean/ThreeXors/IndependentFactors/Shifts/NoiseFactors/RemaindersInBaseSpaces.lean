import ThreeXors.IndependentFactors.CopyAndOpen.IntersectionsInRemainderWindows
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ToolsFromCodes

/-! # The remainders lie in the base spaces

Proposition 25.15. For a good coding, the remainders and cross terms of the five gadgets lie on windows that are
absorbed at their names (`Geo.AbsorbedAt`), so the tables t_l can take them. Gadget by gadget, the proof shows that
these windows are large: `Inside σ own c T W` says that `W` is (own, c)-large in `T`. The result is `Good.setting`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- If two codes do not conflict, then for each sign some label fits both of them with that sign. -/
private theorem Code.exists_fits {κ : Bool → Code C} (h : Apart (Nd := Nd) (κ false).Own (κ true).Own) :
    ∃ ω : Fin 2 → C.Label, ∀ b, (κ b).Fits (ω 0) false ∧ (κ b).Fits (ω 1) true := by
  have ne : (κ false).part ≠ (κ true).part := fun e => h (.part true _ ((κ true).cell none))
    (.part false _ ((κ true).cell none)) (.inl rfl) (.inl rfl) ⟨e, .inl ⟨rfl, nofun⟩⟩
  obtain ⟨j⟩ := C.nonemptyArea
  let cell p := some ((κ (decide (p = (κ true).part))).cell none)
  have fits (b) : cell (κ b).part = some ((κ b).cell none) := by cases b <;> simp [cell, ne]
  exact ⟨![Code.label j cell false, Code.label j cell true], fun b =>
    ⟨(κ b).fits_label j (fits b) _, (κ b).fits_label j (fits b) _⟩⟩

/-- The target of a code is signed (Definition 21.15), for suitable labels. -/
private theorem Code.exists_scratch (κ : Code C) (σ : System Nd C X) : ∃ ω, (κ.target σ).Signed σ κ.Own ω :=
  let ⟨j⟩ := C.nonemptyArea
  ⟨![Code.label j (fun _ => some (κ.cell none)) false, Code.label j (fun _ => some (κ.cell none)) true],
    κ.signed_target σ (κ.fits_label j rfl _) (κ.fits_label j rfl _)⟩

namespace Lane.Coding

variable [Fintype Nd] {g : Geo X} {σ : System Nd C X} {κ : Coding g σ} {own : g.G → Lit Nd C → Prop}

/-- The pool of the two codes of the opening (G1). -/
private abbrev OpeningPool (κ : Coding g σ) (s : κ.Sr) : Lit Nd C → Prop :=
  (κ.rename s false).Own ⊔ (κ.rename s true).Own

private theorem openingPool_le {s} : κ.OpeningPool s ≤ κ.Own s := fun _ h => h.imp_right .inl

private theorem scratch_le {s} : (κ.scratch s).Own ≤ κ.Own s := fun _ h => .inr (.inr (.inl h))

private theorem fall_le {s} : (κ.fall s).OwnBelow κ.b ≤ κ.Own s := fun _ h => .inr (.inr (.inr h))

private theorem forget_injective {e} : (κ.forget (e := e)).Injective :=
  fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

omit [Fintype Nd] [Fintype X] in
/-- The window `W` is absorbed at the name `n` (Section 25.5): a table blind to it, times the unknown factor of `n`,
lies in the base space. -/
private def _root_.Pke.IndependentFactors.Lane.Geo.AbsorbedAt (g : Geo X) (n : g.Name) (W : Finset X) : Prop :=
  Bl (g.unknownFactorWin n ∩ W) ≤ g.B (g.lane n)

omit [Fintype Nd] in
/-- A space that lies on absorbed windows, times the unknown factor, lies in the base space. -/
private theorem mul_le_base {n : g.Name} {V : Keys.Sub X} (h : V ≤ span (g.AbsorbedAt n)) :
    Bl (g.unknownFactorWin n) * V ≤ g.B (g.lane n) :=
  (Bl_mul_le_span (p := fun W => Bl W ≤ g.B (g.lane n)) h fun _ => id).trans (iSup₂_le fun _ => id)

omit [Fintype Nd] in
/-- At an input name the unknown factor is a bit, so such a space lies in the base space itself. -/
private theorem le_base {u : g.Prim} {V : Keys.Sub X} (h : V ≤ span (g.AbsorbedAt (.inr u))) :
    V ≤ g.B (g.lane (.inr u)) :=
  h.trans (iSup₂_le fun W hW => (congrArg Bl (univ_inter W)).ge.trans hW)

variable (h : κ.Good own) {c : ℕ} {W : Finset X}
include h

/-- A pad name determines the component and the index. -/
private theorem Good.padName_inj {e c c'} {y y' : (σ.padTree κ.J e κ.lam).Node} (eq : κ.padName c y = κ.padName c' y') :
    c = c' ∧ y = y' := by
  simpa only [Prod.mk.injEq, forget_injective.eq_iff, ← and_assoc, ← Prod.ext_iff] using h.node eq

/-- A form of Lemma 25.14(a): a window that is large for the pool of the sort is absorbed. -/
private theorem Good.absorbed_of_large {n s} (hs : κ.sort (g.lane n) = s) (hW : Inside σ (κ.Own s) c univ W)
    (hc : c ≤ 30 := by omega) : g.AbsorbedAt n W :=
  h.base_name n W ((hs ▸ hW).mono le_sup_left hc (subset_univ _) subset_rfl)

/-- The intersection of two large windows, one for the upper code of the helper and one for the pool of the sort, is
absorbed. -/
private theorem Good.absorbed_inter {n s c' W'} (hs : κ.sort (g.lane n) = s)
    (hW : Inside σ (own (g.nameFrame n)) c (σ.zone .high) W) (hW' : Inside σ (κ.Own s) c' univ W')
    (hc : c + c' ≤ 30 := by omega) : g.AbsorbedAt n (W ∩ W') :=
  h.base_name n _ ((hW.inter ((hs ▸ hW').mono le_rfl le_rfl (subset_univ _) subset_rfl) (h.apart_target n)).mono
    (sup_comm ..).le hc subset_rfl subset_rfl)

/-- A form of Lemma 25.14(b): a large window is still absorbed after it is cut by the window of an unknown term of the
same class. -/
private theorem Good.absorbed_debtWin_inter {d d'} (e : κ.cls d = κ.cls d')
    (hW : Inside σ (κ.Own (κ.sort (g.lane (Geo.target d)))) c univ W) (hc : c ≤ 30 := by omega) :
    g.AbsorbedAt (Geo.target d) (Geo.debtWin d' ∩ W) :=
  (congrArg Bl (inter_assoc ..)).ge.trans (h.base_debt d d' e W (hW.mono le_rfl hc (subset_univ _) subset_rfl))

/-- The opening of each sort meets the conditions of the opening along strings: signed targets and injective names. -/
private theorem Good.chain (s) : ∃ ω, (κ.chain s).Good σ (fun b => (κ.rename s b).Own) ω := by
  obtain ⟨ω, fits⟩ := Code.exists_fits (κ := κ.rename s) (h.apart_rename s)
  refine ⟨ω, nodeBased_padTree .., fun b => (κ.rename s b).signed_target σ (fits b).1 (fits b).2, h.apart_rename s,
    fun x x' e => ?_, fun _ _ e => Prod.ext_iff.2 (h.padName_inj e)⟩
  have := Prod.mk.inj (@h.home (x.1.1, x.2) (x'.1.1, x'.2) e)
  exact Prod.ext (Subtype.ext this.1) this.2

/-- The remainder of (G1) lies on windows that are large with 10 literals (Fact 1 in the paper's proof). -/
private theorem Good.opening_rest_large (d) : κ.opening.rest (g.debts.cell d) d ≤
    span (Inside σ (κ.OpeningPool (κ.sort (g.lane (Geo.target d)))) 10 univ) :=
  h.cell d ▸ (h.chain _).elim fun _ good => good.rest_le κ.bits _ d

/-- Proposition 25.15(a), for the remainder of (G1) times the known table. -/
private theorem Good.opening_rest_absorbed (d) :
    g.debts.space d * κ.opening.rest (g.debts.cell d) d ≤ span (g.AbsorbedAt (Geo.target d)) :=
  g.debts.space_mul_le d (h.opening_rest_large d) fun _ _ hW =>
    h.absorbed_debtWin_inter rfl (hW.mono openingPool_le le_rfl subset_rfl subset_rfl)

/-- The windows of the factors of an opened box are large with 4 literals (Fact 1). -/
private theorem Good.factor_large (d c a) :
    Inside σ (κ.OpeningPool (κ.sort (g.lane (Geo.target d)))) 4 univ (κ.opening.pair (g.debts.cell d) d c a) :=
  h.cell d ▸ (h.chain _).elim fun _ good =>
    ((good.pairsInside h.bits).pair ⟨_, rfl⟩ d c a).mono inf_le_left le_rfl subset_rfl subset_rfl

/-- Opposite factors of two different unknown terms of one sort have a large intersection (Fact 1). -/
private theorem Good.factors_inter_large {s d d'} (ne : d ≠ d') (hd : κ.sort (g.lane (Geo.target d)) = s)
    (hd' : κ.sort (g.lane (Geo.target d')) = s) (c c') : Inside σ (κ.Own s) 8 univ
      (κ.opening.pair (g.debts.cell d) d c 0 ∩ κ.opening.pair (g.debts.cell d') d' c' 1) := by
  have pair {x} (hx : κ.sort (g.cellLane x) = s) : κ.opening.pair x = ((κ.chain s).opening κ.bits).pair ⟨x, hx⟩ := by
    subst hx; rfl
  obtain ⟨_, good⟩ := h.chain s
  rw [pair (h.cell d ▸ hd), pair (h.cell d' ▸ hd')]
  exact ((good.pairsInside h.bits).cross _ _ c _ _ c' fun e => ne (Prod.mk.inj e).2).mono openingPool_le le_rfl
    subset_rfl subset_rfl

/-- Proposition 25.15(a), for the remainder of the first copy (G2). -/
private theorem Good.norm_rest_absorbed (d) : κ.norm.copy.rest d ≤ span (g.AbsorbedAt (Geo.target d)) := by
  -- a set that is large for the code of the copy stays large when it is cut by a factor of the opening
  have near {c W} (hW : Inside σ (κ.scratch _).Own c univ W) (y a) := (hW.inter (h.factor_large d y a)
    fun l l' hl hl' => hl'.elim (h.apart_scratch _ _ l l' hl) (h.apart_scratch _ _ l l' hl)).mono
      (sup_le scratch_le openingPool_le) le_rfl subset_rfl subset_rfl
  refine κ.norm.rest_le (nodeBased_padTree ..) ⟨?_, ?_⟩ (Code.short_target ..) ?_ ?_ ?_ ?_
  -- the pad names are injective
  · exact fun i i' y y' e e' => ⟨Prod.ext e (Prod.ext rfl (h.padName_inj e').1), (h.padName_inj e').2⟩
  · exact fun i i' y y' e e' => ⟨Prod.ext e (h.padName_inj e').1, (h.padName_inj e').2⟩
  -- cross terms with another unknown term of the same class, on either side
  · rintro ⟨d', _, c⟩ ⟨_, c'⟩ ne e ⟨⟩
    rw [inter_assoc]
    exact h.absorbed_debtWin_inter e.symm (h.factors_inter_large ne (h.cls _ _ e) rfl c c')
  · rintro ⟨_, _, c⟩ ⟨d', c'⟩ ne e ⟨⟩
    rw [inter_assoc]
    exact h.absorbed_debtWin_inter rfl (h.factors_inter_large ne.symm rfl (h.cls _ _ e) c c')
  -- remainders of the pads times a factor of this term, on either side
  · rintro ⟨_, _, c⟩ W ⟨⟩ hW
    rw [inter_left_comm]
    exact h.absorbed_debtWin_inter rfl (near hW c 0)
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact h.absorbed_of_large rfl (near hW c 1)

/-- Proposition 25.15(a), for the cross terms that arise when the copies of the terms of one name are merged. -/
private theorem Good.norm_cross_absorbed (n) : κ.norm.copy.cross Geo.target n ≤ span (g.AbsorbedAt n) :=
  (κ.norm.cross_le _ n (nodeBased_padTree ..) ((κ.scratch (κ.sort (g.lane n))).short_target σ) (by rintro _ rfl; rfl)
    h.debt.injOn).trans
    (span_mono fun _ hW => h.absorbed_of_large rfl (hW.mono scratch_le le_rfl subset_rfl subset_rfl))

omit h in
/-- The windows of the middle factors are large with 4 literals (Fact 2). -/
private theorem mid_large {n s} (hs : κ.sort (g.lane n) = s) (c a) :
    Inside σ (κ.scratch s).Own 4 univ (κ.mid n c a) :=
  hs ▸ ((κ.scratch _).exists_scratch σ).elim fun _ good =>
    ((good.side _ a).pairWin (nodeBased_padTree ..) c).mono inf_le_left le_rfl subset_rfl subset_rfl

/-- Opposite middle factors of two different names of one sort have a large intersection (Fact 2). -/
private theorem Good.mids_inter_large {n n' s} (ne : n ≠ n') (hs : κ.sort (g.lane n) = s) (hs' : κ.sort (g.lane n') = s)
    (c c') : Inside σ (κ.Own s) 7 univ (κ.mid n c 0 ∩ κ.mid n' c' 1) := by
  obtain ⟨_, good⟩ := (κ.scratch s).exists_scratch σ
  rw [mid, mid, hs, hs']
  exact (Inside.pairWin_inter (good.cross _ _ (h.name.ne ne)) (nodeBased_padTree ..) c c').mono scratch_le le_rfl
    subset_rfl subset_rfl

/-- The target of a helper is large in the upper zone. -/
private theorem Good.short_target (f) : (κ.target f).Short σ (own f) (σ.zone .high) :=
  ⟨h.target_cell f, h.target_pair f⟩

/-- Proposition 25.15(b), for the remainder of the edge copy (G3). -/
private theorem Good.second_rest_absorbed (v) : κ.second.copy.rest v ≤ span (g.AbsorbedAt (.inl v)) := by
  have mid (c a) := (mid_large (κ := κ) (n := .inl v) rfl c a).mono scratch_le le_rfl subset_rfl subset_rfl
  refine κ.second.rest_le (nodeBased_padTree_mid ..) ⟨?_, ?_⟩ (h.short_target _) ?_ ?_ ?_ ?_
  iterate 2 exact fun i i' y y' e e' => ⟨Prod.ext e (h.padName_inj e').1, (h.padName_inj e').2⟩
  · rintro ⟨v', c⟩ ⟨_, c'⟩ ne e ⟨⟩
    exact h.absorbed_of_large rfl (h.mids_inter_large (Sum.inl_injective.ne ne) e rfl c c')
  · rintro ⟨_, c⟩ ⟨v', c'⟩ ne e ⟨⟩
    exact h.absorbed_of_large rfl (h.mids_inter_large (Sum.inl_injective.ne ne.symm) rfl e c c')
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact h.absorbed_inter rfl hW (mid c 0)
  · rintro ⟨_, c⟩ W ⟨⟩ hW
    exact h.absorbed_inter rfl hW (mid c 1)

/-- The windows of the sharing are large (Fact 3). Those that are only large in the window of a middle factor are large
by Fact 2. -/
private theorem Good.covered (s) : (κ.listed s).Covered (fun _ => ()) (Inside σ (κ.Own s) 15 univ)
    (Inside σ (κ.Own s) 5 univ) fun _ => Inside σ (κ.Own s) 12 univ := by
  have near {own c W} (e : own ≤ (κ.fall s).OwnBelow κ.b) (hW : Inside σ own (c + 6) univ W ∨
      ∃ j, Inside σ own c ((κ.prims.restrict (fun u => κ.sort (g.lane (.inr u))) s).β j) W) :
      Inside σ (κ.Own s) (c + 6) univ W :=
    hW.elim (·.mono (e.trans fall_le) le_rfl subset_rfl subset_rfl) fun ⟨j, hj⟩ =>
      ((mid_large j.2 j.1.2 1).trans hj ((h.apart_fall s).symm.mono le_rfl e)).mono
        (sup_le scratch_le (e.trans fall_le)) (by omega) subset_rfl subset_rfl
  exact ((κ.fall s).covered_fall _ _ (h.top s) (h.distinct s) (h.short s)).mono (fun _ => near le_rfl)
    (fun _ hW => hW.mono (inf_le_left.trans fall_le) le_rfl subset_rfl subset_rfl) fun _ _ => near inf_le_left

/-- Proposition 25.15(c), for the remainder of the sharing (G4). -/
private theorem Good.share_rest_absorbed (u) : κ.share.rest u ≤ span (g.AbsorbedAt (.inr u)) := by
  refine ((h.covered _).rest ⟨u, rfl⟩).trans (sup_le ?_ (span_mono fun _ hW => h.absorbed_of_large rfl hW))
  refine iSup₂_le fun i ne => iSup₂_le fun _ j => iSup_le fun e => Bl_le_span ?_
  exact h.absorbed_of_large rfl
    (h.mids_inter_large (fun eq => ne (Subtype.ext ((Sum.inr.inj eq).trans (congrArg (·.1) e)))) i.2 j.2 ..)

omit h in
/-- A share has the sort of its input name. -/
private theorem sort_org (j : κ.share.J) : κ.sort (g.lane (.inr (κ.share.org j))) = j.1 := ((κ.listed j.1).org j.2).2

/-- Opposite factors of two different shares of one class have a large intersection (Fact 3). -/
private theorem Good.shares_inter_large {j j' : κ.share.J} (ne : j ≠ j') (e : κ.third.cls j = κ.third.cls j') :
    Inside σ (κ.Own j.1) 15 univ (κ.share.win j' 0 ∩ κ.share.win j 1) := by
  obtain ⟨s, j⟩ := j
  obtain ⟨s', j'⟩ := j'
  obtain ⟨rfl, e₁, e₂⟩ : s = s' ∧ _ ∧ _ := by simpa only [third, Prod.mk.injEq] using e
  have lt (j) : ((κ.listed s).kind j).1 < κ.b := (κ.fall s).kind_fall_lt _ _ j
  rw [dite_eq_left (lt j), dite_eq_left (lt j')] at e₁
  exact (h.covered s).cross j j' (fun eq => ne (eq ▸ rfl)) (congrArg Fin.val (Option.some.inj e₁)) e₂

/-- Proposition 25.15(c), for the remainder of the side copy (G5). -/
private theorem Good.third_rest_absorbed (j) : κ.third.copy.rest j ≤ span (g.AbsorbedAt (.inr (κ.share.org j))) := by
  refine κ.third.rest_le (nodeBased_padTree_mid ..) ⟨?_, ?_⟩ (h.short_target _) ?_ ?_ ?_ ?_
  iterate 2 exact fun _ _ _ _ e e' => ⟨e, forget_injective (Prod.mk.inj (h.node e')).1⟩
  · rintro i _ ne e ⟨⟩
    exact h.absorbed_of_large (sort_org _) (h.shares_inter_large ne.symm e.symm)
  · rintro _ i ne e ⟨⟩
    exact h.absorbed_of_large ((sort_org _).trans (Prod.mk.inj e).1.symm) (h.shares_inter_large ne e)
  · rintro _ W ⟨⟩ hW
    exact h.absorbed_inter (sort_org _) hW ((h.covered _).win_zero _)
  · rintro _ W ⟨⟩ hW
    exact h.absorbed_inter (sort_org _) hW ((h.covered _).win_one _)

/-- Proposition 25.15(c), for the cross terms that arise when the copies of the shares of one side are merged. -/
private theorem Good.third_cross_absorbed (t : g.Prim × F2) :
    κ.third.copy.cross κ.setting.side t ≤ span (g.AbsorbedAt (.inr t.1)) := by
  refine (κ.third.cross_le _ t (nodeBased_padTree_mid ..) (h.short_target (g.nameFrame (.inr t.1))) ?_ ?_).trans
    (span_mono fun W hW => h.base_name _ W (hW.mono le_sup_right (by omega) subset_rfl subset_rfl))
  · rintro j rfl
    rfl
  · rintro ⟨s, j⟩ hj ⟨s', j'⟩ hj' e
    obtain rfl : s = s' := (sort_org ⟨s, j⟩).symm.trans
      ((congrArg (fun t => κ.sort (g.lane (.inr t.1))) (hj.trans hj'.symm)).trans (sort_org ⟨s', j'⟩))
    exact congrArg _ (Naming.toName_injective _ _ _ (h.short s) e)

/-- The gadgets of a good coding satisfy all the inclusions that the identity and the hybrids need. -/
theorem Good.setting (geo : g.Good) : κ.setting.Good where
  next_cont := geo.next_cont
  next_win := geo.next_win
  next_rank := geo.next_rank
  lane_root := geo.lane_root
  lane_leg := geo.lane_leg
  lane_half := geo.lane_half
  lane_opt := geo.lane_opt
  hwin_tag := geo.hwin_tag
  cross := geo.cross
  S_cell := geo.S_cell
  S_idle := geo.S_idle
  idle_cell := geo.idle_cell
  cell_idle := geo.cell_idle
  cell _ := rfl
  mid d := κ.norm.pairWin_subset_out (o := d) subset_rfl
  second v lam a := (h.hwin _ lam a).trans (κ.second.pairWin_subset_out (o := v) subset_rfl _ _)
  third j lam a := (h.hwin _ lam a).trans (κ.third.pairWin_subset_out (o := j) subset_rfl _ _)
  open_rest d := mul_le_base (h.opening_rest_absorbed d)
  norm_rest d := mul_le_base (h.norm_rest_absorbed d)
  norm_cross n := mul_le_base (h.norm_cross_absorbed n)
  second_rest v := mul_le_base (n := .inl v) (h.second_rest_absorbed v)
  share_rest u := le_base (h.share_rest_absorbed u)
  third_rest j := le_base (h.third_rest_absorbed j)
  third_cross t := le_base (h.third_cross_absorbed t)

end Lane.Coding

end Pke.IndependentFactors
