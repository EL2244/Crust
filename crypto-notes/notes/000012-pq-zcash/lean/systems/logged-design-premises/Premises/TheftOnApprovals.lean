import Join.FlatStageMean
import Join.RaidBytes
/-! Theft on octets AND approvals. An approval's witness is only shown to exist: no finder reads it. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
section
variable {S : Sys} {B : Heads S} {M : Main S}
/-- No node type; bod lists the bodies read; with a selected record come all groups on its stub. -/
structure Use.Low (U : Use B M) where
  k : B.Kd
  leaf : ∀ id, S.leaf id ∧ B.cls id = k
  gs : S.Ty → S.Hd → Finset S.Sl
  gs_sub : ∀ id hd, gs id hd ⊆ S.slots id
  cut : S.Hash → U.Cut
  g_eq : U.g = fun a => cut (S.h a)
  w0 : S.Wit
  bod : M.Run → List (S.Rec × S.Body)
  chk : ∀ H, M.Open H → ∀ z ∈ bod H, S.Check z.1 z.2
  tops : ∀ H, ∀ z ∈ M.tops H, (z.1.rc, z.2) ∈ bod H
  whole : ∀ H, M.Open H → U.Win H → ∀ z ∈ U.sel H, S.pick z.1.id z.1.nv ∈ gs z.1.id z.1.hd ∧
    ∀ c ∈ gs z.1.id z.1.hd, ∃ nv b, ({z.1 with nv := nv}, b) ∈ bod H ∧ S.pick z.1.id nv = c
namespace Use.Low
variable {U : Use B M} (L : U.Low) (H : M.Run)
/-- Absent groups hold ONE fixed body, so that no choice can plant a pair there. -/
def Ok (π : Shf S) : Prop := (S.Chain (M.L H) π.rc ∧ ∀ c ∉ L.gs π.rc.id π.rc.hd, π.bd c = Classical.choice ⟨π.bd c⟩) ∧ S.Fresh (M.L H) π.rc ∧
  ∀ c ∈ L.gs π.rc.id π.rc.hd, S.pick π.rc.id (π.nv c) = c ∧ (π.r c, π.bd c) ∈ L.bod H
def Out (π : Shf S) : Prop := M.Open H ∧ π ∈ LoggedLedger.pick fun π' => L.Ok H π' ∧ π'.rc.q 0 = π.rc.q 0
/-- The one-run finder on d bytes: the strings under first digests, in bodies, held openings and heads. -/
def strs : List S.Str := (L.bod H ++ U.held H).flatMap (fun z => B.calls z.1.id (z.2.τ 0)) ++
  (U.sel H).flatMap fun z => z.2.toList.flatMap (B.hcalls z.1.id)
def Split : Prop := Found (B.g L.k) (L.strs H)
noncomputable def wits (w : Shf S → S.Sl → S.Wit) : List S.Wit := (U.sel H).map fun z =>
  (LoggedLedger.pick fun π => L.Ok H π ∧ π.rc.q 0 = z.1.q 0).elim L.w0 fun π => w π (S.pick z.1.id z.1.nv)
noncomputable def flat : Flat B.toBind M where
  gs := L.gs
  gs_sub := L.gs_sub
  ty _ := True
  k := L.k
  ty_ok id _ := L.leaf id
  Out := L.Out
  out_ok H π h := let o := (pick_mem h.2).1; ⟨h.1.1, trivial, o.1.1, o.2.1, fun c g => ⟨(o.2.2 c g).1, L.chk H h.1 _ (o.2.2 c g).2⟩⟩
  one H π π' h h' e := Option.some.inj (h.2.symm.trans (e ▸ h'.2))
  Cut := U.Cut
  cut := L.cut
  Win := U.Win
  Short H := U.Short H ∨ L.Split H
  brk H w := U.brk H (L.wits H w)
  witnessed H op wn ns w hw := by
    have nc : NoColl (B.g L.k) (L.strs H) := not_not.mp fun n => ns (.inr (found_iff.mpr n))
    have ft : ∀ z ∈ L.bod H ++ U.held H, B.fit z.1.id (grp z.1) (z.2.τ 0) ∧ (z.1.st 0).d = S.D z.1.id 0 (z.2.τ 0) := fun z m =>
      (List.mem_append.mp m).elim (fun m => ⟨B.fit_of _ _ (L.chk H op z m) 0 (Nat.zero_le _), (L.chk H op z m).1 0 (Nat.zero_le _)⟩) (U.held_ok H z)
    have sb : ∀ z ∈ L.bod H ++ U.held H, B.calls z.1.id (z.2.τ 0) ⊆ L.strs H := fun z m _ x =>
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨z, m, x⟩)
    let y : S.Qry × Option S.Sl → S.Port := fun q => if e : ∃ z ∈ L.bod H ++ U.held H, key z.1 = q then e.choose.2.y else default
    have ky : ∀ z ∈ L.bod H ++ U.held H, z.2.y = y (key z.1) := fun z m => by
      have e : ∃ z' ∈ L.bod H ++ U.held H, key z'.1 = key z.1 := ⟨z, m, rfl⟩
      obtain ⟨m', h2⟩ := e.choose_spec
      obtain ⟨q, g⟩ := Prod.mk.inj h2
      have i := (Rec.of_q q).1
      have := B.bind z.1.id (grp z.1) (z.2.τ 0) (e.choose.2.τ 0) (ft z m).1 (g ▸ i ▸ (ft _ m').1) rfl
        ((ft z m).2.symm.trans ((Rec.of_q q).2.2.1.symm.trans (i ▸ (ft _ m').2)))
        ((L.leaf _).2.symm ▸ nc_sub nc (List.append_subset.mpr ⟨sb z m, i ▸ sb _ m'⟩))
      exact (Prod.mk.inj (Sum.inl.inj this)).1.trans (show y (key z.1) = e.choose.2.y from dif_pos e).symm
    rw [← L.g_eq]
    refine U.witnessed H op wn (fun x => ns (.inl x)) y _ ⟨List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun z hz => ?_),
      fun z hz _ => ky _ (List.mem_append_left _ (L.tops H z hz)), fun z hz _ => ky _ (List.mem_append_right _ hz),
      fun o _ _ _ _ n => absurd (L.leaf _).1 n⟩
    have c := U.cover H op wn z hz
    obtain ⟨o, p, pl, eo⟩ := c.placed
    obtain ⟨in1, wh⟩ := L.whole H op wn z hz
    obtain ⟨nv0, b0, -⟩ := wh _ in1
    have : ∀ c, ∃ (nv : _) (β : S.Body), (c ∉ L.gs z.1.id z.1.hd → β = Classical.choice ⟨β⟩) ∧
        (c ∈ L.gs z.1.id z.1.hd → S.pick z.1.id nv = c ∧ ({z.1 with nv := nv}, β) ∈ L.bod H) := fun c => by
      by_cases x : c ∈ L.gs z.1.id z.1.hd
      · obtain ⟨nv, b, m, p⟩ := wh c x
        exact ⟨nv, b, (absurd x ·), fun _ => ⟨p, m⟩⟩
      · exact ⟨nv0, Classical.choice ⟨b0⟩, fun _ => rfl, (absurd · x)⟩
    choose nv β k0 k using this
    have ex : ∃ π, L.Ok H π ∧ π.rc.q 0 = z.1.q 0 := ⟨⟨z.1, nv, β⟩, ⟨⟨eo ▸ (M.accepted H o p pl).1, k0⟩, c.fresh, k⟩, rfl⟩
    have pk : LoggedLedger.pick (fun π => L.Ok H π ∧ π.rc.q 0 = z.1.q 0) = some ex.choose := dif_pos ex
    obtain ⟨ok, q⟩ := ex.choose_spec
    rw [pk, Option.elim_some]
    generalize ex.choose = π at *
    have e1 := (Rec.of_q q).1
    have e2 : π.rc.hd = z.1.hd := Sum.inl.inj (Qry.step.inj q).2.2.1
    have in2 : S.pick z.1.id z.1.nv ∈ L.gs π.rc.id π.rc.hd := by rwa [e1, e2]
    obtain ⟨p1, m⟩ := ok.2.2 _ in2
    replace m := List.mem_append_left (U.held H) m
    have g : grp (π.r (S.pick z.1.id z.1.nv)) = grp z.1 := ((if_pos (L.leaf _).1).trans (congrArg some p1)).trans (if_pos (L.leaf _).1).symm
    have kq : key (π.r (S.pick z.1.id z.1.nv)) = key z.1 := Prod.ext q g
    have rel := hw π ⟨op, q ▸ pk⟩ _ in2
    have f := ft _ m
    have s := sb _ m
    have u := ky _ m
    simp only [kq, g, show (π.r (S.pick z.1.id z.1.nv)).id = z.1.id from e1] at f s u
    rw [← u]
    rw [e1, e2] at rel
    refine ⟨rel, fun η hη => B.head z.1.id _ η _ _ f.1 ?_ ((L.leaf _).2.symm ▸ nc_sub nc (List.append_subset.mpr
      ⟨fun _ x => List.mem_append_right _ (List.mem_flatMap.mpr ⟨z, hz, List.mem_flatMap.mpr ⟨η, Option.mem_toList.mpr hη, x⟩⟩), s⟩)), _, f.1⟩
    have := c.opens η hη
    rw [← (Rec.of_q q).2.2.1] at this
    exact f.2 ▸ this
end Use.Low
end
open WitnessLedger WitnessLedger.Par Prog
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
noncomputable def Reads.gs1 (Z : Reads (F.heads is) P) (id : S.Ty) (hd : S.Hd) : Finset S.Sl := if Z.appr id then S.slots id else Z.gs id hd
/-- One stub an octet or approval: with a record the block shows all groups of its header, on the same stub. -/
def Reads.Whole1 (Z : Reads (F.heads is) P) (o : Out F P) : Prop := ∀ b ∈ o.sealed, ∀ r ∈ b.shown.map (·.1.rc), ∀ c ∈ Z.gs1 r.id r.hd,
  ∃ nv, {r with nv := nv} ∈ b.shown.map (·.1.rc) ∧ S.pick r.id nv = c
theorem top_of {M : Main S} (leaf : ∀ id, S.leaf id) {H o p} (pl : Placed (M.tops H) o p) : ∃ b, (o, b) ∈ M.tops H := by
  cases pl with
  | top m => exact ⟨_, m⟩
  | @kid rc cnt kid _ c j pl =>
    obtain ⟨n, e⟩ : ∃ n, cnt c = some n := Option.ne_none_iff_exists'.mp fun e => by have := j.2; simp [e] at this
    have := (((M.accepted H _ _ pl).2.2.1 (leaf _)).2 c _ (Option.map_eq_some_iff.mpr ⟨n, e, rfl⟩)).2
    exact absurd (congrArg List.length this) (by have := j.2; rw [List.length_ofFn]; exact (Nat.zero_lt_of_lt this).ne')
noncomputable def Game.low (Γ : Game is P) (k : F.Kd) (leaf : ∀ id, S.leaf id ∧ F.cls id = k) (wh : ∀ H, Γ.Whole1 (Γ.out H)) : Γ.ledgerGame.use.Low where
  k := k
  leaf := leaf
  gs := Γ.gs1
  gs_sub id hd := by unfold Reads.gs1; split_ifs; exacts [le_rfl, filter_subset _ _]
  cut := P.cut
  g_eq := rfl
  w0 := Γ.w0
  bod H := ((Γ.out H).sealed.flatMap (·.shown)).map fun z => (z.1.rc, z.2)
  chk H op := List.forall_mem_map.mpr fun z hz => by
    obtain ⟨b, hb, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨e, he, m⟩ := List.mem_flatMap.mp hz
    have := op.2.2 b hb e he
    rcases e with ⟨y, x⟩ | _ | y
    · rcases List.mem_cons.mp m with rfl | m
      exacts [this.1, (this.2.2 z (Option.mem_toList.mp m)).1]
    · cases m
    · exact List.mem_singleton.mp m ▸ this
  tops H z hz := List.mem_map_of_mem (List.mem_filter.mp hz).1
  whole H op w z hz := by
    obtain ⟨o, p, pl, eo⟩ := (Γ.ledgerGame.use.cover H op w z hz).placed
    have ac := Γ.M.accepted H _ _ pl
    have sl : S.pick z.1.id z.1.nv ∈ S.slots z.1.id := eo ▸ (ac.2.2.2 _ _ (ac.2.2.1 (leaf _).1).1).1
    obtain ⟨β, m⟩ := top_of (fun id => (leaf id).1) pl
    obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
    refine ⟨?_, fun c hc => ?_⟩
    · unfold Reads.gs1; split_ifs with a
      · exact sl
      rcases List.mem_append.mp hz with h | h <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      · have g := Γ.ledgerGame.read H w.1 op w.2.1 _ (Γ.ledgerGame.mem_idx.mp hi).1 _ (Γ.ledgerGame.mem_idx.mp hi).2
        have n := g.no
        rw [show grp _ = some _ from if_pos (leaf _).1] at n
        refine mem_filter.mpr ⟨sl, lt_of_eq_of_lt n ?_⟩
        have e : Γ.stm _ = _ := (trail_ok _ _).2 _ g.stm
        rw [e]; exact (Γ.ledgerGame.mem_idx.mp hi).2
      · obtain ⟨m, d⟩ := List.mem_filter.mp hi
        exact absurd ((Γ.ledgerGame.read H w.1 op w.2.1 _ (Γ.ledgerGame.mem_idx.mp m).1 _ (Γ.ledgerGame.mem_idx.mp m).2).appr (of_decide_eq_true d).1).1 a
    · obtain ⟨nv, x, y⟩ := wh H b hb z.1 (eo ▸ List.mem_map_of_mem m) c hc
      obtain ⟨z', m', e⟩ := List.mem_map.mp x
      exact ⟨nv, z'.2, List.mem_map.mpr ⟨z', List.mem_flatMap.mpr ⟨b, hb, m'⟩, congrArg (·, _) e⟩, y⟩
end
end LoggedLedger
#print axioms LoggedLedger.Use.Low.flat
#print axioms LoggedLedger.Game.low
