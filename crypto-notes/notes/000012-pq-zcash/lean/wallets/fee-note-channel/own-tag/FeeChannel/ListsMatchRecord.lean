import FeeChannel.ListReaderSessions
/-! With tagd the lists give all that the head reader's record (nf asks, no age cap) gives, and the balance at the tip. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe Safe.Fam PS LightReaderBox
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {au vr : W} {k G d tip : Nat} {dg : Lst → W} {bs : List (Rwf W)} {ms : Ms W} {Fm : Fam o P Hs} {Lg}
  {b : Rwf W} (on : ∀ c, P.off c = false)
include on
theorem rcH_O {c0} (A : AllOwn X k au vr bs ms Fm d Lg c0) {x} (z : c0 := by trivial) : RcH o P Hs X au vr k bs ms x ↔ RcO o P Hs X k au vr bs x ∨ x ∈ (X.mintI o P au vr ms).map (·.ft o) := by
  refine ⟨fun r => ?_, (·.elim rcO_H fun m => .base (mem_append_right _ m))⟩
  induction r with
  | base m => exact (mem_append.1 m).imp_left fun m => .base (mem_append_left _ m)
  | @next x _ y r m u v ih =>
    obtain ⟨b, mb, rfl⟩ := mem_map.1 m
    have nm (n : ∀ t y, x ≠ .hld t y) := ih.resolve_right fun m => by obtain ⟨_, m, rfl⟩ := mem_map.1 m; obtain ⟨_, _, _, _, rfl⟩ := mem_mintI.1 ‹_ ∈ X.mintI o P au vr ms›; exact n _ _ rfl
    obtain ⟨u1, u2⟩ := Bool.and_eq_true_iff.1 u
    obtain ⟨u2, u3⟩ := Bool.and_eq_true_iff.1 u2
    rw [on, Bool.false_or] at u2
    cases x with
    | rcv => exact .inl (.next (nm nofun) m (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨u1, rfl⟩, Bool.and_eq_true_iff.2 ⟨u2, u3⟩⟩) v)
    | snt => exact .inl (.next (nm nofun) m (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨u1, rfl⟩, Bool.and_eq_true_iff.2 ⟨u2, Decidable.by_contra fun n => by
        have : y ∈ Option.getD (ite _ _ _) [] := v
        erw [ite_eq_right n] at this; cases this⟩⟩) v)
    | hld t w => exact .inl (A.2 t w r b mb (contains_iff_mem.1 u3) z y (by have : y ∈ (X.ownM o P au vr _).getD [] := v; rwa [ownM_vw] at this))
    | own => cases u1
omit on in
theorem words_vw {s} (c : b.2.pairs.length = b.2.n.toNat) : (Vle (view o P s (b.2.A o) (X.hed o b)) (vw o P X k b) → ∀ l, words o P s (X.hed o b) = some l → l = filed P b) ∧
    (Vle (vw o P X k b) (view o P s (b.2.A o) (X.hed o b)) → words o P s (X.hed o b) = some (filed P b)) := by
  have e : (range b.2.n.toNat).mapM (vw o P X k b).cel = some (b.2.pairs.map some) := (mapM_tot fun _ _ => rfl).trans (congrArg some (ext_getElem (by simp [c]) fun i h _ => by
    simp only [length_map, length_range] at h
    simp [Body.at, h, getElem?_eq_getElem (c ▸ h)]))
  have f : (b.2.pairs.map some).filterMap (·.map fun g => if b.2.x.toNat = b.1 / P.E then g.1 else g.2) = filed P b := by simp [filed, filterMap_map]
  exact ⟨fun h l u => by obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 u; cases e.symm.trans (OLe.mapM h.2.1 _ ‹mapM _ _ = _›); exact f,
    fun h => Option.map_eq_some_iff.2 ⟨_, OLe.mapM h.2.1 _ e, f⟩⟩
/-- THE BALANCE: after exactT it lists exactly the notes of the head reader's record whose nullifier does not show -/
theorem balT_exact {ar : Arch W (Hs.S W)} {ch a} (lt : Lit o P Hs X ms ar ch au vr) (nd : ((rows ch).map (·.2.A o)).Nodup) (c : ∀ b ∈ rows ch, b.2.pairs.length = b.2.n.toNat)
    {c0} (A : AllOwn X k au vr (rows ch) ms Fm d Lg c0) (e : ∀ x, x ∈ a.S ↔ RcO o P Hs X k au vr (rows ch) x) (z : c0 := by trivial) : ∃ l, X.balT o P Hs au vr (X.indexH o P G dg k tip (rows ch) ms) a = some l ∧
      ∀ n, n ∈ l ↔ ∃ t y, RcH o P Hs X au vr k (rows ch) ms (.hld t (y, n)) ∧ ar.live o P Hs (y.mkk o P n) = true := by
  have tu {y} (m : y ∈ heads a) : ∃ b ∈ rows ch, X.hed o b = y := by
    obtain ⟨x, _, e⟩ | ⟨b, u, _, e⟩ := rcH_sound on (rcO_H (ms := ms) ((e _).1 (mem_heads.1 m)))
    · cases x <;> cases e
    · exact ⟨b, u, Ft.own.inj e⟩
  have w {b} (m : b ∈ rows ch) := (words_vw (c b m)).2 (view_true (G := G) (dg := dg) (X := X) (k := k) (tip := tip) (ms := ms) on nd m)
  obtain ⟨l, p⟩ := Option.isSome_iff_exists.1 (Sys.mapM_all.2 fun h (m : h ∈ heads a) => show ((words o P (X.indexH o P G dg k tip (rows ch) ms) h).map (h.t / P.E, ·)).isSome = true by
    obtain ⟨b, u, rfl⟩ := tu m; rw [w u]; rfl)
  have sp {t y} (r : RcH o P Hs X au vr k (rows ch) ms (.hld t y)) : (l.any fun u => u.2.contains (X.wordF o P Hs (.hld t y) u.1)) = !ar.live o P Hs (y.1.mkk o P y.2) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← ((lt.heads on).2 t y r).2, any_eq_true]
    refine ⟨fun ⟨u, m, v⟩ => ?_, fun ⟨b, m, v⟩ => have v := (Bool.and_eq_true_iff.1 (Sys.hit_files v)).2
      ⟨(b.1 / P.E, filed P b), ((Sys.mapM_mem p).2 _).2 ⟨_, mem_heads.2 ((e _).2 (A.2 t y r b m (contains_iff_mem.1 v) z _ (.head _))), by rw [w m]; rfl⟩, v⟩⟩
    obtain ⟨h, mh, q⟩ := ((Sys.mapM_mem p).2 u).1 m
    obtain ⟨b, mb, rfl⟩ := tu mh
    rw [w mb] at q; cases q
    obtain ⟨x, r', e⟩ | ⟨_, _, _, ⟨⟩⟩ := rcH_sound on r
    cases x <;> cases e
    exact ⟨b, mb, (hit_vw on (x := .hld t y)).trans (Bool.and_eq_true_iff.2 ⟨decide_eq_true (lt.td.above _ r' b mb v), v⟩)⟩
  refine ⟨_, Option.map_eq_some_iff.2 ⟨l, p, rfl⟩, fun n => mem_eraseDups.trans (mem_filterMap.trans ⟨fun ⟨x, m, v⟩ => ?_, fun ⟨t, y, r, v⟩ =>
    ⟨_, mem_append.2 (((rcH_O on A z).1 r).imp_left (e _).2), by simp only [sp r, v]; rfl⟩⟩)⟩
  have r := (rcH_O on A z).2 ((mem_append.1 m).imp_left (e _).1)
  cases x with
  | hld t y => simp only [sp r, Option.ite_none_left_eq_some, Bool.not_eq_true', Bool.not_eq_false, Option.some.injEq] at v; obtain ⟨v, rfl⟩ := v; exact ⟨t, y.1, r, v⟩
  | _ => cases v
omit on in
/-- the count premise holds on witnessed chains -/
theorem rows_cnt {Sg D lv vs Z M} (H : Fm.Ok Sg D lv vs Z M) (er : Z.map (fun y => (y.t, y.b)) = bs) : ∀ b ∈ bs, b.2.pairs.length = b.2.n.toNat :=
  er ▸ forall_mem_map.2 fun z m => (H.body z m).1.count.2.2.1
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.balT_exact
#print axioms LedgerRules.ChainCircuits.FeePay.rcH_O
#print axioms LedgerRules.ChainCircuits.FeePay.rows_cnt
