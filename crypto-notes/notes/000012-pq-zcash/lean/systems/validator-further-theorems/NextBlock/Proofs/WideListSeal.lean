import NextBlock.Proofs.CloserCloses
import NextBlock.Proofs.SealLength
/-! The explicit closer seals every list that an entry holds (8,192 items, 2^21 sites), in 172,000 bytes. -/
namespace ByteValidator
section
set_option linter.deprecated false
open SealFront LaidStringsModel
attribute [local irreducible] SealFront.covers Files.W Prog.wf Tables.okW layOf in
theorem ver_wide {f0 : Files Lib} {l : List Item} {lay : Item → List St} (c : f0.coversBoth) (n : l.length ≤ 8192) (s21 : sites (f0.groups l) ≤ 2 ^ 21)
    (h : ∀ i ∈ l, LaidAs f0 i (lay i)) :
    let gs := f0.groups l; let wd := f0.words f0.tb.pre f0.tb1.pre; let In := inAt (layAll lay gs)
    f0.ver l = SealLevels.back (sites gs) (front wd gs) ∧ sites gs ≤ 2 ^ 21 ∧ (∀ j, sites gs ≤ j → In j = padIn) ∧ FrontF (sites gs) (front wd gs) (frontP wd gs In) In := by
  intro gs
  have e : gs.map _ = _ := groups_sub _
  have m : ∀ g ∈ gs, g.its.size ≤ 8192 ∧ ∀ t ∈ g.its, t ∈ l ∧ g.G = if t.pair then (f0.on t.st.step).x.pair else (f0.on t.st.step).x.full := fun g m => by
    obtain ⟨s, -, y⟩ := List.mem_flatMap.1 (List.mem_filter.1 (e ▸ List.mem_map_of_mem m)).1
    rcases List.mem_pair.1 y with y | y <;> obtain ⟨y, z⟩ := Prod.ext_iff.1 y <;> dsimp only at y z <;> rw [y, z] <;>
    exact ⟨((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans (by omega), by simp +contextual⟩
  have sub : (gs.map (·.G)).Sublist [f0.x.pair, f0.x.full, f0.x.pair1, f0.x.full1] := by
    have := congrArg (List.map Prod.fst) e
    rw [List.map_map] at this
    exact (show gs.map (·.G) = _ from this) ▸ List.filter_sublist.map _
  have x := inAt_ok (W := fun t => (f0.on t.st.step).W t) (lay := lay) (gs := gs) (groups_apart _) fun g y => ⟨Prog.wf_of (by
    unfold Files.coversBoth covers at c
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    exact (c.1 _ (sub.subset (List.mem_map_of_mem y))).1.1), fun t z => by
    obtain ⟨ok, b, d, k, r⟩ := h t ((m g y).2 t z).1
    have := lay_item ok.2 k
    rw [← ((m g y).2 t z).2] at this
    unfold Item0 at this ⊢
    exact r ▸ this⟩
  refine ⟨if_pos ?_, s21, x.1, frontF (fun t => ?_) c le_rfl sub (fun g y => (m g y).1) _ x.2⟩
  · exact List.all_eq_true.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun i x => let ⟨ok, _, _, k, _⟩ := h i x; Bool.and_eq_true_iff.2 ⟨decide_eq_true ok.1, k.1.2⟩))
  · rw [Files.words, ← apply_ite Tables.pre]; exact (f0.on _).wlin t

end
set_option linter.deprecated false
open SealFront SealLevels
attribute [local irreducible] SealLevels.back Tm.sid Tables.census Tables.ok SealFront.Prog.wf LaidAs closeP PP.backP frontP Pg.Ends sortL Files.groups sites entry layAll inAt Files.words front Tm.k Tm.sz XP.verify Files.ver
theorem shut_wide {f0 : Files Lib} {its : Array Item} {lay} {ix : List ℕ} {ts : List (List Str)} (c : f0.coversBoth) (y : f0.aty.length = 32) (n : ix.length ≤ 8192)
    (s21 : sites (f0.groups (sortL (ix.map (its[·]!)))) ≤ 2 ^ 21)
    (t : ts.length ≤ 8 ∧ ∀ r ∈ ts, r.flatten.length < 2 ^ 32) (h : ∀ j ∈ ix, its[j]!.st.recs ∈ ts ∧ its[j]!.Ok (f0.nco its[j]!.st.step) ∧ LaidAs f0 its[j]! (lay its[j]!)) (g) :
    (shutP f0 its lay ix).Ends (fun s h => DeadP h ∨ s.length ≤ 172000 ∧ ∃ z, ∀ k, h.Le k → sealV theM f0 k its (ix, s) = .ok z) (2 ^ 45) g := by
  have h1 : ∀ i ∈ ix.map (its[·]!), i.st.recs ∈ ts ∧ i.Ok (f0.nco i.st.step) ∧ LaidAs f0 i (lay i) := List.forall_mem_map.2 h
  have lo : ListOk f0.nco _ := sort_ok (fun i m => ⟨(h1 i m).2.1, (h1 i m).1⟩) (by rw [List.length_map]; omega) t
  have h2 := fun i m => (h1 i ((sortL_perm _).subset m)).2.2
  obtain ⟨e1, e2, e3, e4⟩ := ver_wide c (by rw [(sortL_perm _).length_eq, List.length_map]; exact n) s21 h2
  have k := (Tm.sid_any (fd := f0.fd) (e := entry (sites (f0.groups (sortL (ix.map (its[·]!)))))) lo y fun i m => by
    have x := h2 i m
    unfold LaidAs at x
    replace x := x.1.2.1.1
    simp only [Files.fixed, Bool.and_eq_true, decide_eq_true_eq] at x
    have := (Tables.ok_of _ x.1.1.1.1.1).n
    show (f0.on i.st.step).tb.nco ≤ _
    unfold Tables.nco Tables.n6; omega).2
  rw [shutP]
  refine (Tm.ends _ g fun sid _ _ s1 s2 => (back_ends' _ _ _ _ sid _ e2 e3 e4 s2 (e1 ▸ rn_ver _ _)).mono fun sl j l => .imp_right fun ⟨r, v1, v2, v3⟩ =>
    (and_iff_right_of_imp fun ⟨_, x⟩ => seal_len c (x j (.refl j))).2 ⟨({r.1 with roots := r.2.1}, r.2.2), fun k u => ?_⟩).le ((Nat.add_le_add_left k _).trans (by norm_num))
  have v : sealV theM f0 j its (ix, sl) = .ok ({r.1 with roots := r.2.1}, r.2.2) := by
    simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok]
    exact ⟨(), lo, sid, (Sq.tm _).mono l s1, r, (congrArg (XP.verify j sid · sl) e1).trans v2, (), v3, rfl⟩
  have w : (sealV theM _ k _ _).toOption = _ := (Sq.seal' theM _ _ _).1.mono u (congrArg Except.toOption v)
  revert w; cases sealV theM _ k _ _ <;> rintro ⟨⟩; rfl
end ByteValidator
#print axioms ByteValidator.shut_wide
