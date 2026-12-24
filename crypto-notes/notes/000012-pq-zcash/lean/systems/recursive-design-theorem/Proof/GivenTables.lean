import RecursiveGate.HashCasesClosed
/-! One stamp with GIVEN inner tables (no log, no decoder). -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory
variable {c : Cfg} {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map} (h : c.ts = 1) {R : Rel Ck} (hN : R.Natural) {w : Asg} (z1 : w 168 = 1#64) (z2 : ∀ i < cap, Leaf.BK Leaf.RealLg (RowChecker.blk w i)) (z3 : (glueC b).Sat w) {T : ℕ → ℕ → UInt64}
include hN z1 z2 z3
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem q_given (k : c.checkQ R b cap j p L gh m g = true) (H : (∀ j < 8, w (m.c (204 + 6 * j)) = 0 ∨ w (m.c (204 + 6 * j)) = 1) → ChildWeights.Tab.Holds ⟨16384, T, fun i => ⟨w (m.c (193 + i))⟩, c.chid, QuadByteHash.p12⟩) :
    let o := (c.instQ h c.chid QuadByteHash.p12).o; c.cut.inn o (R.port (val o) (wit L decW w)) (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows := by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.cons.injEq, and_true] at k
  obtain ⟨⟨⟨⟨⟨⟨o, n⟩, k⟩, -⟩, sv⟩, -⟩, -⟩ := k
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows real_graph (c.instQ h c.chid QuadByteHash.p12).real z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  exact inn_of h n o b3 fun b => holds_congr (fun i l => by dsimp only; rw [sv i (by omega), ev_vr]) (H fun j l => by
    have := b j l; rwa [show 204 + 6 * j = 193 + (11 + 6 * j) by omega, sv _ (by omega), ev_vr, ← Nat.add_assoc] at this)
theorem s_given (k : c.checkSv R b cap j p L gh m g = true) (H : (∀ j < 8, w (m.c (204 + 6 * j)) = 0 ∨ w (m.c (204 + 6 * j)) = 1) → ChildRows.Tab.Holds ⟨4096, T, fun i => ⟨w (m.c (193 + i))⟩, c.chid, QuadByteHash.p12⟩) :
    Chains (ox h) (R.port (LedgerRules.ChainCircuits.val (ox h)) (wit L decW w)) (c.tabSv T) := by
  simp only [checkSv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, -⟩, sv⟩, -⟩, -⟩ := k
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows real_graph (c.instQ h c.chid QuadByteHash.p12).x.real z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  exact (chains_of h (t := ⟨4096, T, fun i => ⟨w (m.c (193 + i))⟩, c.chid, QuadByteHash.p12⟩) (σ := fun i => ev w (gh.2.var i)) ⟨rfl, rfl⟩ (fun i l => by rw [sv i l, ev_vr]) b3 fun b => H fun j l => by
    have := b j l; rw [show 204 + 6 * j = 193 + (11 + 6 * j) by omega]; exact this.imp (congrArg UInt64.toBitVec) (congrArg UInt64.toBitVec)).tab rfl rfl
omit hN z1 z2 z3
theorem q_text (k : c.checkQ R b cap j p L gh m g = true) : ∃ f v, HiddenChild.checkAsk (HiddenChild.SP c.chid) (tableC b) cap f v m g.1 g.2 = true := by simp only [checkQ, Bool.and_eq_true] at k; exact ⟨_, _, k.1.1.1.2⟩
theorem s_text (k : c.checkSv R b cap j p L gh m g = true) : ∃ f v, ServiceTables.checkAsk (ServiceTables.SP c.chid) (tableC b) cap f v m g.1 g.2 = true := by simp only [checkSv, Bool.and_eq_true] at k; exact ⟨_, _, k.1.1.1.2⟩
theorem cut_nat : c.cut.R.Natural := (cutQuad_ok (o := opsB 0 .z) c.vt_nat).natural
theorem rows_x (I : Inst) : rowsC I.x.o = rowsC I.o := rfl
end CompiledCircuits.Cfg
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg)
variable (c : CompiledCircuits.Cfg) (z : Fs) (n : c.ts = 1) (tb : ℕ → Asg → ℕ → ℕ → UInt64) (l : List (ℕ × Asg))
/-- rows, links, a seal that shows y; tb holds the inner rows of hs and pay -/
def Given (y : Dg) : Prop := let o := (c.instQ n c.chid QuadByteHash.p12).o; (∀ x ∈ l, x.1 ∈ ids ∧ Rows z.b z.d.xb x.1 x.2) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ (∃ w, (65, w) ∈ l ∧ y = d4 w 169) ∧
  (∀ w, (1, w) ∈ l → c.cut.inn o ((hR false).port (val o) (wit z.e.h.p.2 decW w)) (rowsT c z.e.h (tb 1 w) w)) ∧ ∀ w, (5, w) ∈ l → c.cut.inn o (c.cut.R.port (val o) (wit z.d.q.p.2 decW w)) (rowsT c z.d.q (tb 5 w) w)
variable {c z n tb l} {key : W4} (t : recOk c z key = true)
include t
attribute [local irreducible] shOk txOk frOk cacOk rowsOk okQ
attribute [local irreducible] oneOk App2 FrameRows.Frm CachedHistory.Val CachedHistory.Kid Sem calC calP stP vin kA kT trap Rows Svc rt cE in
theorem goodG {y} (g : Given c z n tb l y) : let I := c.instQ n c.chid QuadByteHash.p12; Fine I.x.o (cE c 9) (cal c z I tb l) ∧ ∀ D vs as sg lk rr, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D →
    Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I X w) → (∀ x ∈ l, ∀ σ ∈ sgs c z.d x.1 x.2, ∀ u, c.Ver σ u → sg u.1 u.2 = true) →
    let O := pool c z I l; let H := outQuad c.P true c.dQuad c.m; LostC c z l ∨ (∀ x ∈ O, GoodFrame I c.P H sg lk rr c.d 1 kA x) ∧ Links (O.map (·.1)) ∧ (∃ x ∈ O.map (·.1), y = d4 x.2 169) ∧
      Files I.o c.P H sg c.d 1 [] (O.flatMap (·.2.2)) ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as ((O.flatMap (·.2.2)).flatMap (·.base)) := by
  intro I; obtain ⟨⟨-, g8⟩, -, a⟩ := parts t; obtain ⟨⟨ok, -, two, m8⟩, -⟩ := dial t; obtain ⟨r', k, ⟨w0, top⟩, h1, h5⟩ := g
  have fi : Fine I.x.o (cE c 9) (cal c z I tb l) := (lift_dom _).fine.app (.flat fun ⟨i, w⟩ m => by
    dsimp only; split; exacts [calC_fine ok two m8 fun q => by subst q; exact h1 w m, Dom.fine <| calP_dom ok two fun q => by subst q; exact h5 w m])
  refine ⟨fi, fun D vs as sg lk rr nc nx u cx sv s => ?_⟩
  refine Classical.or_iff_not_imp_left.2 fun nl => ?_
  have u1 := (append_subset.1 u).1; replace u := (append_subset.1 (List.Subset.trans fi.2 (rt_mono u))).2; replace u := fun x (m : x ∈ l) => forall_mem_flatMap.1 (fun _ q => u q) x m
  have c4 : ∀ i ∈ ids, i < 5 → i ∈ [1, 2, 3, 4] ∧ wide i = false  := by decide
  have c5 : ∀ i ∈ ids, 4 < i → i ≠ 10 → i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19] := by decide
  have P : ∀ x ∈ l, 4 < x.1 → x.1 ≠ 10 → _ := fun x m p q => appP (I := I) (lk := lk) (rr := rr) rfl nc g8 two n (c5 _ (r' x m).1 p q) (a _ (r' x m).1) (r' x m).2 (by have := u x m; rw [if_neg (by omega)] at this; exact fun _ q => rt_sub (this _ q)) (s x m)
  have V : ∀ w, (10, w) ∈ l → _ := fun w m => valC n ok nx m8 (nc.mono rt_sub) (sg := sg) (lk := lk) (rr := rr) (a := c.d) (alg := 1) (r' _ m).2 ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 (by decide : 4 < 10)) (cac t (by decide)) (u _ m)
  have e : ∀ {Φ : O2 → Prop}, (∀ x ∈ l, 4 < x.1 → Φ (ob c z.b z.d.f (x.1 != 10) x, kn x.1, stp c z I x)) → ∀ x ∈ pool c z I l, Φ x := fun h => forall_mem_map.2 fun x m => h x (mem_filter.1 m).1 (of_decide_eq_true (mem_filter.1 m).2)
  refine ⟨e fun ⟨i, w⟩ m p => ⟨(frame (a _ (r' _ m).1) (r' _ m).2).2.1 p, ?_, rfl⟩, ?_, ⟨_, mem_map_of_mem (mem_map_of_mem (mem_filter.2 ⟨top.1, rfl⟩)), top.2⟩, fun p q v => ?_, u1, fun p q v => ?_⟩
  · by_cases q : i = 10
    · subst q; exact (V w m).1
    · rw [stp, if_neg q, bne_iff_ne.2 q]; exact (P _ m p q).1
  · rw [pool, map_map]; exact links_cut a (Y := (4 < ·)) (q := (· != 10)) (by simp only [decide_eq_true_eq, bne_iff_ne]; omega) r' k
  · obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2 → _) (fun x _ _ v => ?_) x m
    unfold stp at v; split at v; cases mem_singleton.1 v; exact (stP_kind.1 _ _ v).elim
  rw [flatMap_assoc] at v; obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2.flatMap _ → _) (fun ⟨i, w⟩ m p v => ?_) x m
  unfold stp at v; split at v
  · next q =>
    cases q; cases mem_singleton.1 v
    refine .inr (.inr (sem_x (opsQuad_ord ..) (opsQuad_ends _ _ _ _) cx.rt (fun _ q => cx.rt.2.2.2.1 (files_px (o := I.o) _ _ _ ▸ q)) nx ((V w m).2 ((keptK real_graph ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 p) rfl (l := cach c z l) S.ok.1.1 (forall_mem_map.2 fun x m => ?_) (forall_mem_map.2 fun x m => ⟨rfl, ?_⟩)
      (links_cut a (Y := (· < 5)) (q := fun _ => true) (by simp only [decide_eq_true_eq]; omega) r' k)
      (link_cut a (forall_mem_cons.2 ⟨r' _ m, r'⟩) (Links.mem k (mem_map_of_mem m) rfl) (Y := (· < 5)) (by simp))).resolve_left fun y => nl ⟨w, m, lost_pin (forall_mem_map.2 fun _ _ => ⟨rfl, rfl, rfl⟩) (by have := S.ok.1.1; omega) y⟩))))
    all_goals obtain ⟨m, p⟩ := mem_filter.1 m; replace p := of_decide_eq_true p; have j := r' x m; have i := c4 _ j.1 p; have f := (frame (p := true) (a _ j.1) j.2).2.2 p
    · exact ⟨j.2.sat i.2, f, if_pos p, rfl⟩
    · exact keepsC n ok nx m8 i.1 j.2 f (cac t (mem_append_left [10] i.1)) (by have := u x m; rwa [if_pos (.inl p)] at this) (fun q => by rw [q]; exact h1 _ (q ▸ m)) fun q => sv _ (q ▸ m)
  · next q =>
    obtain ⟨⟨⟩, ⟨⟩⟩ := stP_kind.2 _ _ v
    exact .inr (.inl ((P _ m p q).2 rfl (h5 w m)))
end CompiledCircuits.DerivationTables
