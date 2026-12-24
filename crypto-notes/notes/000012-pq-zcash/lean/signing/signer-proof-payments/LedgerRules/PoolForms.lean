import LedgerRules.ClosedTestGood
/-! goodU with rl or mv on top (the pool's forms). -/
set_option maxRecDepth 20000
namespace CompiledCircuits.PaymentCircuits
variable [S : CompiledCircuits.PaymentCircuits.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
variable (c : CompiledCircuits.Cfg) (z : Fs)
def TreeP (l : List (ℕ × Asg)) (p : Bool) (G : Lg) (D0 : Finset TowerProofs.SqueezeOracle.Ent) (y : Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Rows z.b z.d.xb x.1 x.2) ∧ (x.1 = 1 ∨ x.1 = 5 → Logs G x.2) ∧ (x.1 = 11 ∨ x.1 = 12 → LogsR D0 x.1 x.2)) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ ∃ w, (cond p 11 7, w) ∈ l ∧ y = d4 w 169
variable {c z} {key : W4} (t : recOk c z key = true) {p : Bool}
include t
attribute [local irreducible] shOk txOk frOk cacOk rowsOk okQ
attribute [local irreducible] oneOk App2 FrameRows.Frm CachedHistory.Val CachedHistory.Kid Sem Cfg.DecK calC calP stP vin kA kT trap Rows Svc recs LogsR rt cE in
/-- the premises of node_U0 on one stamp. X keeps keyed steps only on chains from cE 9. Svc: the service join -/
theorem goodP (n : c.ts = 1) {G} (g : Cfg.AllK c.chid G) : let I := c.instQ n c.chid QuadByteHash.p12; ∃ tb, ∀ l D0 y, TreeP c z l p G D0 y → (Dec c z tb l G ∧ Fine I.x.o (cE c 9) (cal c z I tb l)) ∧ ∀ D vs as sg rr, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D →
    Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I X w) → (∀ x ∈ l, x.1 = 11 ∨ x.1 = 12 → ∀ u ∈ recs z.d x.1 x.2, rr u.1.1 u.1.2 = true) →
    let O := pool c z I l; let H := outQuad c.P true c.dQuad c.m; LostC c z l ∨ (∀ x ∈ O, GoodFrame I c.P H sg (fun _ _ => true) rr c.d 1 kA x) ∧ Links (O.map (·.1)) ∧ (∃ x ∈ O.map (·.1), y = d4 x.2 169) ∧
      (∀ s ∈ O.flatMap (·.2.2), s.hu) ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as ((O.flatMap (·.2.2)).flatMap (·.base)) := by
  intro I; obtain ⟨-, -, a⟩ := parts t; obtain ⟨⟨ok, -, two, m8⟩, -⟩ := dial t
  obtain ⟨t1, h1⟩ := tabQ (xb := z.d.xb) n (h_nat false) (cac_h (cac t (.head _))) g ⟨S.ok.2.1, rfl⟩
  obtain ⟨t5, h5⟩ := tabQ (xb := z.d.xb) n (cutQuad_ok (o := I.o) c.vt_nat).natural (payQ t) g ⟨rfl, rfl⟩
  refine ⟨fun i => if i = 1 then t1 else t5, fun l D0 y ⟨r, k, w0, top⟩ => ?_⟩
  have fi : Fine I.x.o (cE c 9) (cal c z I (fun i => if i = 1 then t1 else t5) l) := (lift_dom _).fine.app (.flat fun ⟨i, w⟩ m => by
    dsimp only; split; exacts [calC_fine ok two m8 fun q => by subst q; exact (h1 w (r _ m).1.2 ((r _ m).2.1 (.inl rfl))).2, Dom.fine <| calP_dom ok two fun q => by subst q; exact (h5 w (r _ m).1.2 ((r _ m).2.1 (.inr rfl))).2])
  refine ⟨⟨fun w => ⟨fun m => (h1 w (r _ m).1.2 ((r _ m).2.1 (.inl rfl))).1, fun m => (h5 w (r _ m).1.2 ((r _ m).2.1 (.inr rfl))).1⟩, fi⟩, fun D vs as sg rr nc nx u cx sv s => ?_⟩
  refine Classical.or_iff_not_imp_left.2 fun nl => ?_
  have u1 := (append_subset.1 u).1; replace u := (append_subset.1 (List.Subset.trans fi.2 (rt_mono u))).2; replace u := fun x (m : x ∈ l) => forall_mem_flatMap.1 (fun _ q => u q) x m; have r' := fun x m => (r x m).1
  have c4 : ∀ i ∈ ids, i < 5 → i ∈ [1, 2, 3, 4] ∧ wide i = false  := by decide
  have c5 : ∀ i ∈ ids, 4 < i → i ≠ 10 → i ∈ [5, 6, 7, 65, 12, 11, 16, 17, 18, 19] := by decide
  have P : ∀ x ∈ l, 4 < x.1 → x.1 ≠ 10 → _ := fun x m p q => appP (I := I) (D := D) (sg := sg) rfl two n (c5 _ (r' x m).1 p q) (a _ (r' x m).1) (r' x m).2 (by have := u x m; rw [if_neg (by omega)] at this; exact fun _ q => rt_sub (this _ q)) (s x m)
  have V : ∀ w, (10, w) ∈ l → _ := fun w m => valC n ok nx m8 (nc.mono rt_sub) (sg := sg) (lk := fun _ _ => true) (rr := rr) (a := c.d) (alg := 1) (r' _ m).2 ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 (by decide : 4 < 10)) (cac t (by decide)) (u _ m)
  have e : ∀ {Φ : O2 → Prop}, (∀ x ∈ l, 4 < x.1 → Φ (ob c z.b z.d.f (x.1 != 10) x, kn x.1, stp c z I x)) → ∀ x ∈ pool c z I l, Φ x := fun h => forall_mem_map.2 fun x m => h x (mem_filter.1 m).1 (of_decide_eq_true (mem_filter.1 m).2)
  refine ⟨e fun ⟨i, w⟩ m p => ⟨(frame (a _ (r' _ m).1) (r' _ m).2).2.1 p, ?_, rfl⟩, ?_, ⟨_, mem_map_of_mem (mem_map_of_mem (mem_filter.2 ⟨top.1, by cases p <;> rfl⟩)), top.2⟩, fun p v => ?_, u1, fun p q v => ?_⟩
  · by_cases q : i = 10
    · subst q; exact (V w m).1
    · rw [stp, if_neg q, bne_iff_ne.2 q]; exact (P _ m p q).1
  · rw [pool, map_map]; exact links_cut a (Y := (4 < ·)) (q := (· != 10)) (by simp only [decide_eq_true_eq, bne_iff_ne]; omega) r' k
  · obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2 → _) (fun x _ _ v => ?_) x m
    unfold stp at v; split at v; · cases mem_singleton.1 v; trivial
    exact stP_kind.1 _ v
  rw [flatMap_assoc] at v; obtain ⟨x, m, v⟩ := mem_flatMap.1 v; revert v; refine e (Φ := fun x => _ ∈ x.2.2.flatMap _ → _) (fun ⟨i, w⟩ m p v => ?_) x m
  unfold stp at v; split at v
  · next q =>
    cases q; cases mem_singleton.1 v
    refine .inr (.inr (sem_x (opsQuad_ord ..) (opsQuad_ends _ _ _ _) cx.rt (fun _ q => cx.rt.2.2.2.1 (files_px (o := I.o) _ _ _ ▸ q)) nx ((V w m).2 ((keptK real_graph ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 p) rfl (l := cach c z l) S.ok.1.1 (forall_mem_map.2 fun x m => ?_) (forall_mem_map.2 fun x m => ⟨rfl, ?_⟩)
      (links_cut a (Y := (· < 5)) (q := fun _ => true) (by simp only [decide_eq_true_eq]; omega) r' k)
      (link_cut a (forall_mem_cons.2 ⟨r' _ m, r'⟩) (Links.mem k (mem_map_of_mem m) rfl) (Y := (· < 5)) (by simp))).resolve_left fun y => nl ⟨w, m, lost_pin (forall_mem_map.2 fun _ _ => ⟨rfl, rfl, rfl⟩) (by have := S.ok.1.1; omega) y⟩))))
    all_goals obtain ⟨m, p⟩ := mem_filter.1 m; replace p := of_decide_eq_true p; have j := r' x m; have i := c4 _ j.1 p; have f := (frame (p := true) (a _ j.1) j.2).2.2 p
    · exact ⟨j.2.sat i.2, f, if_pos p, rfl⟩
    · exact keepsC n ok nx m8 i.1 j.2 f (cac t (mem_append_left [10] i.1)) (by have := u x m; rwa [if_pos (.inl p)] at this) (fun q => by rw [q]; exact (h1 _ (q ▸ j.2) ((r x m).2.1 (.inl q))).2) fun q => sv _ (q ▸ m)
  · next q =>
    obtain ⟨⟨⟩, ⟨⟩⟩ := stP_kind.2 _ _ v
    exact .inr (.inl ((P _ m p q).2 rfl (h5 w (r' _ m).2 ((r _ m).2.1 (.inr rfl))).2))
#print axioms goodP
end CompiledCircuits.PaymentCircuits
