import RecursiveGate.Ends
import LedgerRules.RegistryEndService
/-! The ledger's end of ONE Check, pool or block form: valid steps that derive the statement's root. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
open RecursiveGate (gtH recAll gateH Same WB xof xof_kh)
set_option autoImplicit false
variable {c : CompiledCircuits.Cfg} {z : Fs} {key : W4}
section
variable (t : recOk c z key = true)
include t
attribute [local irreducible] shOk txOk frOk cacOk rowsOk okQ
attribute [local irreducible] oneOk App2 FrameRows.Frm CachedHistory.Val CachedHistory.Kid Sem Cfg.DecK calC calP stP vin kA kT trap Rows Svc rt cE in
/-- goodH for a list with any head -/
theorem goodP (n : c.ts = 1) {G} (g : Cfg.AllK c.chid G) : let I := c.instQ n c.chid QuadByteHash.p12; ∃ tb, ∀ l, RecursiveGate.TrH c z G l → (Dec c z tb l G ∧ Fine I.x.o (cE c 9) (cal c z I tb l)) ∧ ∀ D vs as sg lk rr, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D →
    Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I X w) → (∀ x ∈ l, ∀ σ ∈ sgs c z.d x.1 x.2, ∀ u, VerO σ u → sg u.1 u.2 = true) →
    let O := pool c z I l; let H := outQuad c.P true c.dQuad c.m; LostC c z l ∨ (∀ x ∈ O, GoodFrame I c.P H sg lk rr c.d 1 kA x) ∧ Links (O.map (·.1)) ∧
      Files I.o c.P H sg c.d 1 [] (O.flatMap (·.2.2)) ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as ((O.flatMap (·.2.2)).flatMap (·.base)) := by
  intro I; obtain ⟨⟨-, g8⟩, -, a⟩ := parts t; obtain ⟨⟨ok, -, two, m8⟩, -⟩ := dial t
  obtain ⟨t1, h1⟩ := tabQ (xb := z.d.xb) n (h_nat false) (cac_h (cac t (.head _))) g ⟨S.ok.2.1, rfl⟩
  obtain ⟨t5, h5⟩ := tabQ (xb := z.d.xb) n (cutQuad_ok (o := I.o) c.vt_nat).natural (payQ t) g ⟨rfl, rfl⟩
  refine ⟨fun i => if i = 1 then t1 else t5, fun l ⟨r, k⟩ => ?_⟩
  replace r := fun x m => (r x m).imp_right fun u (j : x.1 = 1 ∨ x.1 = 5) => u (by rcases j with j | j <;> rw [j]; exact S.ok.2.1)
  have fi : Fine I.x.o (cE c 9) (cal c z I (fun i => if i = 1 then t1 else t5) l) := (lift_dom _).fine.app (.flat fun ⟨i, w⟩ m => by
    dsimp only; split; exacts [calC_fine ok two m8 fun q => by subst q; exact (h1 w (r _ m).1.2 ((r _ m).2 (.inl rfl))).2, Dom.fine <| calP_dom ok two fun q => by subst q; exact (h5 w (r _ m).1.2 ((r _ m).2 (.inr rfl))).2])
  refine ⟨⟨fun w => ⟨fun m => (h1 w (r _ m).1.2 ((r _ m).2 (.inl rfl))).1, fun m => (h5 w (r _ m).1.2 ((r _ m).2 (.inr rfl))).1⟩, fi⟩, fun D vs as sg lk rr nc nx u cx sv s => ?_⟩
  refine Classical.or_iff_not_imp_left.2 fun nl => ?_
  have u1 := (append_subset.1 u).1; replace u := (append_subset.1 (List.Subset.trans fi.2 (rt_mono u))).2; replace u := fun x (m : x ∈ l) => forall_mem_flatMap.1 (fun _ q => u q) x m; have r' := fun x m => (r x m).1
  have c4 : ∀ i ∈ ids, i < 5 → i ∈ [1, 2, 3, 4] ∧ wide i = false  := by decide
  have c5 : ∀ i ∈ ids, 4 < i → i ≠ 10 → i ∈ [5, 6, 7, 65, 8, 9, 11, 16, 17, 18, 19] := by decide
  have P : ∀ x ∈ l, 4 < x.1 → x.1 ≠ 10 → _ := fun x m p q => appP (I := I) (lk := lk) (rr := rr) rfl nc g8 two n (c5 _ (r' x m).1 p q) (a _ (r' x m).1) (r' x m).2 (by have := u x m; rw [if_neg (by omega)] at this; exact fun _ q => rt_sub (this _ q)) (s x m)
  have V : ∀ w, (10, w) ∈ l → _ := fun w m => valC n ok nx m8 (nc.mono rt_sub) (sg := sg) (lk := lk) (rr := rr) (a := c.d) (alg := 1) (r' _ m).2 ((frame (a _ (r' _ m).1) (r' _ m).2).2.1 (by decide : 4 < 10)) (cac t (by decide)) (u _ m)
  have e : ∀ {Φ : O2 → Prop}, (∀ x ∈ l, 4 < x.1 → Φ (ob c z.b z.d.f (x.1 != 10) x, kn x.1, stp c z I x)) → ∀ x ∈ pool c z I l, Φ x := fun h => forall_mem_map.2 fun x m => h x (mem_filter.1 m).1 (of_decide_eq_true (mem_filter.1 m).2)
  refine ⟨e fun ⟨i, w⟩ m p => ⟨(frame (a _ (r' _ m).1) (r' _ m).2).2.1 p, ?_, rfl⟩, ?_, fun p q v => ?_, u1, fun p q v => ?_⟩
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
    · exact keepsC n ok nx m8 i.1 j.2 f (cac t (mem_append_left [10] i.1)) (by have := u x m; rwa [if_pos (.inl p)] at this) (fun q => by rw [q]; exact (h1 _ (q ▸ j.2) ((r x m).2 (.inl q))).2) fun q => sv _ (q ▸ m)
  · next q =>
    obtain ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟨⟩, j⟩, ⟨⟩⟩ := stP_kind.2 _ _ v; swap; exact .inr (.inr (by unfold Sem; exact fun _ y a b => absurd (((P _ m p q).2.2 rfl j y a).symm.trans b) nofun))
    exact .inr (.inl ((P _ m p q).2.1 rfl (h5 w (r' _ m).2 ((r _ m).2 (.inr rfl))).2))
end
theorem head6 {e o r one many blk b ws} (l : 10 ≤ r.n) : d4 ((RecursiveGate.RootCheck.head e o r one many blk b ws).getD · 0) 6 = encW (o.H DomainTagNumber.it [tree1 o ws, b]) := by
  obtain ⟨k, u⟩ := Nat.exists_eq_add_of_le l; rw [RecursiveGate.RootCheck.head, u, RecursiveVerifier.NodeText.R_add]; rfl
attribute [local irreducible] GoodFrame Files TwoLoose Dec cal Svc sgs VerO LostC LostP Links rt cE Cfg.AllK kA RecursiveGate.RootCheck.calls RecursiveGate.RootCheck.Check RecursiveGate.Gt.Loc recOk RecursiveSoundness.valid RecursiveGate.RootCheck.head RecursiveGate.xof in
/-- tables decoded from G; on ONE set Cs of real calls an accepted statement (b, ws) has named tables l such that LostC or LostP holds, or their steps are valid and derive its root -/
theorem poolH {ct a} (t : recAll c z ct a key = true) (n : c.ts = 1) {G} (k : Cfg.AllK c.chid G) : let I := c.instQ n c.chid QuadByteHash.p12; let g := gtH c z ct a key; let r := RecursiveGate.RootCheck.rgy key z.k g.S 65 11; let h := xof realC
    ∃ tb, ∀ Cs, Same Cs G → ∀ blk y e, RecursiveGate.RootCheck.Check key z.k g.S 65 11 7 I.o blk y e = true → ∃ b ws, RecursiveGate.RootCheck.parse y = some (b, ws) ∧ LedgerRules.RecursiveRows.form I.o r blk b ws e = true ∧ let m := RecursiveGate.RootCheck.name h g.R g.V e I.o r 11 7 blk b ws
      g.Loc (g.Blocks Cs) (WB realC Cs) (RecursiveGate.RootCheck.calls h g.R g.V e I.o r 11 7 blk b ws) m → ∃ l, (g.Lists (g.Blocks Cs) (WB realC Cs) m l ∧ RecursiveGate.TrH c z G l) ∧ (Dec c z tb l G ∧ Fine I.x.o (cE c 9) (cal c z I tb l)) ∧
      ∀ D vs as sg lk rr, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D → Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → Svc c z.e I X w) →
      (∀ x ∈ l, ∀ σ ∈ sgs c z.d x.1 x.2, ∀ u, VerO σ u → sg u.1 u.2 = true) → let O := pool c z I l; let H := outQuad c.P true c.dQuad c.m; let p := O.flatMap (·.2.2)
      LostC c z l ∨ LostP c.nt c.chid (r.n, (m.m.getD · 0)) O ∨ (RecursiveSoundness.valid I.o c.P H sg c.d 1 lk rr p ∧ I.o.H DomainTagNumber.it [tree1 I.o ws, b] ∈ p.map (·.root I.o)) ∧ Files I.o c.P H sg c.d 1 [] p ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as (p.flatMap (·.base)) := by
  intro I g r h
  have q : recOk c z key = true ∧ 128 < r.n ∧ r.n ≤ 256 := by
    simp only [recAll, recWide, RecursiveGate.RootCheck.rootB, RecursiveGate.RootCheck.topB, Bool.and_eq_true, decide_eq_true_eq] at t; exact ⟨t.1.1.1.1, t.2.1.1.1.1.2.2.2.1, t.2.1.1.1.1.2.2.2.2.1⟩
  refine (goodP q.1 n k).imp fun tb f Cs s blk y e x => ?_
  obtain ⟨-, b, ws, p, u, i, j⟩ := gateH t s x
  refine ⟨b, ws, p, u, fun w => (j w).imp fun l w => ⟨w.symm, (f l w.1).imp_right fun f D vs as sg lk rr a1 a2 a3 a4 a5 a6 => (f D vs as sg lk rr a1 a2 a3 a4 a5 a6).imp_right fun f => ?_⟩⟩
  obtain ⟨v, -, L, rfl, ⟨-, d, -⟩, -⟩ := w.2
  have l := RecursiveGate.RootCheck.head_len (e := e) (o := I.o) (g := r) (one := 11) (many := 7) (blk := blk) (a := b) (ws := ws) (by omega)
  refine (derivedHeader (m := (r.n, _)) f.1 f.2.1 (mem_map_of_mem (mem_map_of_mem (mem_filter.2 ⟨.head _, by rw [i, RecursiveGate.RootCheck.idH]; split_ifs <;> rfl⟩))) ?_).imp (tied.lost rfl (by omega)) fun d => ⟨⟨d.1, ?_⟩, f.2.2⟩
  · rw [kx, if_neg (by omega), ← l]; exact (xof_kh _ _ _ (l ▸ q.2)).symm.trans (RecursiveGate.CipherLift.cD_inj d.d).symm
  · rw [← I.real.de (I.o.H ..), ← head6 (e := e) (r := r) (one := 11) (many := 7) (blk := blk) (by omega)]; exact d.2
attribute [local irreducible] Files TwoLoose Dec cal Svc sgs VerO LostC LostP rt cE Cfg.AllK Cfg.AllSK Cfg.DecSK Cfg.tabSv Cfg.checkSv RecursiveGate.RootCheck.calls RecursiveGate.RootCheck.name RecursiveGate.RootCheck.Check RecursiveGate.Gt.Loc RecursiveGate.Gt.Lists RecursiveSoundness.valid recAll in
/-- the same with the service child's tables in place of Svc -/
theorem poolS {ct a sv} (t : recAll c z ct a key = true) (o : svOk c z sv = true) (n : c.ts = 1) {G} (k : Cfg.AllK c.chid G) (ks : Cfg.AllSK c.chid G) : let I := c.instQ n c.chid QuadByteHash.p12; let g := gtH c z ct a key; let r := RecursiveGate.RootCheck.rgy key z.k g.S 65 11; let h := xof realC
    ∃ (tb : _) (ts : Asg → _), ∀ Cs, Same Cs G → ∀ blk y e, RecursiveGate.RootCheck.Check key z.k g.S 65 11 7 I.o blk y e = true → ∃ b ws, RecursiveGate.RootCheck.parse y = some (b, ws) ∧ LedgerRules.RecursiveRows.form I.o r blk b ws e = true ∧ let m := RecursiveGate.RootCheck.name h g.R g.V e I.o r 11 7 blk b ws
      g.Loc (g.Blocks Cs) (WB realC Cs) (RecursiveGate.RootCheck.calls h g.R g.V e I.o r 11 7 blk b ws) m → ∃ l, g.Lists (g.Blocks Cs) (WB realC Cs) m l ∧ (Dec c z tb l G ∧ ∀ w, (3, w) ∈ l → c.DecSK G (w ∘ sv.hm.c) (ts w)) ∧
      ∀ D vs as sg lk rr, NC I.o.H (zero I.o) D → let X := rt I.x.o (cE c 9) D; NC I.x.o.H (zero I.o) X → cal c z I tb l ⊆ D → Ctx I.o c.P c.dQuad c.m 5 D vs as → (∀ w, (3, w) ∈ l → rt I.x.o ChildRows.KA0 ((c.tabSv (ts w)).calls I.x.o) ⊆ D) →
      (∀ x ∈ l, ∀ σ ∈ sgs c z.d x.1 x.2, ∀ u, VerO σ u → sg u.1 u.2 = true) → let O := pool c z I l; let H := outQuad c.P true c.dQuad c.m; let p := O.flatMap (·.2.2)
      LostC c z l ∨ LostP c.nt c.chid (r.n, (m.m.getD · 0)) O ∨ (RecursiveSoundness.valid I.o c.P H sg c.d 1 lk rr p ∧ I.o.H DomainTagNumber.it [tree1 I.o ws, b] ∈ p.map (·.root I.o)) ∧ Files I.o c.P H sg c.d 1 [] p ∧ TwoLoose I.o c.P c.dQuad c.m 5 D vs as (p.flatMap (·.base)) := by
  intro I g r h; obtain ⟨tb, f⟩ := poolH t n k; obtain ⟨ts, u⟩ := (Cfg.svc n o).2 G ks; have e3 := (of_decide_eq_true (Bool.and_eq_true_iff.1 o).2).1
  refine ⟨tb, ts, fun Cs s blk y e x => (f Cs s blk y e x).imp fun b => .imp fun ws f => ⟨f.1, f.2.1, fun w => (f.2.2 w).imp fun l f => ?_⟩⟩
  have j := fun w v => (u w).2 (f.1.2.1 (3, w) v).1.2 ((f.1.2.1 _ v).2 e3)
  exact ⟨f.1.1, ⟨f.2.1.1, fun w v => (j w v).1⟩, fun D vs as sg lk rr a1 a2 a3 a4 a5 => f.2.2 D vs as sg lk rr a1 a2 a3 a4 fun w v => (j w v).2 D (a5 w v)⟩
#print axioms goodP
#print axioms poolS
#print axioms poolH
end CompiledCircuits.DerivationTables
