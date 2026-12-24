import WalletProgram.KeyScanFacts
import WalletProgram.BlockPartLaw
/-! The block as the program keeps it, tx by tx. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable (cf : Conf) (X : Xt) (st : Bool)
def mbody (m : Nat × Lane.Out Nat) : Body W := mintBody cf.d.o (m.2.d + 2 ^ 96 * m.2.kind) (m.1, .ofNat m.2.w, .ofNat m.2.v)
structure Shp (c : List OnceLinks.Blk) (b : OnceLinks.Blk) (B : Bk) : Prop where
  bd : ∀ y, y ∈ WalletNet.bodies B.blk ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, y ∈ x.body ∨ ∃ m ∈ x.rows (setup cf X), m.2.kind ≠ 0 ∧ y = mbody cf m
  real : ∀ x ∈ OnceLinks.txsOf (setup cf X) b, (∀ y ∈ x.body, y.n ≠ 0 ∧ (cf.d.sel (cf.d.nb y.branch)).P = (OnceLinks.br (setup cf X) c.length).par ∧ x.id = y.m cf.d.o cf.d.P) ∧
    (∀ m ∈ x.rows (setup cf X), m.2.kind ≤ 1 ∧ m.2.d < 2 ^ 96 ∧ m.2.w < 2 ^ 256) ∧ (x.sec.all (!·.2.1) = true ∨ x.body = none ∧ x.ins = [])
  made : ∀ e, e ∈ B.made ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, ∃ z ∈ x.sec, ∃ m ∈ x.rows (setup cf X), m.2.kind = 0 ∧ e = ⟨m.1, m.2.v, m.2.d, m.2.w, z.1, z.2.1⟩
  spent : ∀ i, i ∈ B.spent ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, i ∈ x.ins
  txs : ∀ i l, (∃ t ∈ B.txs, t.1 = i ∧ t.2.1 = l) ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, x.sec.all (!·.2.1) = true ∧ x.id = i ∧ x.ins = l
  fd : B.found = none
  pr : ∀ p, p ∈ B.pairs ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, x.sec.all (!·.2.1) = true ∧ p = (x.body, x.id, x.ins, x.sec.toList.flatMap (·.2.2.outs))
variable (F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs) (sp : Nat → Bool)
structure FitH : Prop where
  (fit : Fit cf X) (tie : OnceLinks.Tie (setup cf X) F sp) (lane : OnceLinks.LaneOk (setup cf X)) (nb : cf.d.nb (cf.d.sel false).P.branch = false)
variable {cf X st F sp} {U : Univ (linkK cf X st).prog}
theorem wire_outs {y b} (h : FixedLane.decM y = some b) : ∀ q ∈ (b.tied.filterMap id ++ b.free).flatMap (·.outs) ++ b.cb, q.kind ≤ 1 ∧ q.d < 2 ^ 96 ∧ q.w < 2 ^ 256 := fun q m => by
  obtain ⟨⟨_, _⟩, h', rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨p, h⟩ := Option.filter_eq_some_iff.1 h'; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1 q m, ?_⟩; obtain ⟨⟨t, f, -, -, k, -⟩, -⟩ := (wireM.enc_parse p).1.1
  have o {q} (h : outC.ok q) : q.d < 2 ^ 96 ∧ q.w < 2 ^ 256 := ⟨Codec.le_ok.1 h.1.2.2.1, Codec.le_ok.1 h.1.2.2.2⟩; have s {x} (h : TransparentLane.secC.ok x) q (m : q ∈ x.outs) := o ((Codec.list_ok.1 h.1.2.2.2.2).2 q m)
  rcases mem_append.1 m with m | m; swap; exact o ((Codec.list_ok.1 k).2 q m)
  obtain ⟨x, u, m⟩ := mem_flatMap.1 m; rcases mem_append.1 u with u | u; swap; exact s ((Codec.list_ok.1 f).2 x u) q m
  obtain ⟨_, u, rfl⟩ := mem_filterMap.1 u; exact s ((Codec.list_ok.1 ((Codec.list_ok.1 t).2 _ u).1.1).2 x (.head _)) q m
theorem shp (t : FitH cf X F sp) {g b c w sg} (u : U.ch (b :: c)) (d : OnceLinks.Gd (setup cf X) w sg (b :: c)) (z : ¬(st && c.length < g.born) = true) : Shp cf X c b ((readK cf X st).blk g c b) := by
  obtain ⟨cs, n, T⟩ := took t.fit u; have T := T _ _ rfl; rw [blk_eq]; dsimp only; rw [if_neg z]
  obtain ⟨l, _, _, _, bw, p, -, rfl, A, q, x1, x2⟩ := OnceLinks.blk_perm t.tie t.lane d; obtain rfl : resK cf X c b = l := (cons.inj p).1
  generalize eb : map (map fun y : Body W × Nat × W => if st then (y.1, y.2.1, W4.z) else y) _ = B
  have bb : WalletNet.bodies B = WalletNet.bodies (resK cf X c b).1 := by rw [← eb]; cases st <;> simp [WalletNet.bodies, ← map_flatten, Function.comp_def]
  have nz : ∀ y ∈ B.flatten, y.1.n ≠ 0 := fun y m => let ⟨z, a, b⟩ := mem_map.1 (bb ▸ mem_map_of_mem m : y.1 ∈ WalletNet.bodies _); b ▸ T.nz z a
  have mm (y : Body W) : y.m cf.d.o X.b0.par = y.m cf.d.o cf.d.P := by rw [t.fit.b0]; rfl
  have hd : (netK cf.d).heads (addM cf.d.o B (resK cf X c b).2 ⟨b.2.2.toArray⟩) = (resK cf X c b).1.heads cf.d.o X.b0.par := by
    have h (P) (B : Blk W) : B.heads cf.d.o P = (WalletNet.bodies B).map fun y => ⟨y.m cf.d.o P, y.lane, y.coin, toInt y.vbal, y.fee.toNat⟩ := by rw [WalletNet.bodies, map_map]; rfl
    show Blk.heads _ _ (unm _).1 = _; rw [show (unm _).1 = B from congrArg (·.1) (addM_kept (d := cf.d) nz).1, h, h, bb]; simp only [mm]
  have wr : FixedLane.wire ⟨b.2.2.toArray⟩ = some bw := by rw [FixedLane.wire, ba_list]; exact A.dec
  have ti := A.tie; simp only [ChainCircuits.Reads.tie, Bool.and_eq_true, beq_iff_eq] at ti; have rb : readB (setup cf X).c (cutG b.2.2).1 = (bw.tied.map (·.map (bw.y, false, ·)), bw.free.map (bw.y, false, ·) ++ [(bw.y, true, ⟨Lane.vO bw.cb, bw.y, bw.extra, [], bw.cb⟩)]) := by rw [readB, show Cf.dec _ _ = _ from A.dec]; rfl
  have ln : bw.tied.length = ((resK cf X c b).1.heads cf.d.o X.b0.par).length := (length_map ..).symm.trans ((congrArg (·.1.length) rb).symm.trans ti.1.1)
  have hs := secs_eq A.dec; rw [hs] at x2; generalize se : secsOf _ _ _ = SE at x2 hs; replace se := se.symm
  have ms {z} : z ∈ SE ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, ∃ s ∈ x.sec, z = (s, x.id, x.pub) := by simp only [← x2.mem_iff, OnceLinks.Tx.secT, mem_flatMap, mem_map, Option.mem_toList, eq_comm (a := z), Option.mem_def]
  have rows {m} : m ∈ SE.flatMap (idsX FixedLane.cz) ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, m ∈ x.rows (setup cf X) := by
    rw [← (x2.flatMap_right _).mem_iff, flatMap_assoc, mem_flatMap]; simp only [OnceLinks.Tx.secT, flatMap_map]; rfl
  have r2 : (SE.flatMap (idsX FixedLane.cz)).map (·.2) = (bw.tied.filterMap id ++ bw.free).flatMap (·.outs) ++ bw.cb := by
    rw [map_flatMap, flatMap_congr (g := (·.1.2.2.outs)) fun x m => ?_, se]
    · simp only [secsOf, flatMap_append, flatMap_map, flatMap_singleton, append_assoc]; congr 1; generalize Blk.heads .. = h at ln; generalize bw.tied = r at ln
      induction r generalizing h with | nil => simp | cons a r i => cases h; cases ln; cases a <;> simpa using i _ (Nat.succ.inj ln)
    · have := A.ctx x (hs ▸ m); simp only [whole, Bool.and_eq_true, beq_iff_eq] at this; have := this.2
      have o : (TransparentLane.item FixedLane.cz x.1 x.2.1 x.2.2).outs = x.1.2.2.outs := by unfold TransparentLane.item; split <;> simp [Lane.Item.outs, Sec.tx]
      unfold idsX Lane.itemIds at this ⊢; rw [o] at this ⊢; generalize Lane.hMu .. = v at this; cases v; exact (length_eq_zero_iff.1 this.symm).symm
      simp only [Option.toList_some, flatMap_singleton] at this ⊢; exact Lane.ids_all this
  have ow : (resK cf X c b).2 = ((SE.flatMap (idsX FixedLane.cz)).filter (·.2.kind != 0)).map fun m => (m.1, .ofNat m.2.w, .ofNat m.2.v) := by
    refine A.owed.trans ?_; rw [Reads.owed, hs]; rw [filter_flatMap, map_flatMap]; refine flatMap_congr fun x _ => ?_
    simp only [TransparentLane.reads, conv, Lane.itemMints, idsX, Lane.itemIds, OnceLinks.mints_eq, ← filter_flatMap, filter_filter]; exact congrArg _ (filter_congr fun m _ => by simp [isMint])
  have mo {x} : x ∈ OnceLinks.txsOf (setup cf X) b ↔ _ := (OnceLinks.order_perm _ _).mem_iff; rw [rb, q] at mo
  refine ⟨fun y => ?_, fun x m => ⟨fun y v => ?_, fun r v => wire_outs A.dec _ (r2 ▸ mem_map_of_mem (rows.2 ⟨x, m, v⟩)), ?_⟩, fun e => ?_, fun i => ?_, fun i l => ?_, rfl, fun p => ?_⟩
  · have : WalletNet.bodies (addM cf.d.o B (resK cf X c b).2 ⟨b.2.2.toArray⟩) = WalletNet.bodies B ++ ((SE.flatMap (idsX FixedLane.cz)).filter (·.2.kind != 0)).map (mbody cf) := by
      rw [addM, FixedLane.ds, wr, Option.map_some, Option.getD_some, ← r2, filter_map, map_map, ow]; simp only [Function.comp_def]; generalize filter _ (SE.flatMap _) = R; clear * -; split; simp_all
      rw [← append_nil (map _ R), zip_append (by simp)]; simp [WalletNet.bodies, zip_map', Function.comp_def, mbody]
    show y ∈ WalletNet.bodies (addM ..) ↔ _; rw [this, bb, show WalletNet.bodies _ = _ from q.symm, mem_append, ← x1.mem_iff]; simp only [mem_map, mem_filter, rows, mem_flatMap, Option.mem_toList, bne_iff_ne, Option.mem_def]; grind
  · obtain ⟨v, e⟩ := OnceLinks.tx_body m v; obtain ⟨z, mz, rfl⟩ := mem_map.1 (q ▸ v); refine ⟨T.nz z mz, ?_, e.trans (mm _)⟩
    rw [nodeK, map_cons, (addM_kept T.nz).1] at cs; generalize (OnceLinks.state _ _).1 = s' at cs; cases cs with | cons cs ap => ?_
    have l := (idx_le (fun _ => t.fit.ok _) cs).1; simp only [length_map, (took t.fit u.2).2.1] at l
    have k := ((apply_iff (t.fit.ok _)).1 ap).2.1 z mz; simp only [ChainCircuits.St.cks, forall_mem_cons, decide_eq_true_eq, l, Bool.or_eq_true, beq_iff_eq] at k
    rw [t.fit.par, k.2.2.2.1]; cases h : cf.d.hi c.length; rw [t.nb]; congr 2; unfold Dial.hi at h; unfold Dial.nb; cases e : cf.d.up <;> simp_all
  · simp only [mo, Option.map_some, Option.getD_some, map_append, map_map, mem_append, mem_map, zip_map_right, map_cons, map_nil, mem_singleton] at m
    rcases m with ⟨⟨_, _ | _⟩, -, rfl⟩ | ⟨_, -, rfl⟩ | rfl <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩
  · simp only [keep, Conf.for, hd, ba_list]; erw [hs, mem_flatMap]; simp only [ mem_flatMap, ms, ents, mem_map, mem_filter, beq_iff_eq]
    refine ⟨fun ⟨_, ⟨x, a, s, b, e⟩, m, v, f⟩ => ?_, fun ⟨x, a, s, b, m, v, k, f⟩ => ⟨_, ⟨x, a, s, b, rfl⟩, m, ⟨?_, k⟩, f.symm⟩⟩
    · subst e; exact ⟨x, a, s, b, m, mem_flatMap.2 ⟨s, Option.mem_toList.2 b, v.1⟩, v.2, f.symm⟩
    · rw [OnceLinks.Tx.rows, show x.sec = _ from b] at v; exact (mem_append.1 v).resolve_right nofun
  · simp only [keep, Conf.for, hd, ba_list, Reads.ins]; erw [hs, mem_flatMap]; simp only [mem_flatMap, ms, OnceLinks.Tx.ins, Option.mem_toList]
    exact ⟨fun ⟨_, m, v⟩ => let ⟨x, a, s, b, e⟩ := ms.1 m; ⟨x, a, s, b, by subst e; exact v⟩, fun ⟨x, a, s, b, v⟩ => ⟨_, ms.2 ⟨x, a, s, b, rfl⟩, v⟩⟩
  all_goals
    have zz {α β γ} (f : α → Option β → γ) (h : List α) (r : List (Option β)) (e : r.length = h.length) : h.zipIdx.map (fun z => f z.1 r[z.2]?.join) = (h.zip r).map fun z => f z.1 z.2 :=
      ext_getElem (by simp [e]) fun i p q => by simp at p; have : i < r.length := e ▸ p; simp [this]
    simp only [Bk.pairs, keep, Conf.for, hd, wr, Option.bind_some, Option.toList_some, flatMap_singleton]
    rw [zz (fun (a : LHead W) (x : Option FixedLane.Sc) => (a.txid, x.toList.flatMap (·.ins.map (·.id)), x.toList.flatMap (·.outs))) _ _ ln]
  · simp only [mo, Blk.heads, Option.map_some, Option.getD_some, map_append, map_map, mem_append, mem_map, zip_map_left, zip_map_right, map_cons, map_nil, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨y, s⟩, m, rfl⟩ | ⟨s, m, rfl⟩, rfl, rfl⟩; exact ⟨_, .inl ⟨_, m, rfl⟩, by cases s <;> exact ⟨rfl, rfl, rfl⟩⟩; exact ⟨_, .inr (.inl ⟨_, m, rfl⟩), rfl, rfl, append_nil _⟩
    · rintro ⟨_, ⟨⟨y, s⟩, m, rfl⟩ | ⟨s, m, rfl⟩ | rfl, k, rfl, rfl⟩; exact ⟨_, .inl ⟨_, m, rfl⟩, by cases s <;> exact ⟨rfl, rfl⟩⟩; exact ⟨_, .inr ⟨_, m, rfl⟩, rfl, (append_nil _).symm⟩; cases k
  · rw [show filter _ (map _ _) = _ from (addM_bodies (d := cf.d) nz).1, bb, zip_append (by simp only [length_map, length_zip, ln, WalletNet.bodies, Blk.heads, Nat.min_self])]
    have z1 {α β γ} (f : α → γ) (g : α × β → _) : ∀ (l : List α) (r : List β), (l.map f).zip ((l.zip r).map g) = (l.zip r).map fun z => (f z.1, (g z : W × List Nat × List (Lane.Out Nat))) := fun l => by induction l <;> intro r <;> cases r <;> simp [*]
    have z2 {α β γ} : ∀ (r : List β) (l : List α), r.length ≤ l.length → (l.map fun _ => (none : Option γ)).zip r = r.map (none, ·) := fun r => by induction r <;> intro l <;> cases l <;> simp +contextual [*, -map_const']
    rw [z2 _ _ (by simp), Blk.heads, zip_map_left (l₁ := flatten _), WalletNet.bodies, map_map, map_map, z1]
    simp only [mo, Option.map_some, Option.getD_some, map_append, map_map, mem_append, mem_map, zip_map_left, zip_map_right, map_cons, map_nil, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨y, s⟩, m, rfl⟩ | ⟨s, m, rfl⟩); exact ⟨_, .inl ⟨_, m, rfl⟩, by cases s <;> exact ⟨rfl, rfl⟩⟩; exact ⟨_, .inr (.inl ⟨_, m, rfl⟩), rfl, by simp [OnceLinks.Tx.ins]; rfl⟩
    · rintro ⟨_, ⟨⟨y, s⟩, m, rfl⟩ | ⟨s, m, rfl⟩ | rfl, k, rfl⟩; exact .inl ⟨_, m, by cases s <;> rfl⟩; exact .inr ⟨_, m, by simp [OnceLinks.Tx.ins]; rfl⟩; cases k
end WalletNet.PlanLaws
