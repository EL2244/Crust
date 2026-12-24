import WalletProgram.Instances
import WalletProgram.PlanLaws
import HostLayer.VoidPlansUnmined
import LedgerRules.LaneEnrolReader
/-! Ties for plans, both instances: advice is blind, forms are stateless, void files and files that meet are not mined. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Safe List
variable {cf : Conf} {st : Bool}
theorem env_blind {T} (nc : cf.d.ccs = []) : Blind (S := (env cf st).sys) T fun f => (f.pack.map (·.1), f.sec) :=
  ⟨fun {L a a' k r co _ _} _ x y => Option.some.inj (x.symm.trans ((congrArg (Option.map _) (build_blind (o := a) (o' := a') rfl (.inl nc))).trans y)),
   fun _ x y e => Prod.ext (prove_blind x y e).1 (prove_blind x y e).2.1⟩
theorem env_lives (q l) : (env cf st).sys.lives q (l + 1) = true → (env cf st).sys.lives q l = true := lives_anti _ l
theorem redo_aid {p : Pl} {f x} (h : p.redo cf f = some x) : x.aid = p.act.aid ∧ x.outs = p.act.outs ∧ x.cap = p.act.cap ∧ x.only = p.ins cf := by rw [(redo_spec h).2]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem live_free {o : Ops W} {P Hs an f g l nk p fee w} (h : proveWith o P Hs an f g l nk p [] fee = some w) : proveWith o P Hs an f g (fun _ => true) nk p [] fee = some w := by
  simp only [proveWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢; obtain ⟨ws, a, _, b, c⟩ := h
  have b := gd b; exact ⟨ws, a, (), by simp_all [guard], c⟩
/-- the form is the stateless wallet's on any archive that answers with the same anchor word -/
theorem form_stateless {hy o k ch p sg fee an f y a w} {A : Arch W ((cf.of y).hs.S W)} (h : prove cf hy o k ch p sg fee an = some f) (u : p.plan = some y) (v : k[p.act.acct]? = some a)
    (g : ChainCircuits.prove (cf.of y).o (cf.of y).P (cf.of y).hs A (fun j => (a.pk (cf.of y) j).nk) y [] fee an = some w)
    (e : ∀ x ∈ A.ancs[an]?, x.n = an ∧ x.word (cf.of y).o (cf.of y).P = f.anc) : f.pack.map (·.1) = some w.1 := by
  obtain ⟨a', v', -, ⟨z, -⟩ | ⟨y', w', B, _, _, z, k', n, c, g'⟩⟩ := prove_inv h <;> cases u.symm.trans z
  cases v.symm.trans v'; obtain ⟨x, m, g⟩ := Option.bind_eq_some_iff.1 g; rw [k']
  exact congrArg some (with_blind (n.trans (e x m).1.symm) (c.symm.trans (e x m).2.symm) g' (live_free g))
/-! The lane, on any accepted run without collisions (c: the net's, limited to listed calls, as laneBuilt_bytes). -/
section
open TransparentLane _root_.Lane
variable {o : Ops W} {c : Cf W Bytes}
def ids (s : FixedLane.Sc) : List Nat := s.ins.map (·.id)
/-- block y holds a section with the digest of s -/
def Lands (c : Cf W Bytes) (y : LBlk W) (s : FixedLane.Sc) : Prop := ∃ x ∈ (reads c).secs y, x.1.2.1 = false ∧ x.1.2.2.dig c = s.dig c
structure LOk (c : Cf W Bytes) : Prop where (on : c.off = 0) (nc : NoCol c.P)
theorem lands_ins (k : LOk c) {ch t y s} (h : (laneBuilt o c).Run ch t) (m : y ∈ ch) (l : Lands c y s) : ids s ⊆ (reads c).ins y ∧ ∃ x ∈ (reads c).secs y, x.1.2.1 = false ∧ x.1.2.2.exp = s.exp ∧ ids x.1.2.2 = ids s := by
  obtain ⟨x, a, b, e⟩ := l; have w := run_whole k.on h y m x a; simp only [whole, Bool.and_eq_true] at w; obtain ⟨g, w⟩ := Option.isSome_iff_exists.1 w.1.1
  have z := dig_binds k.nc w (e ▸ w); exact ⟨fun i u => mem_flatMap.2 ⟨x, a, (z.2.2.2.1 ▸ u : i ∈ x.1.2.2.ins.map (·.id))⟩, x, a, b, z.2.1, z.2.2.2.1⟩
theorem lands_live (k : LOk c) {ch t y s} (h : (laneBuilt o c).Run (y :: ch) t) (l : Lands c y s) : (s.exp = 0 ∨ ch.length < s.exp) ∧ ∀ i ∈ ids s, i ∉ ch.flatMap (reads c).ins := by
  obtain ⟨i, x, a, b, e, -⟩ := lands_ins k h mem_cons_self l
  refine ⟨?_, fun j u v => (nodup_append.1 (laneBuilt_paid k.on k.nc h (suffix_refl _)).1.once.1).2.2 j (i u) j v rfl⟩
  cases h with | cons h g => ?_
  obtain ⟨w, A⟩ := block_ok k.on g; obtain ⟨_, p, r⟩ := A.run; rw [secs_eq A.dec] at a; obtain ⟨_, m⟩ := ((sec_tx a).2.resolve_left (by simp [b])).2
  obtain ⟨u, _, ⟨-, v⟩, z⟩ := (block_tx r (laneBuilt_paid k.on k.nc h (suffix_refl _)).2.1.2).2 _ (p.symm.subset m)
  simp only [_root_.Lane.apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at z; obtain ⟨_, -, _, -, _, -, z, -⟩ := z
  have := z.2.1; have := A.ht; simp only [Sec.tx] at *; omega
/-- two files that share a coin do not land in two blocks of a chain -/
theorem meet_lane (k : LOk c) {ch t y y' s s' i} (h : (laneBuilt o c).Run (y :: ch) t) (m : y' ∈ ch) (l : Lands c y s) (l' : Lands c y' s') (a : i ∈ ids s) : i ∉ ids s' := fun b =>
  (lands_live k h l).2 i a (mem_flatMap.2 ⟨y', m, (lands_ins k h (mem_cons_of_mem _ m) l').1 b⟩)
/-- nor in one -/
theorem meet_block (k : LOk c) {ch t y} (h : (laneBuilt o c).Run ch t) (m : y ∈ ch) : ((reads c).secs y).Pairwise fun x x' => ∀ i ∈ ids x.1.2.2, i ∉ ids x'.1.2.2 :=
  (nodup_flatMap.1 ((nodup_flatMap.1 (laneBuilt_paid k.on k.nc h (suffix_refl _)).1.once.1).1 y m)).2.imp fun d _ a b => d a b
/-- a mined bundle brings the section that it names -/
theorem tied_lands (k : LOk c) {ch t y s} {g : LHead W} (h : (laneBuilt o c).Run ch t) (m : y ∈ ch) (u : g ∈ y.2.1) (z : g.dig ≠ zero o)
    (dn : ∀ x ∈ (reads c).secs y, g.dig = (reads c).dig x.1 → x.1.2.2.dig c = Sec.dig c s) : ∃ x ∈ (reads c).secs y, (x.1.2.1 = false ∧ x.1.2.2.dig c = s.dig c) ∧ x.2.1 = g.txid := by
  have p := (laneBuilt_paid k.on k.nc h (suffix_refl _)).1.tie y m; simp only [ChainCircuits.Reads.tie, Bool.and_eq_true, beq_iff_eq, all_eq_true] at p
  obtain ⟨i, l, rfl⟩ := getElem_of_mem u; have l' := p.1.1 ▸ l; have q : (y.2.1[i], ((reads c).read y.1).1[i]) ∈ zip _ _ := mem_iff_getElem.2 ⟨i, by rw [length_zip]; omega, getElem_zip⟩
  have w := p.2 _ q; have r := getElem_mem l'; generalize ((reads c).read y.1).1[i] = e at q w r; cases e with
  | none => simp_all
  | some x =>
    have a : (x, y.2.1[i].txid, y.2.1[i].vbal) ∈ (reads c).secs y := mem_append_left _ (mem_filterMap.2 ⟨_, q, rfl⟩)
    refine ⟨_, a, ⟨?_, dn _ a (by simp_all)⟩, rfl⟩; simp only [TransparentLane.reads, readB] at r; cases d : c.dec y.1 <;> simp only [d] at r; cases r
    obtain ⟨_ | _, -, e⟩ := mem_map.1 r <;> cases e; rfl
end
/-- two pool files that share a note are not two bodies of one witnessed chain -/
theorem meet_pool {o : Ops W} {P Hs} {F : Safe.Fam o P Hs} {Sg D lv vs Z1 Z3 M au ks au' ks'} {y z : WB W} {q q' : SReq W} (c : Cx o P D) (H : F.Ok Sg D lv vs (Z1 ++ z :: Z3) M) (m : y ∈ Z1)
    (dv : Dev o (F.at' z.t) D au q ks) (dv' : Dev o (F.at' y.t) D au' q' ks') (e : q.hd.m o P = z.b.m o P) (e' : q'.hd.m o P = y.b.m o P) :
    ∀ i ∈ (q.acts true).map (·.cm o), i ∉ (q'.acts true).map (·.cm o) := fun i a b => by
  have sp {x : WB W} {q au ks} (u : x ∈ Z1 ++ z :: Z3) (dv : Dev o (F.at' x.t) D au q ks) (e : q.hd.m o P = x.b.m o P) (a : i ∈ (q.acts true).map (·.cm o)) : i ∈ F.sig.roots x := by
    have h := (H.body x u).1; obtain ⟨n, j, rfl⟩ := mem_map.1 a
    obtain ⟨g, j', rfl⟩ := mem_map.1 (((Fam.cx c x.t).shown h dv (c.hd dv.hd.1 (mC_sub h.hd) dv.hd.2 h.short e)).inz.subset j)
    exact mem_append_left _ (mem_map.2 ⟨g, j', (note_cm (mem_filter.1 j').2).symm⟩)
  exact (pairwise_append.1 (H.roots c)).2.2 y m z mem_cons_self i (sp (by simp) dv e a) (sp (mem_append_left _ m) dv' e' b)
/-! What a kept block says is in the mined chain: bodies ys, lane ids sp spent, digests fr of free sections. -/
structure Keeps (cf : Conf) (ks : Ks) (ys : List (Body W)) (sp : List Nat) (fr : List W) (b : Bk) : Prop where
  scan : ∀ a j n, .note a j n ∈ scan cf ks b → ∃ k ∈ ks[a]?, n.pk = (k.pk cf.d j).pk cf.d.o cf.d.P ∧ ∃ y ∈ ys, n.cm cf.d.o ∈ y.leaves
  hit : ∀ y ∈ b.blk.flatten, ∃ z ∈ ys, z.x = y.1.x ∧ z.pairs = y.1.pairs
  tx : ∀ i ∈ txids b, (∃ y ∈ ys, y.m cf.d.o cf.d.P = i) ∨ i ∈ fr
  spent : b.spent ⊆ sp
theorem thin_ids {ks xs b i} (m : i ∈ txids (thin cf ks xs b)) : i ∈ txids b ∨ ∃ y ∈ b.blk.flatten, y.1.n ≠ 0 ∧ y.1.m cf.d.o cf.d.P = i :=
  (mem_append.1 m).imp (fun m => mem_append_left _ ((filter_sublist.map _).subset m)) fun m => let ⟨y, u, e⟩ := mem_map.1 m
    ⟨y, (mem_filter.1 u).1, bne_iff_ne.1 (Bool.and_eq_true_iff.1 (mem_filter.1 u).2).1, e⟩
theorem Keeps.thin {ks ys sp fr b} (h : Keeps cf ks ys sp fr b) (xs) (w : ∀ y ∈ b.blk.flatten, y.1.n ≠ 0 → y.1.m cf.d.o cf.d.P ∈ txids b) : Keeps cf ks ys sp fr (thin cf ks xs b) :=
  ⟨h.scan, fun y m => by simp only [PlanLaws.thin, flatten_cons, flatten_nil, append_nil, mem_map] at m; obtain ⟨z, u, rfl⟩ := m; exact h.hit z (mem_filter.1 u).1,
   fun i m => h.tx i ((thin_ids m).elim id fun ⟨y, a, b, e⟩ => e ▸ w y a b), fun _ m => h.spent (mem_filter.1 m).1⟩
theorem keeps_keep {ks ys sp fr h b lb l} (a : bodies b ⊆ ys) (s : (keep cf h b lb l).spent ⊆ sp) (f : ∀ w ∈ FixedLane.wire lb, ∀ x ∈ w.free, dig x ∈ fr) : Keeps cf ks ys sp fr (keep cf h b lb l) := by
  refine ⟨fun i j n m => ?_, fun y m => ⟨y.1, a (mem_map_of_mem m), rfl, rfl⟩, fun i m => ?_, s⟩
  · rcases mem_append.1 m with m | m
    · obtain ⟨k, u, m⟩ := mem_flatMap.1 m; obtain ⟨x, v, e⟩ := mem_map.1 m; cases e; obtain ⟨y, p, -, q, r⟩ := mem_scanK.1 (mem_filter.1 v).1
      exact ⟨k.1, mem_zipIdx_iff_getElem?.1 u, q, y.1, a (mem_map_of_mem p), r⟩
    · unfold coins at m; split at m; cases m; obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain ⟨_, -, e⟩ := mem_map.1 m; cases e
  · obtain ⟨t, u, rfl⟩ := mem_map.1 ((mem_append.1 m).resolve_right nofun); rcases mem_append.1 u with u | u <;> obtain ⟨z, v, rfl⟩ := mem_map.1 u
    · obtain ⟨y, w, e⟩ := mem_map.1 (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 v)); refine .inl ⟨y.1, a (mem_map_of_mem ?_), congrArg (·.txid) e⟩
      unfold unm at w; split at w; split at w; exact (let ⟨g, i, j⟩ := mem_flatten.1 w; mem_flatten.2 ⟨g, dropLast_subset _ i, j⟩); exact w; exact w
    · obtain ⟨w, p, q⟩ := mem_flatMap.1 v; exact .inr (f w (Option.mem_toList.1 p) z q)
/-- names of notes, coins, bundles and sections do not collide -/
structure Apart (cf : Conf) (ys : List (Body W)) (fr : List W) (p : Pl) (X : Nt → Prop) : Prop where
  note : ∀ a j n, X (.note a j n) → ∀ i, n.cm cf.d.o ≠ coinW i
  coin : ∀ a e, X (.coin a e) → coinW e.id ∈ p.ins cf → ∃ s ∈ p.sec, e.id ∈ ids s
  tx : if p.plan.isSome then p.txid cf ∉ fr else ∀ y ∈ ys, y.m cf.d.o cf.d.P ≠ p.txid cf
theorem void_cases {ks ys sp fr} {L : Ch (env cf st).sys} {q : (env cf st).Q} (k : ∀ b ∈ L, Keeps cf ks ys sp fr b.2) (a : Apart cf ys fr q.plan fun x => ∃ b ∈ L, x ∈ scan cf ks b.2)
    (v : (viewOf (S := (env cf st).sys) ks L).void q = true) : let p : Pl := q.plan
    (∃ y ∈ p.plan, ∃ key, Dead cf.d key (fun x => ∃ i, ∃ g ∈ ks[i]?, key = g.pk cf.d ∧ ∃ b ∈ L, .note i x.1 x.2 ∈ scan cf ks b.2) ys L.length y) ∨
    (∃ s ∈ p.sec, (∃ i ∈ ids s, i ∈ sp) ∨ s.exp ≤ L.length ∨ p.plan = none ∧ dig s ∈ fr) ∨ p.plan = none ∧ p.sec = none := by
  have key : Nat → PK W := pakV cf.d.o .z .z; have t := a.tx
  rcases (void_spec (S := (env cf st).sys) ks L q).1 v with ⟨e, me, i, y, u, h⟩ | ⟨y, u, i, b, c⟩ | ⟨y, u, b⟩ | h | h
  · rw [viewOf_eq] at me; obtain ⟨-, b, mb, s⟩ := (box_spec _).1 e me; obtain ⟨y', u', rfl⟩ := mem_map.1 mb; generalize e.x = x at i h s; cases x with
    | coin j g => obtain ⟨z, m, n⟩ := a.coin j g ⟨_, u', s⟩ i; exact .inr (.inl ⟨z, m, .inl ⟨_, n, (k y u).spent (contains_iff_mem.1 h)⟩⟩)
    | note j l n =>
      obtain ⟨g, kg, pk, lf⟩ := (k _ u').scan _ _ _ s; rcases mem_append.1 i with i | i <;> obtain ⟨z, m, i⟩ := mem_flatMap.1 i
      · have h : hitN cf ks y.2.blk (.note j l n) = true := h; simp only [hitN, Option.mem_def.1 kg, Option.any_some, hitK, any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨w, b, -, r, c, f⟩ := h; obtain ⟨w', b', x, p⟩ := (k y u).hit w b
        exact .inl ⟨z, Option.mem_toList.1 m, _, .inl ⟨(l, n), ⟨j, g, kg, rfl, _, u', s⟩, i, pk, lf, w', b', r, p ▸ c, x ▸ f⟩⟩
      · obtain ⟨_, -, i⟩ := mem_map.1 i; exact absurd i.symm (a.note _ _ _ ⟨_, u', s⟩ _)
  · cases c; have b := (k y u).tx (Pl.txid cf q.plan) b; dsimp only; unfold Pl.txid at t b; cases z : (q.plan : Pl).plan <;> simp only [z] at t b
    · cases w : (q.plan : Pl).sec; exact .inr (.inr ⟨rfl, rfl⟩)
      simp only [w] at t b; exact .inr (.inl ⟨_, rfl, .inr (.inr ⟨rfl, b.resolve_left fun ⟨y, m, e⟩ => t y m e⟩)⟩)
    · exact .inl ⟨_, rfl, key, .inr (.inl (b.resolve_right t))⟩
  · cases b
  · have h : (q.plan : Pl).till ≠ 0 ∧ (q.plan : Pl).till < L.length := h; dsimp only; unfold Pl.till at h; cases z : (q.plan : Pl).plan <;> simp only [z] at h
    · cases w : (q.plan : Pl).sec; exact .inr (.inr ⟨rfl, rfl⟩)
      simp only [w, Option.map_some, Option.getD_some] at h; exact .inr (.inl ⟨_, rfl, .inr (.inl (by omega))⟩)
    · exact .inl ⟨_, rfl, key, .inr (.inr (.inr (.inl ⟨fun e => h.1 (by rw [e]; rfl), h.2⟩)))⟩
  · have h : (q.plan : Pl).lives cf L.length = false := h; dsimp only; simp only [Pl.lives, Bool.and_eq_false_iff, Option.all_eq_false, decide_eq_false_iff_not, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases h with (h | ⟨z, m, h⟩) | ⟨z, m, h⟩
    · cases z : (q.plan : Pl).plan <;> simp only [Pl.hi, z] at h; cases h.1.1
      exact .inl ⟨_, rfl, key, .inr (.inr (.inr (.inr (.inl ⟨h.2, h.1.2⟩))))⟩
    · exact .inl ⟨z, m, key, .inr (.inr (.inr (.inr (.inr (Nat.lt_of_not_le h)))))⟩
    · exact .inr (.inl ⟨z, m, .inr (.inl (by omega))⟩)
variable {Mi op} (m : Mined cf.d Mi op) (ok : ∀ c, (cf.d.sel c).P.Ok) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b) {c : TransparentLane.Cf W Bytes} (lk : LOk c)
/-- block r (lane part y), above M, holds a form of p: a witnessed body with its txid, its section (tied_lands) -/
structure Mines (cf : Conf) (c : TransparentLane.Cf W Bytes) (F : Safe.Fam cf.d.o cf.d.P cf.d.hs) (D : List (Safe.Call W)) (M : List Rec) (r : Rec) (y : LBlk W) (p : Pl) : Prop where
  pool : ∀ g ∈ p.plan, ∃ z, Wit cf.d F D M r z g ∧ g.q.hd.m cf.d.o cf.d.P = z.b.m cf.d.o cf.d.P
  lane : ∀ s ∈ p.sec, Lands c y s ∧ s.exp ≠ 0
  free : p.plan = none → ∃ s ∈ p.sec, ids s ≠ []
include m ok mono lk
/-- Void is unminable, archive and stream -/
theorem void_unmined {ks fr F D N M r y LN LM t} {L : Ch (env cf st).sys} {q : (env cf st).Q} (a : Mi (r :: (N ++ M))) (b : (TransparentLane.laneBuilt cf.d.o c).Run (y :: (LN ++ LM)) t)
    (l : L.length = M.length ∧ LM.length = M.length) (k : ∀ b ∈ L, Keeps cf ks (allB M) (LM.flatMap (TransparentLane.reads c).ins) fr b.2) (ap : Apart cf (allB M) fr q.plan fun x => ∃ b ∈ L, x ∈ scan cf ks b.2)
    (fb : ∀ s ∈ (q.plan : Pl).sec, dig s ∈ fr → ∃ u ∈ LM, Lands c u s)
    (cl : ∀ i j n, ∀ g ∈ ks[i]?, ∀ b ∈ L, .note i j n ∈ scan cf ks b.2 → openC cf.d.o (g.pk cf.d j) n ⊆ D ∧ ∀ y ∈ allB M, (F.N 0).nfC ((g.pk cf.d j).mkk cf.d.o cf.d.P n) y.x ⊆ D)
    (v : (viewOf (S := (env cf st).sys) ks L).void q = true) (h : Mines cf c F D M r y q.plan) : False := by
  rcases void_cases k ap v with ⟨g, u, key, d⟩ | ⟨s, u, d⟩ | ⟨z, d⟩
  · obtain ⟨z, w, e⟩ := h.pool g u
    exact absurd e (dead_unmined m ok mono a w (l.1 ▸ d) fun x ⟨i, g, u, e, b, v, s⟩ => e ▸ cl i _ _ g u b v s)
  · obtain ⟨x, z⟩ := h.lane s u; have w := lands_live lk b x; rcases d with ⟨i, p, d⟩ | d | ⟨n, d⟩
    · exact absurd (by rw [flatMap_append]; exact mem_append_right _ d) (w.2 i p)
    · have := w.1; rw [length_append] at this; omega
    · obtain ⟨y', p, d⟩ := fb s u d; obtain ⟨_, e, n⟩ := h.free n; cases e.symm.trans u; obtain ⟨i, j⟩ := exists_mem_of_ne_nil _ n
      exact absurd j (meet_lane lk b (mem_append_right _ p) x d j)
  · obtain ⟨_, e, -⟩ := h.free z; cases d.symm.trans e
/-- what Build gave for act x is mined on no chain longer than the end that she named -/
theorem built_dies {cc o k ch x i pl co p F D M M' r y LM t} (g : build cf cc o k ch x i pl co = some p) (a : Mi (r :: M')) (b : (TransparentLane.laneBuilt cf.d.o c).Run (y :: LM) t) (l : LM.length = M'.length)
    (h : Mines cf c F D M r y p) : M'.length ≤ x.late ∨ 0 < x.last ∧ M'.length ≤ cf.d.hs.exp (x.last - 1) := by
  obtain ⟨g, s⟩ := Option.filter_eq_some_iff.1 g; have g := (Option.filter_eq_some_iff.1 g).1; simp only [Pl.sane, Pl.till, Bool.and_eq_true, Bool.or_eq_true, (build_act g).1, bne_iff_ne, decide_eq_true_eq] at s
  cases z : p.plan with
  | none => obtain ⟨u, e, -⟩ := h.free z; have := (lands_live lk b (h.lane u e).1).1; have := (h.lane u e).2; have := s.2; simp only [Option.mem_def.1 e, Option.all_some, decide_eq_true_eq] at this; omega
  | some u =>
    obtain ⟨_, w, e⟩ := h.pool u z; obtain ⟨t, v, -⟩ := mined_by m ok mono a w e; have s := s.1.2; simp only [z, Option.any_some, decide_eq_true_eq] at s
    exact s.imp (fun s => by have := t.resolve_left fun e => s.1 (by rw [e]; rfl); omega) fun s => ⟨by omega, Nat.le_trans v (mono _ _ (by omega))⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.void_unmined
#print axioms WalletNet.PlanLaws.built_dies
#print axioms WalletNet.PlanLaws.meet_pool
#print axioms WalletNet.PlanLaws.meet_block
#print axioms WalletNet.PlanLaws.keeps_keep
#print axioms WalletNet.PlanLaws.env_blind
#print axioms WalletNet.PlanLaws.form_stateless
#print axioms WalletNet.PlanLaws.void_cases
#print axioms WalletNet.PlanLaws.tied_lands
