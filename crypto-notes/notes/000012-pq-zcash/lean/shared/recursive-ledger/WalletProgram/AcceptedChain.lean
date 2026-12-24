import WalletProgram.NodeLaw
import WalletProgram.ViewAgainstTxs
/-! What an accepted chain of the Net of the recursive design gives off a clash, tx by tx. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam _root_.Lane
abbrev Un := Nat × Option (Body W4) × List W4      -- height, body, leaves
section
variable {o : Ops W4} {P Hs} {F : Fam o P Hs} {Sg D lv vs Z M} (c : Cx o P D) (H : F.Ok Sg D lv vs Z M)
def unV (o : Ops W4) : Nat × (WB W4 ⊕ Mk W4) → Un | (t, .inl z) => (t, z.b, z.b.leaves) | (t, .inr n) => (t, none, [n.cm o])
def VL (Z : List (WB W4)) (M : List (Nat × Mk W4)) : List (Nat × (WB W4 ⊕ Mk W4)) := Z.map (fun z => (z.t, .inl z)) ++ M.map fun m => (m.1, .inr m.2)
def Un.hit (o : Ops W4) (P : Par) (Hs : Hist) (J : Nat) (x : HN W4) (u : Un) : Prop := ∃ t ∈ u.2.1, ∃ g ∈ t.pairs, x.hit o P Hs J g = true
include c H
theorem pool_units : let L := (VL Z M).map (unV o); L.Pairwise (fun u v => ∀ y, Tag o D DomainTagNumber.cm y → y ∈ u.2.2 → y ∉ v.2.2) ∧
    ∀ J (x : HN W4), x.2.pk = x.1.pk o P → x.calls (F.N 0).sc J ⊆ D → ∀ u ∈ L, x.2.cm o ∈ u.2.2 → (∀ v ∈ L, v.hit o P Hs J x → u.1 < v.1) ∧ L.Pairwise fun v w => ¬(v.hit o P Hs J x ∧ w.hit o P Hs J x) := by
  have p : Fam.all Z M ~ (VL Z M).map (·.2) := by simp only [Fam.all, VL, map_append, map_map, Function.comp_def]; exact ((reverse_perm Z).map _).append_right _
  have md {t n} : F.Made Z M t n ↔ ∃ w, (t, w) ∈ VL Z M ∧ n ∈ F.sigM.mks w := by
    simp only [Made, VL, mem_append, mem_map]
    exact ⟨fun h => h.elim (fun ⟨z, a, b, d⟩ => ⟨.inl z, .inl ⟨z, a, b ▸ rfl⟩, d⟩) fun a => ⟨_, .inr ⟨_, a, rfl⟩, .head _⟩, fun ⟨_, h, d⟩ => h.imp (fun ⟨z, a, b⟩ => by cases b; exact ⟨z, a, rfl, d⟩) fun ⟨_, a, b⟩ => by cases b; cases mem_singleton.1 d; exact a⟩
  have zz {t z} (m : (t, .inl z) ∈ VL Z M) : z ∈ Z ∧ z.t = t := by simpa [VL, and_comm, ← and_assoc] using m
  have mk {w y} (m : w ∈ VL Z M) (t : Tag o D DomainTagNumber.cm y) (u : y ∈ (unV o w).2.2) : ∃ n ∈ F.sigM.mks w.2, n.cm o = y := by
    obtain ⟨_, z | n⟩ := w; exact (H.body z (zz m).1).1.leaf (cx c _) u t; exact ⟨n, .head _, (mem_singleton.1 u).symm⟩
  have U := (H.lawsM c).unique.2
  have u1 : (VL Z M).Pairwise fun v w => ∀ n ∈ F.sigM.mks v.2, ∀ n' ∈ F.sigM.mks w.2, n.cm o ≠ n'.cm o :=
    pairwise_map.1 ((p.pairwise_iff fun h a b d e => (h d e a b).symm).1 (pairwise_flatMap.1 (pairwise_map.1 U.1)).2)
  refine ⟨pairwise_map.2 (u1.imp_of_mem fun a b h y t u v => let ⟨_, u, e⟩ := mk a t u; let ⟨_, v, f⟩ := mk b t v; h _ u _ v (e.trans f.symm)), fun J x pk k u0 mu0 l => ?_⟩
  obtain ⟨u, mu, rfl⟩ := mem_map.1 mu0; have oc : cmC o _ _ _ ∈ D := k (.head _); obtain ⟨n, mn, e⟩ := mk mu ⟨_, oc, rfl⟩ l
  have e' := c.cm ((H.loc c _ (p.symm.subset (mem_map_of_mem mu))).2.2 n mn) oc e
  have sp {v} (m : v ∈ VL Z M) (h : (unV o v).hit o P Hs J x) : u.1 < v.1 ∧ x.2.cm o ∈ F.sigM.roots v.2 := by
    obtain ⟨_, z | _⟩ := v <;> obtain ⟨_, ⟨⟩, g, mg, h⟩ := h
    obtain ⟨mz, rfl⟩ := zz m; obtain ⟨b, an⟩ := H.body z mz; obtain ⟨a, ma, rfl⟩ := b.pair (cx c _) mg; obtain ⟨s, -, nt⟩ := Fam.hit c b pk k ma h
    obtain ⟨i, lt, n', m', q, -, -, f, -⟩ := H.birth c b an s; cases H.psi c m' (md.2 ⟨_, mu, mn⟩) (f.trans ((congrArg (·.psi) nt).trans e'.2.1.symm))
    refine ⟨?_, mem_append_left _ (mem_map.2 ⟨a, s, q.symm.trans e⟩)⟩; obtain ⟨w, w1, w2⟩ := md.1 m'
    exact HushGames.pw_all (R := fun v w : Nat × _ => n ∈ F.sigM.mks v.2 → n ∈ F.sigM.mks w.2 → v.1 = w.1) (fun _ _ h a b => (h b a).symm) (fun _ _ _ => rfl) (u1.imp fun h a b => (h _ a _ b rfl).elim) mu w1 mn w2 ▸ lt
  refine ⟨forall_mem_map.2 fun v m h => ?_, pairwise_map.2 ((pairwise_map.1 ((p.pairwise_iff fun h r a b => h r b a).1 U.2)).imp_of_mem fun a b h g => h _ (sp a g.1).2 (sp b g.2).2)⟩
  have := (sp m h).1; obtain ⟨_, _ | _⟩ := u <;> obtain ⟨_, _ | _⟩ := v <;> exact this
end
variable (S : Setup)
def Tx.secT (x : Tx) := x.sec.toList.map (·, x.id, x.pub)
def Tx.mt (x : Tx) : List (Mt W4) := x.secT.flatMap fun z => (reads S.c).mints z.2.1 z.2.2 z.1
def Tx.c0 (x : Tx) : List Nat := (x.secT.flatMap (TransparentLane.made S.c)).map (·.1)
def un (a : Ev (net S)) : List Un := a.2.2.body.toList.map (fun t => (a.1.length, some t, t.leaves)) ++ (a.2.2.mt S).map fun m => (a.1.length, none, [mintCm S.o m])
variable {S} {F : Fam S.o S.b0.par S.Hs} {sp w sg} {a : Cs} {b : Blk} {c : List Blk} (ti : Tie S F sp) (lo : LaneOk S)
theorem evs_flat {α} (f : Ev (net S) → List α) : (evs (N := net S) (b :: c)).flatMap f ~ (txsOf S b).flatMap (fun t => f (c, b, t)) ++ (evs (N := net S) c).flatMap f := by
  rw [evs, flatMap_append, ← flatMap_map (c, b, ·)]; exact ((reverse_perm _).flatMap_right _).append_right _
include ti lo
theorem blk_perm (g : Gd S w sg (b :: c)) : ∃ l y s t bw, chOf S (b :: c) = l :: chOf S c ∧ lv S (b :: c) = y :: lv S c ∧ y = ((cutG b.2.2).1, l.1.heads S.o S.b0.par, l.2) ∧ TransparentLane.Acc S.o S.c s c.length y t bw ∧
    bodies S b = l.1.flatten.map (·.1) ∧ (txsOf S b).flatMap (·.body.toList) ~ bodies S b ∧ (txsOf S b).flatMap Tx.secT ~ (reads S.c).secs y := by
  obtain ⟨l, p, q⟩ := bodies_eq ti g; have e : lv S (b :: c) = ((cutG b.2.2).1, l.1.heads S.o S.b0.par, l.2) :: lv S c := by unfold lv; rw [p]; rfl
  have r : (laneBuilt S.o S.c).Run (lv S (b :: c)) (state S (b :: c)).2.1 := by simpa only [map_map, Function.comp_def, lzOf, lv] using (StandaloneCircuits.net_run _ _ _ (acc ti g).split.2).run.1
  rw [e] at r; generalize (state S (b :: c)).2.1 = t at r; cases r with | cons _ r => ?_
  obtain ⟨bw, A⟩ := block_ok (y := (_, _, l.2)) lo.on r; rw [show (lv S c).length = c.length by simp [lblks, lzOf, chOf_len]] at A
  refine ⟨l, _, _, _, _, p, e, rfl, A, q, ((order_perm _ _).flatMap_right _).trans (.of_eq ?_), ((order_perm _ _).flatMap_right _).trans (.of_eq ?_)⟩
  · have := A.tie; simp only [Reads.tie, Bool.and_eq_true, beq_iff_eq, Blk.heads, length_map] at this
    simp only [flatMap_append, flatMap_map, Option.toList, ← map_eq_flatMap]; rw [map_fst_zip (by rw [q, length_map]; exact Nat.le_of_eq this.1.1.symm)]; simp
  · simp only [flatMap_append, flatMap_map, Reads.secs, q, Blk.heads, zip_map_left, filterMap_map, filterMap_eq_flatMap_toList, map_eq_flatMap (l := (Reads.read ..).2)]
    congr 1; exact flatMap_congr fun z _ => by obtain ⟨_, _ | _⟩ := z <;> rfl
theorem un_perm {G : Fam S.o S.b0.par S.Hs} {lk} : ∀ {c}, Gd S w sg c → (evs (N := net S) c).flatMap (un S) ~ (VL (G.mkZ lk (chOf S c)) (mkM S.o S.b0.par (chOf S c))).map (unV S.o)
  | [], _ => .refl _
  | b :: c, g => by
    obtain ⟨l, _, _, _, _, p, -, rfl, A, q, x, y⟩ := blk_perm ti lo g; have i := un_perm (G := G) (lk := lk) g.2
    have y : (txsOf S b).flatMap (Tx.mt S) ~ l.2 := ((Perm.of_eq flatMap_assoc.symm).trans (y.flatMap_right _)).trans (.of_eq A.owed.symm)
    have z := ((x.map fun t => ((c.length, some t, t.leaves) : Un)).append (y.map fun m => (c.length, none, [mintCm S.o m]))).append i
    rw [map_flatMap, map_flatMap] at z; refine (evs_flat _).trans ((((flatMap_append_perm ..).symm.append_right _).trans z).trans ?_)
    simp only [p, q, VL, Fam.mkZ, mkM, blkZ, map_append, map_map, chOf_len, Function.comp_def]
    refine perm_iff_count.2 fun u => ?_; simp only [count_append]; exact (by omega : ∀ p q r s : Nat, p + q + (r + s) = r + p + (s + q)) _ _ _ _
theorem sec_perm {α} (f : _ → List α) : ∀ {c}, Gd S w sg c → (evs (N := net S) c).flatMap (·.2.2.secT.flatMap f) ~ (lv S c).flatMap fun y => ((reads S.c).secs y).flatMap f
  | [], _ => .refl _
  | b :: c, g => by
    obtain ⟨l, _, _, _, _, -, p, -, -, -, -, y⟩ := blk_perm ti lo g
    rw [p, flatMap_cons]; exact (evs_flat _).trans (.append (flatMap_assoc ▸ y.flatMap_right f) (sec_perm f g.2))
omit ti
theorem hB_val {t l v} (h : S.c.P.h t l = some v) : (Call.lane (216 + t) (l.map .ofNat)).val S = some (.ofNat v) ∧ (W4.ofNat v).toNat = v := by
  rw [lo.h] at h; cases (Option.ite_none_right_eq_some.1 h).2; simp [Call.val, W4.ofNat_toNat]
theorem lim_call {t l v} (h : (S.c.P.lim a.B).h t l = some v) : Call.lane (216 + t) (l.map .ofNat) ∈ a.list ∧ (Call.lane (216 + t) (l.map .ofNat)).val S = some (.ofNat v) ∧ (W4.ofNat v).toNat = v :=
  let u := Option.ite_none_right_eq_some.1 h; ⟨Cs.lane (mem_map_of_mem (f := toW) u.1), hB_val lo u.2⟩
theorem row_calls {x : Tx} {m} (k : ∀ z ∈ x.sec, cSec S.c (z, x.id, x.pub) ⊆ a.B) (cb : ∀ z ∈ x.sec, z.2.1 = true → z.2.2.ins = []) (h : m ∈ x.rows S) : (W4.ofNat m.1).toNat = m.1 ∧ ∃ p q r s : Call, [p, q, r, s] ⊆ a.list ∧
    p.val S = some (.ofNat m.1) ∧ (∃ t l, p = .lane t l) ∧ (q.val S).any p.ins.contains ∧ (r.val S).any q.ins.contains ∧ (s.val S).any r.ins.contains ∧ s.ins = x.ins.map .ofNat := by
  obtain ⟨z, mz, h⟩ := mem_flatMap.1 h; have mz := Option.mem_toList.1 mz; have k := append_subset.1 (append_subset.1 (k z mz)).2; obtain ⟨mu, hm, h⟩ := mem_flatMap.1 h; have hm := Option.mem_toList.1 hm
  have e : ((TransparentLane.item S.c z x.id x.pub).eff z.1).ids = x.ins := by
    have := cb z mz; rw [Tx.ins, show x.sec = _ from mz]; unfold TransparentLane.item; split <;> simp_all [Item.eff, Lane.Tx.eff, Sec.tx]
  have L := @lim_call _ a lo
  dsimp only at k hm h; rw [th, hm] at k; rw [← (ids_lim (by simpa using k.2)).2.2] at h; rw [← mu_lim k.1] at hm; obtain ⟨j, -, h⟩ := mem_ids.1 h
  simp only [hMu, muOf, Option.bind_eq_some_iff] at hm; obtain ⟨_, h1, _, -, _, -, _, h2, h3⟩ := hm
  exact ⟨(L h).2.2, _, _, _, _, cons_subset.2 ⟨(L h).1, cons_subset.2 ⟨(L h3).1, cons_subset.2 ⟨(L h2).1, cons_subset.2 ⟨(L h1).1, nil_subset _⟩⟩⟩⟩, (L h).2.1, ⟨_, _, rfl⟩, by rw [(L h3).2.1]; simp [Call.ins], by rw [(L h2).2.1]; simp [Call.ins], by rw [(L h1).2.1]; simp [Call.ins], congrArg _ e⟩
theorem pick_none {α q} : ∀ {l : List α}, pick q l = none → ∀ x ∈ l, q x = false
  | [], _ => nofun | x :: l, h => by unfold _root_.Lane.pick at h; split at h; cases h; exact forall_mem_cons.2 ⟨by simp_all, pick_none (by simpa using h)⟩
theorem pick_true {α q y} : ∀ {l : List α}, pick q l = some y → q y.1 = true
  | x :: l, h => by unfold _root_.Lane.pick at h; split at h; cases h; assumption; obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact pick_true (y := z) e
/-- off a cycle of calls, makers come before spenders -/
theorem order_ok (gd : Good S a) : ∀ n (l : List Tx), l.length ≤ n → (∀ x ∈ l, (∀ z ∈ x.sec, cSec S.c (z, x.id, x.pub) ⊆ a.B) ∧ ∀ z ∈ x.sec, z.2.1 = true → z.2.2.ins = []) →
    ∀ p x q, order S n l = p ++ x :: q → ∀ y ∈ x :: q, ∀ m ∈ y.rows S, m.1 ∉ x.ins
  | 0, [], _, _, _, _, _, e => by simp [order] at e
  | n + 1, l, ln, k, p, x, q, e => by
    unfold order at e; split at e <;> rename_i h
    · have pm := pick_perm h; cases p with
      | nil => cases e; intro y u m v j; have := pick_true lo h; simp only [all_eq_true] at this; simpa using this _ j y ((((order_perm _ _).cons _).trans pm).subset u) m v
      | cons _ p => exact order_ok gd n _ (by have := pm.length_eq; simp at this; omega) (fun y u => k y (pm.subset (.tail _ u))) p x q (cons.inj e).2
    · exfalso; classical
      have nx y (u : y ∈ l) : ∃ z ∈ l, ∃ m ∈ z.rows S, m.1 ∈ y.ins := by have := pick_none lo h y u; simp at this; obtain ⟨_, j, z, u, m, v⟩ := this; exact ⟨z, u, _, v, j⟩
      let Q (n : Nat) (p : Call) : Prop := n.rec (fun s => ∃ y ∈ l, s.ins = y.ins.map .ofNat) (fun _ R p => ∃ q ∈ a.list, R q ∧ (q.val S).any p.ins.contains) p
      have top y (u : y ∈ l) : ∃ p ∈ a.list, Q 3 p ∧ ∃ i ∈ y.ins, p.val S = some (.ofNat i) := by
        obtain ⟨z, u, m, v, j⟩ := nx y u; obtain ⟨-, p, q, r, s, t, e1, -, e2, e3, e4, e5⟩ := row_calls lo (k z u).1 (k z u).2 v; simp only [cons_subset] at t
        exact ⟨p, t.1, ⟨q, t.2.1, ⟨r, t.2.2.1, ⟨s, t.2.2.2.1, ⟨z, u, e5⟩, e4⟩, e3⟩, e2⟩, _, j, e1⟩
      have := gd.acyc (a.list.filter fun p => ∃ n, Q n p) filter_sublist.subset fun s u => by
        obtain ⟨_ | n, y, u, v⟩ := of_decide_eq_true (mem_filter.1 u).2
        · obtain ⟨p, p1, p2, i, j, p3⟩ := top y u; exact ⟨p, mem_filter.2 ⟨p1, decide_eq_true ⟨3, p2⟩⟩, by rw [p3, v]; simpa using ⟨i, j, rfl⟩⟩
        · exact ⟨y, mem_filter.2 ⟨u, decide_eq_true ⟨_, v.1⟩⟩, v.2⟩
      obtain ⟨p, p1, p2, -⟩ := top x (by simp [e]); exact ne_nil_of_mem (mem_filter.2 ⟨p1, decide_eq_true ⟨3, p2⟩⟩) this
variable (S F) in
structure Led (a : Cs) (c : List Blk) : Prop where
  blk : ∀ {b r}, b :: r <:+ c → b.1.ht = r.length ∧ (∀ t, t ∈ bodies S b ↔ ∃ x ∈ txsOf S b, t ∈ x.body) ∧ ∀ k : PK W4, k.pk S.o (br S r.length).par = k.pk S.o S.b0.par
  cx : Cx S.o S.b0.par a.D
  leaf : ((evs (N := net S) c).flatMap (un S)).Pairwise fun u v => ∀ y, Tag S.o a.D DomainTagNumber.cm y → y ∈ u.2.2 → y ∉ v.2.2
  hit : let L := (evs (N := net S) c).flatMap (un S); ∀ J (x : HN W4), x.2.pk = x.1.pk S.o S.b0.par → x.calls (F.N 0).sc J ⊆ a.D → ∀ u ∈ L, x.2.cm S.o ∈ u.2.2 →
    (∀ v ∈ L, v.hit S.o S.b0.par S.Hs J x → u.1 < v.1) ∧ L.Pairwise fun v w => ¬(v.hit S.o S.b0.par S.Hs J x ∧ w.hit S.o S.b0.par S.Hs J x)
  ids : ((evs (N := net S) c).flatMap (·.2.2.c0 S)).Nodup
  ins : ((evs (N := net S) c).flatMap (·.2.2.ins)).Nodup
  late : ∀ {e l}, e :: l <:+ evs (N := net S) c → ∀ i ∈ e.2.2.c0 S, ∀ u ∈ e :: l, i ∉ u.2.2.ins
  tag : ∀ i ∈ (evs (N := net S) c).flatMap (·.2.2.c0 S), (W4.ofNat i).toNat = i ∧ ∀ t, ¬Tag S.o a.D t (.ofNat i)
  sec : ∀ z ∈ (lv S c).flatMap (reads (S.c.lim a.B)).secs, ∃ e ∈ evs (N := net S) c, e.2.2.id = z.2.1 ∧ e.2.2.ins = z.1.2.2.ins.map (·.id)
  src : ∀ e ∈ evs (N := net S) c, e.2.2.ins ⊆ (evs (N := net S) c).flatMap (·.2.2.c0 S)
  fil : let Q := (S.c.lim a.B).P; ∀ e ∈ evs (N := net S) c, ∀ m ∈ e.2.2.rows S, ∃ mu j f, Q.h tId [mu, Q.num j] = some m.1 ∧ hMu Q f = some mu ∧ f.outs[j]? = some m.2
  txid : ∀ e ∈ evs (N := net S) c, ¬Tag S.o a.D DomainTagNumber.cm e.2.2.id ∧ ∀ i ∈ (evs (N := net S) c).flatMap (·.2.2.c0 S), W4.ofNat i ≠ e.2.2.id
omit lo in
theorem c0_rows {x : Tx} : x.c0 S = ((x.rows S).filter fun m => !isMint m.2).map (·.1) := by
  unfold Tx.c0 Tx.rows Tx.secT TransparentLane.made; cases x.sec <;> simp
omit lo in
theorem c0_mem {x : Tx} {i} (h : i ∈ x.c0 S) : ∃ m ∈ x.rows S, m.1 = i := let ⟨m, u, v⟩ := mem_map.1 (c0_rows ▸ h); ⟨m, (mem_filter.1 u).1, v⟩
omit lo in
theorem ev_split {e l} : ∀ {c}, e :: l <:+ evs (N := net S) c → ∃ p q, e.2.1 :: e.1 <:+ c ∧ txsOf S e.2.1 = p ++ e.2.2 :: q ∧ l = (p.map (e.1, e.2.1, ·)).reverse ++ evs (N := net S) e.1
  | [], s => by simp [evs] at s
  | b :: c, ⟨p, s⟩ => by
    have lo (s) := (ev_split (e := e) (l := l) (c := c) s).imp fun _ => Exists.imp fun _ => And.imp_left (·.trans (suffix_cons b c))
    rcases append_eq_append_iff.1 s with ⟨_ | ⟨z, w⟩, s1, s2⟩ | ⟨w, -, s2⟩; exact lo ⟨[], s2⟩; swap; exact lo ⟨w, s2.symm⟩
    cases s2; obtain ⟨u, v, t, u1, v1⟩ := map_eq_append_iff.1 ((reverse_eq_iff.1 s1).trans (show _ = w.reverse ++ e :: p.reverse by simp))
    obtain ⟨y, v, rfl, rfl, -⟩ := map_eq_cons_iff.1 v1; exact ⟨u, v, suffix_refl _, t, by rw [u1, reverse_reverse]; rfl⟩
include ti
theorem led (gd : Good S a) (g : Gd S w sg (b :: c)) (ls : Lis S F sp w a.D a.D2 (b :: c)) (l : ∀ r, r <:+ b :: c → blkL S r ⊆ a.B) : Led S F a (b :: c) := by
  have z r (s : r <:+ b :: c) := lane (Sh := []) ti lo.1 (g.suf s) (l r s) (nil_subset _) gd.ncL; have l0 := l _ (suffix_refl _)
  obtain ⟨lk, H⟩ := oks ti g gd.nc gd.nc2 ls fun r s => (z r s).2.2; have cx : Cx S.o S.b0.par a.D := ⟨gd.nc, ti.num, ti.ok⟩
  have U := pool_units cx (H _ (suffix_refl _)); have p := (un_perm ti lo (G := (mix S F sp).split _ gd.nc2) (lk := lk) g).symm; have L := lane_base ti lo gd g l0
  have si {e} (m : e ∈ evs (N := net S) (b :: c)) : (∀ z ∈ e.2.2.sec, cSec S.c (z, e.2.2.id, e.2.2.pub) ⊆ a.B) ∧ ∀ z ∈ e.2.2.sec, z.2.1 = true → z.2.2.ins = [] := by
    have m := mem_evs.1 m; refine ⟨(sec_in ti lo gd g l0 m.1).1 _ m.2, fun z u v => ?_⟩; obtain ⟨_, _, _, _, _, -, -, -, A, -, -, y⟩ := blk_perm ti lo (g.suf m.1)
    have := (TransparentLane.sec_tx (secs_eq A.dec ▸ y.subset (mem_flatMap.2 ⟨_, m.2, mem_map_of_mem (Option.mem_toList.2 u)⟩))).2; simp_all
  have sc y (m : y ∈ lv S (b :: c)) : (reads (S.c.lim a.B)).secs y = (reads S.c).secs y := congrArg (_ ++ ·) (map_congr_left fun x u =>
    congrArg (fun d : Option Nat => (x, S.c.dn (d.getD 0), (0 : Int))) (sec_lim (sec_sub L.1.2 L.1.1 m (mem_append_right _ (mem_map_of_mem u)))).1)
  have md r (s : r <:+ b :: c) : (evs (N := net S) r).flatMap (·.2.2.c0 S) ~ ((lv S r).flatMap (fun y => ((reads (S.c.lim a.B)).secs y).flatMap (TransparentLane.made (S.c.lim a.B)))).map (·.1) := by
    refine .trans (.of_eq map_flatMap.symm) (((sec_perm ti lo _ (g.suf s)).trans (.of_eq (flatMap_congr fun y m => ?_))).map _)
    have m := (lv_suf s).subset m; rw [sc y m]; exact flatMap_congr fun x u => by unfold TransparentLane.made; rw [(sec_lim (sec_sub L.1.2 L.1.1 m u)).2.2.2]
  have ip r (s : r <:+ b :: c) : (evs (N := net S) r).flatMap (·.2.2.ins) ~ (lv S r).flatMap (reads (S.c.lim a.B)).ins :=
    .trans (.of_eq (flatMap_congr fun _ _ => by unfold Tx.secT Tx.ins; cases Tx.sec _ <;> rfl)) ((sec_perm ti lo (fun x => (reads S.c).ids x.1) (g.suf s)).trans (.of_eq (flatMap_congr fun y m => by rw [Reads.ins, sc y ((lv_suf s).subset m)]; rfl)))
  have nd r s := (md r s).symm.nodup (z r s).2.1.held.1
  have sr r (s' : r <:+ b :: c) u (v : u ∈ evs (N := net S) r) i (j : i ∈ u.2.2.ins) : i ∈ (evs (N := net S) r).flatMap (·.2.2.c0 S) := by
    obtain ⟨y, y1, y2⟩ := mem_flatMap.1 ((ip _ s').subset (mem_flatMap.2 ⟨u, v, j⟩)); obtain ⟨r, y1⟩ := split_mem y1
    exact (md _ s').symm.subset (mem_map_of_mem (f := Prod.fst) (let ⟨x, h, k⟩ := mem_flatMap.1 (((z _ s').2.1.held.2 _ _ y1).1 _ y2); mem_flatMap.2 ⟨x, y1.subset h, k⟩))
  have tg : ∀ i ∈ (evs (N := net S) (b :: c)).flatMap (·.2.2.c0 S), (W4.ofNat i).toNat = i ∧ ∀ t, ¬Tag S.o a.D t (.ofNat i) := fun i m => by
    have f {p} (u : p ∈ a.list) (v : p.val S = some (.ofNat i)) (k : ∃ t l, p = .lane t l) t : ¬Tag S.o a.D t (.ofNat i) := fun ⟨_, x, y⟩ => by
      obtain ⟨_, _, rfl⟩ := k; exact nomatch gd.same _ (Cs.pool (.inl x)) _ u _ rfl (congrArg some y.symm) v
    obtain ⟨e, m', u⟩ := mem_flatMap.1 m; obtain ⟨_, u', rfl⟩ := c0_mem u; obtain ⟨x, _, _, _, _, y, v, k, -⟩ := row_calls (x := e.2.2) lo (si m').1 (si m').2 u'; exact ⟨x, f (y (.head _)) v k⟩
  have fl : let Q := (S.c.lim a.B).P; ∀ e ∈ evs (N := net S) (b :: c), ∀ m ∈ e.2.2.rows S, ∃ mu j f, Q.h tId [mu, Q.num j] = some m.1 ∧ hMu Q f = some mu ∧ f.outs[j]? = some m.2 := fun e m r u => by
    obtain ⟨s, v, w⟩ := mem_flatMap.1 u; rw [← (sec_lim ((si m).1 s (Option.mem_toList.1 v))).2.2.2] at w; obtain ⟨mu, p, q⟩ := mem_flatMap.1 w; obtain ⟨j, q, y⟩ := mem_ids.1 q
    exact ⟨mu, j, _, by simpa using y, Option.mem_toList.1 p, item_outs .. ▸ q⟩
  refine ⟨fun s => ?_, cx, (p.pairwise_iff fun h y t u v => h y t v u).1 U.1, fun J x a1 a2 u m a3 => (U.2 J x a1 a2 u (p.symm.subset m) a3).imp (fun h v m => h v (p.symm.subset m)) (p.pairwise_iff fun h g => h g.symm).1,
    nd _ (suffix_refl _), (ip _ (suffix_refl _)).symm.nodup L.2.2, fun {e r} s0 i mi u mu j => ?_, tg, fun y m => ?_, sr _ (suffix_refl _), fl, fun e m => ?_⟩
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, x, -⟩ := blk_perm ti lo (g.suf s); exact ⟨(ok_inv (g.suf s).1).1, fun t => by simp [← x.mem_iff], fun k => by rw [ti.par]; rfl⟩
  · obtain ⟨p, q, s, t, rfl⟩ := ev_split s0; obtain ⟨m, m1, rfl⟩ := c0_mem mi
    obtain ⟨l0, e0⟩ : ∃ l : List Tx, txsOf S e.2.1 = order S l.length l := ⟨_, rfl⟩
    have O := order_ok lo gd _ l0 (Nat.le_refl _) fun x v => si (e := (e.1, e.2.1, x)) (mem_evs.2 ⟨s, show x ∈ txsOf S e.2.1 from e0 ▸ (order_perm _ _).symm.subset v⟩); rw [← e0] at O
    rcases mem_cons.1 mu with rfl | v; exact O _ _ _ t _ (.head _) m m1 j
    rcases mem_append.1 v with v | v
    · obtain ⟨x, v', rfl⟩ := mem_map.1 (mem_reverse.1 v); obtain ⟨_, _, rfl⟩ := append_of_mem v'
      exact O _ x _ (t.trans (append_assoc ..)) e.2.2 (by simp) m m1 j
    · have := sr _ ((suffix_cons ..).trans s) u v _ j
      exact (nodup_append.1 ((evs_flat _).nodup (nd _ s))).2.2 _ (mem_flatMap.2 ⟨_, by simp [t], mi⟩) _ this rfl
  · obtain ⟨x, p, q⟩ := mem_flatMap.1 m; rw [sc x p] at q; obtain ⟨e, u, v⟩ := mem_flatMap.1 ((sec_perm ti lo ([·]) g).symm.subset (mem_flatMap.2 ⟨x, p, mem_flatMap.2 ⟨y, q, .head _⟩⟩))
    obtain ⟨_, v, w⟩ := mem_flatMap.1 v; obtain ⟨s, v', rfl⟩ := mem_map.1 v; cases mem_singleton.1 w; exact ⟨e, u, rfl, by rw [Tx.ins, Option.mem_toList.1 v']; exact append_nil _⟩
  · obtain ⟨⟨r, x, y⟩, s, u⟩ := e, mem_evs.1 m; obtain v | v := mem_append.1 (order_sub _ u) <;> obtain ⟨z, v', rfl⟩ := mem_map.1 v
    · obtain ⟨_, p, q⟩ := bodies_eq ti (g.suf s); obtain ⟨y, y1, y2⟩ := mem_map.1 (q ▸ (of_mem_zip (a := z.1) (b := z.2) v').1)
      have cs := ch_suf (S := S) s; rw [p] at cs; have ib := StandaloneCircuits.inb cs y1; rw [y2] at ib
      have k : Tag S.o a.D DomainTagNumber.m (z.1.m S.o S.b0.par) := ⟨_, txid_in ti g ls _ ib (mem_append_left _ (.head _)), by simp [Hd.m, LedgerRules.ChainCircuits.u, uN, ti.ok.on]⟩
      exact ⟨fun h => absurd (cx.tag h k) (by decide), fun i j h => (tg i j).2 _ (by rw [h]; exact k)⟩
    · obtain ⟨_, p, rfl, y, y1, y2⟩ := (sec_in ti lo gd g l0 s).2 z v'; obtain ⟨_, -, p⟩ := Option.bind_eq_some_iff.1 p
      refine ⟨fun ⟨_, h, k⟩ => (nomatch gd.same _ (Cs.pool (.inl h)) _ (Cs.lane y1) _ rfl (congrArg some k.symm) (congrArg some y2)), fun i j h => ?_⟩; rw [← show W4.ofNat i = (reads S.c).dig z from h, (tg i j).1] at p
      obtain ⟨f, j, k⟩ := mem_flatMap.1 j; obtain ⟨n, k', v⟩ := c0_mem k; obtain ⟨_, _, _, q, -⟩ := fl f j n k'; rw [v] at q; exact absurd (L.2.1.h p q).1 (by decide)
end LedgerRules.HushGames.OnceLinks
