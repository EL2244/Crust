import WalletProgram.LaneLastBlock
import WalletProgram.NodePoolHalf
/-! LawL.node on the net. -/
namespace LedgerRules.HushGames
open List
theorem walk_src {N : Net} {k n} : ∀ {c : Chain N}, (∀ e ∈ credit k n c, ∃ a r, a :: r <:+ c ∧ ∃ u ∈ N.txs a, e.1 ∈ N.made k r a u) ∧
    ∀ b, ∀ y ∈ walk k n c b, y.1 ∈ N.txs b ∧ ∀ e ∈ y.2, ∃ a r, a :: r <:+ b :: c ∧ ∃ u ∈ N.txs a, e.1 ∈ N.made k r a u := by
  have f {c b} (Q : Item N.I → Prop) : ∀ (l : List N.Tx) (y : Box N), (∀ u ∈ l, ∀ i ∈ N.made k c b u, Q i) → (∀ e ∈ y, Q e.1) →
      (∀ e ∈ l.foldl (grow k c b) y, Q e.1) ∧ ∀ z ∈ l.scanl (grow k c b) y, ∀ e ∈ z, Q e.1 := fun l => by
    induction l with
    | nil => exact fun y _ h => ⟨h, by simpa using h⟩
    | cons u l ih => exact fun y g h =>
      have := ih (grow k c b y u) (fun v m => g v (.tail _ m)) fun e m => (mem_append.1 m).elim (fun m => h e (mem_filter.1 m).1) fun m => let ⟨_, p, q⟩ := mem_map.1 m; q ▸ g u (.head _) _ (mem_filter.1 p).1
      ⟨this.1, by rw [scanl_cons]; exact forall_mem_cons.2 ⟨h, this.2⟩⟩
  have g {c b} (h : ∀ e ∈ credit k n c, ∃ a r, a :: r <:+ c ∧ ∃ u ∈ N.txs a, e.1 ∈ N.made k r a u) := f (c := c) (b := b) (fun i => ∃ a r, a :: r <:+ b :: c ∧ ∃ u ∈ N.txs a, i ∈ N.made k r a u)
    (N.txs b) _ (fun u m _ p => ⟨b, c, suffix_refl _, u, m, p⟩) fun e m => let ⟨a, r, s, t⟩ := h e m; ⟨a, r, s.trans (suffix_cons ..), t⟩
  intro c; suffices h : _ from ⟨h, fun b y m => ⟨(of_mem_zip m).1, (g h).2 _ (of_mem_zip m).2⟩⟩
  induction c with
  | nil => exact nofun
  | cons b c ih => exact fun e m => (g ih).1 e (mem_filter.1 m).1
namespace OnceLinks
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe _root_.Lane
variable (S : Setup) (F : Fam S.o S.b0.par S.Hs) (sp : Nat → Bool)
/-- the lane's dials that the law reads -/
structure LaneOk : Prop extends LaneTies S.c S.net.H where
  (lock : S.c.P.isLock 1 = false) (viewLeaf : ∀ y k m e, S.c.P.vf y 255 k m e = false)
abbrev lv (c : List Blk) := lblks S.o S.b0.par (lzOf c) (chOf S c)
def frees (b : Blk) := (readB S.c (cutG b.2.2).1).2
/-- calls of a mined block; of a key on it -/
def blkCs (x : List Blk × Blk × Tb) : Cs := { D := blkD S F sp x.1 x.2.1 x.2.2, D2 := blkH S F x.1 x.2.1 x.2.2, B := blkL S (x.2.1 :: x.1) }
def keyCs (k : Key) (c : List Blk) (b : Blk) : Cs :=
  { D := (bodies S b).flatMap fun t => (seen S k (b :: c)).flatMap (·.calls (F.N 0).sc (t.x.toNat + 1))
    B := k.z.toList.flatMap fun z => (txsOf S b).flatMap fun u => (u.rows S).flatMap (viewC S.net S.o z k.vr ·.2.d) }
variable {S F sp} {w sg} {a : Cs} {b : Blk} {c : List Blk}
theorem order_perm : ∀ n l, (order S n l).Perm l
  | 0, _ => .refl _ | n + 1, l => by unfold order; split; rename_i e; exact ((order_perm n _).cons _).trans (pick_perm e); rfl
theorem lv_suf {r} : ∀ {c}, r <:+ c → lv S r <:+ lv S c
  | [], e => eq_nil_of_suffix_nil e ▸ suffix_refl _ | _ :: _, e => (suffix_cons_iff.1 e).elim (· ▸ suffix_refl _) fun e => (lv_suf e).trans (suffix_cons ..)
theorem count_split (v) : ∀ c : List Blk, (mined (N := net S) c).count v ≤ ((c.flatMap (bodies S)).map (·.m S.o S.b0.par)).count v + ((c.flatMap (frees S)).map (reads S.c).dig).count v
  | [] => Nat.le_refl _
  | b :: c => by
    have := count_split v c; have p := ((order_perm (S := S) _ _).map Tx.id).count_eq v (l₁ := (txsOf S b).map Tx.id)
    have q : (((bodies S b).zip (readB S.c (cutG b.2.2).1).1).map fun z => z.1.m S.o S.b0.par).count v ≤ ((bodies S b).map (·.m S.o S.b0.par)).count v := by
      generalize bodies S b = l, (readB ..).1 = r; induction l generalizing r with | nil => simp | cons _ _ ih => cases r; simp; simp only [zip_cons_cons, map_cons, count_cons]; exact Nat.add_le_add_right (ih _) _
    simp only [mined, flatMap_cons, map_append, count_append, map_map, Function.comp_def, frees] at this p q ⊢; erw [p, map_append, count_append]; exact (show ∀ x y z u t s : Nat, x ≤ u → z ≤ t + s → x + y + z ≤ u + t + (y + s) by omega) _ _ _ _ _ _ q this
variable (ti : Tie S F sp) (lo : LaneOk S) (gd : Good S a) (g : Gd S w sg (b :: c)) (l : blkL S (b :: c) ⊆ a.B)
include ti in
theorem bodies_count (v) : ∀ {c}, Gd S w sg c → ((c.flatMap (bodies S)).map (·.m S.o S.b0.par)).count v = ((Safe.bodies ((chOf S c).map (·.1))).map (·.m S.o S.b0.par)).count v
  | [], _ => rfl
  | _ :: _, g => by
    obtain ⟨_, p, q⟩ := bodies_eq ti g; have := bodies_count v g.2; rw [p, flatMap_cons, q]
    simp only [Safe.bodies, map_cons, reverse_cons, flatten_append, map_append, count_append, flatMap_append, flatMap_cons, flatten_cons, flatten_nil, flatMap_nil, append_nil] at this ⊢; omega
include ti g in
theorem tx_sec : ∃ y r, lv S (b :: c) = y :: lv S c ∧ next S (state S c) b = some r ∧ y = ((cutG b.2.2).1, r.2.1.heads S.o S.b0.par, r.2.2) ∧
    (∀ u ∈ txsOf S b, ∀ z ∈ u.sec, (z, u.id, u.pub) ∈ (reads S.c).secs y) ∧ ∀ z ∈ frees S b, (z, (reads S.c).dig z, 0) ∈ (reads S.c).secs y := by
  obtain ⟨-, r, e, -⟩ := ok_inv g.1; obtain ⟨_, p, q⟩ := bodies_eq ti g; have p0 := p; simp only [chOf, e, Option.map_some, Option.getD_some, cons.injEq, and_true] at p; subst p
  refine ⟨_, r, by unfold lv; rw [p0]; rfl, e, rfl, fun u m z s => ?_, fun z m => mem_append_right _ (mem_map_of_mem m)⟩
  obtain m | m := mem_append.1 (order_sub _ m) <;> obtain ⟨x, v, rfl⟩ := mem_map.1 m
  · rw [q, zip_map_left] at v; (replace v := mem_map.1 v; obtain ⟨t, v, rfl⟩ := v); refine mem_append_left _ (mem_filterMap.2 ⟨_, by unfold Blk.heads; rw [zip_map_left]; exact mem_map_of_mem v, ?_⟩)
    show Option.map _ t.2 = _; rw [show t.2 = some z from s]; rfl
  · cases s; exact mem_append_right _ (mem_map_of_mem v)
include ti lo gd g l
theorem lane_base : (TransparentLane.laneC S.o S.c (lv S (b :: c)) ⊆ a.B ∧ (laneBuilt S.o S.c).Run (lv S (b :: c)) (state S (b :: c)).2.1) ∧ NoCol (S.c.lim a.B).P ∧
    ((lv S (b :: c)).flatMap (reads (S.c.lim a.B)).ins).Nodup :=
  have z := lane (Sh := []) ti lo.1 g l (nil_subset _) gd.ncL; have u := append_subset.1 (append_subset.1 l).1
  ⟨⟨u.1, z.1.run.1⟩, z.2.1.clean, z.2.1.paid.once.1⟩
theorem sec_in {x r} (s : x :: r <:+ b :: c) : (∀ u ∈ txsOf S x, ∀ z ∈ u.sec, cSec S.c (z, u.id, u.pub) ⊆ a.B) ∧ ∀ z ∈ frees S x, ∃ d, z.2.2.dig (S.c.lim a.B) = some d ∧ ((reads S.c).dig z).toNat = d ∧
    ∃ y ∈ a.B.map toW, S.net.H y.1 y.2 = (reads S.c).dig z := by
  obtain ⟨y, _, e, -, -, p, q⟩ := tx_sec ti (g.suf s); have L := (lane_base ti lo gd g l).1; have m : y ∈ lv S (b :: c) := (lv_suf s).subset (e ▸ .head _)
  refine ⟨fun u v z t => sec_sub L.2 L.1 m (p u v z t), fun z v => ?_⟩
  have k := run_whole lo.on L.2 y m _ (q z v); simp only [whole, Bool.and_eq_true] at k; obtain ⟨d, k⟩ := Option.isSome_iff_exists.1 k.1.1
  have j := (sec_lim (sec_sub L.2 L.1 m (q z v))).1.trans k; obtain ⟨u, -, i⟩ := Option.bind_eq_some_iff.1 j; obtain ⟨t, -, rfl⟩ := lim_val lo.1 i
  have : (reads S.c).dig z = S.net.H (216 + 15) ([u].map .ofNat) := by show S.c.dn (Option.getD _ 0) = _; rw [show z.2.2.dig S.c = _ from k, lo.num.2]; exact W4.ofNat_toNat _
  exact ⟨_, j, by rw [this], _, t, this.symm⟩
/-- a bundle, or a section with inputs, is mined once -/
theorem mined_once (ls : Lis S F sp w a.D a.D2 (b :: c)) {x} (m : x ∈ txsOf S b) (h : x.body.isSome ∨ x.ins ≠ []) : (mined (N := net S) (b :: c)).count x.id = 1 := by
  refine Nat.le_antisymm (Nat.le_trans (count_split _ _) ?_) (count_pos_iff.2 (mem_append_left _ (mem_map_of_mem m)))
  have L := lane_base ti lo gd g l; have nd := (spend_of (J := 0) (ground (Sh := []) ti g gd.nc gd.nc2 ls lo.1 l (nil_subset _) gd.ncL).w).1; rw [bodies_count ti _ g]
  have fr z (u : z ∈ (b :: c).flatMap (frees S)) := let ⟨y, p, q⟩ := mem_flatMap.1 u; let ⟨_, r, e⟩ := append_of_mem p; (sec_in (x := y) (r := r) ti lo gd g l ⟨_, e.symm⟩).2 z q
  have ap : ∀ v ∈ (Safe.bodies ((chOf S (b :: c)).map (·.1))).map (·.m S.o S.b0.par), v ∉ ((b :: c).flatMap (frees S)).map (reads S.c).dig := fun v p q => by
    (replace p := mem_map.1 p; obtain ⟨t, p, rfl⟩ := p); obtain ⟨z, q, e⟩ := mem_map.1 q; obtain ⟨_, -, -, y, i, j⟩ := fr z q
    exact nomatch gd.same _ (Cs.pool (.inl (txid_in ti g ls t p (mem_append_left _ (.head _))))) _ (Cs.lane i) _ rfl (by simp [Call.val, Hd.m, LedgerRules.ChainCircuits.u, uN, ti.ok.on]) (congrArg some (j.trans e))
  obtain u | u := mem_append.1 (order_sub _ m) <;> (replace u := mem_map.1 u; obtain ⟨z, u, rfl⟩ := u)
  · have := nodup_iff_count.1 nd (z.1.m S.o S.b0.par); rw [count_eq_zero.2 (ap _ (count_pos_iff.1 ?_))]; exact this
    rw [← bodies_count ti _ g]; exact count_pos_iff.2 (mem_map_of_mem (mem_append_left _ (of_mem_zip u).1))
  · have u : z ∈ (b :: c).flatMap (frees S) := mem_append_left _ u; rw [count_eq_zero.2 (ap _ · (mem_map_of_mem u)), Nat.zero_add]
    obtain ⟨i, k⟩ := exists_mem_of_ne_nil _ (h.resolve_left nofun); refine once_le (f := fun z : Nat × Bool × Sec Bytes => z.2.2.ins.map (·.id)) (l := (b :: c).flatMap (frees S)) (i := i) (L.2.2.sublist ?_) fun y v e => ?_
    · generalize b :: c = r; induction r with | nil => exact .slnil | cons _ _ ih => rw [flatMap_cons, flatMap_append]; exact .append (by simp only [Reads.ins, Reads.secs]; erw [flatMap_append, flatMap_map]; exact sublist_append_right ..) ih
    · obtain ⟨_, p, rfl, -⟩ := fr y v; obtain ⟨_, q, rfl, -⟩ := fr z u; rw [(dig_binds L.2.1 p (by rw [e]; exact q)).2.2.2.1]; simpa [Tx.ins] using k
/-- The lane half -/
theorem node_lane {k p} (ko : KeyOk S a k p) (kc : ∀ x r, x :: r <:+ b :: c → (keyCs S F k r x).B ⊆ a.B) {x i} (m : x ∈ txsOf S b) (k0 : i.kind ≠ 0) (h : i.id.toNat ∈ x.ins)
    (src : ∃ y r, y :: r <:+ b :: c ∧ ∃ u ∈ txsOf S y, i ∈ made S k r y u) :
    ∃ J : List Nat, J.Nodup ∧ k.t ≤ J.length ∧ ∀ j ∈ J, j < p.ks.length ∧ ∃ v m, (v, m) ∈ sg c.length ∧ At p k j v ∧ MsgL S a k m x.id := by
  obtain ⟨⟨l1, rn⟩, N, -⟩ := lane_base ti lo gd g l
  have back {t xs d} (e : (S.c.lim a.B).P.h t xs = some d) : (W4.ofNat d).toNat = d := by rw [(lim_val lo.1 e).2.2, W4.ofNat_toNat]
  obtain ⟨z, zk, e0, f0, i0, w0⟩ : ∃ z ∈ k.z, ∃ e0, Fil (S.c.lim a.B).P e0 ∧ e0.id = i.id.toNat ∧
      viewC S.net S.o z k.vr e0.d ⊆ a.B ∧ e0.w = ((view S.net S.o z k.vr).addr S.net e0.d 0).w := by
    obtain ⟨y, r, s, u, mu, s'⟩ := src
    rcases mem_append.1 s' with t | t <;> (replace t := mem_map.1 t; obtain ⟨q, t, rfl⟩ := t); exact absurd rfl k0
    obtain ⟨t, v⟩ := mem_filter.1 t; obtain ⟨z, p, v⟩ := (Option.any_eq_true ..).1 v; have v := eq_of_beq v; obtain ⟨e, j, t'⟩ := mem_flatMap.1 t
    rw [← (sec_lim ((sec_in ti lo gd g l s).1 u mu e (Option.mem_toList.1 j))).2.2.2] at t'
    have f := ids_fil (e := ⟨q.1, q.2.v, q.2.d, q.2.w, 0, false⟩) (item_outs ..) (by rw [show (⟨0, q.2.v, q.2.d, q.2.w⟩ : Lane.Out Nat) = q.2 by rw [v]; rfl]; exact t')
    exact ⟨z, p, _, f, let ⟨_, _, _, n, _⟩ := f; (back n).symm, fun _ n => kc y r s (mem_flatMap.2 ⟨z, Option.mem_toList.2 p, mem_flatMap.2 ⟨u, mu, mem_flatMap.2 ⟨q, t, n⟩⟩⟩), congrArg (·.w) v⟩
  obtain ⟨y, r, e, nx, rfl, ts, -⟩ := tx_sec ti g; obtain ⟨s, ms, h⟩ := mem_flatMap.1 h; obtain ⟨q, mq, iq⟩ := mem_map.1 h; have ms' := Option.mem_toList.1 ms
  have cs := (sec_in ti lo gd g l (suffix_refl _)).1 x m s ms'; have wh := run_whole lo.on rn _ (e ▸ .head _) _ (ts x m s ms'); rw [e] at l1 rn
  have ok := g.1; simp only [OnceLinks.ok, nx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, exists_eq_left'] at ok; obtain ⟨_, -, bw, db, _, -, ok⟩ := ok
  obtain ⟨cb, sy, fee, t1, t2⟩ := sec_tx (secs_eq (y := (_, _, r.2.2)) db ▸ ts x m s ms') (ne_nil_of_mem mq) cs
  have pr : (laneBuilt S.o S.c).Run (lv S c) (state S c).2.1 := by simpa only [map_map, Function.comp_def, lzOf, lv] using (StandaloneCircuits.net_run _ _ _ (acc ti g.2).split.2).run.1
  have bl := (block_lim (y := (_, _, r.2.2)) ((run_lim pr (append_subset.1 l1).2).2 ▸ (append_subset.1 l1).1)).trans (net_block (by have := (checkNode_inv _ _ _ _ _ (opt_ok nx)).2; rw [ti.par] at this; exact this))
  obtain ⟨mu, en, ht, hm, ky, ew⟩ := spend_last (c := S.c.lim a.B) lo.on N (run_lim pr (append_subset.1 l1).2).1 bl db t2 mq f0 (i0.trans iq.symm)
  have hm' := (mu_lim (by have := (append_subset.1 (append_subset.1 cs).2).1; rw [TransparentLane.item, if_neg (by simpa using cb), sy] at this; exact this)).symm.trans hm
  have cx : (S.c.lim a.B).P.h 16 [S.c.branch bw.y, s.2.2.memo, x.id.toNat] = some (s.2.2.tx S.c bw.y x.id x.pub fee).eff.ctx := by
    simp only [whole, Bool.and_eq_true] at wh; obtain ⟨d, wh⟩ := Option.isSome_iff_exists.1 wh.1.2; have u := (sec_lim cs).2.1.trans wh; dsimp only at sy u wh; rw [sy] at u wh
    simp only [Sec.tx, Tx.eff, wh, Option.getD_some]; rw [← lo.up]; exact u
  have sig {lam v u} (e1 : S.c.P.h tLf (leafWords S.c.P q.leaf) = some lam) (e2 : S.c.P.h tMsg [mu, lam] = some v) (e3 : u ∈ q.tris) (e4 : u.alg = 1) :
      (W4.ofNat u.key, W4.ofNat v) ∈ sg c.length := by
    rw [← ok, ti.par]; refine mem_append_right _ (mem_flatMap.2 ⟨_, t1, mem_flatMap.2 ⟨q, mq, mem_flatMap.2 ⟨v, Option.mem_toList.2 ?_, mem_map_of_mem (mem_filter.2 ⟨e3, ?_⟩)⟩⟩⟩)
    · erw [hm', Option.bind_some, e1]; exact e2
    · simp [e4, lo.lock]
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := ko.z z zk
  simp only [keyOk, Bool.and_eq_true] at ky; obtain ⟨lam, ml, v, u1, u2, u3, u4, u5⟩ := own_key lo.h lo.num.1 N w0.1 z2 z4 z5 z6 (ew.trans w0.2) ky.1
  have u6 : ∀ u ∈ q.tris, u.alg = 1 ∧ u.key ∈ z.keys := fun u t => (u5 u t).1.resolve_right fun n => by have := (u5 u t).2; rw [n, lo.viewLeaf] at this; cases this
  refine ⟨q.tris.map (z.keys.idxOf ·.key), pairwise_map.2 ((pairwise_map.1 u4).imp_of_mem fun s t d n => d (Prod.ext ((u6 _ s).1.trans (u6 _ t).1.symm) ((idxOf_inj (u6 _ s).2).1 n))), by rw [length_map, u3, z1]; exact Nat.le_refl _, forall_mem_map.2 fun u t => ?_⟩
  exact ⟨z3 ▸ idxOf_lt_length_of_mem (u6 u t).2, _, _, sig (lim_le u1) (lim_le u2) t (u6 u t).1, .inr ⟨z, zk, _, getElem?_idxOf (u6 u t).2, rfl⟩, z, zk, _, _, _, _, _, _, hm, cx, u2, rfl, ml⟩
omit g l
variable (S F sp) in
def nodeCs (ks : List Key) (l : List (List Blk × Blk × Tb)) : Cs := .join (l.flatMap fun x => blkCs S F sp x :: ks.map (keyCs S F · x.1 x.2.1))
/-- LawL.node -/
theorem node_law {P : Prog (net S)} {U : Univ P} {Y ks} (i : U.In Y) (sb : (nodeCs S F sp ks Y.blk).Sub a) {k p t s y e} (mk : k ∈ ks) (ko : KeyOk S a k p) (u : U.ch c) (v : U.blk c b t) (o : ok S c b t = some s)
    (my : y ∈ walk (N := net S) k 0 c b) (me : e ∈ y.2) (h : hit S k c b y.1 e.1 = true) : (mined (N := net S) (b :: c)).count y.1.id = 1 ∧
    ∃ J : List Nat, J.Nodup ∧ k.t ≤ J.length ∧ ∀ j ∈ J, j < p.ks.length ∧ ∃ v m, (v, m) ∈ s ∧ At p k j v ∧ Msg S a k m y.1.id := by
  obtain ⟨w, sg, g, -, rfl, z⟩ := gd_of u v o; obtain ⟨m, src⟩ := (walk_src (N := net S)).2 b y my
  have b1 x r (e : x :: r <:+ b :: c) := sb.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .head _⟩); have b2 x r (e : x :: r <:+ b :: c) := sb.of_join (mem_flatMap.2 ⟨_, i.blk (z x r e), .tail _ (mem_map_of_mem mk)⟩)
  have ls : Lis S F sp w a.D a.D2 (b :: c) := fun x r e => ⟨(b1 x r e).D, (b1 x r e).D2⟩; have l := (b1 _ _ (suffix_refl _)).B
  by_cases k0 : e.1.kind = 0
  · obtain ⟨-, t, tb, -, ti', lo', hi, ⟨J, j1, -, j2, j3⟩, ⟨x, x1, -, x2⟩, x3⟩ := node_pool (ground (Sh := []) ti g gd.nc gd.nc2 ls lo.1 l (nil_subset _) gd.ncL) ko.au ko.pol
      (fun t p y q _ n => (b2 _ _ (suffix_refl _)).D (mem_flatMap.2 ⟨t, p, mem_flatMap.2 ⟨y, q, n⟩⟩)) m k0 h
    exact ⟨mined_once ti lo gd g l ls m (.inl (Option.isSome_of_eq_some tb)), J, j1, ko.t ▸ j2, fun j n => let ⟨q, q1, q2⟩ := j3 j n
      ⟨(List.getElem?_eq_some_iff.1 q1).1, _, _, q2, .inl ⟨q, q1, rfl⟩, .inl ⟨⟨x, x1, x2⟩, fun au r r1 r2 r3 => (x3 au r r1 r2 r3).imp_right fun n => by rw [n, ti']⟩⟩⟩
  · rw [hit, if_pos (by simpa using k0), contains_iff_mem] at h
    obtain ⟨J, j1, j2, j3⟩ := node_lane ti lo gd g l ko (fun x r e => (b2 x r e).B) m k0 h (src e me)
    exact ⟨mined_once ti lo gd g l ls m (.inr (ne_nil_of_mem h)), J, j1, j2, fun j n => (j3 j n).imp_right fun ⟨v, m, x, y, z⟩ => ⟨v, m, x, y, .inr z⟩⟩
omit lo gd
theorem wf_of (d : Tg a.D) (e : ∀ x ∈ a.D2, x.1 ≠ DomainTagNumber.nf ∧ (Call.pool x.1 x.2).form S [] = true) (f : Sm a.B) (x : a.X = []) : a.Wf S :=
  ⟨fun y m => by have := d y m; unfold ledgerTag at this; omega, fun y m => (e y m).imp_right (form_mono (nil_subset _)), fun y m => Nat.lt_trans (f y m) (by decide), x ▸ nofun⟩
theorem node_wf (ks l) : (nodeCs S F sp ks l).Wf S := .join fun y m => by
  obtain ⟨x, -, m⟩ := mem_flatMap.1 m; rcases mem_cons.1 m with rfl | m
  · exact wf_of ti (forms ti _).1 (forms ti _).2.1 (forms (b := x.2.1) ti []).2.2 rfl
  · obtain ⟨k, -, rfl⟩ := mem_map.1 m
    exact wf_of ti (Tg_flat fun _ => Tg_flat fun _ => Tg_app.2 ⟨by unfold openC keyC cmC; tg, Tg_flat fun _ => (ti.tg 0).nf _ _⟩) nofun
      (Sm_flat fun _ => Sm_flat fun _ => Sm_flat fun _ => sm_view) rfl
end OnceLinks
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.OnceLinks.node_law
#print axioms LedgerRules.HushGames.OnceLinks.node_wf
