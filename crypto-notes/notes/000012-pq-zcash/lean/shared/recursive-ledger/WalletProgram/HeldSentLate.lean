import WalletProgram.BlockKeeping
/-! LawC held, sent and Late on the recursive design, off a clash. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable (cf : Conf) (X : Xt) (st : Bool)
def sgK (a : AK) : Nt → W ⊕ Nat | .note _ j m => .inl ((a.pk cf.d j).mkk cf.d.o cf.d.P m) | .coin _ e => .inr e.id
def valK (x : To W) : Nt → Prop | .note _ _ m => x.2.1 = m.v.toNat | .coin _ e => x = (lnW ⟨0, e.v, e.d, e.w⟩, e.v, [])
def RK (ks : Ks) (i : Nat) (x : HushGames.Item W × (W ⊕ Nat)) (n : Nt) : Prop := ∃ a, ks[i]? = some a ∧ n.acct = i ∧ x.1.id = n.id cf.d ∧ valK x.1.to n ∧ x.2 = sgK cf a n
def rdK (g : HushGames.Cfg (netW cf X)) (c : List OnceLinks.Blk) (b : OnceLinks.Blk) : HostCore.Hd ((linkK cf X st).env g).sys × Bk := (⟨(netW cf X).id b, HushGames.tipOf (N := netW cf X) c, b.1.anc, b.1.time⟩, (readK cf X st).blk g c b)
abbrev VK (g ks c) := VTie (N := netW cf X) (S := ((linkK cf X st).env g).sys) ks (rdK cf X st g) (ks.map AK.key) (OnceLinks.fK (setup cf X)) (OnceLinks.hX (setup cf X)) (RK cf ks) (ConsentProgram.Born (readK cf X st) g ks c) c
variable (F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs) (sp : Nat → Bool)
/-- the node's calls; those of each host's keys on each chain -/
def heldC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := .join (Y.blk.flatMap fun x => OnceLinks.blkCs _ F sp x ::
  Y.st.flatMap fun s => s.2.s.core.toList.flatMap fun k => (show Ks from k.k).map fun a => OnceLinks.heldCs _ F a.key (x.2.1 :: x.1))
structure Has (g : HushGames.Cfg (netW cf X)) (ks : Ks) (a : OnceLinks.Cs) (c : List OnceLinks.Blk) : Prop where
  led : OnceLinks.Led _ F a c
  shp : ∀ {b r}, b :: r <:+ c → ¬(st && r.length < g.born) = true → Shp cf X r b ((readK cf X st).blk g r b)
  (kc : ∀ k ∈ ks, (OnceLinks.heldCs _ F k.key c).Sub a) (ap : ks.Pairwise fun a b => OnceLinks.Apart (setup cf X) a.key b.key)
variable {cf X st F sp} {ks : Ks} {c : List OnceLinks.Blk} {b : OnceLinks.Blk} {B : Bk} {g : HushGames.Cfg (netW cf X)} {a : OnceLinks.Cs} (t : FitH cf X F sp)
theorem ch_eq : ∀ c, ConsentProgram.chOf (linkK cf X st) (readK cf X st) g c = chG (N := netW cf X) (rdK cf X st g) c | [] => rfl | _ :: c => congrArg (_ :: ·) (ch_eq c)
theorem key_z {k : AK} {p : TransparentLane.Text → Bool} : k.key.z.any p = (!k.zk.isEmpty && p ⟨1, k.t, 0, 0, k.zk⟩) := by unfold AK.key; cases k.zk <;> rfl
theorem born_to : ∀ {c}, ConsentProgram.Born (readK cf X st) g ks c → ∀ y ∈ ks.map AK.key, HushGames.Born (N := netW cf X) y g.born c
  | [], _, _, _ => nofun
  | _ :: _, h, y, m => forall_mem_append.2 ⟨fun _ u l => by obtain ⟨x, v, rfl⟩ := mem_map.1 (mem_reverse.1 u); exact h.2 l y m x v, born_to h.1 y m⟩
theorem blank (z : (st && c.length < g.born) = true) : let B := (readK cf X st).blk g c b; scan cf ks B = [] ∧ (∀ n, hit cf ks B n = false) ∧ B.txs = [] ∧ c.length < g.born := by
  rw [blk_eq]; dsimp only; rw [if_pos z]; exact ⟨by simp [scan, notes, coins, scanK], fun n => by cases n <;> simp [hit, hitN, hitK], rfl, by simp_all⟩
theorem hit_one {i j m k y} (h : ks[i]? = some k) : hitN cf ks [[y]] (.note i j m) = OnceLinks.shows (setup cf X) ((k.pk cf.d j).mkk cf.d.o cf.d.P m) y.1 := by
  simp only [hitN, h, hitK, Option.any_some, flatten_cons, flatten_nil, append_nil, any_cons, any_nil, Bool.or_false, OnceLinks.shows]; cases y.1.pairs <;> rfl
theorem body_hit (s : Shp cf X c b B) {w} {Q : W → Prop} : (∃ y ∈ B.blk.flatten, OnceLinks.shows (setup cf X) w y.1 = true ∧ Q (y.1.m cf.d.o cf.d.P)) ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, OnceLinks.hX (setup cf X) (c, b, x) (.inl w) = true ∧ Q x.id := by
  refine ⟨fun ⟨y, u, v, q⟩ => ?_, fun ⟨x, u, v, q⟩ => ?_⟩
  · obtain ⟨x, p, r | ⟨_, -, -, r⟩⟩ := (s.bd _).1 (mem_map_of_mem u); exact ⟨x, p, (Option.any_eq_true ..).2 ⟨_, r, v⟩, ((s.real x p).1 _ r).2.2 ▸ q⟩; rw [r] at v; cases v
  · obtain ⟨_, r, v⟩ := (Option.any_eq_true ..).1 v; obtain ⟨y, p, rfl⟩ := mem_map.1 ((s.bd _).2 ⟨x, u, .inl r⟩); exact ⟨y, p, v, ((s.real x u).1 _ r).2.2 ▸ q⟩
theorem hit_iff (s : Shp cf X c b B) {i x n} (r : RK cf ks i x n) : hit cf ks B n = true ↔ ∃ u ∈ OnceLinks.txsOf (setup cf X) b, OnceLinks.hX (setup cf X) (c, b, u) x.2 = true := by
  obtain ⟨k, h, rfl, -, -, e⟩ := r; rw [e]; cases n with
  | note i j m => have := body_hit s (Q := fun _ => True) (w := (k.pk cf.d j).mkk cf.d.o cf.d.P m); simp only [and_true] at this; exact hitN_iff.trans (.trans (exists_congr fun y => by rw [hit_one (X := X) (show ks[i]? = _ from h)]) this)
  | coin => simp only [hit, sgK, OnceLinks.hX, contains_iff_mem, s.spent]
theorem valK.v {x} : ∀ {n}, valK x n → x.2.1 = n.v | .note .., h => h | .coin .., h => by rw [show x = _ from h]; rfl
theorem thin_own (s : Shp cf X c b B) {xs u n j x z} (p : u ∈ OnceLinks.txsOf (setup cf X) b) (m : n ∈ xs ++ scan cf ks B) (r : RK cf ks j x n) (w : OnceLinks.hX (setup cf X) (c, b, u) x.2 = true) (z1 : z ∈ B.txs) (z2 : z.1 = u.id) (z3 : z.2.1 = u.ins) :
    z ∈ (thin cf ks xs B).txs := by
  obtain ⟨k, h, rfl, -, -, f⟩ := r; rw [f] at w; simp only [thin, mem_map, mem_filter, Bool.or_eq_true, contains_iff_mem, any_eq_true, mem_filterMap]; refine ⟨z1, ?_⟩; cases n with
  | note => obtain ⟨y, y1, y2, y3⟩ := (body_hit s (Q := (· = z.1))).2 ⟨u, p, w, z2.symm⟩; rw [← hit_one h] at y2; exact .inl ⟨y, ⟨⟨y1, any_eq_true.1 (kept_of m y1 y2)⟩, _, m, y2⟩, y3⟩
  | coin => exact .inr ⟨_, z3 ▸ contains_iff_mem.1 w, _, m, rfl⟩
theorem hit_plain (s : Shp cf X c b B) {u x} (p : u ∈ OnceLinks.txsOf (setup cf X) b) (w : OnceLinks.hX (setup cf X) (c, b, u) x = true) : u.sec.all (!·.2.1) = true :=
  (s.real u p).2.2.resolve_right fun e => by cases x <;> simp [OnceLinks.hX, e.1, e.2] at w
theorem thin_iff (s : Shp cf X c b B) {xs i} (v : ∀ n ∈ xs ++ scan cf ks B, ∃ j x, RK cf ks j x n) : i ∈ (thin cf ks xs B).txs.map (·.1) ↔
    ∃ u ∈ OnceLinks.txsOf (setup cf X) b, u.id = i ∧ ∃ n ∈ xs ++ scan cf ks B, ∃ j x, RK cf ks j x n ∧ OnceLinks.hX (setup cf X) (c, b, u) x.2 = true := by
  refine ⟨?_, fun ⟨u, p, q, n, m, _, _, ⟨k, h, e, e1, e2, f⟩, w⟩ => mem_map.2 ?_⟩
  · simp only [thin, mem_map, mem_filter, Bool.or_eq_true, contains_iff_mem, any_eq_true, mem_filterMap]; generalize xs ++ _ = xs at v
    rintro ⟨z, ⟨p, ⟨y, ⟨⟨q, -⟩, n, m, h⟩, e⟩ | ⟨j, q, n, m, h⟩⟩, rfl⟩ <;> obtain ⟨_, x, r⟩ := v n m <;> obtain ⟨k, k1, rfl, -, -, f⟩ := id r <;> cases n <;> try cases h
    · obtain ⟨u, u1, u2, u3⟩ := (body_hit s (Q := (· = z.1))).1 ⟨y, q, hit_one k1 ▸ h, e⟩; exact ⟨u, u1, u3, _, m, _, x, r, f ▸ u2⟩
    · obtain ⟨u, u1, -, u2, u3⟩ := (s.txs _ _).1 ⟨z, p, rfl, rfl⟩; exact ⟨u, u1, u2, _, m, _, x, r, f ▸ contains_iff_mem.2 (u3 ▸ q)⟩
  · obtain ⟨z, z1, z2, z3⟩ := (s.txs _ _).2 ⟨u, p, hit_plain s p w, q, rfl⟩
    exact ⟨z, thin_own s p m ⟨k, h, e, e1, e2, f⟩ w z1 (z2.trans q.symm) z3, z2⟩
include t
theorem mk_eq {k : AK} {y} : OnceLinks.mkG (setup cf X) k.key y = (k.pk cf.d y.j).mkk cf.d.o cf.d.P y.nt := by show PK.mkk _ X.b0.par _ _ = _; rw [t.fit.b0]; rfl
theorem got_mint (s : Shp cf X c b B) {k : AK} {x m} (u : x ∈ OnceLinks.txsOf (setup cf X) b) (v : m ∈ x.rows (setup cf X)) (z : m.2.kind ≠ 0) : got cf k (mbody cf m) = (k.key.mint (setup cf X) m.1 m.2).toList ∧ mintRow (mbody cf m) = (m.2.d + 2 ^ 96 * m.2.kind, m.1, .ofNat m.2.w, .ofNat m.2.v) ∧ isMint m.2 = true := by
  have := (s.real x u).2.1 m v; refine ⟨?_, Prod.ext (W4.toNat_ofNat (by omega)) (row_body ..), bne_iff_ne.2 z⟩
  have e : mintRow (mbody cf m) = (m.2.d + 2 ^ 96 * m.2.kind, m.1, .ofNat m.2.w, .ofNat m.2.v) := Prod.ext (W4.toNat_ofNat (by omega)) (row_body ..)
  rw [OnceLinks.Key.mint, show (m.2.kind == 1) = true by simp; omega, ← e]; show _ = (Option.filter _ (PS.minted _ X.b0.par _ _ _ _)).toList; rw [show ∀ x : Option (ChainCircuits.Got W), x.filter (fun _ => true) = x from fun x => by cases x <;> rfl]; rw [t.fit.b0]; rfl
theorem got_body (s : Shp cf X c b B) {k : AK} {x y} (u : x ∈ OnceLinks.txsOf (setup cf X) b) (v : y ∈ x.body) : got cf k y = ((DefaultFormat.all cf.tb.tab).flatMap (·.scan cf.d.o (OnceLinks.br (setup cf X) c.length).par k.au k.vr y)).eraseDups := by
  have := (s.real x u).1 y v; rw [← this.2.1]; exact if_neg (by simpa using this.1)
theorem sc_raw (s : Shp cf X c b B) {k : AK} {y} : (y.2.v ≠ 0 ∧ y ∈ scanK cf.d.o cf.d.P (some <| k.pk cf.d ·) (rd cf k) B.blk) ↔ ∃ x ∈ OnceLinks.txsOf (setup cf X) b, ∃ g ∈ OnceLinks.raw (setup cf X) k.key c.length x, (g.j, g.nt) = y := by
  have mt := @got_mint _ _ _ _ _ _ _ _ t s k; have rl := @got_body _ _ _ _ _ _ _ _ t s k
  have pk (z : PK W) : z.pk cf.d.o (OnceLinks.br (setup cf X) c.length).par = z.pk cf.d.o cf.d.P := by rw [t.fit.par]; rfl
  simp only [scanK, rd, OnceLinks.raw, mem_flatMap (l := B.blk.flatten), mem_flatMap (l := Option.toList _), mem_filter, mem_map, mem_append, mem_filterMap, Option.any_some, Option.mem_toList, Option.map_eq_some_iff, Option.filter_eq_some_iff (o := OnceLinks.Key.mint ..), bne_iff_ne, pk]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, y, u, ⟨g, v, rfl⟩, w⟩; obtain ⟨x, p, r | ⟨m, m1, m2, r⟩⟩ := (s.bd _).1 (mem_map_of_mem u)
    · exact ⟨x, p, g, ⟨.inl ⟨_, r, rl p r ▸ v, w⟩, z⟩, rfl⟩
    · rw [r, (mt p m1 m2).1] at v; exact ⟨x, p, _, ⟨.inr ⟨m, m1, g, ⟨Option.mem_toList.1 v, (mt p m1 m2).2.2⟩, rfl⟩, z⟩, rfl⟩
  · rintro ⟨x, p, _, ⟨⟨y, r, v, w⟩ | ⟨m, m1, g, ⟨v, -⟩, rfl⟩, z⟩, rfl⟩ <;> refine ⟨z, ?_⟩
    · obtain ⟨y, u, rfl⟩ := mem_map.1 ((s.bd _).2 ⟨x, p, .inl r⟩); exact ⟨y, u, ⟨_, rl p r ▸ v, rfl⟩, w⟩
    · have v' := v; simp only [OnceLinks.Key.mint, PS.minted, Option.filter_eq_some_iff, show ∀ c, X.b0.par.off c = false from t.tie.ok.on, Bool.false_or, beq_iff_eq, Option.some.injEq] at v'; obtain ⟨⟨e, n⟩, k1⟩ := v'
      obtain ⟨y, u, q⟩ := mem_map.1 ((s.bd _).2 ⟨x, p, .inr ⟨m, m1, by omega, rfl⟩⟩); refine ⟨y, u, ⟨g, by rw [q, (mt p m1 (by omega)).1, v]; exact .head _, rfl⟩, ?_⟩
      rw [q, Bool.and_eq_true, beq_iff_eq, contains_iff_mem]; subst e; exact ⟨by show PK.pk _ X.b0.par _ = _; rw [t.fit.b0]; rfl, mem_singleton.2 (congrArg (cmOf (val cf.d.o) · (mintPsi cf.d.o m.1) (.ofNat m.2.v)) n)⟩
theorem vtie (nl : NC FixedLane.prim.H (zero cf.d.o) (a.B.map toW)) (h : Has cf X st F g ks a c) : VK cf X st g ks c := by
  have dn := t.lane.num.2; have ix {i : Nat} {y} (e : (ks.map AK.key)[i]? = some y) : ∃ k, ks[i]? = some k ∧ k.key = y := by simpa using e
  have kc {i : Nat} {k} (e : ks[i]? = some k) := h.kc k (mem_of_getElem? e); have cl {i : Nat} {k} (e : ks[i]? = some k) := OnceLinks.clean dn h.led (kc e)
  have cn {k : AK} {m : Nat × Lane.Out Nat} {y z} (e : m.2.kind = 0) : k.key.coin (setup cf X) m.2 = ownC (k.lane cf.d) ⟨m.1, m.2.v, m.2.d, m.2.w, y, z⟩ := by
    rw [OnceLinks.Key.coin, key_z]; obtain ⟨_, _, _, _, _⟩ := m; cases e; rw [ownC, show (k.lane cf.d).keys = k.zk from rfl, AK.lane]; rfl
  have cv {m : Nat × Lane.Out Nat} {i y z} (e : m.2.kind = 0) : valK (OnceLinks.toL (setup cf X) m.2) (.coin i ⟨m.1, m.2.v, m.2.d, m.2.w, y, z⟩) := by rw [valK, OnceLinks.toL, OnceLinks.lfp, lnW, e]
  have nb (B : ConsentProgram.Born (readK cf X st) g ks c) {i : Nat} {k x} (e : ks[i]? = some k) {n} (l : n < g.born) : ∀ u ∈ evs (N := netW cf X) c, u.1.length ≤ n → x ∉ OnceLinks.fK (setup cf X) k.key u := by
    have T := OnceLinks.tie dn h.led (kc e); have B := born_to B _ (mem_map_of_mem (mem_of_getElem? e))
    exact fun u m p => map_eq_nil_iff.1 ((T.md u m).symm.trans (B u m (by omega))) ▸ nofun
  refine ⟨fun ⟨_, _, _, p, _⟩ ⟨_, _, _, q, _⟩ => p ▸ q ▸ .rfl, forall_mem_map.2 fun k m => OnceLinks.clean dn h.led (h.kc k m), fun {i j _ _ _ _} p0 q0 u v e => ?_, fun {b r n} s m => ?_, fun {b r _ x i} B s e m => ?_,
    fun {b r _ _ n} s p q => ?_, fun {b r _ x n u i} B s e p m v w => ?_⟩
  · obtain ⟨k, p, rfl⟩ := ix p0; obtain ⟨k', q, rfl⟩ := ix q0; have A := pairwise_iff_getElem.1 h.ap; obtain ⟨p1, rfl⟩ := List.getElem?_eq_some_iff.1 p; obtain ⟨q1, rfl⟩ := List.getElem?_eq_some_iff.1 q
    rcases Nat.lt_trichotomy i j with l | l | l; exact (OnceLinks.apart dn h.led (kc p) (kc q) nl (A _ _ p1 q1 l) u v e).elim; exact l; exact (OnceLinks.apart dn h.led (kc q) (kc p) nl (A _ _ q1 p1 l) v u e.symm).elim
  all_goals by_cases z : (st && r.length < g.born) = true
  · exact absurd m ((blank z).1 ▸ nofun : n ∉ scan cf ks _)
  · have S := h.shp s z; replace m : n ∈ scan cf ks ((readK cf X st).blk g r b) := m; rw [scan, S.fd] at m; rcases mem_append.1 m with m | m
    · obtain ⟨i, k, j, y, rfl, e, m⟩ := mem_notes.1 m; obtain ⟨x, p, y, q, ⟨⟩⟩ := (sc_raw t S (y := (j, y))).1 m; obtain ⟨y', q', f⟩ := (OnceLinks.ded_nd (f := fun y : ChainCircuits.Got W => y.nt.cm cf.d.o) _).2 y q
      have ev : (r, b, x) ∈ evs (N := netW cf X) c := mem_evs.2 ⟨s, p⟩; have D := (OnceLinks.bind dn h.led (kc e) (kc e) ev (OnceLinks.ded_sub q') ev q f).2
      exact ⟨i, k.key, OnceLinks.nI (setup cf X) _ y', by simp [e], ⟨k, e, rfl, f, congrArg UInt64.toNat D.2, congrArg _ (D.1.trans (mk_eq t))⟩, x, p, mem_append_left _ (mem_map_of_mem q')⟩
    · obtain ⟨i, k, y, rfl, e, p, q⟩ := mem_coins.1 m; obtain ⟨x, x1, _, -, w, w1, w2, rfl⟩ := (S.made _).1 p
      exact ⟨i, k.key, OnceLinks.cI (setup cf X) x w, by simp [e], ⟨k, e, rfl, rfl, cv w2, rfl⟩, x, x1, mem_append_right _ (mem_map_of_mem (mem_filter.2 ⟨w1, (cn w2).trans q⟩))⟩
  · obtain ⟨k, e', rfl⟩ := ix e; have N := nb B (x := x) e' (blank (ks := ks) (b := b) z).2.2.2; exact (m.elim fun u ⟨v, w⟩ => N (r, b, u) (mem_evs.2 ⟨s, v⟩) (Nat.le_refl _) w).elim
  · obtain ⟨k, e', rfl⟩ := ix e; have S := h.shp s z; show ∃ n ∈ scan cf ks ((readK cf X st).blk g r b), _; rw [scan, S.fd]
    obtain ⟨u, v, m⟩ := m
    rcases mem_append.1 m with m | m <;> obtain ⟨y, p, rfl⟩ := mem_map.1 m
    · exact ⟨_, mem_append_left _ (mem_notes.2 ⟨i, k, y.j, y.nt, rfl, e', (sc_raw t S (y := (y.j, y.nt))).2 ⟨u, v, y, OnceLinks.nt_raw p, rfl⟩⟩), k, e', rfl, rfl, rfl, congrArg _ (mk_eq t)⟩
    · have p := mem_filter.1 p; obtain ⟨w, w1, -⟩ := mem_flatMap.1 p.1; have k0 := (OnceLinks.coin_own p.2).1
      exact ⟨_, mem_append_right _ (mem_coins.2 ⟨i, k, _, rfl, e', (S.made _).2 ⟨u, v, w, Option.mem_toList.1 w1, y, p.1, k0, rfl⟩, (cn k0).symm.trans p.2⟩), k, e', rfl, rfl, cv k0, rfl⟩
  · exact absurd q (Bool.eq_false_iff.1 ((blank z).2.1 n))
  · exact (hit_iff (h.shp s z) p).1 q
  · obtain ⟨k, e', rfl⟩ := ix e; have N := nb B (x := x) e' (blank (ks := ks) (b := b) z).2.2.2; obtain ⟨l, s'⟩ := split_mem (mem_evs.2 (show (r, b, u).2.1 :: _ <:+ c ∧ _ from ⟨s, v⟩))
    exact ((mem_fnd.1 ((cl e').after s' m w)).elim fun y ⟨y1, y2⟩ => N y (s'.subset (.tail _ y1)) (OnceLinks.ev_ht s' y (.tail _ y1)) y2).elim
  · exact (hit_iff (h.shp s z) p).2 ⟨u, v, w⟩
end WalletNet.PlanLaws
