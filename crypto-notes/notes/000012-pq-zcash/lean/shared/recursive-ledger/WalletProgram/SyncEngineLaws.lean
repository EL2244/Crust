import WalletProgram.ReadKidCalls
import WalletProgram.BranchReading
import WalletProgram.UnconditionalLinkLaws
import WalletProgram.StreamingSync
/-! LawSy and LawEg on the recursive design: the engine laneK and the honest server give. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ConsentProgram List
variable {cf : Conf} {X : Xt} {st : Bool} (U : Univ (linkK cf X st).prog)
variable (cf X) in
/-- a condition on miners: the host's block test (the node's, proofs apart) takes the block's bytes. The game's node does not look at evidence bytes. -/
def reads : List OnceLinks.Blk → Bool
  | [] => true | b :: c => (dec (α := ByteArray × ByteArray) (rawOf b)).isSome && (spv (netK cf.d) ((netK cf.d).stOf (nodeK cf X c)) (unhxK b.1, rawOf b)).isSome
variable (cf X) in
def Reads (b : List OnceLinks.Blk) : Prop := ∀ c, c <:+ b → reads cf X c = true
theorem reads_ok {b c ch} (r : reads cf X (b :: c) = true) (e : blks ch = nodeK cf X c) : readF cf (unhxK b.1) (rawOf b) ch ≠ none := by
  obtain ⟨p, q⟩ := Bool.and_eq_true_iff.1 r; obtain ⟨_, p⟩ := Option.isSome_iff_exists.1 p; obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 q; rw [readF, e, p, q]; nofun
def Fars : Prop := ∀ {m x b c}, U.msg m → x ∈ offers cf st m → U.ch (b :: c) → Far cf x.2 b
variable {U} (cf X) in
def AtK (e : Eg) (o : Bool) (c : List OnceLinks.Blk) : Prop := e.on = o ∧ e.lie = none ∧ e.ids = c.map (netW cf X).id ∧ blks e.ch = nodeK cf X c
variable {U} {C : List (Chain (netW cf X))} {best a c d : List OnceLinks.Blk} {e : Eg} {o : Bool}
theorem ch_sfx {N P} {U : @Univ N P} {d} : ∀ {c}, U.ch c → d <:+ c → U.ch d
  | [], _, s => eq_nil_of_suffix_nil s ▸ trivial | _ :: _, u, s => (suffix_cons_iff.1 s).elim (· ▸ u) (ch_sfx u.2)
theorem nodeK_len : ∀ c, (nodeK cf X c).length = c.length | [] => rfl | _ :: c => congrArg (· + 1) (nodeK_len c)
theorem nodeK_drop : ∀ n c, (nodeK cf X c).drop n = nodeK cf X (c.drop n) | 0, _ => rfl | _ + 1, [] => rfl | n + 1, _ :: c => nodeK_drop n c
theorem AtK.len (x : AtK cf X e o c) : e.ids.length = c.length ∧ e.ch.length = c.length := ⟨by simp [x.2.2.1], by simpa [blks, nodeK_len] using congrArg length x.2.2.2⟩
theorem AtK.cut (x : AtK cf X e o c) (f) : AtK cf X (e.cut f) o (c.drop (c.length - f)) :=
  ⟨x.1, x.2.1, by simp only [Eg.cut, x.len.1]; rw [x.2.2.1, map_drop], by simp only [Eg.cut, x.len.2, blks, map_drop]; rw [← nodeK_drop, ← x.2.2.2, blks]⟩
theorem AtK.tip (x : AtK cf X e o c) : e.ids.headD initId = HushGames.tipOf (N := netW cf X) c := by rw [x.2.2.1]; cases c <;> rfl
theorem take_rev {α} {r : List α} {j x} (h : r[j]? = some x) : (r.take (j + 1)).reverse = x :: (r.take j).reverse := by simp [take_add_one, h]
theorem take_sfx {α} (b : List α) (f) : (b.reverse.take f).reverse <:+ b := reverse_prefix.1 (by simpa using take_prefix f b.reverse)
variable (F : Fit cf X)
include F
theorem rdF {b h x ch B} (u : U.ch (b :: c)) (far : Far cf x b) (p : hxK h = b.1) (q : blks ch = nodeK cf X c) (r : readF cf h x ch = some B) :
    blks (B :: ch) = nodeK cf X (b :: c) ∧ ∀ g n ch, length ch = c.length → readS (cf.for g n) h x ch ≠ none := by
  have T := (took F u).2.2 _ _ rfl; obtain ⟨i, n, -⟩ := took F u.2
  have ds (w : (lnK cf.d).word (cutB x).2.toList = h.laneH) := ds_bind (d := cf.d) (a := (cutB x).2) (b := ⟨b.2.2.toArray⟩) ((ba_list b.2.2).symm ▸ T.word.2)
    (by rw [ba_list b.2.2, w, T.word.1, ← p]; rfl) ((ba_list b.2.2).symm ▸ far.2.1) ((ba_list b.2.2).symm ▸ far.2.2)
  have hw : (b.1.anc, b.1.wtx) = (h.anc, h.wtx) := by rw [← p]; rfl
  have pl := T.pool; rw [hw] at pl
  obtain ⟨y, dy, r⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨z, sz, r⟩ := Option.bind_eq_some_iff.1 r; cases r
  have ey : cutB x = y := by rw [cutB, dy]; rfl
  have s : (netK cf.d).stOf (nodeK cf X c) = (OnceLinks.state (setup cf X) c).1 := by show (archM _ _).st = _; rw [archM_eq]; exact i.arch.1
  have ln : (OnceLinks.state (setup cf X) c).1.n = c.length := by simpa [n] using (idx_le (fun t => F.ok _) i).1
  erw [q, s] at sz; have sz := spv_inv (d := cf.d) sz; rw [show cutX cf.d x = cutB x by simp only [cutX, F.builtLane, ite_true, cutB]] at sz
  obtain ⟨_, t, a, rfl, -⟩ := acc_inv sz.2; rw [ln] at a; have d := ds (sz.1 F.builtLane)
  cases ((full_sound F.num (F.ok _).on (F.ok _).C.1 a pl).resolve_right (far.1 _)).2
  refine ⟨by rw [blks, map_cons, ← blks, q]; simp [keep, nodeK, addM, d.1], fun g m ch l => ?_⟩
  have ht : c.length = h.height := T.hd.1.symm.trans (p ▸ rfl); have rt := LedgerRules.Safe.block_root a; have pz := ((checkBlock_ok ..).1 a).1; subst ey
  simp only [readS, l]; rw [if_neg (not_not_intro ht)]; split; nofun
  have w : (netK (cf.for g m).d).laneW (cutB x).2 = h.laneH := by rw [← sz.1 F.builtLane]; exact if_pos F.builtLane
  rw [dy, Option.filter_some, if_pos (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨w, rt⟩), Option.bind_some]
  have p0 := pz; unfold ChainCircuits.checkBytes at pz; split at pz; cases pz; rename_i z; obtain ⟨_, hm, em⟩ := bytes_res p0 z
  exact Option.isSome_iff_ne_none.1 (Option.isSome_iff_exists.2 ⟨_, Option.map_eq_some_iff.2 ⟨_, Option.filter_eq_some_iff.2 ⟨z, guard_ok F u hm (congrArg (·.1) em) d.2⟩, rfl⟩⟩)
theorem unhx {b} (u : U.ch (b :: c)) : hxK (unhxK b.1) = b.1 := ((took F u).2.2 _ _ rfl).hd.2.2
theorem hd_K {b h} (u : U.ch (b :: c)) (p : hxK h = b.1) : h.id = (netW cf X).id b ∧ h.parent = HushGames.tipOf (N := netW cf X) c := have := law_hd F u p; ⟨congrArg (·.1) this, congrArg (·.2.1) this⟩
/-- the server's fork point: on both chains, at most 127 deep -/
theorem give_at (cx : Cx U C best) (fin : cf.fin ≤ 127) (ua : U.ch a) (dp : a.drop cf.fin <:+ best) : let f := (give best (locator (a.map (netW cf X).id).reverse.toArray)).1
    (best.reverse.take f).reverse <:+ a ∧ f ≤ best.length ∧ a.length ≤ f + 127 := by
  have ub := cx.ch _ cx.best
  have hit (j) (l : j < a.length) : ((best.reverse[a.length - j - 1]?.any fun b => (unhxK b.1).id == (a.map (netW cf X).id).reverse.toArray[a.length - j - 1]!) = true) ↔ a.drop j <:+ best := by
    have v : (a.map (netW cf X).id).reverse.toArray[a.length - j - 1]! = HushGames.tipOf (N := netW cf X) (a.drop j) := by
      rw [drop_eq_getElem_cons l]; simp [HushGames.tipOf, getElem?_reverse, show a.length - j - 1 < a.length by omega, show a.length - 1 - (a.length - j - 1) = j by omega, l]
    have w {x} (m : best.reverse[a.length - j - 1]? = some x) : (unhxK x.1).id = HushGames.tipOf (N := netW cf X) (best.reverse.take (a.length - j - 1 + 1)).reverse := by
      have := ch_sfx ub (take_sfx best (a.length - j - 1 + 1)); rw [take_rev m] at this ⊢; exact (hd_K F this (unhx F this)).1
    rw [v]; simp only [Option.any_eq_true, beq_iff_eq]; constructor
    · rintro ⟨x, m, y⟩; rw [← cx.uq _ _ (ch_sfx ub (take_sfx ..)) (ch_sfx ua (drop_suffix ..)) ((w m).symm.trans y)]; exact take_sfx ..
    · intro s; have := s.length_le; have m := getElem?_eq_getElem (l := best.reverse) (i := a.length - j - 1) (by simp at this ⊢; omega)
      refine ⟨_, m, (w m).trans (congrArg _ ?_)⟩; exact (suffix_of_suffix_length_le (take_sfx ..) s (by simp; omega)).eq_of_length (by simp at this ⊢; omega)
  have h7 (l : 127 < a.length) := (hit 127 l).2 (.trans (by rw [show 127 = cf.fin + (127 - cf.fin) by omega, ← drop_drop]; exact drop_suffix ..) dp)
  simp only [give, locator, find?_map, find?_filter, size_toArray, length_reverse, length_map]; cases q : find? _ (range 12) with
  | none => refine ⟨by simp, Nat.zero_le _, Nat.le_of_not_lt fun l => ?_⟩; have := find?_eq_none.1 q 7 (by decide); simp only [Function.comp, decide_eq_true_eq] at this; exact this ⟨by simpa using l, h7 (by simpa using l)⟩
  | some i =>
    obtain ⟨p, -, r⟩ := find?_range_eq_some.1 q; simp only [Function.comp, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at p r; have s := (hit _ p.1).1 p.2; have l := s.length_le
    simp only [Option.map_some, Option.getD_some, length_drop] at l ⊢; refine ⟨.trans (suffix_of_suffix_length_le (take_sfx ..) s (by simp; omega)) (drop_suffix ..), l, ?_⟩
    by_cases z : 7 < i; (have := Nat.pow_le_pow_right (n := 2) (by omega) z; exact absurd ⟨by omega, h7 (by omega)⟩ (r 7 z)); have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_of_not_lt z); omega
theorem takes_all : ∀ (l : List OnceLinks.Blk) {e d}, AtK cf X e o d → U.ch (l.reverse ++ d) → Reads cf X (l.reverse ++ d) → (∀ b ∈ l, ∀ c, U.ch (b :: c) → Far cf (rawOf b) b) →
    (∀ b ∈ l, hxK (unhxK b.1) = b.1) ∧ ∃ y, (l.map fun b => (unhxK b.1, rawOf b)).foldlM (egTake cf) e = some y ∧ y.ids.length = d.length + l.length
  | [], e, _, x, _, _, _ => ⟨nofun, e, rfl, x.len.1⟩
  | b :: l, e, d, x, u, rs, far => by
    rw [reverse_cons, append_assoc] at u rs; have v : U.ch (b :: d) := ch_sfx u (suffix_append ..); have p := unhx F v; obtain ⟨B, r⟩ := Option.ne_none_iff_exists'.1 (reads_ok (rs _ (suffix_append ..)) x.2.2.2)
    obtain ⟨q, y, s, t⟩ := takes_all l (e := { e with ids := (unhxK b.1).id :: e.ids, ch := B :: e.ch }) (d := b :: d) ⟨x.1, x.2.1, by rw [(hd_K F v p).1, x.2.2.1]; rfl, (rdF F v (far b mem_cons_self d v) p x.2.2.2 r).1⟩ u rs fun a m => far a (mem_cons_of_mem _ m)
    exact ⟨forall_mem_cons.2 ⟨p, q⟩, y, by simp only [map_cons, foldlM_cons, egTake, (hd_K F v p).2, x.tip, beq_self_eq_true, ite_true, r]; exact s, by simp at t ⊢; omega⟩
theorem lawH_K (t : ∀ c h, X.legal c h = true → h.time ≠ 0) : LawSy (linkK cf X st) (readK cf X st) U where
  du _ := rfl
  ud _ := rfl
  gen := rfl
  work := law_work
  hd u _ e := law_hd F u e
  time := lawX_time t
  wt _ _ := by rw [weight_len, weight_len]
  par := (by decide : 2 ≤ 19 ∧ 0 < 16 ∧ 0 < 10)
  hint _ _ := rfl
  heard := fun {C b} x cx => ⟨fun y m => by
    obtain ⟨a, n, rfl⟩ := mem_map.1 m; obtain ⟨s, r, e⟩ := append_of_mem (mem_reverse.1 (mem_of_mem_drop (mem_of_mem_take n))); exact ⟨a, r, cx.sfx _ cx.best _ (e ▸ suffix_append ..), rfl⟩, rfl⟩
omit U
variable {U : Univ (linkK cf X true).prog}
theorem takes_ok (cx : Cx U C best) {hs f} (hr : Hrd C hs) : ∀ (bs : List (Hdr × ByteArray)) (i) {e d y}, AtK cf X e o d → d ∈ C → f + i = d.length → (∀ x ∈ bs, hxK x.1 ∈ hs ∧ ∀ b c, U.ch (b :: c) → Far cf x.2 b) →
    bs.foldlM (egTake cf) e = some y → ∃ c ∈ C, AtK cf X y o c ∧ c.map (·.1) = (bs.map (hxK ·.1)).reverse ++ d.map (·.1) ∧ Feeds (linkK cf X true) C hs d ((bs.zipIdx i).map fun x => (f + x.2, x.1.1, x.1.2, true)) c
  | [], _, _, d, _, x, m, _, _, r => by cases r; exact ⟨d, m, x, rfl, .nil⟩
  | z :: bs, i, e, d, y, x, m, l, p, r => by
    obtain ⟨e', r, s⟩ := Option.bind_eq_some_iff.1 r; simp only [egTake, Option.ite_none_right_eq_some, beq_iff_eq, Option.map_eq_some_iff] at r; obtain ⟨q, B, r, rfl⟩ := r
    obtain ⟨p1, p2⟩ := p z mem_cons_self; obtain ⟨b, c, mb, eb⟩ := hr _ p1; have u := cx.ch _ mb; have k := hd_K F u eb.symm
    cases cx.uq _ _ u.2 (cx.ch _ m) (k.2.symm.trans (q.trans x.tip)); have w := rdF F u (p2 _ _ u) eb.symm x.2.2.2 r
    obtain ⟨c, mc, a1, a2, a3⟩ := takes_ok cx hr bs (i + 1) (e := { e with ids := z.1.id :: e.ids, ch := B :: e.ch }) (d := b :: d) ⟨x.1, x.2.1, by rw [k.1, x.2.2.1]; rfl, w.1⟩ mb (congrArg (· + 1) l) (fun a m => p a (mem_cons_of_mem _ m)) s
    refine ⟨c, mc, a1, by rw [a2]; simp [show b.1 = hxK z.1 from eb], ?_⟩; simp only [zipIdx_cons, map_cons, l]; exact .cons mb eb.symm p1 (fun g => w.2 _ _) a3
omit F in
theorem common {α} [BEq α] [LawfulBEq α] : ∀ (x y : List α), let n := ((x.zip y).takeWhile fun z => z.1 == z.2).length; x.take n = y.take n ∧ n ≤ x.length ∧ ∀ z, z <+: x → z <+: y → z.length ≤ n
  | [], _ => by simp | _ :: _, [] => by simp
  | a :: x, b :: y => by
    have ⟨p, q, r⟩ := common x y; simp only [zip_cons_cons, takeWhile_cons]; split
    · refine ⟨by simp_all, by simpa using q, fun z s t => ?_⟩; cases z; simp; exact Nat.succ_le_succ (r _ (cons_prefix_cons.1 s).2 (cons_prefix_cons.1 t).2)
    · refine ⟨rfl, Nat.zero_le _, fun z s t => ?_⟩; cases z; simp; simp_all [cons_prefix_cons]
/-- The engine law on laneK -/
def lawE_K (fin : cf.fin ≤ 127) (far : Fars U) : LawEg (linkK cf X true) U where
  At := AtK cf X
  lo c := locator (c.map (netW cf X).id).reverse.toArray
  Fine := Reads cf X
  fn x y := x.tip.symm.trans y.tip
  adv0 _ := ⟨rfl, rfl, rfl, rfl⟩
  disk _ x := ⟨rfl, x.2⟩
  off _ m x := by rcases m with _ | ⟨_, _, _, _⟩ <;> simp only [laneK, x.1]; rfl; split; (rename_i q; simp [Option.filter_eq_some_iff] at q); rfl
  start := fun {C b e c v} _ cx mc mv _ x => by
    obtain ⟨p, q, r⟩ := common (v.reverse.map (netW cf X).id) e.ids.reverse; refine ⟨_, ⟨rfl, (x.cut _).2⟩, ?_⟩; simp only [idsOf, id, x.len.2]
    generalize length (takeWhile _ _) = n at *; rw [x.2.2.1, ← map_reverse, ← map_take, ← map_take] at p; have l := congrArg length p; simp only [length_map, length_take, length_reverse] at l q
    have : (v.reverse.take n).reverse = (c.reverse.take n).reverse := cx.uq _ _ (ch_sfx (cx.ch _ mv) (take_sfx ..)) (ch_sfx (cx.ch _ mc) (take_sfx ..)) (by simp only [HushGames.tipOf, head?_reverse, ← getLast?_map, p])
    refine ⟨.trans (suffix_of_suffix_length_le (drop_suffix ..) (take_sfx c n) (by simp; omega)) (this ▸ take_sfx ..), by cases v; exact .inr rfl; left; simp at q ⊢; omega, fun d s t => ?_⟩
    have := r (d.reverse.map (netW cf X).id) ((reverse_prefix.2 t).map _) (by rw [x.2.2.1, ← map_reverse]; exact (reverse_prefix.2 s).map _); simp at this ⊢; omega
  tick _ x := by simp only [laneK, x.1, x.2.2.1]; rfl
  eng _ _ := ⟨_, rfl⟩
  msg := fun {C b e c hs m} _ cx mc _ x um hr => by
    obtain ⟨f, bs, top⟩ := m; have ub := cx.ch _ cx.best; have xc := x.cut f; have xl := x.len.1
    have sv {u} (z : (linkK cf X true).serve b u = (hs, [], .eng (f, bs, top))) : ∃ l : List OnceLinks.Blk, (give b u).1 = f ∧ hs = l.map (·.1) ∧ bs = l.map (fun b => (unhxK b.1, rawOf b)) ∧ l.length = min 256 (b.length - f) ∧ l.reverse ++ (b.reverse.take f).reverse <:+ b := by
      simp only [linkK, ite_true, Prod.mk.injEq, ConsentProgram.Msg.eng.injEq] at z; obtain ⟨rfl, -, rfl, rfl, -⟩ := z
      exact ⟨_, rfl, rfl, rfl, by simp [give], by rw [← reverse_append]; simp only [give]; rw [← take_add]; exact take_sfx ..⟩
    simp only [laneK]; split
    · rename_i y q; obtain ⟨q, g⟩ := Option.filter_eq_some_iff.1 q; simp only [Bool.and_eq_true, decide_eq_true_eq, all_eq_true, contains_iff_mem] at g
      obtain ⟨c', mc', a1, a2, a3⟩ := takes_ok F cx (f := f) hr bs 0 xc (cx.sfx _ mc _ (drop_suffix ..)) (by simp; omega) (fun z m => ⟨g.2 z m, fun _ _ => far um m⟩) q
      have l := congrArg length a2; have yl := a1.len.1; simp only [length_map, length_append, length_reverse, length_drop] at l
      refine ⟨c', a1, .inr ⟨by omega, by rw [a1.2.2.1], _, drop_suffix .., a3⟩, fun u z => ?_⟩; obtain ⟨r, e1, -, rfl, e2, e3⟩ := sv z; rw [length_map] at l
      refine ⟨.inr ?_, fun a _ ua dp eu _ => ?_⟩
      · rw [← map_reverse, ← map_reverse] at a2; cases w : r.reverse; (have := congrArg length w; simp at this; subst this; simp at l; omega)
        rw [w] at a2 e3; have v := ch_sfx ub e3; rw [cx.uq c' _ (cx.ch _ mc') v ?_]; exact e3
        cases c'; cases a2; exact congrArg (b3 ⟨·.rest.toArray⟩) ((cons.inj a2).1.trans (unhx F v))
      · have := give_at F cx fin ua dp; subst eu; rw [e1] at this; show min _ (_ + 16 + 39 + 1) ≤ _; omega
    · rename_i q; refine ⟨c, x, .inl ⟨rfl, rfl⟩, fun u z => ⟨.inl rfl, fun a R ua dp eu ca => ?_⟩⟩; obtain ⟨r, e1, rfl, rfl, e2, e3⟩ := sv z
      have g := give_at F cx fin ua dp; subst eu; rw [e1] at g; have gl := g.1.length_le; simp only [length_reverse, length_take] at gl
      have s : (b.reverse.take f).reverse <:+ c := ca.elim (· ▸ g.1) fun y => suffix_of_suffix_length_le (take_sfx ..) y.1 (by simp; omega)
      have sl := s.length_le; simp only [length_reverse, length_take] at sl
      rw [(suffix_of_suffix_length_le (drop_suffix ..) s (by simp; omega)).eq_of_length (by simp; omega)] at xc
      obtain ⟨p, y, t, w⟩ := takes_all F r xc (ch_sfx ub e3) (fun _ s => R _ (s.trans e3)) fun z m _ v => far (x := (unhxK z.1, rawOf z)) um (mem_map.2 ⟨z, m, rfl⟩) v
      simp only [length_reverse, length_take] at w; rw [t] at q
      refine Nat.le_of_not_lt fun k => Option.filter_eq_none_iff.1 q y rfl ?_; change _ < min _ (_ + 16 + 39 + 1) at k
      simp only [Bool.and_eq_true, decide_eq_true_eq, all_eq_true, contains_iff_mem]; exact ⟨⟨⟨x.1, by omega⟩, by omega⟩, forall_mem_map.2 fun z m => (p z m).symm ▸ mem_map_of_mem m⟩
/-- Sync for the streaming host on the recursive design -/
def syncK (t : ∀ c h, X.legal c h = true → h.time ≠ 0) (fin : cf.fin ≤ 127) (far : Fars U) : Sync U := syncS (lawH_K F t) (lawE_K F fin far) rfl
theorem gives_fars {st} : OnceLinks.Gives (callsC cf X st) fun _ => Fars := by
  refine ⟨(gives_read F).1, fun G ms a _ s k => fun {_ x b c} v w ⟨⟨_, _, m, _⟩, _⟩ => ?_⟩
  have I := of_in G ms; have mb : b.2 ∈ raws cf X st (.of G ms) := mem_append_right _ (mem_map_of_mem (I.blk m))
  have mx : cutL x ∈ raws cf X st (.of G ms) := mem_append_left _ (mem_map_of_mem (mem_flatMap.2 ⟨_, I.msg v, w⟩))
  have d {y c t} (m : y ∈ raws cf X st (.of G ms)) (u : t ∈ HeaderBytes.calls (cf.d.sel c).P cf.d.o y.1) : t ∈ a.D := s.D (mem_flatMap.2 ⟨y, m, mem_flatMap.2 ⟨c, by cases c <;> simp, u⟩⟩)
  have l {y t} (m : y ∈ raws cf X st (.of G ms)) (u : t ∈ laneD y.2) : OnceLinks.Call.lane t.1 t.2 ∈ a.list := mem_append_right _ (s.X (mem_append_left _ (mem_flatMap.2 ⟨y, m, mem_map_of_mem u⟩)))
  refine ⟨fun c ⟨_, p, _, q, n, e⟩ => n (k.nc.1 _ (d mx p) _ (d mb q) e), fun _ p _ q e => ?_, fun _ p e => ?_⟩
  · have := OnceLinks.Call.lane.inj (k.same _ (l mx p) _ (l mb q) _ rfl rfl (congrArg some e.symm)); exact Prod.ext this.1 this.2
  · exact absurd (k.big _ (l mb p) rfl _ (congrArg some e)) (by decide)
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.gives_fars
#print axioms WalletNet.PlanLaws.syncK
#print axioms WalletNet.PlanLaws.lawE_K
#print axioms WalletNet.PlanLaws.lawH_K
