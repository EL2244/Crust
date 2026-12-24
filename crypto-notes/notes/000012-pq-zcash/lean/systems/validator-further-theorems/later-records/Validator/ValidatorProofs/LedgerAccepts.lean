import Validator.ValidatorProofs.HeldCoins
/-! What the executable ledger accepts is Valid, and each statement is bound to nx and nr. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
variable (c : Cfg) (net : Net) (g : Log)
structure FOk (ch : Chain) (e : ℕ) (F : FS) : Prop where
  len : F.recs.length = e
  nr : nrOf g c.pid F.recs.reverse = some F.nr
  whole : ∀ r ∈ F.recs, r.length = 136 + 64 * ntops r
  tops : ∀ f, f < e → Tops c ch f (F.recs.getD f [])
def AllF (ch : Chain) (a : Array FS) : Prop := ∀ e F, a[e]? = some F → FOk c g ch e F
/-- The pruned state s stands for the chain ch. -/
structure Inv (s : LS) (ch : Chain) (ys : List Mined) : Prop where
  len : s.len = ch.len
  valid : Valid c ch ys
  low : ∀ m ∈ ch.mints, m.t < ch.len
  ms : s.ms = ch.mints.filter (ch.len ≤ ·.t + c.delay)
  names : ∀ a ∈ ch.forms.flatMap (·.slots c), live c ch.len (c.era a.t) → s.names.contains (c.era a.t, a.filed c)
  cur : s.cur.reverse.flatten = ch.file c (c.era ch.len)
  fr : s.fr.length = 25 ∧ (ch.len ≤ 2 ^ 25 → Edge (ch.leaf c ch.len) 15 ch.len s.fr)
  anc : ∀ i a, s.anc[i]? = some a → ch.len - i ≤ 2 ^ 25 → a.1 = tn 23 (ch.leaf c (ch.len - i)) 40 0
  files : s.files.size = min (c.era ch.len) 1023 + 1 ∧ AllF c g ch s.files
  mv : ys.flatMap (·.ids) = ch.moves.flatMap (·.2.ids) ∧ Sane (ch.len + 1) ch.moves
  purse : (∃ m, after [] ch.moves = some m ∧ Holds s.purse m) ∧ s.pool = ((ch.mints.map (·.v)).sum : ℕ) - (ch.forms.map fun x => x.vbal + (x.fee : ℤ)).sum
  tm : ch.len ≤ c.stop ∧ (∀ m ∈ ch.mints, c.Open (c.br m.t) (m.t + c.delay + 1)) ∧ ∀ x ∈ ch.forms, x.vbal < 0 → c.Open (c.br x.t) (x.t + 1)
variable {c net g} {ch ch' : Chain}
theorem add_ok {e F r fw N F'} (k : FOk c g ch e F) (h : F.add g r fw N = some F') (t : Tops c ch e r) : FOk c g ch (e + 1) F' := by
  unfold FS.add at h
  split_ifs at h with u
  obtain ⟨z, a, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨by simp [k.len], by rw [List.reverse_concat, nrOf, k.nr, List.length_reverse]; exact a,
    List.forall_mem_append.2 ⟨k.whole, List.forall_mem_singleton.2 (not_not.1 u)⟩, fun f l' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 l' with v | rfl
  · rw [List.getD_append _ _ _ _ (k.len ▸ v)]; exact k.tops f v
  · rw [List.getD_append_right _ _ _ _ k.len.le, k.len, Nat.sub_self]; exact t
theorem push_ok {a a' fn n} (k : AllF c g ch a) (sz : a.size = n + 1) (h : push a fn = some a')
    (s : ∀ F F', FOk c g ch n F → fn F = some F' → FOk c g ch (n + 1) F') : AllF c g ch a' ∧ a'.size = n + 2 := by
  obtain ⟨F', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨F, b, h⟩ := Option.bind_eq_some_iff.1 h1
  rw [Array.back?_eq_getElem?, sz] at b
  refine ⟨fun e G u => ?_, by simp [sz]⟩
  rw [Array.getElem?_push] at u
  split_ifs at u with v
  · cases u; rw [v, sz]; exact s _ _ (k _ _ b) h
  · exact k _ _ u
theorem init_ok {s} (h : LS.init c g = some s) : c.Ok ∧ Inv c g s ⟨0, [], [], [], []⟩ [] := by
  simp only [LS.init, files0, Option.map_eq_some_iff, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h
  obtain ⟨ok, _, ⟨z, a, rfl⟩, rfl⟩ := h
  have x : AllF c g ⟨0, [], [], [], []⟩ #[⟨[], z, zf 40 c.pid, 0⟩] := fun e F u => by
    cases e with
    | zero => cases u; exact ⟨rfl, a, nofun, nofun⟩
    | succ e => cases u
  refine ⟨ok, rfl, ⟨rfl, .nil, nofun, .nil, nofun, .nil, fun _ _ _ => .nil, nofun, nofun, rfl, nofun⟩, nofun, rfl, nofun, rfl, ⟨rfl, fun _ => edge0 25 15 _⟩,
    fun i a u _ => ?_, ⟨by simp [Cfg.era], x⟩, ⟨rfl, nofun, .nil⟩, ⟨⟨[], rfl, by simp, nofun, .nil, rfl⟩, rfl⟩, Nat.zero_le _, nofun, nofun⟩
  cases i with
  | zero => cases u; exact (tn_emp 40 0).symm
  | succ e => cases u
theorem Derived.congr {x y i} (b : ∀ t < y.f.l, ch'.born c t = ch.born c t) (f : ∀ f < c.ix y.f.l, ch'.file c f = ch.file c f)
    (h : Derived c x ch y i) : Derived c x ch' y i :=
  {h with rt := leaf_congr b ▸ h.rt, recs := fun e l => Tops.congr (f e (h.nums.1 ▸ l)) (h.recs e l)}
/-- What is known of a mined form. -/
def Fine (c : Cfg) (net : Net) (g : Log) (ch : Chain) (y : Mined) : Prop := (y.f.Ok c ∧ y.f.t = ch.len) ∧
  ((∀ i ∈ y.ids, i.length = 38) ∧ (y.f.vbal < 0 → y.ids ≠ [])) ∧ (∀ i < (y.f.n + 1) / 2, ∃ x, y.st[i]? = some x ∧ Derived c x ch y i) ∧
  ∀ x ∈ y.st, x.Fits ∧ (x.pid = c.pid ∧ x.br = c.no (c.br ch.len).bd) ∧ Bound c net g x
theorem bound_eq {k : Core} {pre recs nx nr i sb ap dp} (co : coreOf c pre = k) :
    ({k.grp c net (k.m c) k.A pre recs nx nr i with stub := sb, as := ap, deps := dp} : Stmt) =
      {stmtOf c net pre recs nx nr i with stub := sb, as := ap, deps := dp} := by subst co; rfl
theorem mine_ok {s ys f x y} (I : Inv c g s ch ys) (h : mine c net g s f x = some y) : y.f = f ∧ Fine c net g ch y := by
  simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h
  obtain ⟨⟨ok, t, t25⟩, an, ha, F, hF, z, -, d, hd, co, fit, ids, rfl⟩ := h
  have k := I.files.2 _ _ hF
  have tm := ok.time
  rw [I.len] at t
  have rt := I.anc _ _ ha (by omega)
  rw [show ch.len - (f.t - f.l) = f.l by omega] at rt
  refine ⟨rfl, ⟨ok, t⟩, ids, fun i l => ⟨_, by rw [List.getElem?_map, List.getElem?_range l]; rfl, ?_⟩, fun u m => ?_⟩
  · have l : i < (f.n + 1) / 2 := l
    have as : ∀ j < (f.n + 1) / 2, f.as[j]? = some (f.as.getD j []) := fun j u => by
      rw [List.getD_eq_getElem _ _ (ok.len.1 ▸ u), List.getElem?_eq_getElem]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl, ⟨as i l, as (prev f.n i) (by unfold prev; split_ifs <;> omega)⟩, fun j u => ⟨?_, fun p v => ?_⟩, fun j u => ?_, rt, k.tops⟩
    · simp only [Core.grp]; split_ifs <;> omega
    · interval_cases j <;> simp [Stmt.nf, Core.grp]
    · have p : (c.pb f.l).toNat = 1 := p
      have v : 2 * i + j < f.n := v
      have n := ok.len.2.2
      rw [Bool.toNat_eq_one.1 p, if_pos rfl] at n
      have : f.nf[f.n + (2 * i + j)]? = some (f.nf.getD (1 * f.n + (2 * i + j)) []) := by
        rw [Nat.one_mul, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem]
      interval_cases j <;> simp only [Stmt.nf, Core.grp, p, this, v, lt_irrefl, if_true, if_false, one_ne_zero]
    · interval_cases j <;> simp only [Stmt.cm, Core.grp, if_true, if_false, one_ne_zero, List.getD_eq_getElem?_getD] <;> split <;> rename_i e <;> rw [e] <;> rfl
  · obtain ⟨⟨⟨a1, -, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩, b, -⟩, e⟩ := fit u m
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact ⟨⟨⟨a1, e, a3, a4, a5, a6, a7, a8, a9, a10, a11, k.len⟩, b, k.whole⟩, ⟨rfl, t ▸ rfl⟩, d.2, F.nr.2, hd, k.nr, rfl, bound_eq co⟩
theorem mines_ok {s ys} (I : Inv c g s ch ys) : ∀ {fs xs zs}, mines c net g s fs xs = some zs → zs.map (·.f) = fs ∧ ∀ y ∈ zs, Fine c net g ch y
  | [], _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | _ :: _, [], _, h => nomatch h
  | f :: fs, x :: xs, _, h => by
    obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, b, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨congrArg₂ _ (mine_ok I a).1 (mines_ok I b).1, List.forall_mem_cons.2 ⟨(mine_ok I a).2, (mines_ok I b).2⟩⟩
theorem gain_pool {e t k d e'} (h : gain c e t k d = some e') : e' = e + d ∧ 0 ≤ e' := by
  obtain ⟨_, p, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨rfl, (test_eq.1 p).2⟩
theorem cur_eq (l : List Str) (k) : (l.reverse.map ([·]) ++ k).reverse.flatten = (l :: k).reverse.flatten := by
  simp [← List.map_reverse, ← List.flatMap_def]
/-- What a block gives its statements. -/
def Gave (c : Cfg) (net : Net) (g : Log) (k : Blk) : Prop := ∀ y ∈ k.ys, ∀ x ∈ y.st, (x.Fits ∧ (x.pid = c.pid ∧ x.br = k.br) ∧ Bound c net g x) ∧ ∃ l ∈ k.lists, x ∈ l.1
theorem step_ok (ok : c.Ok) {s ys b s' k} (I : Inv c g s ch ys) (h : s.step c net g b = some (s', k)) :
    ∃ ch', ch.add c b = some ch' ∧ ch'.len = ch.len + 1 ∧ Inv c g s' ch' (ys ++ k.ys) ∧ Gave c net g k := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨v, -, h⟩ := B.1 h; obtain ⟨_, hm, h⟩ := B.1 h
  obtain ⟨names, hn, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h; obtain ⟨an, ha, h⟩ := B.1 h; obtain ⟨r, hr, h⟩ := B.1 h
  obtain ⟨fl, hf, h⟩ := B.1 h; obtain ⟨w, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨ls, hl, h⟩ := B.1 h
  obtain ⟨⟨tx, mv⟩, hv, h⟩ := B.1 h; obtain ⟨_, hd, h⟩ := B.1 h; obtain ⟨_, hp, ⟨⟩⟩ := B.1 h
  clear h B
  simp only [spend, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at hp hm hd
  obtain ⟨M, hM, _, md, ⟨y32, my⟩, ti, en, he, -, rfl⟩ := hp
  obtain ⟨hm, hi⟩ := hm
  obtain ⟨hd, sg⟩ := hd
  obtain ⟨rfl, fine⟩ := mines_ok I hz
  simp only [I.len, I.ms] at *
  refine ⟨⟨ch.len + 1, ch.mints ++ ms, ch.forms ++ zs.map (·.f), ch.txs ++ tx, ch.moves ++ mv⟩, ?_⟩
  generalize e' : Chain.mk .. = ch'
  have V := I.valid
  have ft : ∀ f ∈ zs.map (·.f), f.Ok c ∧ f.t = ch.len := List.forall_mem_map.2 fun y m => (fine y m).1
  have bn : ∀ t < ch.len, ch'.born c t = ch.born c t := fun t l => by
    simp only [← e', Chain.born, List.filter_append]
    rw [List.filter_eq_nil_iff (l := ms) |>.2 fun m u => by have := hm m u; simp; omega,
      List.filter_eq_nil_iff (l := zs.map _) |>.2 fun m u => by have := ft m u; simp; omega, List.append_nil, List.append_nil]
  have fi : ∀ f ≠ c.era ch.len, ch'.file c f = ch.file c f := fun t l => by
    simp only [← e', Chain.file, List.filter_append]
    rw [List.filter_eq_nil_iff (l := zs.map _) |>.2 fun m u => by rw [(ft m u).2]; simp; omega, List.append_nil]
  have cu : ((zs.map (·.f)).flatMap (·.filed c) :: s.cur).reverse.flatten = ch'.file c (c.era ch.len) := by
    rw [List.reverse_cons, List.flatten_concat, I.cur, ← e']
    simp only [Chain.file, List.filter_append, List.flatMap_append]
    rw [List.filter_eq_self (l := zs.map _) |>.2 fun m u => by rw [(ft m u).2]; simp]
  have b0 : ((ch.mints.filter (ch.len ≤ ·.t + c.delay) ++ ms).filter (·.t + c.delay = ch.len)).map (·.cm c) ++ (zs.map (·.f)).flatMap (·.cms) = ch'.born c ch.len := by
    simp only [← e', Chain.born, List.filter_append, List.filter_filter]
    rw [List.filter_eq_nil_iff (l := ch.forms) |>.2 fun m u => by have := (V.each m u).2; simp; omega,
      List.filter_eq_self (l := zs.map _) |>.2 fun m u => by simp [(ft m u).2], List.filter_congr (l := ch.mints) (q := (·.t + c.delay = ch.len)) fun m _ => by
        rw [← Bool.decide_and, decide_eq_decide]; omega, List.nil_append]
  rw [b0] at hr
  obtain ⟨n1, n2⟩ := file1_ok _ _ hn I.names V.names (List.forall_mem_flatMap.2 fun f u => List.forall_mem_map.2 fun _ _ => (ft f u).2 ▸ live_ix ok (ft f u).1)
  obtain ⟨g1, g2⟩ := grow_ok hr I.fr.1 fun l => leaf_congr bn ▸ I.fr.2 l
  have low := I.low
  have old : AllF c g ch' s.files := fun e F u =>
    have : e < s.files.size := (Array.getElem?_eq_some_iff.1 u).1
    have := I.files.1
    {I.files.2 e F u with tops := fun f l => ((I.files.2 e F u).tops f l).congr (fi f (by omega))}
  have er : c.era (ch.len + 1) = c.era ch.len + if (ch.len + 1) % c.E = 0 then 1 else 0 := by
    simp only [Cfg.era, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
  obtain ⟨⟨m0, p1, p2⟩, p3⟩ := I.purse
  have pu : ∃ m, after [] (ch.moves ++ mv) = some m ∧ Holds M m := by rw [after, List.foldlM_append, ← after, p1]; exact move_ok _ hM p2
  have nd := List.nodup_flatMap.1 (once_ok _ md).2.1
  have ie : (ys ++ zs).flatMap (·.ids) = (ch.moves ++ mv).flatMap (·.2.ids) := by rw [List.flatMap_append, List.flatMap_append, I.mv.1, hd]
  have sn : Sane (ch.len + 1 + 1) (ch.moves ++ mv) := ⟨List.forall_mem_append.2 ⟨fun m u => (I.mv.2.1 m u).imp_right (.imp_left fun x => by omega),
    fun m u => ⟨(my m u).2, by have := (my m u).1; omega, nd.1 m u⟩⟩, List.pairwise_append.2 ⟨I.mv.2.2, nd.2.imp fun x => fun _ : _ = _ => x,
    fun a u b v e => by have := (I.mv.2.1 a u).2.1; have := (my b v).1; omega⟩⟩
  subst e'
  refine ⟨?_, rfl, ⟨rfl, ⟨?_, ?_, ?_, List.flatMap_append ▸ n2, ?_, ?_, fun S k n => ?_, List.forall_mem_append.2 ⟨V.ids, fun y m => (fine y m).2.1⟩, fun y m i l => ?_, Signs.app V.signs (signsB_ok sg)⟩,
    List.forall_mem_append.2 ⟨fun m u => Nat.lt_succ_of_lt (low m u), fun m u => (hm m u).1.trans_lt (Nat.lt_succ_self _)⟩,
    ?_, fun a m l => prune_ok l (n1 a (List.flatMap_append ▸ m) (decide_eq_true (Nat.lt_of_succ_lt (of_decide_eq_true l)))), ?_, ⟨g1, fun l => (g2 l).1⟩,
    fun i a u l => ?_, ?_, ⟨ie, sn⟩, ⟨pu, ?_⟩, ti.1,
    List.forall_mem_append.2 ⟨I.tm.2.1, fun m u => (hm m u).1 ▸ ti.2.1 (List.length_pos_of_mem u).ne'⟩,
    List.forall_mem_append.2 ⟨I.tm.2.2, fun f u => (ft f u).2 ▸ ti.2.2 f u⟩⟩, fun y m x u => ⟨(fine y m).2.2.2 x u, (cover_ok hl).1 x (List.mem_flatMap.2 ⟨y, m, u⟩)⟩⟩
  · show (cols b).bind (fun cs => ((rdBlk c ch.len b.length).run' cs).bind _) = _
    rw [hc, Option.bind_some, StateT.run', hu]
    exact congrArg (Option.bind · _) hv
  · rw [List.map_append, ← V.forms]
  · exact List.pairwise_append.2 ⟨V.sorted, List.pairwise_of_forall_mem_list fun a u b v => ((ft a u).2.trans (ft b v).2.symm).le,
      fun a u b v => ((V.each a u).2.trans_eq (ft b v).2.symm).le⟩
  · exact List.forall_mem_append.2 ⟨fun f u => (V.each f u).imp_right Nat.lt_succ_of_lt, fun f u => (ft f u).imp_right fun e => e.trans_lt (Nat.lt_succ_self _)⟩
  · exact List.forall_mem_append.2 ⟨V.mints, fun m u => (hm m u).2⟩
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨V.places, .of_map Prod.snd (by rw [List.map_map]; exact hi ▸ List.nodup_range), ?_⟩
    rintro _ u _ v rfl
    obtain ⟨m, a, rfl⟩ := List.mem_map.1 u
    obtain ⟨m', b, e⟩ := List.mem_map.1 v
    exact (low m a).ne ((Prod.mk.inj e).1.symm.trans (hm m' b).1)
  · obtain ⟨m, x, -⟩ := pu
    obtain ⟨a, b⟩ := fresh (no_of n) _ x sn k
    exact ie ▸ (List.nodup_append.1 (b.nodup_iff.2 a)).2.1
  · have : (y.f.Ok c ∧ y.f.t ≤ ch.len) ∧ ∃ x, y.st[i]? = some x ∧ Derived c x ch y i := (List.mem_append.1 m).elim
      (fun m => ⟨(V.each _ (V.forms ▸ List.mem_map_of_mem m)).imp_right le_of_lt, V.st y m i l⟩) fun m => ⟨(fine y m).1.imp_right le_of_eq, (fine y m).2.2.1 i l⟩
    have tm := this.1.1.time.1.trans this.1.2
    exact this.2.imp fun x u => ⟨u.1, Derived.congr (fun t v => bn t (v.trans_le tm)) (fun f v => fi f (v.trans_le (ix_le tm)).ne) u.2⟩
  · simp only [List.filter_append, List.filter_filter]
    rw [List.filter_congr (l := ch.mints) (q := (ch.len + 1 ≤ ·.t + c.delay)) fun m _ => by rw [← Bool.decide_and, decide_eq_decide]; omega]
  · rw [er]
    split_ifs
    · rw [fi _ (Nat.succ_ne_self _), Chain.file, (List.filter_eq_nil_iff (l := ch.forms)).2 fun m u => by have := era_mono (c := c) (V.each m u).2.le; simp; omega]; rfl
    · exact (cur_eq ..).trans cu
  · cases i with
    | zero => cases u; exact (g2 l).2
    | succ i =>
      rw [Nat.add_sub_add_right] at l ⊢
      rw [leaf_congr (ch := ch) fun t v => bn t (by omega)]
      exact I.anc i a (Option.ite_none_right_eq_some.1 (List.getElem?_take.symm.trans u)).2 l
  · have sz := I.files.1
    rw [shut, cu] at hf
    split_ifs at hf with u
    · obtain ⟨x, y⟩ := push_ok old (n := c.era ch.len) (by omega) hf fun F F' k h => by
        simp only [FS.close, bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, _, -, h⟩ := h
        exact add_ok k h (record_ok _)
      exact ⟨by rw [y, er, if_pos u.1]; omega, x⟩
    · cases hf
      exact ⟨by rw [sz, er]; split_ifs <;> omega, old⟩
  · simp only [List.map_append, List.sum_append, (gain_pool he).1, p3]
    omega
theorem run_ok (ok : c.Ok) : ∀ (bs) {s ch ys s' ks}, Inv c g s ch ys → LS.run c net g s bs = some (s', ks) → ∃ ch',
    bs.foldlM (Chain.add c) ch = some ch' ∧ ch'.len = ch.len + bs.length ∧ Inv c g s' ch' (ys ++ ks.flatMap (·.ys)) ∧ ∀ k ∈ ks, Gave c net g k
  | [], _, _, _, _, _, I, h => by cases h; exact ⟨_, rfl, rfl, by simpa using I, nofun⟩
  | b :: bs, s, ch, ys, _, _, I, h => by
    obtain ⟨⟨s1, k⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨s2, ks⟩, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c1, x, n, y, z⟩ := step_ok ok I a
    obtain ⟨c2, x', n', y', z'⟩ := run_ok ok bs y u
    exact ⟨c2, by rw [List.foldlM_cons, x]; exact x', by rw [n', n, List.length_cons]; omega, by rwa [List.flatMap_cons, ← List.append_assoc],
      List.forall_mem_cons.2 ⟨z, z'⟩⟩
theorem all_ok {bs s ks} (h : ledgerV c net g bs = some (s, ks)) : c.Ok ∧ ∃ ch, parse c bs = some ch ∧ ch.len = bs.length ∧
    Inv c g s ch (ks.flatMap (·.ys)) ∧ ∀ k ∈ ks, Gave c net g k := by
  obtain ⟨s0, a, b⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ok, I⟩ := init_ok a
  exact ⟨ok, (run_ok ok bs I b).imp fun _ => .imp_right (.imp_left (·.trans (Nat.zero_add _)))⟩
end ByteValidator.ExecLedger
namespace ByteValidator
/-- **The executable ledger.** -/
theorem ledgerV_ok : ∀ c net g bs s ks, ledgerV c net g bs = some (s, ks) → (∃ ch, parse c bs = some ch ∧ c.Ok ∧ Valid c ch (ks.flatMap (·.ys))) ∧
    ∀ k ∈ ks, ∀ y ∈ k.ys, ∀ x ∈ y.st, Bound c net g x := fun _ _ _ _ _ _ h =>
  let ⟨ok, ch, a, _, I, z⟩ := ExecLedger.all_ok h; ⟨⟨ch, a, ok, I.valid⟩, fun k a y b x d => (z k a y b x d).1.2.2⟩
end ByteValidator
#print axioms ByteValidator.ledgerV_ok
