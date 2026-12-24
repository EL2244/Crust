import PrivacyJoin.Proofs.ColumnReadings
/-! The state at an earlier height; statements; the first and third parts of the join. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ColumnReadings
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc name fmd ByteValidator.dig zid tn lk stream cat climb
variable {c : Cfg} {net : Net} {g : Log} {nf : Nets Lib} {r : Coin} {k : Core}
theorem snoc {bs b v'} (h : ByteValidator.after theM c nf g r (bs ++ [b]) = some v') : ∃ v k, ByteValidator.after theM c nf g r bs = some v ∧ v.s.step c nf.net g b = some (v'.s, k) ∧
    more c nf.net (nf.kit k.br).rules g v.s v'.s v.m b k = .ok v'.m := by
  simp only [after_snoc, Option.bind_eq_some_iff, to_ok, VS.step, bind_ok, orE_ok, pure_ok] at h
  obtain ⟨v, a, _, b, -, -, _, d, _, -, -, -, rfl⟩ := h
  exact ⟨v, _, a, b, d⟩
theorem shape {s s' : LS} {b k} (h : s.step c net g b = some (s', k)) : s'.anc.tail = s.anc.take (c.life - 1) ∧ ∀ (e : ℕ) F, s.files[e]? = some F → s'.files[e]? = some F := by
  have B := @Option.bind_eq_some_iff
  iterate 8 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, x, h⟩ := B.1 h
  iterate 5 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  refine ⟨rfl, fun e F u => ?_⟩
  rw [shut] at x
  split at x
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 x
    exact (Array.getElem?_push_lt (Array.getElem?_eq_some_iff.1 u).1).trans (congrArg _ (Array.getElem?_eq_some_iff.1 u).2)
  · cases x; exact u
theorem past (bs : List Str) : ∀ {v}, ByteValidator.after theM c nf g r bs = some v → ∀ n ≤ bs.length, ∃ v0, ByteValidator.after theM c nf g r (bs.take n) = some v0 ∧
    (∀ a, v.s.anc[bs.length - n]? = some a → v0.s.anc[0]? = some a) ∧ ∀ (e : ℕ) F, v0.s.files[e]? = some F → v.s.files[e]? = some F := by
  induction bs using List.reverseRecOn with
  | nil => exact fun h n _ => ⟨_, by rwa [List.take_nil], by simp, fun _ _ => id⟩
  | append_singleton bs b ih =>
    intro v' h n l
    rcases l.eq_or_lt with rfl | l
    · exact ⟨_, List.take_length ▸ h, by simp, fun _ _ => id⟩
    obtain ⟨v, k, a, s, -⟩ := snoc h
    rw [List.length_append, List.length_singleton] at l ⊢
    obtain ⟨v0, x, y, z⟩ := ih a n (by omega)
    refine ⟨v0, by rwa [List.take_append_of_le_length (by omega)], fun a e => y a ?_, fun e F u => (shape s).2 e F (z e F u)⟩
    rw [show bs.length + 1 - n = bs.length - n + 1 by omega, ← List.getElem?_tail, (shape s).1, List.getElem?_take] at e
    exact (Option.ite_none_right_eq_some.1 e).2
theorem later : ∀ {bs : List Str} {ch ch' : Chain}, bs.foldlM (Chain.add c) ch = some ch' → (∀ t < ch.len, ch'.born c t = ch.born c t) ∧ ∀ f < c.era ch.len, ch'.file c f = ch.file c f
  | [], _, _, h => by cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | b :: _, ch, _, h => by
    obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, e, -⟩ := Option.bind_eq_some_iff.1 a
    obtain ⟨⟨⟨ms, fs⟩, _⟩, l, x, y⟩ := add_inv a e
    cases (add_of e x y ch rfl).symm.trans a
    obtain ⟨_, _, p, x⟩ := bind_inv x; obtain ⟨_, _, q, ⟨⟩⟩ := bind_inv x
    iterate 3 obtain ⟨_, _, -, p⟩ := bind_inv p
    obtain ⟨_, _, -, ⟨⟩⟩ := bind_inv p
    have := (forms_ok q).1
    refine ⟨fun t u => ((later h).1 t (Nat.lt_succ_of_lt u)).trans ?_, fun f u => ((later h).2 f (u.trans_le (era_mono (Nat.le_succ _)))).trans ?_⟩ <;>
      simp only [Chain.born, Chain.file, List.filter_append] <;> rw [List.filter_eq_nil_iff (l := fs) |>.2 fun m w => by rw [this m w]; simp; omega, List.append_nil]
    rw [List.filter_eq_nil_iff (l := List.map _ _) |>.2 (List.forall_mem_map.2 fun m w => by simp; omega), List.append_nil]
theorem grp_fit {m A pre recs nx nr i st as dp} (w : Wf c k) (n : 2 ≤ k.n ∧ k.n < 4096 ∧ k.R ≤ 16 ∧ k.l < 2 ^ 25 ∧ k.fee < 2 ^ 51 ∧ k.vbal.natAbs < 2 ^ 51)
    (l : [c.pid, m, nx, nr, k.rt, k.zid, st].map List.length = [31, 32, 32, 32, 64, 32, 420]) (hg : i < (k.n + 1) / 2) : let x := k.grp c net m A pre recs nx nr i
    x.e ≤ x.K ∧ x.K < 1023 ∧ x.ty.length = 32 → ({x with stub := st, as := as, deps := dp} : Stmt).Fit0 := by
  intro x q
  simp only [List.map, List.cons.injEq] at l
  have o := w.cm.2.1
  have a : ∀ i < (k.n + 1) / 2, (k.as.getD i []).length = 32 := fun i m => by rw [List.getD_eq_getElem _ _ (w.len.2.1.1 ▸ m)]; exact w.len.2.1.2 _ (List.getElem_mem _)
  have b : ∀ d j, j < 2 → (if (c.pb k.l).toNat < d then zero 32 else if 2 * i + j < k.n then k.nf.getD (d * k.n + (2 * i + j)) [] else name (H (dmc c (zero 32) (c.ix k.l + d)))).length = 32 := fun d j m => by
    split_ifs with u v
    · rfl
    · rw [List.getD_eq_getElem _ _ (by cases p : c.pb k.l <;> simp only [p, Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false] at u o <;> interval_cases d <;> omega)]
      exact w.cm.2.2 _ (List.getElem_mem _)
    · exact name_len _
  have d : x.cm0.length = 62 ∧ x.cm1.length = 62 := by
    simp only [x, Core.grp]
    constructor <;> split <;> first | exact w.cm.1.2 _ (List.mem_of_getElem? ‹_›) | simp
  have e : (idw (idsOf k.tp)).length = 64 := by
    rw [idw, idsOf]; cases (k.tp.getD 1 0).1; exacts [rfl, by simp [chunks, zf]; omega]
  refine ⟨⟨⟨q.2.1, Nat.zero_le _, Bool.toNat_lt _, n.2.2.2.1, n.1, n.2.1, (by omega : 2 * i < k.n), (by split <;> omega : (if i = 0 then k.fee else 0) < _),
    (by split <;> omega : (if i = 0 then k.vbal.toNat else 0) < _), (by split <;> omega : (if i = 0 then (-k.vbal).toNat else 0) < _), n.2.2.1, rfl⟩, ?_, nofun⟩, q.1⟩
  simp only [List.map, List.cons.injEq]
  exact ⟨l.1, l.2.1, a i hg, e, by simp [x, Core.grp], a (prev k.n i) (by unfold prev; split <;> omega), q.2.2, l.2.2.1, l.2.2.2.1,
    b 0 0 (by decide), b 0 1 (by decide), b 1 0 (by decide), b 1 1 (by decide), d.1, d.2, l.2.2.2.2.1, l.2.2.2.2.2.1, l.2.2.2.2.2.2.1, trivial⟩
theorem nr_len : ∀ {l y}, nrOf g c.pid l = some y → y.1.length = 32
  | [], _, h => dig_len h (by decide)
  | _ :: _, _, h => by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (dig_len u (by decide) :)
theorem m_len : (k.m c).length = 32 := by simp [Core.m]
theorem txid {fl bs f s} (h : Form.In c f s) : Fmt c (f.core s) ∧ (∀ x ∈ stm c fl g bs (f.core s), x.m = s.m) ∧ ∃ ll, coreOf c (f.core s ++ zero 96) =
    ⟨f.n, s.R, f.l, f.ex, f.fee, f.vbal, s.net.drop 32, s.tp, zero 64, zero 32, f.as, f.cms, ll, f.nf⟩ := by
  obtain ⟨⟨a1, a2, -, a4, a5, -⟩, e, n, u, b1, b2⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  have A : ∀ {l : List Str} {n w}, l.map List.length = .replicate n w → All w n l := fun h => by simpa [All, List.eq_replicate_iff] using h
  let k : Core := ⟨f.n, s.R, f.l, f.ex, f.fee, f.vbal, s.net.drop 32, s.tp, [], [], f.as, f.cms, s.parts.map fun p => le 4 p.length ++ fmd p.length p, f.nf⟩
  have w : Wf c k := ⟨by dsimp only [k]; omega, ⟨by simp [k, a5], A (by rwa [e1, e4] at a2), by simp [All, k, a4, e1, fmd_len]⟩, (show f.n - 1 + 1 = f.n by omega).symm ▸ A b1, A b2⟩
  rw [show f.core s = hd k by simp [Form.core, hd, Core.enc, Core.vb, k, e5]]
  refine ⟨fmt_of w n, ?_, _, hd_dec w (zero_len 96).ge⟩
  simp only [stm, hd_dec w (zero_len 96).ge]
  refine List.forall_mem_map.2 fun _ _ => ?_
  have : ∀ p : Str, (le 4 p.length ++ fmd p.length p).drop 4 = fmd p.length p := fun p => List.drop_left' (ExecLedger.le_len _ _)
  have p : c.pid.length = 31 := by have := congrArg List.length e6; simp at this; omega
  have q : s.net = zf 32 c.pid ++ s.net.drop 32 := by rw [zf, p]; exact (List.take_append_drop 32 _).symm.trans (congrArg (· ++ _) e6)
  simp only [Core.st, Core.grp, Core.m, Signed.m, Signed.txc, k, List.map_map, Function.comp_def, this, Core.vb, Signed.tpc, List.cons_append, List.flatten_cons, ← List.append_assoc (zf ..), ← q, e1, e2, e3, e4, e5]
  unfold fmd; rfl
/-! The third part of the join -/
structure Eat (N : ℕ) (p : Rd Ext) : Prop where
  ok : ∀ s a t, p s = some (a, t) → a.stubs = sl (at' s 8) 0 (N + 180 * a.R) ∧ at' t 8 = (at' s 8).drop (N + 180 * a.R)
theorem Eat.bind {α N} {p : Rd α} {f} (a : Prs (· ≠ 8) p) (b : ∀ x, Eat N (f x)) : Eat N (p >>= f) := ⟨fun _ _ _ h => let ⟨_, _, u, w⟩ := bind_inv h; ((a.all u).1 8).2 (· rfl) ▸ (b _).1 _ _ _ w⟩
theorem eat (f : Form) : Eat (420 * (((f.n + 1) / 2 + 7) / 8)) (ext c f) := by
  unfold ext
  refine iteInduction (fun _ => .bind (.pure _) fun _ => ?_) fun _ => .bind (.num (by decide) _) fun _ => .bind (.num (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.num (by decide) _) fun _ =>
    .bind (.get (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.pure _) fun _ => ?_ <;>
  exact .bind (.mapM (fun _ => .bind (.get (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .pure _) _) fun _ => ⟨fun _ _ _ h => by
    obtain ⟨_, _, u, ⟨⟩⟩ := bind_inv h; exact ⟨(get_inv u).1, (get_inv u).2.2 8⟩⟩
variable {fl : theN.Files} {bs : List Str} {v : LS}
def Old (c : Cfg) (fl : theN.Files) (g : Log) (bs : List Str) (v : LS) : Prop := ∀ l ≤ v.len, c.ix l < 1023 → ∀ a F, v.anc[v.len - l]? = some a → v.files[c.ix l]? = some F →
  let s := stateOf c (Raws.of fl).load.net g (bs.take l); s.anc.head! = a ∧ s.files[c.ix l]! = F
theorem stms (p : c.pid.length = 31) : ∀ {fs xs ys l s s' t t'}, (fs.mapM (ext c) : Rd _) s = some (xs, t) → (fs.mapM (Form.clear c ·) : Rd _) s' = some (l, t') → Agr s s' →
    mines c (Raws.of fl).load.net g v fs xs = some ys → let κ := (fs.zip (l.map Prod.fst)).map fun y => y.1.core y.2
    (∀ k ∈ κ, Fmt c k) ∧ (Old c fl g bs v → ys.flatMap (·.st) = stubbed (κ.map (stm c fl g bs)) (at' s 8))
  | [], _, _, _, _, _, _, _, _, _, _, m => by cases m; exact ⟨nofun, fun _ => rfl⟩
  | f :: fs, _, _, _, s, _, _, _, h, h', e, m => by
    rw [List.mapM_cons] at h h'
    obtain ⟨x, _, a, h⟩ := bind_inv h; obtain ⟨_, _, b, ⟨⟩⟩ := bind_inv h; obtain ⟨z, _, a', h'⟩ := bind_inv h'; obtain ⟨_, _, b', ⟨⟩⟩ := bind_inv h'
    obtain ⟨y, u, m⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨ys, m', rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨e', k⟩ := two_eq p a a' e
    obtain ⟨n, r⟩ := stms p b b' e' m'
    obtain ⟨s1, s2⟩ := (eat f).1 _ _ _ a
    simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at u
    obtain ⟨⟨ok, t, t25⟩, an, h1, F, h2, zd, h3, d, h4, co, fit, -, rfl⟩ := u
    have := ok.nums; have := ok.time
    have w := (wf_of co (by dsimp only; omega)).1
    have q := List.append_cancel_right ((k an.1 zd).trans (enc_hd ⟨f.n, x.R, f.l, f.ex, f.fee, f.vbal, _, x.tp, an.1, zd, f.as, f.cms, x.ll, f.nf⟩ _ _))
    have R : x.R ≤ 16 := (fit _ (List.mem_map_of_mem (a := 0) (List.mem_range.2 (by omega)))).1.1.2.2.2.2.2.2.2.2.2.2.1
    simp only [List.map_cons, List.zip_cons_cons, q]
    refine ⟨List.forall_mem_cons.2 ⟨fmt_of w (by dsimp only; omega), n⟩, fun o => ?_⟩
    obtain ⟨o1, o2⟩ := o f.l (by omega) ((ix_le ok.time.1).trans_lt ok.time.2.2) an F (t ▸ h1) h2
    obtain ⟨C, hC⟩ : ∃ C, (f.n + 1) / 2 = C + 1 := ⟨(f.n + 1) / 2 - 1, by omega⟩
    rw [List.flatMap_cons, r o, s2, stubbed, stm]
    simp only [hd_dec w (zero_len 96).ge, o1, o2, h3, h4, Option.get!_some, List.map_map, List.length_map, List.length_range]
    refine congrArg₂ _ (List.map_congr_left fun i m => ?_) (by rw [hC, List.range_succ_eq_map]; rfl)
    have := List.mem_range.1 m
    simp only [chunks_at, Function.comp, Core.st, Core.grp]
    rw [if_pos (show i / 8 < _ by omega), s1, sl_sl (by omega)]
    congr 1
    · rw [Nat.zero_add]; rfl
    split
    exacts [by simp only [sl, List.drop_take, List.take_take, List.drop_drop]; rw [min_eq_left (by omega), Nat.zero_add], rfl]
theorem lax_st (p : c.pid.length = 31) {b k} (h : v.lax c (Raws.of fl).load.net g b = some k) (ch : Chain) (e : ch.len = v.len) : ∃ x ∈ ch.add c b, ∃ tx, x.txs = ch.txs ++ tx ∧
    let κ := tx.map fun y => y.1.core y.2; (∀ k ∈ κ, Fmt c k) ∧ (Old c fl g bs v → k.ys.flatMap (·.st) = stubbed (κ.map (stm c fl g bs)) (at' k.cols 8)) := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨⟨xs, r1⟩, hx, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨l, hv, h⟩ := B.1 h; obtain ⟨_, e', ⟨⟩⟩ := B.1 h
  refine ⟨_, add_of hc hu hv ch e, _, rfl, ?_⟩
  obtain ⟨⟨_, _⟩, hv', rfl⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨_, _, a, hv'⟩ := bind_inv hv'; obtain ⟨f, _, d, hv'⟩ := bind_inv hv'; obtain ⟨l, _, u, ⟨⟩⟩ := bind_inv hv'
  obtain rfl : f = fs := (List.map_fst_zip (by rw [List.length_map, len_map u])).symm.trans (test_eq.1 e')
  have x : Keeps (rdBlk c v.len b.length) := .bind (.bind (.leb (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.leb (by decide) _) fun _ =>
    .bind (.many (.get (by decide) _) _) fun _ => .pure _) fun _ => .bind (.forms _ _) fun _ => .pure _
  have y := fun j l => (x _ _ _ hu j l).trans ((Keeps.forms _ _ _ _ _ d j l).trans (Keeps.bind (.leb (by decide) _) (.many (.get (by decide) _)) _ _ _ a j l)).symm
  exact x _ _ _ hu 8 (by decide) ▸ stms p hx u ⟨⟨y 5 (by decide), y 6 (by decide)⟩, y 7 (by decide)⟩ hz
end ByteValidator.ColumnReadings
