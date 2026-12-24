import PrivacyJoin.Proofs.PastState
/-! Blocks that agree once the fields that k2 lists (names, leaves, stubs and others) are blanked: lax, step, more. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ColumnReadings
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc tq name fmd ByteValidator.dig zid tn zc record
variable {c : Cfg} {net : Net} {g : Log} {Φ : Pt → Ans} {v : LS}
def N2 (x : Stmt) : Stmt := {x with stub := [], as := [], nx := [], pre := [], deps := [], n00 := [], n01 := [], n10 := [], n11 := [], cm0 := [], cm1 := []}
def f2 (f : Form) : Form := {f with cms := [], nf := .replicate f.nf.length []}
def y2 (y : Mined) : Mined := ⟨f2 y.f, y.ids, y.st.map N2⟩
def x2 (x : Ext) : Ext := {x with stubs := zero x.stubs.length}
def k2 (k : Blk) : Blk := {k with ys := k.ys.map y2, xs := k.xs.map x2, lists := k.lists.map fun l => (l.1.map N2, l.2)}
theorem more_k2 {ru v' m b k} : more c net ru g v v' m b (k2 k) = more c net ru g v v' m b k := by
  have h : ∀ l : List Stmt, (l.map N2).headD default = N2 (l.headD default) := by rintro (_ | _) <;> rfl
  unfold more
  simp only [k2, y2, x2, List.zip_map, List.forIn_map, Prod.map, h, N2, f2, piece, zero_len, List.length_map, List.flatMap_map, List.map_map, Function.comp_def, List.isEmpty_map, List.foldl_map,
    ne_eq, List.map_eq_nil_iff, List.length_replicate]
  rfl
theorem mine_r {f f' x x' y} (a : FR f f') (t : f'.cms.tail = f.cms.tail) (b : XR x x') (h : mine c net (some ∘ Φ) v f x = some y) : ∃ y', mine c net (some ∘ Φ) v f' x' = some y' ∧ y2 y' = y2 y := by
  obtain ⟨cm, nf, m, rfl, ⟨a1, a2⟩, a3, a4⟩ := a; obtain ⟨S, rfl, b⟩ := b
  simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at h ⊢
  obtain ⟨⟨ok, t1⟩, an, h1, F, h2, zd, h3, d, h4, co, fit, ids, rfl⟩ := h
  have := ok.nums; have := ok.time; have n := a4.1.trans a3.1.symm
  obtain ⟨w, l⟩ := wf_of co (by dsimp only; omega)
  have w' : Wf c ⟨f.n, x.R, f.l, f.ex, f.fee, f.vbal, (c.br f.t).bd, x.tp, an.1, zd, f.as, cm, x.ll, nf⟩ := ⟨w.1, w.2, ⟨a2.1.trans (by dsimp only; omega), a2.2⟩, n.trans w.3.2.1, a4.2⟩
  obtain ⟨d', e⟩ := dig_tot (Φ := Φ) 1 rNx _ 32
  dsimp only at t l
  refine ⟨_, ⟨⟨⟨ok.1, ok.2, ⟨ok.3.1, a2.1, n.trans ok.3.2.2⟩, ok.4⟩, t1⟩, an, h1, F, h2, zd, h3, d', e, List.append_nil (Core.enc _) ▸ dec_enc w' l [],
    List.forall_mem_map.2 fun i u => ?_, ids, rfl⟩, by simp only [y2, f2, n, List.map_map, Function.comp_def, N2, Core.grp, Core.m, Core.A, Core.vb, t]⟩
  obtain ⟨⟨p, q, -⟩, r⟩ := fit _ (List.mem_map_of_mem u)
  simp only [List.map, List.cons.injEq, chunks_at, apply_ite List.length, sl, List.length_take, List.length_drop] at q
  have : x.R ≤ 16 := p.2.2.2.2.2.2.2.2.2.2.1
  refine grp_fit w' (by dsimp only; omega) ?_ (List.mem_range.1 u) ⟨r, p.1, q.2.2.2.2.2.2.1⟩
  simp only [List.map, List.cons.injEq, chunks_at, apply_ite List.length, sl, List.length_take, List.length_drop, b, m_len, dig_len e (by decide), l]
  exact ⟨q.1, trivial, trivial, q.2.2.2.2.2.2.2.2.1, trivial, trivial, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
theorem mines_r {fs fs'} (a : List.Forall₂ FR fs fs') : ∀ {xs xs' ys}, fs'.map (·.cms.tail) = fs.map (·.cms.tail) → List.Forall₂ XR xs xs' → mines c net (some ∘ Φ) v fs xs = some ys →
    ∃ ys', mines c net (some ∘ Φ) v fs' xs' = some ys' ∧ ys'.map y2 = ys.map y2 := by
  induction a with
  | nil => intro _ _ _ _ _ h; cases h; exact ⟨_, rfl, rfl⟩
  | cons a _ ih =>
    rintro _ _ _ t (_ | ⟨b, d⟩) h
    · cases h
    obtain ⟨y, u, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨ys, m, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, p, q⟩ := mine_r a (List.cons.inj t).1 b u; obtain ⟨_, r, s⟩ := ih (List.cons.inj t).2 d m
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, p, congrArg _ r⟩, congrArg₂ List.cons q s⟩
theorem signs_r : ∀ {ys ys' : List Mined} {sg}, ys'.map y2 = ys.map y2 → signsB ys ((ys.map (·.f)).zip sg) → signsB ys' ((ys'.map (·.f)).zip sg)
  | [], [], _, _, h => h
  | _ :: _, _ :: _, [], _, h => nomatch h
  | y :: _, y' :: _, s :: _, e, h => by
    have q := (List.cons.inj e).1
    have a : ∀ y : Mined, (y.st.all fun x => x.m = s.m ∧ x.id = s.id ∧ x.l = y.f.l) = (y2 y).st.all fun x => x.m = s.m ∧ x.id = s.id ∧ x.l = (y2 y).f.l := fun _ => by rw [y2, List.all_map]; rfl
    simp only [List.map_cons, List.zip_cons_cons, signsB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rw [a] at h ⊢
    simp only [q, show y'.f.as = y.f.as from congrArg (·.f.as) q, show y'.f.t = y.f.t from congrArg (·.f.t) q] at h ⊢
    exact ⟨h.1, signs_r (List.cons.inj e).2 h.2⟩
theorem fold_tot {α β : Type} {f : β → α → Option β} (h : ∀ b a, ∃ y, f b a = some y) : ∀ (l : List α) b, ∃ y, l.foldlM f b = some y
  | [], _ => ⟨_, rfl⟩
  | a :: l, b => let ⟨y, e⟩ := h b a; (fold_tot h l y).imp fun _ z => Option.bind_eq_some_iff.2 ⟨_, e, z⟩
theorem grow_r {b t fr an r} (h : grow c (some ∘ Φ) b t fr an = some r) (b') : ∃ r', grow c (some ∘ Φ) b' t fr an = some r' ∧ r'.2.1.length = r.2.1.length := by
  have l : ∀ lv, (rise 15 t ((ups 23 (empT.getD · []) lv (14 + 1)).getD 0 (empT.getD 15 [])) fr).1.length = 64 := fun lv => rise_len _ _ _ _ (by
    rw [List.getD_eq_getElem?_getD]; cases e : (ups ..)[0]?; exacts [by rw [Option.getD_none, empT_get (by decide)]; exact emp_len _, up_len _ _ _ _ _ (List.mem_of_getElem? e)])
  rw [grow] at h ⊢
  split_ifs at h ⊢
  · exact ⟨_, h, rfl⟩
  obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, e⟩ := fold_tot (fun w z => zc_tot (Φ := Φ) 0 (t * 2 ^ 15 + z.2) (w ++ z.1)) (b'.map (wd · (c.era t))).zipIdx an.2
  exact ⟨_, Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩, (l _).trans (l _).symm⟩
theorem zf2_tot (f) : ∀ i w l, ∃ y, zf2 (some ∘ Φ) f i w l = some y
  | _, _, _ :: _ :: l => let ⟨y, e⟩ := zc_tot ..; (zf2_tot f _ y l).imp fun _ z => Option.bind_eq_some_iff.2 ⟨_, e, z⟩
  | _, _, [_] => zc_tot ..
  | _, _, [] => ⟨_, rfl⟩
theorem shut_tot {cur : List (List Str)} {t a e} (s : a.size = e + 1) (l : cur.reverse.flatten.length ≤ 2 ^ 29) : ∃ a', shut c (some ∘ Φ) cur t a = some a' := by
  rw [shut]; split_ifs; swap; exact ⟨_, rfl⟩
  rw [← List.length_map val, ← List.length_mergeSort (le := (· ≤ ·))] at l
  choose p hp using zc_tot (Φ := Φ); choose q hq using zf2_tot (Φ := Φ); choose r hr using dig_tot (Φ := Φ)
  simp only [push, (back_eq s).1, FS.close, FS.add, nrStep, bind, hp, hq, hr, Option.bind_some, if_neg (not_not.2 (rec_any _ l).2), Option.map_some]
  exact ⟨_, rfl⟩
attribute [local irreducible] grow shut
theorem lax_r {b b' k u'} {ch x x' : Chain} (h : v.lax c net (some ∘ Φ) b = some k) (r : R k.cols u') (a1 : cols b' = some u') (e : b'.take 4 = b.take 4) (n : ch.len = v.len)
    (p : ch.add c b = some x) (p' : ch.add c b' = some x') (t : x'.forms.map (·.cms.tail) = x.forms.map (·.cms.tail)) : ∃ k', v.lax c net (some ∘ Φ) b' = some k' ∧ k2 k' = {k2 k with cols := u'} ∧
    let fs := k'.ys.map (·.f); x'.forms = ch.forms ++ fs ∧ ∀ s1, v.step c net (some ∘ Φ) b = some (s1, k) → (∃ S, (fs.flatMap (·.slots c)).foldlM (file1 c) v.names = some S) →
      (∃ a, shut c (some ∘ Φ) (fs.flatMap (·.filed c) :: v.cur) v.len v.files = some a) → ∃ s2, v.step c net (some ∘ Φ) b' = some (s2, k') ∧ ∃ a, s2.anc.head? = some a ∧ a.1.length = s1.anc.head!.1.length := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, h1, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, h2, h⟩ := B.1 h; obtain ⟨⟨xs, r1⟩, h3, h⟩ := B.1 h; obtain ⟨ys, hz, h⟩ := B.1 h; obtain ⟨w, h4, h⟩ := B.1 h
  obtain ⟨_, h5, h⟩ := B.1 h; obtain ⟨ls, h6, h⟩ := B.1 h; obtain ⟨l, h7, h⟩ := B.1 h; obtain ⟨_, h8, ⟨⟩⟩ := B.1 h
  obtain ⟨fs', r0', _, sg, _, ⟨a2, r2, fr⟩, -, ⟨l1, l2⟩, a7, eq⟩ := reads h2 h7 r
  have hd := head (c := c) ((r 1).1.trans_le (col_le h1).1) (col_le a1).1 e v.len
  rw [← hd.1] at a2; rw [← hd.2] at a7
  cases (add_of h1 h2 h7 ch n).symm.trans p; cases (add_of a1 a2 a7 ch n).symm.trans p'
  simp only [List.map_append, List.append_cancel_left_eq] at t
  obtain ⟨rfl, rfl⟩ := eq t
  obtain ⟨xs', r1', a3, r3, xr⟩ := (Two.mapM two_ext fr).1 _ _ _ _ h3 r2
  obtain ⟨ys', az, ey⟩ := mines_r fr t xr hz
  obtain rfl := mines_f hz; obtain rfl := mines_f az
  dsimp only at *
  have ex : (ys'.flatMap (·.st)).map N2 = (ys.flatMap (·.st)).map N2 := by simpa only [List.flatMap_map, List.map_flatMap, y2] using congrArg (List.flatMap (·.st)) ey
  obtain ⟨t', a4, a5⟩ : ∃ t', (if ys'.isEmpty then some ([], r1') else rlog r1') = some (w.1, t') ∧ test (∀ y ∈ t'.take 11, y = []) = some () := by
    have z := nil_iff.1 (test_eq.1 h5)
    have y : ∀ j, at' r1 j = [] → at' r1' j = [] := fun j e => List.eq_nil_of_length_eq_zero (by rw [(r3 j).1, e]; rfl)
    rw [← List.isEmpty_map (f := y2), ey, List.isEmpty_map]
    split_ifs at h4 ⊢
    · cases h4; exact ⟨_, rfl, test_eq.2 (nil_iff.2 fun j l => y j (z j l))⟩
    · obtain ⟨_, p, q⟩ := (rlog_loc h4 rfl rfl).2
      obtain rfl : w.2 = _ := congrArg Prod.snd (Option.some.inj (h4.symm.trans p))
      exact (rlog_loc h4 ((r3 9).2 (by decide)) ((r3 10).2 (by decide))).2.imp fun _ => .imp_right fun e => test_eq.2 (nil_iff.2 fun j l => by
        rw [e]; split; exacts [z j l, y j ((if_neg ‹_›).symm.trans ((q j).symm.trans (z j l)))])
  obtain ⟨_, c1, h9⟩ := B.1 h6; obtain ⟨_, c2, ⟨⟩⟩ := B.1 h9
  have a6 : cover (ys'.flatMap (·.st)).toArray w.1 = some _ := B.2 ⟨_, c1, B.2 ⟨_, by rw [List.size_toArray, ← List.length_map N2, ex, List.length_map]; exact c2, rfl⟩⟩
  refine ⟨_, B.2 ⟨_, a1, B.2 ⟨_, a2, B.2 ⟨_, a3, B.2 ⟨_, az, B.2 ⟨_, a4, B.2 ⟨_, a5, B.2 ⟨_, a6, B.2 ⟨_, a7, B.2 ⟨(), test_eq.2 (List.map_fst_zip (l2.trans fr.length_eq).ge), rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩, ?_,
    rfl, fun s1 s ⟨_, n1⟩ ⟨_, n2⟩ => ?_⟩
  · simp only [k2, ey, List.map_map, Function.comp_def, ← LaxLedger.get_map (f := N2) rfl, ex]
    rw [show xs.map x2 = xs'.map x2 from List.forall₂_eq_eq_eq ▸ List.rel_map (by rintro _ _ ⟨_, rfl, e⟩; rw [x2, x2, e]) xr]
  have ei : ys'.flatMap (·.ids) = ys.flatMap (·.ids) := by simpa only [List.flatMap_map, y2] using congrArg (List.flatMap (·.ids)) ey
  have ev : ∀ y l ms, spend c v y l ms (ys'.map (·.f)) = spend c v y l ms (ys.map (·.f)) := fun _ _ _ => by
    have it := congrArg (∀ y ∈ ·, y.f.vbal < 0 → c.Open (c.br v.len) (v.len + 1)) ey
    have := congrArg (List.map fun y => y.f.vbal + (y.f.fee : ℤ)) ey
    simp only [spend, InTime, List.forall_mem_map, List.map_map, Function.comp_def, y2, f2] at this it ⊢; simp only [this, it]
  have ep : part u' ((ys'.map (·.f)).zip sg) = part cs ((ys.map (·.f)).zip sg) := by
    have := fun l : List (Form × Signed) => List.countP_map (l := l) (f := Prod.snd) (p := fun s => decide (s.tp.head? = some 2))
    simp only [Function.comp_def] at this
    rw [part, part, ← this, ← this, List.map_snd_zip l2.le, List.map_snd_zip (l2.trans fr.length_eq).le, show u'.getD 11 [] = cs.getD 11 [] from (r 11).2 (by decide)]
  simp (maxSteps := 999999) only [LS.step, bind, h1, h2, h3, hz, h4, h5, h6, h7, a1, a2, a3, az, a4, a5, a6, a7, Option.bind_some, ei, ev, n1, n2, l1, ep] at s ⊢
  obtain ⟨_, s1, s⟩ := B.1 s; obtain ⟨_, -, s⟩ := B.1 s; obtain ⟨_, s3, s⟩ := B.1 s; obtain ⟨_, s4, s⟩ := B.1 s; obtain ⟨_, -, s⟩ := B.1 s
  obtain ⟨_, s6, s⟩ := B.1 s; obtain ⟨_, s7, ⟨⟩⟩ := B.1 s
  obtain ⟨_, g1, g2⟩ := grow_r s4 _
  exact ⟨_, B.2 ⟨_, s1, B.2 ⟨_, s3, B.2 ⟨_, g1, B.2 ⟨(), test_eq.2 ((test_eq.1 s6).imp_right (signs_r ey)), B.2 ⟨_, s7, rfl⟩⟩⟩⟩⟩, _, rfl, g2⟩
/-- The tests of a header. -/
def Hdr (c : Cfg) (g : Log) (t y : ℕ) (v' : LS) (hh b : Str) (cs : List Str) : Prop := (val (b.take 4) = y ∧ sub b 4 32 = hh) ∧ (b.drop 196 = body cs ∧ cs.all (·.length < 2 ^ 28)) ∧
  hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) = sub b 164 32 ∧ ∃ a F, v'.anc.head? = some a ∧ v'.files[min (c.ix (t + 1)) 1023]? = some F ∧
    sub b 36 64 = a.1 ∧ sub b 100 32 = F.nr.1 ∧ some (sub b 132 32) = (zid g (t + 1) a.2 F.fw).map (if t + 1 = c.stop then zero 32 else ·)
theorem more_hdr (ru v' m b k) : LedgerBytes.Ends (fun _ => b.length ≤ ru.cap c v.len ∧ Hdr c g v.len (v.len + 1) v' m.hh b k.cols) (more c net ru g v v' m b k) := by
  unfold more
  dsimp only
  refine .bind fun _ a0 => .bind fun _ a1 => .bind fun _ a2 => .bind fun _ a3 => ?_
  iterate 9 refine .bind fun _ _ => ?_
  split; swap; exact .throw
  split; swap; exact .throw
  exact .bind fun _ a4 => .bind fun _ a5 => .bind fun _ a6 _ _ => have D := fun {p} [Decidable p] {e u} (h : need (decide p) e = .ok u) => of_decide_eq_true (need_ok h)
    ⟨D a0, D a1, D a2, D a3, _, _, ‹_›, ‹_›, D a4, D a5, D a6⟩
theorem more_r {ru v' v'' m b b' k cs} (l : b'.length ≤ ru.cap c v.len) (h : Hdr c g v.len (v.len + 1) v'' m.hh b' cs) (y : cs.getD 0 [] = k.cols.getD 0 [] ∧ cs.getD 1 [] = k.cols.getD 1 []) :
    Too (more c net ru g v v' m b k) (more c net ru g v v'' m b' {k with cols := cs}) := by
  obtain ⟨a1, a2, a3, _, _, e1, e2, a4, a5, a6⟩ := h
  unfold more
  refine .skip (decide_eq_true l) (.skip (decide_eq_true a1) (.skip (decide_eq_true a2) (.skip (decide_eq_true a3) ?_)))
  simp only [y, e1, e2]
  iterate 9 refine .bind fun _ => ?_
  split; swap; exact ⟨nofun⟩
  split; swap; exact ⟨nofun⟩
  refine .skip (decide_eq_true a4) (.skip (decide_eq_true a5) (.skip (decide_eq_true a6) ?_))
  repeat' first | exact ⟨fun _ _ => ⟨_, rfl⟩⟩ | refine .bind fun _ => ?_ | exact ⟨fun _ e => ⟨_, e⟩⟩ | split
end ByteValidator.ColumnReadings
