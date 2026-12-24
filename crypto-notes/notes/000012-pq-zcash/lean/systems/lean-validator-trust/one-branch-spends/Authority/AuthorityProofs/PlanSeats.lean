import Validator.ValidatorProofs.Led
import Authority.AuthorityProofs.LedgerInterface
import Authority.ApprovalTables.Tx
/-! Plans and seats on witnesses. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
theorem peel {r r' : Str} : ∀ {l l' : List Str}, l.map List.length = l'.map List.length → l.flatten ++ r = l'.flatten ++ r' → l = l' ∧ r = r'
  | [], [], _, h => ⟨rfl, h⟩
  | a :: l, b :: l', e, h => by
    rw [List.flatten_cons, List.flatten_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨x, y⟩ := List.append_inj h (List.cons.inj e).1
    exact (peel (List.cons.inj e).2 y).imp_left (congrArg₂ _ x)
theorem two_snd {t i a b t' i' a' b'} (h : t < 32 ∧ i < 2 ^ 51) (h' : t' < 32 ∧ i' < 2 ^ 51) (e : two t i a b = two t' i' a' b')
    (l : a.length ≤ 64) (l' : a'.length ≤ 64) (k : b.length = b'.length) : b = b' :=
  (List.append_inj' ((frame_inj h h' e).2 (by simp; omega)) k).2
variable {c : Cfg} {Kn K1 : Str → Prop}
theorem fm_inj (s1 : No nmf K1) {i d i' d'} (h : i < 2 ^ 40) (h' : i' < 2 ^ 40) (a : K1 (fmc i d)) (b : K1 (fmc i' d'))
    (e : (H (fmc i d)).take 32 = (H (fmc i' d')).take 32) : i = i' ∧ (d.length = d'.length → d = d') :=
  (frame_inj (by omega) (by omega) (s1.c32 a b e)).imp_left fun x => by omega
theorem signed_eq (s1 : No nmf K1) {s s' : Signed} (f : s.Fits) (f' : s'.Fits) (k : ∀ x ∈ s.calls, K1 x) (k' : ∀ x ∈ s'.calls, K1 x)
    (e : s.m = s'.m) : s = s' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9, a0, a10⟩ := f
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7, b8, b9, b0, b10⟩ := f'
  simp only [Signed.calls, List.forall_mem_cons, List.forall_mem_map] at k k'
  have e := s1.c32 k.1 k'.1 e
  simp only [Signed.txc, frame, List.flatten_append, List.append_assoc] at e
  obtain ⟨e1, e⟩ := peel (by simp [a0, b0]) e
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e0, e1⟩ := e1
  have n := le_inj (by omega) (by omega) e1.1
  have v := le_inj (by omega) (by omega) e1.2.1
  have n' : s.n = s'.n := by omega
  obtain ⟨e2, e⟩ := peel (by rw [a7, b7, n']) e
  obtain ⟨e3, e⟩ := peel (by rw [a8, b8, n']) e
  obtain ⟨e4, -⟩ := peel (by simp [Function.comp_def, List.map_const', a9, b9, n']) e
  obtain ⟨t, t'⟩ := fm_inj s1 (by omega) (by omega) k.2.1 k'.2.1 e1.2.2
  obtain ⟨x, t⟩ := List.append_inj (t' (by simp; omega)) (by simp)
  have x := le_inj a4 b4 x
  have p : s.parts = s'.parts := List.ext_getElem (by omega) fun i u w => by
    have := a10 _ (List.getElem_mem u); have := b10 _ (List.getElem_mem w)
    obtain ⟨y, z⟩ := fm_inj s1 (by omega) (by omega) (k.2.2 _ (List.getElem_mem u)) (k'.2.2 _ (List.getElem_mem w))
      (by simpa [u, w] using congrArg (·[i]?) e4)
    exact z y
  cases s; cases s'
  simp only [Signed.mk.injEq] at *
  exact ⟨n', by omega, x, by omega, e0, t, e2, e3, p⟩
theorem descendAt (nc : No (·.take 62) Kn) {a : Acct} (f : a.Fits) {p y} (hp : p < 16)
    (k : ∀ j < 16, ∀ d < 4, Kn (subc 2 (d + 1) (a.node d (2 * j)) (a.node d (2 * j + 1)))) :
    ∀ n ≤ 4, ClimbsAt Kn p y n (a.node n (p / 2 ^ n)) → y = a.node 0 p
  | 0, _, h => by simpa [ClimbsAt] using h
  | n + 1, l, ⟨u, v, lu, lv, m, e, h⟩ => by
    have len : ∀ j ≤ 2 * (p / 2 ^ (n + 1)) + 1, (a.node n j).length = 64 := fun j u => by cases n; exacts [(f.2.2.2 j (by omega)).1, H_len _]
    obtain ⟨rfl, rfl⟩ := (two_inj (by omega) (by omega) (nc.full m (k _ ((Nat.div_le_self _ _).trans_lt hp) n l) e.symm)).2 (lu.trans (len _ (Nat.le_succ _)).symm)
      (lv.trans (len _ le_rfl).symm)
    refine descendAt nc f hp k n (by omega) ?_
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul] at h
    split_ifs at h with o <;> convert h using 2 <;> simp only [decide_eq_true_eq] at o <;> omega
namespace Ctx
variable {ch : Chain} {es : List En} {cl Lk} (X : Ctx c ch es cl Kn K1) {e : En} (he : e ∈ es) {pc : ℕ → Str} {s : ℕ → Seat}
  (R : ∀ g < ((e.y.f.n + 1) / 2), RelSeat c Kn Lk (e.st g) (e.q g) (pc g) (e.w g) (s g))
include X he
theorem real_lt {i} (h : i / 2 < ((e.y.f.n + 1) / 2)) (hr : e.real i) : i < e.y.f.n := by
  by_contra l
  have d := X.der e he _ h
  have v := fun s m => X.pub s (.form (X.fm he) le_rfl m)
  have := X.ixs he
  obtain ⟨a, b⟩ := (X.rel e he _ h).y0 _ (lt2 i)
  obtain ⟨u, t⟩ := (X.tie e he _ h).n0 _ (lt2 i)
  rw [(d.nf _ (lt2 _)).1, Nat.div_add_mod, if_neg l] at t
  rw [b] at u t
  rw [d.nums.1] at u t a
  have y := X.nc.full (v _ (by simp)).1 a (X.s1.name (v _ (by simp)).2 u (by simp) t)
  rw [InW.yc, if_pos hr] at y
  exact yc_ne (by omega) (by omega) y
theorem shows {i o} (h : i / 2 < ((e.y.f.n + 1) / 2)) (ho : o ∈ cl) (fit : o.Fits) :
    ((e.inp i).cw c = wd (o.cm c) 0 ↔ e.y.f.Shows c i o) ∧ (e.y.f.Shows c i o → ¬ ch.Live c o) := by
  refine ⟨⟨fun u => ?_, fun u => ?_⟩, fun u => ?_⟩
  · unfold InW.cw at u
    split_ifs at u with hr
    · have hi := X.real_lt he h hr
      have := (X.tie0 he hi).2.2
      rw [InW.yc, if_pos hr] at this
      exact note_eq X.nc (X.has he hi hr) (X.claim ho fit) (wd_inj (by omega) (by omega) u).1 ▸ ⟨hi, _, (X.ixs he).trans (by omega), .inl this⟩
    · exact absurd u.symm (wd_ne (by omega))
  · obtain ⟨r, rfl⟩ := X.names_name he ho fit u
    exact if_pos r
  · obtain ⟨r, rfl⟩ := X.names_name he ho fit u
    exact X.not_live he u.1 r
include R
theorem linkPrev {g} (hg : g < ((e.y.f.n + 1) / 2)) : (s g).acc' = (s (prev e.y.f.n g)).acc ∧ (s g).rem' = (s (prev e.y.f.n g)).rem ∧ (e.w g).kd = (e.w (prev e.y.f.n g)).kd := by
  have hp := prev_lt hg
  have r := X.rel e he g hg; have r' := X.rel e he _ hp
  have d := X.der e he g hg; have d' := X.der e he _ hp
  have t := (X.tie e he g hg).a'; have t' := (X.tie e he _ hp).a
  have a := X.s1.name t.1 t'.1 (by rw [r.B.2.2, r'.B.2.1, H_len, H_len]) (t.2.symm.trans ((Option.some.inj (d.a.2.symm.trans d'.a.1)).trans t'.2))
  rw [r.B.2.2, r'.B.2.1] at a
  have l := r.len; have l' := r'.len
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at l l'
  obtain ⟨x, y⟩ := (two_inj (X.num he hg (by rw [d.nums.2.2.1, d.nums.2.2.2.1]; exact hp)) (X.num he hp (d'.nums.2.2.2.1.trans_lt hp))
    (X.nc.full (r.B.1 (Wit.Bc' ..) (by simp)) (r'.B.1 (Wit.Bc ..) (by simp)) a)).2 (by simp; omega) (by simp; omega)
  have u := (R g hg).u; have u' := (R _ hp).u; have D := (R g hg).Dp
  obtain ⟨p, q⟩ := List.append_inj (List.append_cancel_right (u.1.2.symm.trans ((List.append_inj' x (by omega)).2.trans u'.1.1))) (by simp)
  exact ⟨le_inj (by omega) (by omega) p, le_inj (by omega) (by omega) q, two_snd (by omega) (by omega)
    (X.nc.full D.2.1 (r'.B.1 (Wit.D3 ..) (by simp)) (D.2.2.symm.trans y)) D.1.le (by simp) (by omega)⟩
theorem one_kd : ∀ g < ((e.y.f.n + 1) / 2), (e.w g).kd = (e.w 0).kd
  | 0, _ => rfl
  | g + 1, hg => (X.linkPrev he R hg).2.2.trans (one_kd g (by omega))
theorem count : ∀ g < ((e.y.f.n + 1) / 2), ∃ S : Finset ℕ, (∀ p ∈ S, (s g).acc.testBit p = true ∧ ∃ i ≤ g, (s i).on = true ∧ (s i).ps = p) ∧ (s g).rem = (s 0).tm / 2 ^ S.card := by
  intro g hg
  have r := R g hg
  have z := (X.der e he g hg).nums.2.2.2.1
  obtain ⟨S, a, b⟩ : ∃ S : Finset ℕ, (∀ p ∈ S, (e.st g).g ≠ 0 ∧ (s g).acc'.testBit p = true ∧ ∃ i ≤ g, (s i).on = true ∧ (s i).ps = p) ∧
      (if (e.st g).g = 0 then (s g).tm else (s g).rem') = (s 0).tm / 2 ^ S.card := by
    cases g with
    | zero => exact ⟨∅, by simp, by simp [z]⟩
    | succ g =>
      obtain ⟨S, a, b⟩ := count g (by omega)
      obtain ⟨x, y, -⟩ := X.linkPrev he R hg
      exact ⟨S, fun p m => ⟨by omega, x ▸ (a p m).1, (a p m).2.imp fun _ u => ⟨u.1.trans (Nat.le_succ _), u.2⟩⟩, (if_neg (by omega)).trans (y.trans b)⟩
  have a' := fun p m => And.intro (r.acc (a p m).1 p (a p m).2.1) (a p m).2.2
  have rm := r.rem
  rw [b] at rm
  cases o : (s g).on
  · exact ⟨S, a', by simpa [o] using rm⟩
  · obtain ⟨-, -, n, y, -⟩ := r.on o
    refine ⟨insert (s g).ps S, fun p m => (Finset.mem_insert.1 m).elim (fun u => u ▸ ⟨y, g, le_rfl, o, rfl⟩) (a' p), ?_⟩
    rw [Finset.card_insert_of_notMem fun m => by simpa [n (a _ m).1] using (a _ m).2.1, rm, if_pos o, Nat.div_div_eq_div_mul, pow_succ]
/-- A ring on the account's word has a seat at a place that is not listed, on that place's key. -/
theorem seat {a : Acct} (f : a.Fits) (k : ∀ p < 16, ∀ d < 4, ∀ z ∈ a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p, Kn z)
    {i} (hi : i < e.y.f.n) (hr : e.real i) (ak : (e.op i).ak = H a.akc) (D : List ℕ) (l : D.length < a.t) :
    ∃ g < ((e.y.f.n + 1) / 2), (s g).on = true ∧ (s g).ps ∉ D ∧ a.pl (s g).ps ≠ .pad ∧ ∀ Y r, a.pl (s g).ps = .key Y r → (s g).Y = Y := by
  have k0 := k 0 (by omega) 0 (by omega)
  have ln := fun g hg => (X.rel e he g hg).len.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at ln
  obtain ⟨b, u, v⟩ := (R _ (half hi)).ak _ (lt2 i) hr
  have kd := two_snd (by omega) (by omega) (X.nc.full u (k0 a.akc (.head _)) (v.symm.trans ak)) (by omega) (by rw [f.2.2.1]; omega)
    (by rw [H_len]; exact (ln _ (half hi)).2.2.2.2.2.1)
  have t16 : 2 ^ a.t ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos f.1
  have po : ∀ g < ((e.y.f.n + 1) / 2), (s g).tm = 2 ^ a.t - 1 ∧ (s g).rt = a.node 4 0 := fun g hg => by
    obtain ⟨x, y, z, w⟩ := (R g hg).po
    have := (R g hg).u.2
    obtain ⟨p, q⟩ := two_inj (by omega) (by omega) (X.nc.full z (k0 a.po (.tail _ (.head _)))
      (w.symm.trans ((X.one_kd he R g hg).trans ((X.one_kd he R _ (half hi)).symm.trans kd))))
    exact ⟨by omega, (q (x.trans (H_len _).symm) (y.trans f.2.1.symm)).1⟩
  have z : 0 < ((e.y.f.n + 1) / 2) := by omega
  obtain ⟨S, m, b⟩ := X.count he R _ (prev_lt z)
  rw [← (X.linkPrev he R z).2.1, (R 0 z).close (X.der e he 0 z).nums.2.2.2.1, (po 0 z).1] at b
  have : a.t ≤ S.card := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).mp (by
    have := (Nat.div_eq_zero_iff_lt (by positivity)).mp b.symm; omega)
  obtain ⟨p, m1, m2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := D.toFinset) (t := S) (D.toFinset_card_le.trans_lt (by omega))
  obtain ⟨-, g, hg, on, rfl⟩ := m p m1
  replace hg := hg.trans_lt (prev_lt z)
  obtain ⟨-, p16, -, -, ⟨y1, y2, y3, y4⟩, cb, -⟩ := (R g hg).on on
  have y := descendAt X.nc f p16 (fun j u d v => k j u d v _ (.tail _ (.tail _ (.head _)))) 4 le_rfl (by
    rwa [Nat.div_eq_of_lt (by omega), ← (po g hg).2])
  have kp := fun z m => k _ p16 0 (by omega) z (.tail _ (.tail _ (.tail _ m)))
  refine ⟨g, hg, on, fun x => m2 (List.mem_toFinset.2 x), fun x => ?_, fun Y r x => ?_⟩ <;> rw [Acct.node, x] at y <;> rw [x] at kp
  · exact absurd (two_inj (by omega) (by omega) (X.nc.full y4 (kp _ (.head _)) y)).1.1 (by omega)
  · have w := (f.2.2.2 _ p16).2 Y r x
    exact List.append_cancel_left ((frame_inj (by omega) (by omega) (X.nc.full y3 (kp _ (.tail _ (.head _)))
      ((two_inj (by omega) (by omega) (X.nc.full y4 (kp _ (.head _)) y)).2 (by simp) (by omega)).1)).2 (by simp; omega))
/-- An opening of a_g is the witness's. -/
theorem plan {q : Plan} (f : q.Fits) (k : ∀ z ∈ q.calls, Kn z ∧ K1 z) {g} (hg : g < ((e.y.f.n + 1) / 2)) (ea : e.y.f.as[g]? = name (H q.B)) :
    q.n = e.y.f.n ∧ q.g = g ∧ q.id = (e.st g).id ∧ (e.st g).l ≤ q.lmax ∧ (g = 0 → e.y.f.fee ≤ q.cap ∧ e.y.f.fee ≤ q.w ∧
      e.y.f.cms[0]? = (H (cmc c q.ow ((H (e.y.f.alc 0)).take 32) 0 (q.w - e.y.f.fee))).take 62) ∧ ∀ j < 2, (if j = 0 then q.c0 else q.c1) = ((e.w g).ins j).cw c := by
  have r := X.rel e he g hg; have d := X.der e he g hg; have t := (X.tie e he g hg).a; have r2 := R g hg
  have l := r.len.1; have k' := r.B.1; have o := r.outs 0 two_pos; have nu := r2.nums; have dn := d.nums; have on := (X.ok he).nums
  obtain ⟨f1, f2⟩ := f
  simp only [Plan.calls, List.map_cons, List.map_nil, List.cons.injEq, List.forall_mem_cons] at l f1 k k'
  have a := X.s1.name k.2.2.2.2.2.2.1.2 t.1 (by rw [r.B.2.1, H_len, H_len]) ((Option.some.inj (ea.symm.trans d.a.1)).trans t.2)
  have b := X.nc.full k.2.2.2.2.2.1.1 k'.2.2.2.2.1 (a.trans r.B.2.1)
  have n := (two_inj (by omega) (by omega) b).1
  have b3 := (two_inj (by omega) (by omega) (X.nc.full k.2.2.2.2.1.1 k'.2.2.2.1
    (two_snd (by omega) (by omega) b (by omega) (by simp; omega) (by simp)))).2 (by simp) (by omega)
  have b2 := (two_inj (by omega) (by omega) (X.nc.full k.2.2.2.1.1 k'.2.2.1 b3.1)).2 (by simp) (by simp; omega)
  have b1 := (two_inj (by omega) (by omega) (X.nc.full k.2.2.1.1 k'.2.1 b2.1)).2 (by simp) (by simp; omega)
  have b0 := (two_inj (by omega) (by omega) (X.nc.full k.2.1.1 k'.1 b1.1)).2 (by simp; omega) (by rw [d.id, idw_len (X.idl he)]; omega)
  obtain ⟨ow, z⟩ := (two_inj (by omega) (by omega) (X.nc.full k.1.1 r2.fe.1 (b0.1.trans r2.fe.2))).2 (by split_ifs; exacts [by omega, by rw [zero_len]; omega]) (by simp)
  obtain ⟨z, z3⟩ := List.append_inj' z (by simp)
  obtain ⟨z1, z2⟩ := List.append_inj' z (by simp)
  have := le_inj (by omega) (by split_ifs at dn <;> omega) z1; have := le_inj (by omega) (by omega) z2; have := le_inj (by omega) (by omega) z3
  refine ⟨by omega, by omega, b0.2, by omega, ?_, fun j u => by interval_cases j; exacts [b1.2, b2.2]⟩
  rintro rfl
  simp only [if_true] at dn
  refine ⟨by omega, by omega, ?_⟩
  rw [X.cms_eq he, List.getElem?_map, List.getElem?_range (by omega), ow, if_pos dn.2.2.2.1, ← d.al, show q.w - e.y.f.fee = (e.w 0).v' 0 by omega]
  rfl
end Ctx
end ByteValidator.ExecLedger
namespace ByteValidator
open ExecLedger
theorem ledgerSeat : LedgerSeat := fun c ch ys tx N Kn K1 Lk App ok v sg fit r pub a b => by
  let P := fun (y : Mined) g (z : Stmt × Ports × Wit) => Derived c z.1 ch y g ∧ Tie K1 z.1 z.2.1 ∧ z.1 ∈ y.st ∧
    ∃ u : Str × Seat, RelSeat c Kn Lk z.1 z.2.1 u.1 z.2.2 u.2 ∧ (z.1.g < z.1.R → App z.1.m z.1.g u.1)
  have G0 : ∀ y ∈ ys, 0 < (y.f.n + 1) / 2 := fun y hy => by have := (v.each _ (v.forms ▸ List.mem_map_of_mem hy)).1.nums; omega
  have : ∀ y ∈ ys, ∃ e : En, e.y = y ∧ ∀ g < (y.f.n + 1) / 2, P y g (e.st g, e.q g, e.w g) := by
    intro y hy
    have : ∀ g, g < (y.f.n + 1) / 2 → ∃ z, P y g z := fun g l => by
      obtain ⟨x, m, d⟩ := v.st y hy g l
      obtain ⟨q, pc, w, s, t, u⟩ := r y hy x (List.mem_of_getElem? m)
      exact ⟨(x, q, w), d, t, List.mem_of_getElem? m, (pc, s), u⟩
    haveI ne : Nonempty (Stmt × Ports × Wit) := (this 0 (G0 y hy)).nonempty
    choose! z hz using this
    exact ⟨⟨y, fun g => (z g).1, fun g => (z g).2.1, fun g => (z g).2.2⟩, rfl, hz⟩
  choose en h1 h2 using this
  have m : (ys.attach.map fun y => en y.1 y.2).map (·.y) = ys := by simp [Function.comp_def, h1]
  have k : ∀ x ∈ ys.attach.map fun y => en y.1 y.2, ∀ g < (x.y.f.n + 1) / 2, P x.y g (x.st g, x.q g, x.w g) :=
    List.forall_mem_map.2 fun y _ => by rw [h1]; exact h2 _ _
  generalize ys.attach.map _ = es at m k
  subst m
  have X : Ctx c ch es N.notes Kn K1 := ⟨ok, v, fun x u g l => (k x u g l).1, fun x u g l => (k x u g l).2.2.2.elim fun _ h => h.1.rel,
    fun x u g l => (k x u g l).2.1, no_of a, no_of b, fun s h => pub s (.chain h)⟩
  have T : ∀ z ∈ tx, ∃ e ∈ es, e.y.f = z.1 ∧ ∃ u : ℕ → Str × Seat, ∀ g < ((e.y.f.n + 1) / 2), ((e.st g).m = z.2.m ∧ (e.st g).id = z.2.id ∧ (e.st g).l = z.1.l) ∧
      RelSeat c Kn Lk (e.st g) (e.q g) (u g).1 (e.w g) (u g).2 ∧ ((e.st g).g < (e.st g).R → App (e.st g).m (e.st g).g (u g).1) := fun z hz => by
    obtain ⟨-, y, hy, f, s⟩ := sg.2 z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    have := fun g l => (k e he g l).2.2.2
    haveI ne : Nonempty (Str × Seat) := (this 0 (G0 _ hy)).nonempty
    choose! u hu using this
    exact ⟨e, he, f, u, fun g l => ⟨s _ (k e he g l).2.2.1, hu g l⟩⟩
  constructor
  · have kn := fun z (hz : z ∈ tx) x m => (pub x (.signed (List.mem_append_right _ (List.mem_map_of_mem hz)) m)).2
    rintro (n | ⟨z, hz, (n | n) | ⟨s, hs, e, n⟩ | ⟨q, hq, g, ea, n⟩⟩)
    · refine n (List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j u w l e => l.ne ?_))
      have ln : tx.length = es.length := by simpa using congrArg List.length sg.1
      have at' : ∀ i (u : i < tx.length), tx[i].2.as = (es[i]'(ln ▸ u)).y.f.as := fun i u => (sg.2 _ (List.getElem_mem u)).1.2.1.trans
        (congrArg Form.as (by simpa [u, ln ▸ u] using congrArg (·[i]?) sg.1))
      have := signed_eq X.s1 (sg.2 _ (List.getElem_mem u)).1.1 (sg.2 _ (List.getElem_mem w)).1.1 (kn _ (List.getElem_mem u)) (kn _ (List.getElem_mem w)) e
      exact Fin.mk.inj (X.plan_once (k := ⟨i, ln ▸ u⟩) (k' := ⟨j, ln ▸ w⟩) (X.once_of (X.differ ch.len)) (X.valid.each _ (X.fm (Ctx.mem _))).2.le (X.valid.each _ (X.fm (Ctx.mem _))).2.le
        ((at' i u).symm.trans (this ▸ at' j w)))
    · exact (sg.2 z hz).1.2.2 n
    · obtain ⟨e, he, f, -⟩ := T z hz
      exact n.not_gt (f ▸ (X.ok he).time.2.1)
    · exact n (signed_eq X.s1 (fit.2.1 s hs) (sg.2 z hz).1.1 (fun x m => (pub x (.signed (List.mem_append_left _ hs) m)).2) (kn z hz) e)
    · obtain ⟨e, he, f, u, hu⟩ := T z hz
      rw [← f] at ea n hu
      have hg : g < ((e.y.f.n + 1) / 2) := (X.ok he).len.1 ▸ (List.getElem?_eq_some_iff.1 ea).1
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := X.plan he (fun g l => (hu g l).2.1) (fit.2.2.1 q hq) (fun x m => pub x (.plan hq m)) hg ea
      refine n ⟨a1, a2, a3.trans (hu g hg).1.2.1, (hu g hg).1.2.2 ▸ a4, a5, fun o ho j l => ?_⟩
      have := X.shows he (i := 2 * g + j) (by omega) ho (fit.1 o ho)
      rwa [En.inp, show (2 * g + j) / 2 = g by omega, show (2 * g + j) % 2 = j by omega, ← a6 j l] at this
  · rintro Clean ⟨ac, ha, o, ho, ak, z, hz, i, sh, D, l, h⟩
    obtain ⟨e, he, f, u, hu⟩ := T z hz
    rw [← f] at sh
    obtain ⟨hr, rfl⟩ := X.names_name he ho (fit.1 o ho) sh
    obtain ⟨g, hg, on, n1, n2, n3⟩ := X.seat he (fun g l => (hu g l).2.1) (fit.2.2.2 ac ha) (fun p x d y s m => (pub s (.acct ha x y m)).1) sh.1 hr ak D l
    obtain ⟨lt, p16, -, -, y, -, lk⟩ := (hu g hg).2.1.on on
    obtain ⟨Y, r, x, cl⟩ := ((h _ p16).resolve_left n1).resolve_left n2
    exact ⟨_, _, _, _, _, (n3 Y r x).symm ▸ (hu g hg).1.1.symm ▸ cl, (hu g hg).2.2 lt, lk.1, y.1, lk.2⟩
theorem signsB_ok {c} : ∀ {ys tx}, signsB c ys tx = true → Signs c ys tx
  | [], [], _ => ⟨rfl, nofun⟩
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | y :: ys, z :: tx, h => by
    simp only [signsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨congrArg₂ _ h.1.1.2.symm (signsB_ok h.2).1, List.forall_mem_cons.2 ⟨⟨h.1.1.1, y, .head _, h.1.1.2, h.1.2⟩,
      fun u m => ((signsB_ok h.2).2 u m).imp_right (.imp fun _ x => ⟨.tail _ x.1, x.2⟩)⟩⟩
theorem txOk_ok {c bs ys} (h : txOk c bs ys = true) : ∃ tx ∈ txs c bs, Signs c ys tx :=
  (Option.any_eq_true _ _).1 h |>.imp fun _ x => ⟨x.1, signsB_ok x.2⟩
end ByteValidator
#print axioms ByteValidator.ledgerSeat
#print axioms ByteValidator.txOk_ok
