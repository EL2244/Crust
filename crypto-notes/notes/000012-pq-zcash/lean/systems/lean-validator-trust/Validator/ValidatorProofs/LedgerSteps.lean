import Validator.ValidatorProofs.LedgerBytes
/-! The ledger's proof steps on bytes: leaves, values, gaps, rings, balance, names, one spend a note. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
theorem half {n i : ℕ} (h : i < n) : i / 2 < (n + 1) / 2 := by omega
theorem prev_lt {n g : ℕ} (h : g < (n + 1) / 2) : prev n g < (n + 1) / 2 := by unfold prev; split_ifs <;> omega
theorem lt2 (i : ℕ) : i % 2 < 2 := Nat.mod_lt _ two_pos
structure En where
  y : Mined
  st : ℕ → Stmt
  q : ℕ → Ports
  w : ℕ → Wit
variable (c : Cfg)
namespace En
variable (e : En)
abbrev inp (i : ℕ) : InW := (e.w (i / 2)).ins (i % 2)
abbrev real (i : ℕ) : Prop := (e.inp i).real = true
abbrev op (i : ℕ) : Note := (e.inp i).o
def vin (i : ℕ) : ℕ := (e.op i).v
def vout (i : ℕ) : ℕ := (e.w (i / 2)).v' (i % 2)
def call (i : ℕ) : Str := (e.w (i / 2)).out c (e.st (i / 2)) (i % 2)
abbrev out (i : ℕ) : Str := (H (e.call c i)).take 62
def slot (i : ℕ) : Slot := ⟨e.y.f.t, c.ix e.y.f.l, e.y.f.nf[i]?, e.y.f.nf[e.y.f.n + i]?⟩
end En
abbrev Mk (es : List En) := (Fin es.length × ℕ) ⊕ Mint
namespace Mk
variable {es : List En}
def ok (ch : Chain) : Mk es → Prop := Sum.elim (fun z => z.2 < es[z.1].y.f.n) (· ∈ ch.mints)
def t : Mk es → ℕ := Sum.elim (fun z => es[z.1].y.f.t) (·.t + c.delay)
def call : Mk es → Str := Sum.elim (fun z => es[z.1].call c z.2) (·.call c)
def v : Mk es → ℕ := Sum.elim (fun z => es[z.1].vout z.2) (·.v)
abbrev cm (μ : Mk es) : Str := (H (μ.call c)).take 62
end Mk
structure Ctx (ch : Chain) (es : List En) (cl : List Note) (Kn K1 : Str → Prop) : Prop where
  cfg : c.Ok
  valid : Valid c ch (es.map (·.y))
  der : ∀ e ∈ es, ∀ g < ((e.y.f.n + 1) / 2), Derived c (e.st g) ch e.y g
  rel : ∀ e ∈ es, ∀ g < ((e.y.f.n + 1) / 2), Rel c Kn (e.st g) (e.q g) (e.w g)
  tie : ∀ e ∈ es, ∀ g < ((e.y.f.n + 1) / 2), Tie K1 (e.st g) (e.q g)
  nc : No (·.take 62) Kn
  s1 : No nmf K1
  pub : ∀ s, ch.Pub c cl s → Kn s ∧ K1 s
namespace Ctx
variable {c} {ch : Chain} {es : List En} {cl Kn K1} (X : Ctx c ch es cl Kn K1) {e e' : En}
theorem index (he : e ∈ es) : ∃ k : Fin es.length, es[k] = e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact ⟨⟨k, hk⟩, rfl⟩
theorem mem (k : Fin es.length) : es[k] ∈ es := List.getElem_mem k.2
include X
theorem forms : ch.forms = es.map (·.y.f) := X.valid.forms.trans List.map_map
theorem fm (he : e ∈ es) : e.y.f ∈ ch.forms := X.forms ▸ List.mem_map_of_mem he
theorem ok (he : e ∈ es) : e.y.f.Ok c := (X.valid.each _ (X.fm he)).1
theorem ixs (he : e ∈ es) : c.ix e.y.f.l < 1023 := (ix_le (X.ok he).time.1).trans_lt (X.ok he).time.2.2
theorem has (he : e ∈ es) {i} (hi : i < e.y.f.n) (hr : e.real i) : Has c Kn (e.op i) :=
  let r := (X.rel e he _ (half hi)).real _ (lt2 i) hr; ⟨r.1, r.2.1⟩
theorem vlt (he : e ∈ es) {g} (hg : g < ((e.y.f.n + 1) / 2)) {j} (hj : j < 2) : ((e.w g).ins j).o.v < 2 ^ 51 := by
  cases h : ((e.w g).ins j).real
  · rw [((X.rel e he g hg).dummy j hj h).1]; omega
  · exact ((X.rel e he g hg).real j hj h).1.2.2.2.2.2
theorem cm_eq (he : e ∈ es) {i} (hi : i / 2 < ((e.y.f.n + 1) / 2)) : e.y.f.cms.getD i ((H (cmc c [] (e.st (i / 2)).al 1 0)).take 62) = e.out c i := by
  have := ((X.der e he _ hi).cm _ (lt2 i)).symm.trans ((X.rel e he _ hi).outs _ (lt2 i)).2.2.2
  rwa [Nat.div_add_mod] at this
theorem cms_eq (he : e ∈ es) : e.y.f.cms = (List.range e.y.f.n).map (e.out c) := by
  have l : e.y.f.cms.length = e.y.f.n := (X.ok he).len.2.1
  refine List.ext_getElem (by simpa using l) fun i a _ => ?_
  rw [List.getElem_map, List.getElem_range, ← X.cm_eq he (half (l ▸ a)), List.getD_eq_getElem _ _ a]
/-- The name shown for era f comes from a known call. -/
def Dated (c : Cfg) (Kn K1 : Str → Prop) (u : InW) (f : ℕ) (z : Option Str) : Prop :=
  Kn (u.yc c f) ∧ K1 (two 12 0 (H (u.yc c f)) []) ∧ z = some (name (H (u.yc c f)))
theorem tie0 (he : e ∈ es) {i} (hi : i < e.y.f.n) : Dated c Kn K1 (e.inp i) (c.ix e.y.f.l) e.y.f.nf[i]? := by
  have d := X.der e he _ (half hi)
  obtain ⟨a, b⟩ := (X.rel e he _ (half hi)).y0 _ (lt2 i)
  obtain ⟨u, v⟩ := (X.tie e he _ (half hi)).n0 _ (lt2 i)
  have l : i < e.y.f.nf.length := by rw [(X.ok he).len.2.2]; split_ifs <;> omega
  rw [(d.nf _ (lt2 i)).1, Nat.div_add_mod, if_pos hi, List.getD_eq_getElem _ _ l] at v
  rw [b, d.nums.1] at u v
  exact ⟨d.nums.1 ▸ a, u, v ▸ List.getElem?_eq_getElem l⟩
theorem tie1 (he : e ∈ es) (hp : c.pb e.y.f.l = true) {i} (hi : i < e.y.f.n) : Dated c Kn K1 (e.inp i) (c.ix e.y.f.l + 1) e.y.f.nf[e.y.f.n + i]? := by
  have d := X.der e he _ (half hi)
  have p : (e.st (i / 2)).p = 1 := by rw [d.nums.2.1, hp]; rfl
  obtain ⟨a, b⟩ := (X.rel e he _ (half hi)).y1 p _ (lt2 i)
  obtain ⟨u, v⟩ := (X.tie e he _ (half hi)).n1 p _ (lt2 i)
  have l := (d.nf _ (lt2 i)).2 p
  rw [Nat.div_add_mod] at l
  rw [b, d.nums.1] at u v
  exact ⟨d.nums.1 ▸ a, u, v ▸ l hi⟩
theorem dated (he : e ∈ es) {i} (hi : i < e.y.f.n) : Dated c Kn K1 (e.inp i) (c.era e.y.f.t) ((e.slot c i).filed c) ∧
    (e.y.f.filed c)[i]? = (e.slot c i).filed c := by
  rw [Form.filed, List.getElem?_take_of_lt hi, List.getElem?_drop, Slot.filed, En.slot]
  dsimp only
  rcases era_window X.cfg (X.ok he).time.1 (X.ok he).time.2.1 with h | h
  · rw [if_pos h, h, Nat.sub_self, Nat.zero_mul, Nat.zero_add]; exact ⟨X.tie0 he hi, rfl⟩
  · rw [if_neg (show ¬ c.era e.y.f.t = c.ix e.y.f.l by omega), h.2, Nat.add_sub_cancel_left, Nat.one_mul]; exact ⟨X.tie1 he h.1 hi, rfl⟩
theorem file_len {f} : ∀ z ∈ ch.file c f, z.length = 32 := fun z h => by
  obtain ⟨x, m, h⟩ := List.mem_flatMap.1 h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (X.forms ▸ (List.mem_filter.1 m).1)
  obtain ⟨i, a⟩ := List.getElem?_of_mem h
  have hi : i < e.y.f.n := (List.getElem?_eq_some_iff.1 a).1.trans_le (List.length_take_le _ _)
  rw [Option.some.inj (a.symm.trans ((X.dated he hi).2.trans (X.dated he hi).1.2.2)), name_len]
theorem files (he : e ∈ es) {i} (hi : i < e.y.f.n) (hr : e.real i) : (e.slot c i).filed c = some ((e.op i).nf c (c.era e.y.f.t)) ∧
    (e.op i).nf c (c.era e.y.f.t) ∈ ch.file c (c.era e.y.f.t) := by
  obtain ⟨⟨-, -, a⟩, b⟩ := X.dated he hi
  rw [InW.yc, if_pos hr] at a
  exact ⟨a, List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨X.fm he, decide_eq_true rfl⟩, List.mem_of_getElem? (b.trans a)⟩⟩
theorem mkMem {μ : Mk es} (h : μ.ok ch) : Kn (μ.call c) ∧ μ.v < 2 ^ 51 := by
  rcases μ with z | m
  · have := (X.rel _ (mem z.1) _ (half h)).outs _ (lt2 z.2)
    exact ⟨this.2.2.1, this.2.1⟩
  · have := X.valid.mints m h
    exact ⟨(X.pub _ (.mint h (.tail _ (.head _)))).1, this.2.2.1⟩
theorem maker {t y} (h : y ∈ ch.born c t) : ∃ μ : Mk es, μ.ok ch ∧ μ.t c = t ∧ μ.cm c = y := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨m, hm, e'⟩ := List.mem_map.mp h
    exact ⟨.inr m, (List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2, e'⟩
  · obtain ⟨y, hy, h1⟩ := List.mem_flatMap.mp h
    have := of_decide_eq_true (List.mem_filter.mp hy).2
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp (X.forms ▸ (List.mem_filter.mp hy).1)
    obtain ⟨k, ek⟩ := index hz
    rw [← ez, ← ek] at h1 this
    rw [X.cms_eq (mem k)] at h1
    obtain ⟨j, hj, e'⟩ := List.mem_map.mp h1
    exact ⟨.inl (k, j), List.mem_range.mp hj, this, e'⟩
omit X in
theorem leaf_cases (l p) : ch.leaf c l p = zero 64 ∨ ∃ t < l, ∃ y ∈ ch.born c t, ch.leaf c l p = wd y (c.era t) := by
  unfold Chain.leaf
  cases h : ((ch.born c (p / 2 ^ 15))[p % 2 ^ 15]?).filter fun _ => p / 2 ^ 15 < l with
  | none => exact .inl rfl
  | some y => have := Option.filter_eq_some_iff.1 h; exact .inr ⟨_, of_decide_eq_true this.2, y, List.mem_of_getElem? this.1, rfl⟩
theorem leaf (he : e ∈ es) {i} (hi : i < e.y.f.n) (hr : e.real i) :
    ∃ μ : Mk es, μ.ok ch ∧ μ.t c < e.y.f.l ∧ c.era (μ.t c) = (e.inp i).b ∧ μ.cm c = (e.op i).cm c := by
  obtain ⟨-, -, a, b, -⟩ := (X.rel e he _ (half hi)).real _ (lt2 i) hr
  rw [(X.der e he _ (half hi)).rt] at b
  obtain ⟨q, h⟩ := descend X.nc (by omega) (fun p => (leaf_cases (c := c) (ch := ch) e.y.f.l p).elim (fun x => by rw [x, zero_len]) fun ⟨_, _, _, m, x⟩ => by
    obtain ⟨μ, -, -, rfl⟩ := X.maker m; simp [x]) 40 0 (by omega) (fun d l p => (X.pub _ (.tree (X.fm he) l)).1) b
  obtain x | ⟨t, lt, y, m, x⟩ := leaf_cases (c := c) (ch := ch) e.y.f.l q
  · exact absurd (h.trans x) (wd_ne a)
  · obtain ⟨μ, u, rfl, rfl⟩ := X.maker m
    have := (X.ok he).time
    have := era_mono (c := c) (lt.le.trans this.1)
    have := wd_inj a (by omega) (h.trans x)
    exact ⟨μ, u, lt, this.2.symm, this.1.symm⟩
theorem value {μ : Mk es} (h : μ.ok ch) {o : Note} (ho : Has c Kn o) (e : μ.cm c = o.cm c) : μ.v = o.v := by
  have := X.nc (X.mkMem h).1 (ho.2 (o.call c) (by simp)) e
  have v := (X.mkMem h).2
  rcases μ with z | m <;> exact (cmc_inj v ho.1.2.2.2.2.2 this).1
theorem gap (he : e ∈ es) {i} (hi : i < e.y.f.n) (hr : e.real i) {f} (h0 : (e.inp i).b ≤ f) (h1 : f < c.ix e.y.f.l) :
    (e.op i).nf c f ∉ ch.file c f := by
  have d := X.der e he _ (half hi)
  exact absent X.nc (fun s h => (X.pub s h).1) X.file_len (d.recs f (d.nums.1 ▸ h1))
    (((X.rel e he _ (half hi)).real _ (lt2 i) hr).2.2.2.2 f h0 (d.nums.1 ▸ h1))
theorem num (he : e ∈ es) {g g'} (hg : g < ((e.y.f.n + 1) / 2)) (hg' : g' < ((e.y.f.n + 1) / 2)) : 13 < 32 ∧ (e.st g).n + 4096 * g' < 2 ^ 51 := by
  have := (X.ok he).nums; rw [(X.der e he g hg).nums.2.2.1]; omega
omit X in
theorem sm_eq {th u th' u' : Str} {s s'} (l : th.length = th'.length) (l' : u.length = u'.length) (h : s < 2 ^ 64) (h' : s' < 2 ^ 64)
    (e : th ++ le 8 s ++ u = th' ++ le 8 s' ++ u') : s = s' := le_inj h h' (List.append_inj (List.append_inj' e l').1 l).2
theorem link (he : e ∈ es) {g} (hg : g < ((e.y.f.n + 1) / 2)) : (e.w g).sm' = (e.w (prev e.y.f.n g)).sm := by
  have hp := prev_lt hg
  have r := X.rel e he g hg; have r' := X.rel e he _ hp
  have d := X.der e he g hg; have d' := X.der e he _ hp
  have t := (X.tie e he g hg).a'; have t' := (X.tie e he _ hp).a
  have a := X.s1.name t.1 t'.1 (by rw [r.B.2.2, r'.B.2.1, H_len, H_len]) (t.2.symm.trans ((Option.some.inj (d.a.2.symm.trans d'.a.1)).trans t'.2))
  rw [r.B.2.2, r'.B.2.1] at a
  have l := r.len; have l' := r'.len
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at l l'
  exact sm_eq (by omega) (by omega) l.2.2 l'.2.1 ((two_inj (X.num he hg (by rw [d.nums.2.2.1, d.nums.2.2.2.1]; exact hp)) (X.num he hp (d'.nums.2.2.2.1.trans_lt hp))
    (X.nc.full (r.B.1 (Wit.Bc' ..) (by simp)) (r'.B.1 (Wit.Bc ..) (by simp)) a)).2 (by simp; omega) (by simp; omega)).1
omit X in
@[simp] theorem cw_len (u : InW) : (u.cw c).length = 64 := by unfold InW.cw; split_ifs <;> simp
theorem idl (he : e ∈ es) : ∀ i ∈ e.y.ids, i.length = 38 := (X.valid.ids _ (List.mem_map_of_mem he)).1
theorem same_a (he : e ∈ es) (he' : e' ∈ es) (ea : e.y.f.as = e'.y.f.as) {g} (hg : g < ((e.y.f.n + 1) / 2)) : e.y.f.n = e'.y.f.n ∧ idw e.y.ids = idw e'.y.ids ∧
    ∀ j < 2, ((e.w g).ins j).cw c = ((e'.w g).ins j).cw c := by
  have hg' : g < ((e'.y.f.n + 1) / 2) := hg.trans_eq ((X.ok he).len.1.symm.trans (ea ▸ (X.ok he').len.1))
  have r := X.rel e he g hg; have r' := X.rel e' he' g hg'
  have d := X.der e he g hg; have d' := X.der e' he' g hg'
  have t := (X.tie e he g hg).a; have t' := (X.tie e' he' g hg').a
  have a := X.s1.name t.1 t'.1 (by rw [r.B.2.1, r'.B.2.1, H_len, H_len]) (t.2.symm.trans ((Option.some.inj (d.a.1.symm.trans (ea ▸ d'.a.1))).trans t'.2))
  rw [r.B.2.1, r'.B.2.1] at a
  have l := r.len.1; have l' := r'.len.1
  have k := r.B.1; have k' := r'.B.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, List.forall_mem_cons] at l l' k k'
  obtain ⟨n, b⟩ := two_inj (X.num he hg (d.nums.2.2.2.1.trans_lt hg)) (X.num he' hg' (d'.nums.2.2.2.1.trans_lt hg')) (X.nc.full k.2.2.2.2.1 k'.2.2.2.2.1 a)
  have b3 := (two_inj (by omega) (by omega) (X.nc.full k.2.2.2.1 k'.2.2.2.1 (b (by simp; omega) (by simp)).2)).2 (by simp) (by omega)
  have b2 := (two_inj (by omega) (by omega) (X.nc.full k.2.2.1 k'.2.2.1 b3.1)).2 (by simp) (by simp)
  have b1 := (two_inj (by omega) (by omega) (X.nc.full k.2.1 k'.2.1 b2.1)).2 (by simp) (by simp)
  have b0 := (two_inj (by omega) (by omega) (X.nc.full k.1 k'.1 b1.1)).2 (by omega) (by rw [d.id, d'.id, idw_len (X.idl he), idw_len (X.idl he')])
  have := d.nums; have := d'.nums
  exact ⟨by omega, d.id.symm.trans (b0.2.trans d'.id), fun j l => by interval_cases j; exacts [b1.2, b2.2]⟩
theorem off (he : e ∈ es) (h : e.y.f.n / 2 < ((e.y.f.n + 1) / 2)) : e.vin e.y.f.n = 0 ∧ e.vout e.y.f.n = 0 := by
  have r := X.rel e he _ h
  have d := X.der e he _ h
  have v := fun s m => X.pub s (.form (X.fm he) le_rfl m)
  have := X.ixs he
  constructor
  · obtain ⟨a, b⟩ := r.y0 _ (lt2 e.y.f.n)
    obtain ⟨u, t⟩ := (X.tie e he _ h).n0 _ (lt2 e.y.f.n)
    rw [(d.nf _ (lt2 _)).1, Nat.div_add_mod, if_neg (lt_irrefl _)] at t
    rw [b] at u t
    rw [d.nums.1] at u t a
    have y := X.nc.full (v _ (by simp)).1 a (X.s1.name (v _ (by simp)).2 u (by simp) t)
    refine (r.dummy _ (lt2 e.y.f.n) (eq_false_of_ne_true fun hr => ?_)).1
    rw [InW.yc, if_pos hr] at y
    exact yc_ne (by omega) (by omega) y
  · have t := X.cm_eq he h
    rw [List.getD_eq_default _ _ (X.ok he).len.2.1.le, d.al] at t
    have o := r.outs _ (lt2 e.y.f.n)
    exact (cmc_inj (by omega) o.2.1 (X.nc (v _ (by simp)).1 o.2.2.1 t)).1.symm
theorem balance (he : e ∈ es) : ((∑ i ∈ Finset.range e.y.f.n, e.vin i : ℕ) : ℤ) = (∑ i ∈ Finset.range e.y.f.n, e.vout i : ℕ) + e.y.f.fee + e.y.f.vbal := by
  have o := (X.ok he).nums
  have key : ∀ g < ((e.y.f.n + 1) / 2), ∑ i ∈ Finset.range (2 * g + 2), e.vin i ≤ (g + 1) * 2 ^ 52 ∧
      ∑ i ∈ Finset.range (2 * g + 2), e.vout i ≤ (g + 1) * 2 ^ 52 ∧ (((e.w g).sm : ℤ) - (e.w 0).sm' -
      (∑ i ∈ Finset.range (2 * g + 2), e.vin i : ℕ) + (∑ i ∈ Finset.range (2 * g + 2), e.vout i : ℕ) + e.y.f.fee + e.y.f.vbal) % 2 ^ 64 = 0 := by
    intro g hg
    have st : ∀ g, (2 * g) / 2 = g ∧ (2 * g) % 2 = 0 ∧ (2 * g + 1) / 2 = g ∧ (2 * g + 1) % 2 = 1 := fun g => by omega
    induction g with
    | zero =>
      have r := X.rel e he 0 hg
      have a := r.bal; have b := (X.der e he 0 hg).nums.2.2.2.2; have := X.vlt he hg two_pos; have := X.vlt he hg one_lt_two
      have := (r.outs 0 two_pos).2.1; have := (r.outs 1 one_lt_two).2.1
      simp only [if_true] at b
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, En.vin, En.vout, En.op, En.inp, st 0, mul_zero, zero_add,
        Nat.reduceDiv, Nat.reduceMod]
      omega
    | succ g ih =>
      have r := X.rel e he _ hg
      have a := r.bal; have b := (X.der e he _ hg).nums.2.2.2.2; have := X.vlt he hg two_pos; have := X.vlt he hg one_lt_two
      have := (r.outs 0 two_pos).2.1; have := (r.outs 1 one_lt_two).2.1
      have l := X.link he hg
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      simp only [prev, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at b l
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * (g + 1) + 1),
        Finset.sum_range_succ (n := 2 * (g + 1))]
      rw [show 2 * g + 2 = 2 * (g + 1) from rfl] at i1 i2 i3
      generalize ∑ i ∈ Finset.range (2 * (g + 1)), e.vin i = A at *
      generalize ∑ i ∈ Finset.range (2 * (g + 1)), e.vout i = B at *
      simp only [En.vin, En.vout, En.op, En.inp, st (g + 1)]
      omega
  have n2 : 2 ≤ e.y.f.n := o.2.2.2.1
  have n3 : e.y.f.n < 4096 := o.2.2.2.2
  have g0 : 0 < ((e.y.f.n + 1) / 2) := half (i := 0) (by omega)
  have l := X.link he g0
  obtain ⟨k1, k2, k3⟩ := key (prev e.y.f.n 0) (prev_lt g0)
  have pv : prev e.y.f.n 0 < 2 ^ 11 := by simp only [prev, if_true]; omega
  rw [l] at k3
  rcases Nat.mod_two_eq_zero_or_one e.y.f.n with c | c
  · rw [show 2 * prev e.y.f.n 0 + 2 = e.y.f.n by simp only [prev, if_true]; omega] at k1 k2 k3
    omega
  · obtain ⟨z1, z2⟩ := X.off he (show e.y.f.n / 2 < (e.y.f.n + 1) / 2 by omega)
    rw [show 2 * prev e.y.f.n 0 + 2 = e.y.f.n + 1 by simp only [prev, if_true]; omega] at k1 k2 k3
    simp only [Finset.sum_range_succ, z1, z2] at k1 k2 k3
    omega
end Ctx
end ByteValidator.ExecLedger
