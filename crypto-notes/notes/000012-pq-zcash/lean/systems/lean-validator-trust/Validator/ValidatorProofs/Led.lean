import Validator.ValidatorProofs.LedgerSteps
/-! One spend a note, one leaf a commitment; not Sup, not Dbl. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ExecLedger
theorem nodup_pos {α β : Type} (es : List α) (S : α → List ℕ) (f : α → ℕ → β) (hS : ∀ e, (S e).Nodup)
    (h : ∀ k k' : Fin es.length, ∀ i ∈ S es[k], ∀ i' ∈ S es[k'], f es[k] i = f es[k'] i' → k = k' ∧ i = i') :
    (es.flatMap fun e => (S e).map (f e)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun e he => ?_, List.pairwise_iff_getElem.mpr fun k k' hk hk' lt x hx y hy e => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact (hS _).map_on fun i hi i' hi' e => (h ⟨k, hk⟩ ⟨k, hk⟩ i hi i' hi' e).2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hy
    have := Fin.mk.inj (h ⟨k, hk⟩ ⟨k', hk'⟩ i hi i' hi' e).1
    omega
theorem sum_le_of_sub {α : Type} {l l' : List α} (f : α → ℕ) (nd : l.Nodup) (sub : l ⊆ l') : (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨m, pm, sl⟩ := nd.subperm sub
  rw [← (pm.map f).sum_eq]
  exact (sl.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem sum_filter (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (h : ∀ i ∈ l, p i = false → f i = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    cases hp : p a with
    | false => simp [hp, this, h a List.mem_cons_self hp]
    | true => simp [hp, this]
variable (c : Cfg)
def outsL (es : List En) : List (Str × ℕ) := es.flatMap fun e => (List.range e.y.f.n).map fun j => (e.out c j, e.vout j)
def insL (es : List En) : List (Str × ℕ) :=
  es.flatMap fun e => ((List.range e.y.f.n).filter fun i => (e.inp i).real).map fun i => ((e.op i).cm c, e.vin i)
theorem pool_eq (es : List En) (h : ∀ e ∈ es, (∀ i < e.y.f.n, (e.inp i).real = false → e.vin i = 0) ∧
    ((∑ i ∈ Finset.range e.y.f.n, e.vin i : ℕ) : ℤ) = (∑ i ∈ Finset.range e.y.f.n, e.vout i : ℕ) + e.y.f.fee + e.y.f.vbal) :
    - ((es.map (·.y.f)).map fun x => x.vbal + (x.fee : ℤ)).sum = (((outsL c es).map (·.2)).sum : ℕ) - (((insL c es).map (·.2)).sum : ℕ) := by
  induction es with
  | nil => simp [outsL, insL]
  | cons e es ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨r, b⟩ := h e List.mem_cons_self
    have d := sum_filter (List.range e.y.f.n) (fun i => (e.inp i).real) e.vin fun i hi => r i (List.mem_range.mp hi)
    rw [sum_range] at d
    simp only [outsL, insL, List.map_cons, List.flatMap_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_map, Function.comp_def, Nat.cast_add] at ih ⊢
    rw [show (fun i => e.vin i) = e.vin from rfl, d, sum_range]
    omega
def LeavesDiffer (ch : Chain) (es : List En) (t : ℕ) : Prop :=
  ∀ μ μ' : Mk es, μ.ok ch → μ'.ok ch → μ.t c < t → μ'.t c < t → μ.cm c = μ'.cm c → μ = μ'
def SpentOnce (es : List En) (t : ℕ) : Prop := ∀ k k' : Fin es.length, ∀ i i', es[k].y.f.t ≤ t → es[k'].y.f.t ≤ t →
  i < es[k].y.f.n → i' < es[k'].y.f.n → es[k].real i → es[k'].real i' → (es[k].op i).cm c = (es[k'].op i').cm c → k = k' ∧ i = i'
namespace Ctx
variable {c} {ch : Chain} {es : List En} {cl Kn K1} (X : Ctx c ch es cl Kn K1) {e e' : En}
include X
theorem claim {o} (ho : o ∈ cl) (fit : o.Fits) : Has c Kn o := ⟨fit, fun s m => (X.pub s (.note (f := 0) ho (by omega)
  (List.mem_of_mem_take (i := 4) m))).1⟩
theorem names_name (he : e ∈ es) {i o} (ho : o ∈ cl) (fit : o.Fits) (h : e.y.f.Shows c i o) : e.real i ∧ e.op i = o := by
  obtain ⟨hi, g, hg, h⟩ := h
  have fin : ∀ f z, f < 1024 → Dated c Kn K1 (e.inp i) f z → z = some (o.nf c g) → e.real i ∧ e.op i = o := by
    rintro f z hf ⟨a, b, rfl⟩ u
    have v := fun s m => X.pub s (.note ho hg m)
    have y := X.nc.full a (v _ (by simp)).1 (X.s1.name b (v _ (by simp)).2 (by simp) (Option.some.inj u))
    unfold InW.yc at y
    split_ifs at y with hr
    · exact ⟨hr, note_eq X.nc (X.has he hi hr) (X.claim ho fit) (yc_inj (by omega) (by omega) y)⟩
    · exact absurd y (yc_ne (by omega) (by omega))
  have := X.ixs he
  rcases h with h | h
  · exact fin _ _ (by omega) (X.tie0 he hi) h
  · cases hp : c.pb e.y.f.l with
    | false =>
      have l := (X.ok he).len.2.2
      rw [hp, if_neg nofun] at l
      rw [List.getElem?_eq_none (by omega)] at h; cases h
    | true => exact fin _ _ (by omega) (X.tie1 he hp hi) h
theorem order {k k' : Fin es.length} {i i'} (hi : i < es[k].y.f.n) (hi' : i' < es[k'].y.f.n)
    (lt : k < k' ∨ (k = k' ∧ i < i')) : es[k].y.f.t ≤ es[k'].y.f.t ∧ Passes c (es[k].slot c i) (es[k'].slot c i') := by
  have nm := List.pairwise_flatMap.mp X.valid.names
  have so := X.valid.sorted
  rw [X.forms] at nm so
  rcases lt with lt | ⟨rfl, lt⟩
  · have a := List.pairwise_iff_getElem.mp (List.pairwise_map.mp so) k k' k.2 k'.2 lt
    have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp nm.2) k k' k.2 k'.2 lt
    exact ⟨a, b _ (List.mem_map_of_mem (List.mem_range.mpr hi)) _ (List.mem_map_of_mem (List.mem_range.mpr hi'))⟩
  · have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp
      (nm.1 es[k].y.f (List.mem_map_of_mem (List.getElem_mem k.2)))) i i' (by simpa using hi) (by simpa using hi') lt
    exact ⟨le_rfl, by simpa [En.slot] using b⟩
theorem window {t} (U : LeavesDiffer c ch es t) {k k' : Fin es.length} {i i'} (ht : es[k'].y.f.t ≤ t) (hi : i < es[k].y.f.n)
    (hi' : i' < es[k'].y.f.n) (hr : es[k].real i) (hr' : es[k'].real i') (e : (es[k].op i).cm c = (es[k'].op i').cm c) :
    ¬ (k < k' ∨ (k = k' ∧ i < i')) := by
  intro lt
  obtain ⟨le, ps⟩ := X.order hi hi' lt
  have eo := note_eq X.nc (X.has (mem k) hi hr) (X.has (mem k') hi' hr') e
  obtain ⟨μ, hy, a1, a2, a3⟩ := X.leaf (mem k) hi hr
  obtain ⟨μ', hy', b1, b2, b3⟩ := X.leaf (mem k') hi' hr'
  have s := (X.ok (mem k)).time.1
  have s' := (X.ok (mem k')).time.1
  obtain rfl := U μ μ' hy hy' (by omega) (by omega) (a3.trans (e.trans b3.symm))
  obtain ⟨fl, fm⟩ := X.files (mem k) hi hr
  have e1 : c.era (μ.t c) ≤ c.era es[k].y.f.t := era_mono (by omega)
  have e2 : c.era es[k].y.f.t ≤ c.era es[k'].y.f.t := era_mono le
  by_cases u : c.era es[k].y.f.t < c.ix es[k'].y.f.l
  · exact X.gap (mem k') hi' hr' (by omega) u (eo ▸ fm)
  · by_cases u' : c.era es[k].y.f.t = c.ix es[k'].y.f.l
    · have sh := (X.tie0 (mem k') hi').2.2
      rw [InW.yc, if_pos hr'] at sh
      exact ps.1 ⟨u', by rw [fl, eo, u']; exact sh.symm⟩
    · rcases era_window X.cfg s' (X.ok (mem k')).time.2.1 with h | h
      · omega
      · have u'' : c.era es[k].y.f.t = c.ix es[k'].y.f.l + 1 := by omega
        have sh := (X.tie1 (mem k') h.1 hi').2.2
        rw [InW.yc, if_pos hr'] at sh
        exact ps.2 ⟨u'', by rw [fl, eo, u'']; exact sh.symm⟩
theorem once_of {t} (U : LeavesDiffer c ch es t) : SpentOnce c es t := by
  intro k k' i i' ht ht' hi hi' hr hr' e
  have a := X.window U ht' hi hi' hr hr' e
  have b := X.window U ht hi' hi hr' hr e.symm
  simp only [not_or, not_and, not_lt] at a b
  have : k = k' := le_antisymm b.1 a.1
  exact ⟨this, le_antisymm (b.2 this.symm) (a.2 this)⟩
theorem idle (he : e ∈ es) {i} (hi : i < e.y.f.n) (h : (e.inp i).real = false) : e.vin i = 0 := ((X.rel e he _ (half hi)).dummy _ (lt2 i) h).1
theorem plan_once {t} (O : SpentOnce c es t) {k k' : Fin es.length} (ht : es[k].y.f.t ≤ t) (ht' : es[k'].y.f.t ≤ t)
    (ea : es[k].y.f.as = es[k'].y.f.as) : k = k' := by
  have sm := fun {g} => X.same_a (mem k) (mem k') ea (g := g)
  by_cases hr : ∃ i < es[k].y.f.n, es[k].real i
  · obtain ⟨i, hi, hr⟩ := hr
    have u := (sm (half hi)).2.2 _ (lt2 i)
    rw [InW.cw, InW.cw, if_pos hr] at u
    split_ifs at u with hr'
    · exact (O k k' i i ht ht' hi ((sm (half hi)).1 ▸ hi) hr hr' (wd_inj (by omega) (by omega) u).1).1
    · exact absurd u (wd_ne (by omega))
  · have z : ∑ i ∈ Finset.range es[k].y.f.n, es[k].vin i = 0 := Finset.sum_eq_zero fun i hi =>
      X.idle (mem k) (Finset.mem_range.mp hi) (eq_false_of_ne_true fun u => hr ⟨i, Finset.mem_range.mp hi, u⟩)
    have b := X.balance (mem k)
    have f0 := (X.ok (mem k)).nums
    rw [z] at b
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ((X.valid.ids _ (List.mem_map_of_mem (mem k))).2 (by omega))
    have m1 : d ∈ es[k].y.ids := hd ▸ .head _
    have m2 : d ∈ es[k'].y.ids := idw_inj (X.idl (mem k) d m1) (X.idl (mem k')) (hd ▸ (sm (g := 0) (by omega)).2.1)
    have pw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.pairwise_flatMap.mp
      (X.valid.once K1 (fun _ a _ b => (X.pub _ (.move a b)).2) fun ⟨_, _, a, b, n, e⟩ => n (X.s1 a b e))).2)
    rcases lt_trichotomy k k' with u | u | u
    · exact absurd rfl (pw k k' k.2 k'.2 u d m1 d m2)
    · exact u
    · exact absurd rfl (pw k' k k'.2 k.2 u d m2 d m1)
/-- A leaf's call, with the call that names its maker. -/
theorem mk_call {μ : Mk es} (h : μ.ok ch) : ∃ ow s j, μ.call c = cmc c ow ((H s).take 32) j μ.v ∧ ow.length = 64 ∧ j < 256 ∧ K1 s ∧
    μ.elim (fun z => s = es[z.1].y.f.alc (z.2 / 2) ∧ j = z.2 % 2) fun m => s = m.alc ∧ j = m.i % 256 := by
  rcases μ with z | m
  · have h : z.2 < es[z.1].y.f.n := h
    exact ⟨_, _, _, by rw [← (X.der _ (mem z.1) _ (half h)).al]; rfl, ((X.rel _ (mem z.1) _ (half h)).outs _ (lt2 _)).1, by omega,
      (X.pub _ (.form (g := z.2 / 2) (X.fm (mem z.1)) (by omega) (.tail _ (.head _)))).2, rfl, rfl⟩
  · exact ⟨_, _, _, rfl, (X.valid.mints m h).2.2.2, by omega, (X.pub _ (.mint h (.head _))).2, rfl, rfl⟩
theorem differ (t : ℕ) : LeavesDiffer c ch es t := by
  induction t with
  | zero => intro _ _ _ _ h; omega
  | succ t ih =>
    intro μ μ' h h' ht ht' e
    have u := X.nc (X.mkMem h).1 (X.mkMem h').1 e
    obtain ⟨ow, s, j, a1, a2, a3, a4, a5⟩ := X.mk_call h
    obtain ⟨ow', s', j', b1, b2, b3, b4, b5⟩ := X.mk_call h'
    rw [a1, b1] at u
    obtain ⟨-, u2, rfl⟩ := (cmc_inj (X.mkMem h).2 (X.mkMem h').2 u).2 (by omega) (by simp) a3 b3
    obtain rfl := X.s1.c32 a4 b4 u2
    have fz : ∀ z : Fin es.length × ℕ, z.2 < es[z.1].y.f.n → z.2 < 4096 := fun z hz => hz.trans (X.ok (mem z.1)).nums.2.2.2.2
    have fm := X.valid.mints
    rcases μ with z | m <;> rcases μ' with z' | m' <;> obtain ⟨a5, a6⟩ := a5 <;> obtain ⟨b5, b6⟩ := b5
    · have := fz z h; have := fz z' h'
      obtain ⟨g, a⟩ := bn_inj (by omega) (by omega) (a5.symm.trans b5)
      have o := X.ok (mem z.1); have o' := X.ok (mem z'.1)
      have := o.len.1; have := o'.len.1; have := o.nums; have := o'.nums
      obtain ⟨l, b⟩ := bn_inj (by omega) (by omega) (X.s1.full (X.pub _ (.form (g := 0) (X.fm (mem z.1)) (by omega) (.head _))).2
        (X.pub _ (.form (g := 0) (X.fm (mem z'.1)) (by omega) (.head _))).2 (a (by simp)))
      obtain ⟨x, y⟩ := flat_inj o.as o'.as l
      exact congrArg _ (Prod.ext (X.plan_once (X.once_of ih) (Nat.le_of_lt_succ ht) (Nat.le_of_lt_succ ht') (y (b x))) (by omega))
    · have := fz z h; have := fm m' h'
      have := (bn_inj (by omega) (by omega) (a5.symm.trans b5)).1; omega
    · have := fz z' h'; have := fm m h
      have := (bn_inj (by omega) (by omega) (a5.symm.trans b5)).1; omega
    · have := fm m h; have := fm m' h'
      obtain ⟨g, a⟩ := bn_inj (by omega) (by omega) (a5.symm.trans b5)
      exact congrArg _ (List.inj_on_of_nodup_map X.valid.places h h' (Prod.ext (le_inj (by omega) (by omega) (a (by simp))) (by omega)))
theorem leaves_differ {μ μ' : Mk es} (h : μ.ok ch) (h' : μ'.ok ch) (e : μ.cm c = μ'.cm c) : μ = μ' :=
  X.differ (μ.t c + μ'.t c + 1) μ μ' h h' (by omega) (by omega) e
theorem spent_once {k k' : Fin es.length} {i i'} (hi : i < es[k].y.f.n) (hi' : i' < es[k'].y.f.n) (hr : es[k].real i)
    (hr' : es[k'].real i') (e : (es[k].op i).cm c = (es[k'].op i').cm c) : k = k' ∧ i = i' :=
  X.once_of (X.differ (es[k].y.f.t + es[k'].y.f.t)) k k' i i' (by omega) (by omega) hi hi' hr hr' e
theorem not_live (he : e ∈ es) {i} (hi : i < e.y.f.n) (hr : e.real i) : ¬ ch.Live c (e.op i) := by
  rintro ⟨t, -, h1, h2⟩
  obtain ⟨μ, hy, rfl, a3⟩ := X.maker h1
  obtain ⟨μ', hy', b1, b2, b3⟩ := X.leaf he hi hr
  obtain rfl := X.leaves_differ hy hy' (a3.trans b3.symm)
  have s := (X.ok he).time
  exact h2 (c.era e.y.f.t) (era_mono (by omega)) (by omega) (X.files he hi hr).2
theorem no_sup (fit : ∀ o ∈ cl, o.Fits) : ¬ ch.Sup c cl := by
  rintro ⟨nd, lv, lt⟩
  have hc := fun o ho => X.claim ho (fit o ho)
  have mo : ∀ μ : Mk es, μ.ok ch → μ.t c < ch.len → ∀ o : Note, Has c Kn o → μ.cm c = o.cm c →
      (o.cm c, o.v) ∈ (ch.mints.filter (·.t + c.delay < ch.len)).map (fun m => (m.cm c, m.v)) ++ outsL c es := fun μ h lt o ho e => by
    rw [← e, ← X.value h ho e]
    rcases μ with z | m
    exacts [List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem z.1, List.mem_map.mpr ⟨_, List.mem_range.mpr h, rfl⟩⟩),
      List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨h, decide_eq_true lt⟩, rfl⟩)]
  have mi : ∀ z ∈ insL c es, ∃ e ∈ es, ∃ i < e.y.f.n, e.real i ∧ z = ((e.op i).cm c, (e.op i).v) := by
    intro z hz
    obtain ⟨e, he, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact ⟨e, he, i, List.mem_range.mp h1, h2, rfl⟩
  have le := sum_le_of_sub (l := insL c es ++ cl.map fun o => (o.cm c, o.v))
    (l' := (ch.mints.filter (·.t + c.delay < ch.len)).map (fun m => (m.cm c, m.v)) ++ outsL c es) (·.2)
    (List.nodup_append.mpr ⟨nodup_pos _ _ _ (fun _ => List.nodup_range.filter _) fun k k' i hi i' hi' e =>
        X.spent_once (List.mem_range.mp (List.mem_filter.mp hi).1) (List.mem_range.mp (List.mem_filter.mp hi').1)
          (List.mem_filter.mp hi).2 (List.mem_filter.mp hi').2 (Prod.mk.inj e).1,
      nd.map_on fun o ho o' ho' e => note_eq X.nc (hc o ho) (hc o' ho') (Prod.mk.inj e).1,
      fun a ha b hb e => by
        obtain ⟨x, hx, i, hi, hr, rfl⟩ := mi a ha
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
        exact X.not_live hx hi hr (note_eq X.nc (X.has hx hi hr) (hc o ho) (Prod.mk.inj e).1 ▸ lv o ho)⟩)
    (List.append_subset.mpr ⟨fun z hz => by
        obtain ⟨x, hx, i, hi, hr, rfl⟩ := mi z hz
        obtain ⟨y, hy, lt, -, e⟩ := X.leaf hx hi hr
        exact mo y hy (lt.trans ((X.ok hx).time.1.trans_lt (X.valid.each _ (X.fm hx)).2)) _ (X.has hx hi hr) e,
      fun z hz => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
        obtain ⟨t, lt, h1, -⟩ := lv o ho
        obtain ⟨y, hy, rfl, e⟩ := X.maker h1
        exact mo y hy lt o (hc o ho) e⟩)
  have := pool_eq c es fun e he => ⟨fun i => X.idle he, X.balance he⟩
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def] at le
  rw [Chain.pool, X.forms] at lt
  omega
theorem no_dbl (fit : ∀ o ∈ cl, o.Fits) : ¬ ch.Dbl c cl := by
  have cast : ∀ k : Fin ch.forms.length, ∃ m : Fin es.length, (m : ℕ) = k ∧ ch.forms[k] = es[m].y.f :=
    fun k => ⟨⟨k, by simpa [X.forms] using k.2⟩, rfl, by simp [X.forms]⟩
  rintro (⟨o, ho, k, k', i, i', ne, s, s'⟩ | nd)
  · obtain ⟨m, e1, e2⟩ := cast k
    obtain ⟨m', e1', e2'⟩ := cast k'
    rw [e2] at s; rw [e2'] at s'
    obtain ⟨r, a⟩ := X.names_name (mem m) ho (fit o ho) s
    obtain ⟨r', a'⟩ := X.names_name (mem m') ho (fit o ho) s'
    obtain ⟨rfl, rfl⟩ := X.spent_once s.1 s'.1 r r' (by rw [a, a'])
    exact ne (by rw [Fin.ext (e1.symm.trans e1')])
  · refine nd ?_
    rw [X.forms, List.flatMap_map, List.flatMap_congr fun e he => X.cms_eq he]
    refine List.nodup_append.mpr ⟨(List.Nodup.of_map _ X.valid.places).map_on fun m h m' h' e =>
      Sum.inr.inj (X.leaves_differ (μ := .inr m) (μ' := .inr m') h h' e), nodup_pos _ _ _ (fun _ => List.nodup_range) fun k k' i hi i' hi' e =>
      Prod.mk.inj (Sum.inl.inj (X.leaves_differ (μ := .inl (k, i)) (μ' := .inl (k', i')) (List.mem_range.mp hi) (List.mem_range.mp hi') e)), ?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨m, hm, e1⟩ := List.mem_map.mp ha
    obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k, rfl⟩ := index hx
    obtain ⟨i, hi, e2⟩ := List.mem_map.mp hb
    exact nomatch X.leaves_differ (μ := .inr m) (μ' := .inl (k, i)) hm (List.mem_range.mp hi) (e1.trans e2.symm)
end Ctx
end ByteValidator.ExecLedger
namespace ByteValidator
open ExecLedger
theorem ledger : Ledger := fun c ch ys cl Kn K1 ok v fit r pub a b => by
  have : ∀ y ∈ ys, ∃ e : En, e.y = y ∧ ∀ g < (y.f.n + 1) / 2, Derived c (e.st g) ch y g ∧ Tie K1 (e.st g) (e.q g) ∧ Rel c Kn (e.st g) (e.q g) (e.w g) := by
    intro y hy
    have : ∀ g, g < (y.f.n + 1) / 2 → ∃ z : Stmt × Ports × Wit, Derived c z.1 ch y g ∧ Tie K1 z.1 z.2.1 ∧ Rel c Kn z.1 z.2.1 z.2.2 := fun g l => by
      obtain ⟨x, m, d⟩ := v.st y hy g l
      obtain ⟨q, w, t⟩ := r y hy x (List.mem_of_getElem? m)
      exact ⟨(x, q, w), d, t⟩
    have n := (v.each _ (v.forms ▸ List.mem_map_of_mem hy)).1.nums
    haveI ne : Nonempty (Stmt × Ports × Wit) := (this 0 (by omega)).nonempty
    choose! z hz using this
    exact ⟨⟨y, fun g => (z g).1, fun g => (z g).2.1, fun g => (z g).2.2⟩, rfl, hz⟩
  choose e h1 h2 using this
  have m : (ys.attach.map fun y => e y.1 y.2).map (·.y) = ys := by simp [Function.comp_def, h1]
  have k : ∀ x ∈ ys.attach.map fun y => e y.1 y.2, ∀ g < (x.y.f.n + 1) / 2,
      Derived c (x.st g) ch x.y g ∧ Tie K1 (x.st g) (x.q g) ∧ Rel c Kn (x.st g) (x.q g) (x.w g) :=
    List.forall_mem_map.2 fun y _ => by rw [h1]; exact h2 _ _
  have X : Ctx c ch _ cl Kn K1 := ⟨ok, m.symm ▸ v, fun x u g l => (k x u g l).1, fun x u g l => (k x u g l).2.2, fun x u g l => (k x u g l).2.1,
    no_of a, no_of b, pub⟩
  exact ⟨X.no_sup fit, X.no_dbl fit⟩
end ByteValidator
#print axioms ByteValidator.ledger
