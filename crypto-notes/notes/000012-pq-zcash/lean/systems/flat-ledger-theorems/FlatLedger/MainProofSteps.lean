import FlatLedger.TreesAndOpenings
/-! The steps of the proof of the main theorem. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par
variable {W : Type} {P : Par W}

theorem mem_notes {ch : List P.Mined} {c β} : c ∈ notes ch β ↔ ∃ y ∈ ch, P.era y.t = β ∧ c ∈ y.f.cms := by
  simp [notes, and_assoc]
theorem mem_slots {ch : List P.Mined} {s} : s ∈ slots ch ↔ ∃ y ∈ ch, ∃ i < y.f.sd.n, y.slot i = s := by
  simp [slots, Mined.slots]
theorem mem_F {ch : List P.Mined} {x f} :
    x ∈ F ch f ↔ ∃ y ∈ ch, ∃ i < y.f.sd.n, P.era y.t = f ∧ P.filed (y.slot i) = x := by
  simp only [F, List.mem_map, List.mem_filter, mem_slots, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨y, hy, i, hi, rfl⟩, e⟩, rfl⟩; exact ⟨y, hy, i, hi, e, rfl⟩
  · rintro ⟨y, hy, i, hi, e, rfl⟩; exact ⟨_, ⟨⟨y, hy, i, hi, rfl⟩, e⟩, rfl⟩
theorem mem_pre {ch : List P.Mined} {l y} : y ∈ pre ch l ↔ y ∈ ch ∧ y.t < l := by simp [pre]
theorem name_pos (y : W) : 0 < P.name y := P.fmt_pos _
theorem name_lt (y : W) : P.name y < P.top := P.fmt_lt _

/-- A mined form with ports and a witness. -/
structure En (P : Par W) where
  x : P.Mined
  q : P.Ports
  w : P.Wit
namespace En
variable (e : En P)
abbrev n : ℕ := e.x.f.sd.n
abbrev real (i : ℕ) : Prop := (e.w.ins i).real = true
abbrev β (i : ℕ) : ℕ := (e.w.ins i).β
abbrev out (j : ℕ) : P.Cm := P.com (e.w.ow j) e.x.f.sd.a j (e.w.v' j)
abbrev plan : P.Plan := e.w.plan e.x.f.sd
end En
abbrev chain (es : List (En P)) : List P.Mined := es.map (·.x)

/-- Off the short collision, with any witnesses, and no collision on omega bytes. -/
structure Ctx (len : ℕ) (es : List (En P)) (C C1 : List P.Cl) : Prop where
  valid : Valid len (chain es)
  tr : Tr (chain es)
  rel : ∀ e ∈ es, Rel (stmt (chain es) e.x.f) e.q e.w
  tie : ∀ e ∈ es, Tie e.x.f e.q
  nc : NC P C
  s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1
  wsub : ∀ e ∈ es, e.w.calls e.x.f ⊆ C
  vsub : ∀ e ∈ es, vcalls (chain es) e.x.f.l ⊆ C
  tsub : ∀ e ∈ es, tieCalls e.x.f e.q ⊆ C1

namespace Ctx
variable {len : ℕ} {es : List (En P)} {C C1 : List P.Cl} (X : Ctx len es C C1)
include X

theorem ok {e} (he : e ∈ es) : e.x.Ok := X.valid.each _ (List.mem_map_of_mem he)
theorem inSub {e} (he : e ∈ es) {i} (hi : i < e.n) : e.w.inCalls e.x.f i ⊆ C := fun _ hc =>
  X.wsub e he (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩))
theorem opSub {e} (he : e ∈ es) {i} (hi : i < e.n) : (e.w.op i).calls ⊆ C := fun _ hc =>
  X.inSub he hi (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inl (Or.inl hc)))
theorem planSub {e} (he : e ∈ es) : e.plan.calls ⊆ C := fun _ hc =>
  X.wsub e he (List.mem_append_left _ (List.mem_append_right _ hc))
theorem outMem {e} (he : e ∈ es) {j} (hj : j < e.n) : Call.cm (e.w.ow j) e.x.f.sd.a j (e.w.v' j) ∈ C :=
  X.inSub he hj (by simp [Wit.inCalls])
theorem mem_cms {e} (he : e ∈ es) {c} : c ∈ e.x.f.cms ↔ ∃ j < e.n, e.out j = c := by
  have := (X.rel e he).outs
  simp only [stmt] at this
  rw [this]; simp

/-- Leaves. -/
theorem leaf {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    ∃ y ∈ es, y.x.t < e.x.f.l ∧ P.era y.x.t = e.β i ∧ ∃ j < y.n, y.out j = (e.w.op i).cm := by
  obtain ⟨a, b, c⟩ := (X.rel e he).path i hi hr
  have := leaf_sound X.nc (pre (chain es) e.x.f.l) _ _ a _ b c
    (fun _ hc => X.inSub he hi (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inr hc)))
    (fun _ hc => X.vsub e he (List.mem_append_left _ hc))
  obtain ⟨y, hy, e1, e2⟩ := mem_notes.mp this
  obtain ⟨hy1, lt⟩ := mem_pre.mp hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy1
  exact ⟨z, hz, lt, e1, (X.mem_cms hz).mp e2⟩
/-- Values. -/
theorem value {y} (hy : y ∈ es) {j} (hj : j < y.n) {o : P.Opening} (ho : o.calls ⊆ C) (e : y.out j = o.cm) :
    y.w.v' j = o.v :=
  (Call.cm.inj (X.nc _ (X.outMem hy hj) (.cm o.ow o.a o.j o.v) (ho (by simp [Opening.calls])) e)).2.2.2
/-- Gaps. -/
theorem gap {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) {f} (h0 : e.β i ≤ f) (h1 : f < P.ix e.x.f.l) :
    (e.w.op i).nf f ∉ F (chain es) f := by
  obtain ⟨a, b, c⟩ := (X.rel e he).read i hi hr f h0 h1
  simp only [stmt, List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at c
  have := read_sound X.nc (F (pre (chain es) e.x.f.l) f) _ _ a b c.symm
    (fun _ hc => X.inSub he hi (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩)))
    (fun _ hc => X.vsub e he (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩)))
  intro hm
  obtain ⟨y, hy, j, hj, e1, e2⟩ := mem_F.mp hm
  exact this (mem_F.mpr ⟨y, mem_pre.mpr ⟨hy, lt_of_era (P := P) (by omega)⟩, j, hj, e1, e2⟩)

theorem showsAll {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) : ShowsAll e.x.f i (e.w.op i) := by
  have r := X.rel e he
  have t := X.tie e he
  refine ⟨?_, fun hp => ?_⟩
  · rw [t.n0 i hi, r.y0 i hi]; simp [Wit.ycall, hr, stmt, Opening.nf, Opening.y]
  · rw [t.n1 hp i hi, r.y1 i hi]; simp [Wit.ycall, hr, stmt, hp, Opening.nf, Opening.y]
theorem files {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    P.filed (e.x.slot i) = (e.w.op i).nf (P.era e.x.t) := by
  obtain ⟨a, b⟩ := X.showsAll he hi hr
  rcases era_window (P := P) (X.ok he).since (X.ok he).till with h | h
  · simp [filed, Mined.slot, h, a]
  · simp [filed, Mined.slot, h.2, b h.1]

/-- Ports. -/
theorem port_B {e} (he : e ∈ es) {B} (hB : Call.nm B ∈ C1) (ea : e.x.f.sd.a = P.name B) : e.plan.B = B := by
  have := Call.nm.inj (X.s1 (.nm e.q.B) (X.tsub e he (by simp [tieCalls])) _ hB ((X.tie e he).a.symm.trans ea))
  rw [← this]; exact (X.rel e he).B.symm
theorem same_a {e e'} (he : e ∈ es) (he' : e' ∈ es) (ea : e.x.f.sd.a = e'.x.f.sd.a) : e.plan.Same e'.plan :=
  plan_same X.nc (X.planSub he) (X.planSub he')
    ((X.port_B he (X.tsub e' he' (by simp [tieCalls])) (ea.trans (X.tie e' he').a)).trans (X.rel e' he').B)
theorem same_m {e} (he : e ∈ es) {s} (hs : Call.tx s ∈ C1) (em : P.tid e.x.f.sd = P.tid s) : e.x.f.sd = s :=
  Call.tx.inj (X.s1 (.tx e.x.f.sd) (X.tsub e he (by simp [tieCalls])) _ hs (congrArg P.fmt em))

/-- Names. -/
theorem names_name {e} (he : e ∈ es) {i} {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1)
    (h : Shows e.x.f i o) : e.real i ∧ e.w.op i = o := by
  obtain ⟨hi, g, hg, h⟩ := h
  have r := X.rel e he
  have t := X.tie e he
  have m1 : Call.nm (o.y g) ∈ C1 := hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hg))
  have m2 : Call.nf o.kx o.cm g ∈ C :=
    hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hg)))
  have fin : ∀ f, e.w.ycall i f ∈ C → P.h (e.w.ycall i f) = o.y g → e.real i ∧ e.w.op i = o := by
    intro f hf ey
    have := X.nc.full hf m2 ey
    unfold Wit.ycall at this
    split_ifs at this with hr
    exact ⟨hr, opening_eq X.nc (X.opSub he hi) (fun _ hc => hw (List.mem_append_left _ hc)) (Call.nf.inj this).2.1⟩
  have mem : ∀ c, c ∈ [Call.nm (e.q.y0 i), Call.nm (e.q.y1 i)] → c ∈ C1 := fun c hc =>
    X.tsub e he (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩))
  rcases h with h | h
  · have := Call.nm.inj (X.s1 (.nm (e.q.y0 i)) (mem _ (by simp)) _ m1 ((t.n0 i hi).symm.trans h))
    exact fin (P.ix e.x.f.l) (X.inSub he hi (by simp [Wit.inCalls])) ((r.y0 i hi).symm.trans this)
  · cases hp : P.pb e.x.f.l with
    | false => have := (X.ok he).one hp i hi; have := name_pos (P := P) (o.y g); unfold Opening.nf at h; omega
    | true =>
      have := Call.nm.inj (X.s1 (.nm (e.q.y1 i)) (mem _ (by simp)) _ m1 ((t.n1 hp i hi).symm.trans h))
      have y1 := r.y1 i hi
      simp only [stmt, hp, if_true] at y1
      exact fin _ (X.inSub he hi (by simp [Wit.inCalls])) (y1.symm.trans this)

/-- Dates: f = e + d. -/
theorem names_date {e} (he : e ∈ es) {i} (hi : i < e.n) {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1) {g}
    (hg : g < 2 ^ P.dE) : (e.x.f.nf0 i = o.nf g → g = P.ix e.x.f.l) ∧ (e.x.f.nf1 i = o.nf g → g = P.ix e.x.f.l + 1) := by
  have er := (X.ok he).eras
  have il := ix_le (P := P) (X.ok he).since
  have inj : ∀ f < 2 ^ P.dE, o.nf g = o.nf f → g = f := fun f hf x => (Call.nf.inj (X.nc.full
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hg))))
    (hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hf))))
    (Call.nm.inj (X.s1 _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hg)))
      _ (hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hf))) x)))).2.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hr, rfl⟩ := X.names_name he hw hs ⟨hi, g, hg, Or.inl h⟩
    exact inj _ (by omega) (h.symm.trans (X.showsAll he hi hr).1)
  · obtain ⟨hr, rfl⟩ := X.names_name he hw hs ⟨hi, g, hg, Or.inr h⟩
    cases hp : P.pb e.x.f.l with
    | false => have := (X.ok he).one hp i hi; have := name_pos (P := P) ((e.w.op i).y g); unfold Opening.nf at h; omega
    | true => exact inj _ (by omega) (h.symm.trans ((X.showsAll he hi hr).2 hp))

theorem order {k k' : Fin es.length} {i i'} (hi : i < es[k].n) (hi' : i' < es[k'].n)
    (lt : k < k' ∨ (k = k' ∧ i < i')) : es[k].x.t ≤ es[k'].x.t ∧ P.Passes (es[k].x.slot i) (es[k'].x.slot i') := by
  have nm := List.pairwise_flatMap.mp X.valid.names
  rcases lt with lt | ⟨rfl, lt⟩
  · have a := List.pairwise_iff_getElem.mp (List.pairwise_map.mp X.valid.sorted) k k' k.2 k'.2 lt
    have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp nm.2) k k' k.2 k'.2 lt
    exact ⟨a, b _ (List.mem_map_of_mem (List.mem_range.mpr hi)) _ (List.mem_map_of_mem (List.mem_range.mpr hi'))⟩
  · have b := List.pairwise_iff_getElem.mp (List.pairwise_map.mp
      (nm.1 es[k].x (List.mem_map_of_mem (List.getElem_mem k.2)))) i i' (by simpa using hi) (by simpa using hi') lt
    exact ⟨le_rfl, by simpa using b⟩

omit X in
theorem index {e} (he : e ∈ es) : ∃ k : Fin es.length, es[k] = e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact ⟨⟨k, hk⟩, rfl⟩
omit X in
theorem mem (k : Fin es.length) : es[k] ∈ es := List.getElem_mem k.2

omit X in
def LeavesDiffer (es : List (En P)) (t : ℕ) : Prop := ∀ k k' : Fin es.length, ∀ j j', es[k].x.t < t → es[k'].x.t < t →
  j < es[k].n → j' < es[k'].n → es[k].out j = es[k'].out j' → k = k' ∧ j = j'
omit X in
def SpentOnce (es : List (En P)) (t : ℕ) : Prop := ∀ k k' : Fin es.length, ∀ i i', es[k].x.t ≤ t → es[k'].x.t ≤ t →
  i < es[k].n → i' < es[k'].n → es[k].real i → es[k'].real i' → (es[k].w.op i).cm = (es[k'].w.op i').cm → k = k' ∧ i = i'

theorem window {t} (U : LeavesDiffer es t) {k k' : Fin es.length} {i i'} (ht : es[k'].x.t ≤ t) (hi : i < es[k].n)
    (hi' : i' < es[k'].n) (hr : es[k].real i) (hr' : es[k'].real i') (e : (es[k].w.op i).cm = (es[k'].w.op i').cm) :
    ¬ (k < k' ∨ (k = k' ∧ i < i')) := by
  intro lt
  obtain ⟨le, ps⟩ := X.order hi hi' lt
  have eo := opening_eq X.nc (X.opSub (mem k) hi) (X.opSub (mem k') hi') e
  obtain ⟨y, hy, a1, a2, j, hj, a3⟩ := X.leaf (mem k) hi hr
  obtain ⟨y', hy', b1, b2, j', hj', b3⟩ := X.leaf (mem k') hi' hr'
  obtain ⟨m, rfl⟩ := index hy
  obtain ⟨m', rfl⟩ := index hy'
  have s := (X.ok (mem k)).since
  have s' := (X.ok (mem k')).since
  obtain ⟨rfl, -⟩ := U m m' j j' (by omega) (by omega) hj hj' (a3.trans (e.trans b3.symm))
  have fl := X.files (mem k) hi hr
  have e1 : P.era es[m].x.t ≤ P.era es[k].x.t := era_mono (by omega)
  have e2 : P.era es[k].x.t ≤ P.era es[k'].x.t := era_mono le
  obtain ⟨sh0, sh1⟩ := X.showsAll (mem k') hi' hr'
  by_cases c : P.era es[k].x.t < P.ix es[k'].x.f.l
  · exact X.gap (mem k') hi' hr' (by omega) c
      (mem_F.mpr ⟨_, List.mem_map_of_mem (mem k), i, hi, rfl, by rw [fl, eo]⟩)
  · by_cases c' : P.era es[k].x.t = P.ix es[k'].x.f.l
    · exact ps.1 ⟨c', by rw [fl, eo, c']; exact sh0.symm⟩
    · rcases era_window (P := P) s' (X.ok (mem k')).till with h | h
      · omega
      · have c'' : P.era es[k].x.t = P.ix es[k'].x.f.l + 1 := by omega
        exact ps.2 ⟨h.1, c'', by rw [fl, eo, c'']; exact (sh1 h.1).symm⟩

theorem once_of {t} (U : LeavesDiffer es t) : SpentOnce es t := by
  intro k k' i i' ht ht' hi hi' hr hr' e
  have a := X.window U ht' hi hi' hr hr' e
  have b := X.window U ht hi' hi hr' hr e.symm
  simp only [not_or, not_and, not_lt] at a b
  have : k = k' := le_antisymm b.1 a.1
  exact ⟨this, le_antisymm (b.2 this.symm) (a.2 this)⟩

/-- Two forms with one a are one form. -/
theorem plan_once {t} (O : SpentOnce es t) {k k' : Fin es.length} (ht : es[k].x.t ≤ t) (ht' : es[k'].x.t ≤ t)
    (ea : es[k].x.f.sd.a = es[k'].x.f.sd.a) : k = k' := by
  have sm := X.same_a (mem k) (mem k') ea
  by_cases hr : ∃ i < es[k].n, es[k].real i
  · obtain ⟨i, hi, hr⟩ := hr
    have c := sm.c i hi
    simp only [Wit.plan, Wit.c, hr, if_true] at c
    split_ifs at c with hr'
    exact (O k k' i i ht ht' hi (lt_of_lt_of_eq hi sm.n) hr hr' (Option.some.inj c)).1
  · have r := X.rel _ (mem k)
    have z : ∑ i ∈ Finset.range es[k].n, (es[k].w.ins i).v = 0 := Finset.sum_eq_zero fun i hi =>
      r.dummy i (Finset.mem_range.mp hi) (by
        by_contra c; exact hr ⟨i, Finset.mem_range.mp hi, by simpa using c⟩)
    have b := r.bal
    have f0 := (X.ok (mem k)).fee0
    have f1 := r.fee
    have f2 := r.cap
    simp only [stmt] at b f1
    rw [z] at b
    have ne := X.tr.funded _ (List.mem_map_of_mem (mem k)) (by omega)
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ne
    have id := sm.id
    simp only [Wit.plan, idOf, hd, List.head?_cons] at id
    have m1 : d ∈ P.tins es[k].x.f.sd.rest := by rw [hd]; simp
    have m2 : d ∈ P.tins es[k'].x.f.sd.rest := List.mem_of_mem_head? (by rw [← id]; simp)
    have pw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.pairwise_flatMap.mp X.tr.once).2)
    rcases lt_trichotomy k k' with c | c | c
    · exact absurd rfl (pw k k' k.2 k'.2 c d m1 d m2)
    · exact c
    · exact absurd rfl (pw k' k k'.2 k.2 c d m2 d m1)

/-- Leaves differ. -/
theorem differ (t : ℕ) : LeavesDiffer es t := by
  induction t with
  | zero => intro k k' j j' h; omega
  | succ t ih =>
    intro k k' j j' ht ht' hj hj' e
    have := Call.cm.inj (X.nc _ (X.outMem (mem k) hj) _ (X.outMem (mem k') hj') e)
    exact ⟨X.plan_once (X.once_of ih) (by omega) (by omega) this.2.1, this.2.2.1⟩
theorem leaves_differ {k k' : Fin es.length} {j j'} (hj : j < es[k].n) (hj' : j' < es[k'].n)
    (e : es[k].out j = es[k'].out j') : k = k' ∧ j = j' :=
  X.differ (es[k].x.t + es[k'].x.t + 1) k k' j j' (by omega) (by omega) hj hj' e
theorem spent_once {k k' : Fin es.length} {i i'} (hi : i < es[k].n) (hi' : i' < es[k'].n) (hr : es[k].real i)
    (hr' : es[k'].real i') (e : (es[k].w.op i).cm = (es[k'].w.op i').cm) : k = k' ∧ i = i' :=
  X.once_of (X.differ (es[k].x.t + es[k'].x.t)) k k' i i' (by omega) (by omega) hi hi' hr hr' e
theorem one_plan {k k' : Fin es.length} (ea : es[k].x.f.sd.a = es[k'].x.f.sd.a) : k = k' :=
  X.plan_once (X.once_of (X.differ (es[k].x.t + es[k'].x.t))) (by omega) (by omega) ea
end Ctx
end FlatLedger.Par
