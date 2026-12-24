import FlatLedger.MainProofSteps
/-! Sup, Dbl, Dev, Lost, Thf on witnesses. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par
variable {W : Type} {P : Par W}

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
theorem sum_le_of_sub {α : Type} {l l' : List α} (f : α → ℕ) (nd : l.Nodup) (sub : l ⊆ l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨m, pm, sl⟩ := nd.subperm sub
  rw [← (pm.map f).sum_eq]
  exact (sl.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem sum_filter (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (h : ∀ i ∈ l, p i = false → f i = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    cases hp : p a with
    | false => simp [hp, this, h a List.mem_cons_self hp]
    | true => simp [hp, this]

def outsL (es : List (En P)) : List (P.Cm × ℕ) := es.flatMap fun e => (List.range e.n).map fun j => (e.out j, e.w.v' j)
def insL (es : List (En P)) : List (P.Cm × ℕ) :=
  es.flatMap fun e => ((List.range e.n).filter fun i => (e.w.ins i).real).map fun i => ((e.w.op i).cm, (e.w.ins i).v)
theorem pool_eq (ch : List P.Mined) (es : List (En P)) (h : ∀ e ∈ es, Rel (stmt ch e.x.f) e.q e.w ∧ 0 < e.n) :
    pool (chain es) = (((outsL es).map (·.2)).sum : ℕ) - (((insL es).map (·.2)).sum : ℕ) := by
  induction es with
  | nil => simp [pool, outsL, insL]
  | cons e es ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨r, n0⟩ := h e List.mem_cons_self
    have b := r.bal
    have c := r.chg
    have d := sum_filter (List.range e.n) (fun i => (e.w.ins i).real) (fun i => (e.w.ins i).v)
      fun i hi => r.dummy i (List.mem_range.mp hi)
    have o : ∑ j ∈ Finset.range e.n, e.w.v' j = e.w.v' 0 + ∑ j ∈ Finset.Ico 1 e.n, e.w.v' j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot n0]
    rw [sum_range] at d
    simp only [stmt] at b c
    simp only [pool, outsL, insL, List.map_cons, List.flatMap_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_map, Function.comp_def, Nat.cast_add] at ih ⊢
    rw [d, sum_range, o]
    simp only [En.n] at *
    omega

namespace Ctx
variable {len : ℕ} {es : List (En P)} {C C1 : List P.Cl} (X : Ctx len es C C1)
include X

theorem note_of {c β} (h : c ∈ notes (chain es) β) : ∃ y ∈ es, P.era y.x.t = β ∧ ∃ j < y.n, y.out j = c := by
  obtain ⟨y, hy, e1, e2⟩ := mem_notes.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact ⟨z, hz, e1, (X.mem_cms hz).mp e2⟩

/-- A real input is not live. -/
theorem not_live {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) : ¬ Live (chain es) (e.w.op i) := by
  rintro ⟨β, h1, h2⟩
  obtain ⟨y, hy, a2, j, hj, a3⟩ := X.note_of h1
  obtain ⟨y', hy', b1, b2, j', hj', b3⟩ := X.leaf he hi hr
  obtain ⟨m, rfl⟩ := index hy
  obtain ⟨m', rfl⟩ := index hy'
  obtain ⟨rfl, -⟩ := X.leaves_differ hj hj' (a3.trans b3.symm)
  have s := (X.ok he).since
  have s' := (X.ok he).eras
  exact h2 (P.era e.x.t) (a2 ▸ era_mono (by omega)) (by omega)
    (mem_F.mpr ⟨_, List.mem_map_of_mem he, i, hi, rfl, X.files he hi hr⟩)

theorem no_sup {cl : List P.Opening} (hc : ∀ o ∈ cl, o.calls ⊆ C) : ¬ Sup (chain es) cl := by
  rintro ⟨nd, lv, big⟩
  replace lv := fun o ho => (lv o ho).2
  have mo : ∀ {y j}, y ∈ es → j < y.n → ∀ o : P.Opening, o.calls ⊆ C → y.out j = o.cm → (o.cm, o.v) ∈ outsL es :=
    fun hy hj o ho e => List.mem_flatMap.mpr ⟨_, hy, List.mem_map.mpr ⟨_, List.mem_range.mpr hj, by
      rw [e, X.value hy hj ho e]⟩⟩
  have mi : ∀ z ∈ insL es, ∃ e ∈ es, ∃ i < e.n, e.real i ∧ z = ((e.w.op i).cm, (e.w.op i).v) := by
    intro z hz
    obtain ⟨e, he, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact ⟨e, he, i, List.mem_range.mp h1, h2, rfl⟩
  have le := sum_le_of_sub (l := insL es ++ cl.map fun o => (o.cm, o.v)) (l' := outsL es) (·.2)
    (List.nodup_append.mpr ⟨nodup_pos _ _ _ (fun _ => List.nodup_range.filter _) fun k k' i hi i' hi' e =>
        X.spent_once (List.mem_range.mp (List.mem_filter.mp hi).1) (List.mem_range.mp (List.mem_filter.mp hi').1)
          (List.mem_filter.mp hi).2 (List.mem_filter.mp hi').2 (Prod.mk.inj e).1,
      nd.map_on fun o ho o' ho' e => opening_eq X.nc (hc o ho) (hc o' ho') (Prod.mk.inj e).1,
      fun a ha b hb e => by
        obtain ⟨x, hx, i, hi, hr, rfl⟩ := mi a ha
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
        exact X.not_live hx hi hr (opening_eq X.nc (X.opSub hx hi) (hc o ho) (Prod.mk.inj e).1 ▸ lv o ho)⟩)
    (List.append_subset.mpr ⟨fun z hz => by
        obtain ⟨x, hx, i, hi, hr, rfl⟩ := mi z hz
        obtain ⟨y, hy, -, -, j, hj, e⟩ := X.leaf hx hi hr
        exact mo hy hj _ (X.opSub hx hi) e,
      fun z hz => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
        obtain ⟨β, h1, -⟩ := lv o ho
        obtain ⟨y, hy, -, j, hj, e⟩ := X.note_of h1
        exact mo hy hj o (hc o ho) e⟩)
  rw [pool_eq _ es fun e he => ⟨X.rel e he, by have := (X.ok he).shape; unfold En.n; omega⟩] at big
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def] at le
  omega

theorem no_dbl {named : List P.Opening} (hw : ∀ o ∈ named, o.wide ⊆ C) (hs : ∀ o ∈ named, o.short ⊆ C1) :
    ¬ Dbl (chain es) named := by
  have cast : ∀ k : Fin (chain es).length, ∃ m : Fin es.length, (m : ℕ) = k ∧ (chain es)[k] = es[m].x :=
    fun k => ⟨⟨k, by simpa using k.2⟩, rfl, by simp⟩
  rintro (⟨o, ho, k, k', i, i', ne, s, s'⟩ | ⟨k, k', ne, e⟩ | nd)
  · obtain ⟨m, e1, e2⟩ := cast k
    obtain ⟨m', e1', e2'⟩ := cast k'
    rw [e2] at s; rw [e2'] at s'
    obtain ⟨r, a⟩ := X.names_name (mem m) (hw o ho) (hs o ho) s
    obtain ⟨r', a'⟩ := X.names_name (mem m') (hw o ho) (hs o ho) s'
    obtain ⟨rfl, rfl⟩ := X.spent_once s.1 s'.1 r r' (by rw [a, a'])
    exact ne (by rw [Fin.ext (e1.symm.trans e1')])
  · obtain ⟨m, e1, e2⟩ := cast k
    obtain ⟨m', e1', e2'⟩ := cast k'
    rw [e2, e2'] at e
    have := X.same_m (mem m) (X.tsub _ (mem m') (by simp [tieCalls])) e
    obtain rfl := X.one_plan (congrArg (·.a) this)
    exact ne (Fin.ext (e1.symm.trans e1'))
  · refine nd ?_
    have : (chain es).flatMap (·.f.cms) = es.flatMap fun e => (List.range e.n).map e.out := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun e he => (X.rel e he).outs
    rw [this]
    exact nodup_pos _ _ _ (fun _ => List.nodup_range) fun k k' j hj j' hj' e =>
      X.leaves_differ (List.mem_range.mp hj) (List.mem_range.mp hj') e

/-- The step against a log entry. -/
theorem logged {e} (he : e ∈ es) {A : P.Acct} {r : P.Req} (h1 : (r.plan A).calls ⊆ C)
    (h2 : [Call.tx (r.sd A), .nm (r.plan A).B] ⊆ C1) (em : P.tid e.x.f.sd = P.tid (r.sd A)) :
    e.x.f.sd = r.sd A ∧ e.plan.Same (r.plan A) ∧ e.x.f.fee ≤ r.cap ∧ e.x.f.l ≤ r.lmax ∧
      e.x.f.cm0 = (A.op (r.change A e.x.f.fee)).cm := by
  have sd := X.same_m he (h2 (by simp)) em
  have ea : e.x.f.sd.a = r.a A := by rw [sd]; rfl
  have sm := plan_same X.nc (X.planSub he) h1 (X.port_B he (h2 (by simp)) ea)
  have rl := X.rel e he
  refine ⟨sd, sm, rl.fee.trans_eq sm.cap, rl.last.trans_eq sm.lmax, ?_⟩
  have o := rl.outs
  have c := rl.chg
  have w : e.w.w = r.w := sm.w
  have ow : e.w.ow 0 = r.ow0 A := sm.ow0
  simp only [stmt, Form.cms] at o c
  rw [← (X.ok he).shape, List.range_succ_eq_map, List.map_cons] at o
  rw [(List.cons.inj o).1, ow, ea, show e.w.v' 0 = r.w - e.x.f.fee by omega]
  rfl

variable {A : ℕ → P.Acct} {lg : Log P} (l1 : ∀ z ∈ lg, (z.2.plan (A z.1)).calls ⊆ C)
  (l2 : ∀ z ∈ lg, [Call.tx (z.2.sd (A z.1)), .nm (z.2.plan (A z.1)).B] ⊆ C1)
include l1 l2

theorem no_dev {named : List P.Opening} (hw : ∀ o ∈ named, o.wide ⊆ C) (hs : ∀ o ∈ named, o.short ⊆ C1) :
    ¬ Dev A lg (chain es) named := by
  rintro ⟨x, hx, z, hz, em, h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, sm, b, c, d⟩ := X.logged he (l1 z hz) (l2 z hz) em
  rcases h with h | h | h | h | ⟨o, ho, i, hi, h | h⟩
  · exact h a
  · omega
  · omega
  · exact h d
  · have ci := (sm.c i hi).trans h.1
    simp only [Wit.plan, Wit.c] at ci
    split_ifs at ci with hr
    obtain rfl := opening_eq X.nc (X.opSub he hi) (fun _ hc => hw o ho (List.mem_append_left _ hc)) (Option.some.inj ci)
    exact h.2.elim (fun c => c (X.showsAll he hi hr)) (X.not_live he hi hr)
  · obtain ⟨hr, eo⟩ := X.names_name he (hw o ho) (hs o ho) h.1
    exact h.2 (by rw [← sm.c i hi, ← eo]; simp [Wit.plan, Wit.c, hr])

theorem no_lost (ap : ∀ z ∈ lg, z.2.Ok) (nm : ¬ Miss A lg) : ¬ Lost A lg (chain es) := by
  rintro ⟨x, hx, z, hz, em, h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, sm, b, c, d⟩ := X.logged he (l1 z hz) (l2 z hz) em
  have ok := ap z hz
  have two := ok.two
  rcases h with h | ⟨j, b, u, v, rcm, text, coin, py, h⟩
  · refine h (List.mem_flatMap.mpr ⟨_, hx, List.mem_filter.mpr ⟨List.mem_append_right _ ?_, ?_⟩⟩)
    · obtain ⟨m, hm⟩ : ∃ m, z.2.n - 1 = m + 1 := ⟨z.2.n - 2, by omega⟩
      simp [a, Req.sd, hm, List.range'_succ, Req.change]
    · have := ok.wlt
      simp only [Req.change, Form.cms, List.getElem?_cons_zero, d, decide_eq_true_eq, and_true]; omega
  · obtain ⟨j1, jn, uj, eo⟩ := id py
    have dec : P.Dec ((A b).dk u) (P.Enc ((A b).ek u) (v, rcm, text) coin) = some (v, rcm, text) := by
      by_contra c; exact nm ⟨z, hz, j, b, u, v, rcm, text, coin, py, c⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have jl : j < z.2.n - 1 := by omega
    refine h (List.mem_flatMap.mpr ⟨_, hx, List.mem_filter.mpr ⟨List.mem_append_left _ ?_, ?_⟩⟩)
    · refine List.mem_flatMap.mpr ⟨((z.2.outs (j + 1)).ent, j + 1), ?_, List.mem_filterMap.mpr ⟨u, List.mem_range.mpr uj, ?_⟩⟩
      · rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
        simp [a, Req.sd, jl, add_comm]
      · simp [eo, Out.ent, dec, a, Req.sd]
    · have := ok.vout _ jn
      rw [eo] at this
      simp only [Form.cms, List.getElem?_cons_succ, a, Req.sd, decide_eq_true_eq]
      refine ⟨this, ?_⟩
      simp [jl, add_comm 1 j, eo, Out.ow, Out.v, Acct.op, Opening.cm, Opening.ow, Acct.pk]

theorem thf_forge {e} (he : e ∈ es) {b i} {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1)
    (hk : P.kcalls (A b).vk (A b).uw ⊆ C) (h : ThfAt A lg b o e.x.f i) : ForgeAt A lg b o e.x.f e.q i := by
  obtain ⟨kd, sh, no⟩ := h
  obtain ⟨hr, eo⟩ := X.names_name he hw hs sh
  have rl := X.rel e he
  have ks : P.kcalls e.w.vk e.w.uw ⊆ C := fun _ hc => X.wsub e he (List.mem_append_left _ (List.mem_append_left _ hc))
  simp only [kcalls, List.cons_subset] at hk ks
  have e1 := Call.kd.inj (X.nc.full ks.2.1 hk.2.1 ((congrArg (·.kd) eo).trans kd))
  have e2 := Call.vk.inj (X.nc.full ks.1 hk.1 e1.1)
  refine ⟨?_, fun ⟨r, hr', em⟩ => no ⟨r, hr', em, ?_⟩⟩
  · rw [readSig, rl.wr i sh.1 hr, rl.ct, eo, P.xor_cancel, P.sxor_cancel, ← e2]; exact rl.ver
  · obtain ⟨-, sm, -⟩ := X.logged he (l1 _ hr') (l2 _ hr') em.symm
    refine ⟨lt_of_lt_of_eq sh.1 sm.n, ?_⟩
    rw [← sm.c i sh.1, ← eo]; simp [Wit.plan, Wit.c, hr]
end Ctx
end FlatLedger.Par
