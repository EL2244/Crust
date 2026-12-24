import BranchLedger.Trees
/-! The proof steps on leaves, values, gaps, ports, differing leaves and names, on rings. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}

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

theorem half {n i : ℕ} (h : i < n) : i / 2 < groups n := by unfold groups; omega
theorem prev_lt {n g : ℕ} (h : g < groups n) : prev n g < groups n := by unfold prev; split_ifs <;> omega
theorem two (i : ℕ) : i % 2 < 2 := Nat.mod_lt _ two_pos

/-- A mined form with ports, inner ports and witnesses. -/
structure En (P : Par W) where
  x : P.Mined
  q : ℕ → Ports W
  r : View.Ring P
namespace En
variable (e : En P)
abbrev n : ℕ := e.x.f.sd.n
abbrev w (g : ℕ) : P.Wit := (e.r g).2
abbrev real (i : ℕ) : Prop := ((e.w (i / 2)).ins (i % 2)).real = true
abbrev β (i : ℕ) : ℕ := ((e.w (i / 2)).ins (i % 2)).β
abbrev op (i : ℕ) : P.Opening := (e.w (i / 2)).op (i % 2)
def vin (i : ℕ) : ℕ := ((e.w (i / 2)).ins (i % 2)).v
def vout (i : ℕ) : ℕ := (e.w (i / 2)).v' (i % 2)
def call (i : ℕ) : P.Cl := .cm ((e.w (i / 2)).ow (i % 2)) (P.al e.x.f.sd.as (i / 2)) (i % 2) (e.vout i)
abbrev out (i : ℕ) : P.Cm := P.cut (P.h (e.call i))
abbrev plan (g : ℕ) : P.Plan := (e.w g).plan e.x.f.sd g
end En
abbrev chain (es : List (En P)) : List P.Mined := es.map (·.x)
/-- The maker of a leaf: an output of a form, or a mint. -/
abbrev Mk (es : List (En P)) := (Fin es.length × ℕ) ⊕ P.Mint
namespace Mk
variable {es : List (En P)}
def ok (ms : List P.Mint) : Mk es → Prop := Sum.elim (fun z => z.2 < es[z.1].n) (· ∈ ms)
def t : Mk es → ℕ := Sum.elim (fun z => es[z.1].x.t) (·.t + P.mat)
def call : Mk es → P.Cl := Sum.elim (fun z => es[z.1].call z.2) (·.call)
def v : Mk es → ℕ := Sum.elim (fun z => es[z.1].vout z.2) (·.v)
abbrev cm (μ : Mk es) : P.Cm := P.cut (P.h μ.call)
end Mk

/-- A valid chain with any witnesses, no collision on the 255 bits among C1 and none on w0 bytes among C. -/
structure Ctx (len : ℕ) (es : List (En P)) (ms : List P.Mint) (C C1 : List P.Cl) : Prop where
  valid : Valid len (chain es) ms
  tr : Tr (chain es)
  rel : ∀ e ∈ es, ∀ g < groups e.n, Rel (stmt (chain es) ms e.x.f) g (e.q g) (e.r g).1 (e.w g)
  tie : ∀ e ∈ es, ∀ g < groups e.n, Tie e.x.f g (e.q g)
  nc : NC P C
  s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1
  wsub : ∀ e ∈ es, ∀ g < groups e.n, (e.w g).calls e.x.f g ⊆ C
  vsub : ∀ e ∈ es, vcalls (chain es) ms e.x.f ⊆ C
  tsub : ∀ e ∈ es, tieCalls e.x.f e.q ⊆ C1
  msub : ∀ m ∈ ms, m.call ∈ C ∧ m.alc ∈ C1

namespace Ctx
variable {len : ℕ} {es : List (En P)} {ms : List P.Mint} {C C1 : List P.Cl} (X : Ctx len es ms C C1)
theorem index {e} (he : e ∈ es) : ∃ k : Fin es.length, es[k] = e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact ⟨⟨k, hk⟩, rfl⟩
theorem mem (k : Fin es.length) : es[k] ∈ es := List.getElem_mem k.2

include X

theorem ok {e} (he : e ∈ es) : e.x.Ok := X.valid.each _ (List.mem_map_of_mem he)
theorem inSub {e} (he : e ∈ es) {i} (hi : i / 2 < groups e.n) : (e.w (i / 2)).inCalls e.x.f (i / 2) (i % 2) ⊆ C := fun _ hc =>
  X.wsub e he _ hi (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (two i), hc⟩))
theorem opSub {e} (he : e ∈ es) {i} (hi : i < e.n) : (e.op i).calls ⊆ C := fun _ hc =>
  X.inSub he (half hi) (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inl (Or.inl hc)))
theorem planSub {e} (he : e ∈ es) {g} (hg : g < groups e.n) : (e.plan g).calls ⊆ C := fun _ hc =>
  X.wsub e he g hg (List.mem_append_left _ (List.mem_append_right _ hc))
theorem seatSub {e} (he : e ∈ es) {g} (hg : g < groups e.n) : (e.w g).seatCalls e.x.f g ⊆ C := fun _ hc =>
  X.wsub e he g hg (List.mem_append_left _ (List.mem_append_left _ hc))
theorem outMem {e} (he : e ∈ es) {i} (hi : i / 2 < groups e.n) : e.call i ∈ C :=
  X.inSub he hi (by simp [Wit.inCalls, En.call, En.vout])
theorem tieMem {e} (he : e ∈ es) {g} (hg : g < groups e.n) : [P.alc e.x.f.sd.as g, .nm (e.q g).B, .nm (e.q g).B',
    .nm ((e.q g).y0 0), .nm ((e.q g).y0 1), .nm ((e.q g).y1 0), .nm ((e.q g).y1 1)] ⊆ C1 := fun _ hc =>
  X.tsub e he (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hc⟩)))
theorem yMem {e} (he : e ∈ es) {i} (hi : i / 2 < groups e.n) :
    Call.nm ((e.q (i / 2)).y0 (i % 2)) ∈ C1 ∧ Call.nm ((e.q (i / 2)).y1 (i % 2)) ∈ C1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> exact ⟨X.tieMem he hi (by simp), X.tieMem he hi (by simp)⟩
theorem cm_eq {e} (he : e ∈ es) {i} (hi : i / 2 < groups e.n) : e.x.f.cm i = e.out i := by
  have := (X.rel e he _ hi).outs _ (two i)
  rwa [Nat.div_add_mod] at this
theorem cms_eq {e} (he : e ∈ es) : e.x.f.cms = (List.range e.n).map e.out := by
  have l : e.x.f.cms.length = e.n := (X.ok he).shape
  refine List.ext_getElem (by simpa using l) fun i a _ => ?_
  rw [List.getElem_map, List.getElem_range, ← X.cm_eq he (half (l ▸ a)), Form.cm, List.getD_eq_getElem _ _ a]
theorem tie0 {e} (he : e ∈ es) {i} (hi : i < e.n) : e.x.f.nf0 i = P.name ((e.q (i / 2)).y0 (i % 2)) := by
  have := (X.tie e he _ (half hi)).n0 _ (two i)
  rwa [Nat.div_add_mod, Form.N0, if_pos hi] at this
theorem tie1 {e} (he : e ∈ es) (hp : P.pb e.x.f.sd.br e.x.f.l = true) {i} (hi : i < e.n) :
    e.x.f.nf1 i = P.name ((e.q (i / 2)).y1 (i % 2)) := by
  have := (X.tie e he _ (half hi)).n1 hp _ (two i)
  rwa [Nat.div_add_mod, Form.N1, if_pos hi] at this
theorem mkMem {μ : Mk es} (h : μ.ok ms) : μ.call ∈ C := by
  rcases μ with z | m
  exacts [X.outMem (mem z.1) (half h), (X.msub m h).1]
theorem maker {l c β} (h : Leaf (chain es) ms l c β) : ∃ μ : Mk es, μ.ok ms ∧ μ.t < l ∧ P.era μ.t = β ∧ μ.cm = c := by
  obtain ⟨t, lt, e, h⟩ := h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨m, hm, e'⟩ := List.mem_map.mp h
    have := of_decide_eq_true (List.mem_filter.mp hm).2
    exact ⟨.inr m, (List.mem_filter.mp hm).1, this.trans_lt lt, (congrArg _ this).trans e, e'⟩
  · obtain ⟨y, hy, h1⟩ := List.mem_flatMap.mp h
    have := of_decide_eq_true (List.mem_filter.mp hy).2
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    obtain ⟨k, ek⟩ := index hz
    rw [← ez, ← ek] at h1 this
    rw [X.cms_eq (mem k)] at h1
    obtain ⟨j, hj, e'⟩ := List.mem_map.mp h1
    exact ⟨.inl (k, j), List.mem_range.mp hj, this.trans_lt lt, (congrArg _ this).trans e, e'⟩

/-- Leaves. -/
theorem leaf {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    ∃ μ : Mk es, μ.ok ms ∧ μ.t < e.x.f.l ∧ P.era μ.t = e.β i ∧ μ.cm = (e.op i).cm := by
  obtain ⟨a, b, c⟩ := (X.rel e he _ (half hi)).path _ (two i) hr
  exact X.maker (leaf_sound X.nc (chain es) ms _ (by
    have := (X.ok he).eras; have := P.era_mono (X.ok he).since; have := P.X_ge; omega) _ _ a _ b c
    (fun _ hc => X.inSub he (half hi) (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inr hc)))
    fun _ hc => X.vsub e he (List.mem_append_left _ hc))
/-- Values. -/
theorem value {μ : Mk es} (h : μ.ok ms) {o : P.Opening} (ho : o.calls ⊆ C) (e : μ.cm = o.cm) : μ.v = o.v := by
  have := X.nc _ (X.mkMem h) (.cm o.ow o.a o.j o.v) (ho (by simp [Opening.calls])) e
  rcases μ with z | m <;> exact (Call.cm.inj this).2.2.2
/-- Gaps. -/
theorem gap {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) {f} (h0 : e.β i ≤ f) (h1 : f < P.ix e.x.f.sd.br e.x.f.l) :
    (e.op i).nf f ∉ F (chain es) f := by
  obtain ⟨a, b, T, c, d⟩ := (X.rel e he _ (half hi)).read _ (two i) hr f h0 h1
  simp only [stmt, List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at c
  have := read_sound X.nc (F (pre (chain es) e.x.f.l) f) _ _ a b (c ▸ d)
    (fun _ hc => X.inSub he (half hi) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩)))
    (fun _ hc => X.vsub e he (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩))))
  intro hm
  obtain ⟨y, hy, j, hj, e1, e2⟩ := mem_F.mp hm
  exact this (mem_F.mpr ⟨y, mem_pre.mpr ⟨hy, lt_of_era (P := P) (b := e.x.f.sd.br) (by omega)⟩, j, hj, e1, e2⟩)

theorem showsAll {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) : ShowsAll e.x.f i (e.op i) := by
  have r := X.rel e he _ (half hi)
  refine ⟨?_, fun hp => ?_⟩
  · rw [X.tie0 he hi, r.y0 _ (two i)]; simp [Wit.ycall, hr, stmt, Opening.nf, Opening.y]
  · rw [X.tie1 he hp hi, r.y1 hp _ (two i)]; simp [Wit.ycall, hr, stmt, hp, Opening.nf, Opening.y]
theorem files {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) :
    P.filed (e.x.slot i) = (e.op i).nf (P.era e.x.t) := by
  obtain ⟨a, b⟩ := X.showsAll he hi hr
  rcases era_window (P := P) (X.ok he).since (X.ok he).till with h | h
  · simp [filed, Mined.slot, h, a]
  · simp [filed, Mined.slot, h.2, b h.1]

/-- Ports. -/
theorem port_B {e} (he : e ∈ es) {g} (hg : g < groups e.n) {B} (hB : Call.nm B ∈ C1) (ea : e.x.f.sd.as[g]? = some (P.name B)) :
    (e.plan g).B = B := by
  have := Call.nm.inj (X.s1 (.nm (e.q g).B) (X.tieMem he hg (by simp)) _ hB
    (Option.some.inj ((X.tie e he g hg).a.symm.trans ea)))
  rw [← this]; exact (X.rel e he g hg).B.symm
theorem same_G {e e'} (he : e ∈ es) (he' : e' ∈ es) (ea : e.x.f.sd.as = e'.x.f.sd.as) : groups e.n = groups e'.n :=
  have z {e} (he : e ∈ es) : 0 < groups e.n := half (Nat.lt_of_lt_of_eq (Nat.succ_pos _) (X.ok he).shape)
  congrArg (groups ·.n) (plan_eq X.nc (X.planSub he (z he)) (X.planSub he' (z he'))
    ((X.port_B he (z he) (X.tieMem he' (z he') (by simp)) (ea ▸ (X.tie e' he' 0 (z he')).a)).trans (X.rel e' he' 0 (z he')).B))
theorem same_a {e e'} (he : e ∈ es) (he' : e' ∈ es) (ea : e.x.f.sd.as = e'.x.f.sd.as) {g} (hg : g < groups e.n) :
    e.plan g = e'.plan g :=
  have hg' := X.same_G he he' ea ▸ hg
  plan_eq X.nc (X.planSub he hg) (X.planSub he' hg')
    ((X.port_B he hg (X.tieMem he' hg' (by simp)) (ea ▸ (X.tie e' he' g hg').a)).trans (X.rel e' he' g hg').B)
theorem sSub {e} (he : e ∈ es) : P.scalls e.x.f.sd e.x.f.parts ⊆ C1 := fun _ hc => X.tsub e he (List.mem_append_left _ hc)
theorem same_m {e} (he : e ∈ es) {s ps} (hs : P.scalls s ps ⊆ C1) (l : s.lams = ps.map P.lam) (em : P.tid e.x.f.sd = P.tid s) :
    e.x.f.sd = s ∧ e.x.f.parts = ps := signed_eq X.s1 (X.sSub he) hs (X.ok he).lam l em

/-- Both readers of a_g hold one B. -/
theorem link {e} (he : e ∈ es) {g} (hg : g < groups e.n) : (e.w g).sm' = (e.w (prev e.n g)).sm ∧
    (e.w g).acc' = (e.w (prev e.n g)).acc ∧ (e.w g).rem' = (e.w (prev e.n g)).rem ∧ (e.w g).kd = (e.w (prev e.n g)).kd := by
  have a := (X.port_B he (prev_lt hg) (X.tieMem he hg (by simp)) (X.tie e he g hg).a').trans (X.rel e he g hg).B'
  have s := X.seatSub he hg
  have p := X.planSub he (prev_lt hg)
  simp only [Wit.seatCalls, Plan.calls, List.cons_append, List.cons_subset] at s p
  have b := Call.B.inj (X.nc.full s.1 p.1 a.symm)
  exact ⟨b.2.1, b.2.2.1, b.2.2.2.1, (Call.Dk.inj (X.nc.full s.2.1 p.2.1 b.2.2.2.2.1)).2⟩
/-- The off action carries no value. -/
theorem off {e} (he : e ∈ es) (h : e.n / 2 < groups e.n) : e.vin e.n = 0 ∧ e.vout e.n = 0 := by
  have r := X.rel e he _ h
  have v : ∀ c ∈ [Call.dm P.k0 (P.ix e.x.f.sd.br e.x.f.l), .cm P.zero (P.al e.x.f.sd.as (e.n / 2)) 1 0], c ∈ C := fun c hc =>
    X.vsub e he (List.mem_append_right _ (List.mem_append_right _ hc))
  constructor
  · have t := (X.tie e he _ h).n0 _ (two e.n)
    rw [Nat.div_add_mod, Form.N0, if_neg (lt_irrefl _)] at t
    have y := Call.nm.inj (X.s1 _ (X.tsub e he (by simp [tieCalls])) _ (X.yMem he h).1 t)
    have := X.nc.full (v _ (by simp)) (X.inSub he h (by simp [Wit.inCalls, stmt])) (y.trans (r.y0 _ (two e.n)))
    refine r.dummy _ (two e.n) ?_
    unfold Wit.ycall at this
    split_ifs at this with hr
    simpa using hr
  · have t := X.cm_eq he h
    rw [Form.cm, List.getD_eq_default _ _ (X.ok he).shape.le] at t
    exact (Call.cm.inj (X.nc (.cm _ _ _ _) (v _ (by simp)) _ (X.outMem he h) t)).2.2.2.symm
/-- Balance: the per-action balance summed round the ring. -/
theorem balance {e} (he : e ∈ es) : ((∑ i ∈ Finset.range e.n, e.vin i : ℕ) : ℤ) =
    (∑ i ∈ Finset.range e.n, e.vout i : ℕ) + e.x.f.fee + e.x.f.sd.vbal := by
  have o := X.ok he
  have key : ∀ g < groups e.n, ∑ i ∈ Finset.range (2 * g + 2), e.vin i ≤ (g + 1) * 2 ^ 52 ∧
      ∑ i ∈ Finset.range (2 * g + 2), e.vout i ≤ (g + 1) * 2 ^ 52 ∧ (((e.w g).sm : ℤ) - (e.w 0).sm' -
      (∑ i ∈ Finset.range (2 * g + 2), e.vin i : ℕ) + (∑ i ∈ Finset.range (2 * g + 2), e.vout i : ℕ) + e.x.f.fee +
      e.x.f.sd.vbal) % 2 ^ 64 = 0 := by
    intro g hg
    have st : ∀ g, (2 * g) / 2 = g ∧ (2 * g) % 2 = 0 ∧ (2 * g + 1) / 2 = g ∧ (2 * g + 1) % 2 = 1 := fun g => by omega
    induction g with
    | zero =>
      have r := X.rel e he 0 hg
      have a := r.bal; have b := r.chg; have c := r.vlt 0 (by omega); have d := r.vlt 1 (by omega)
      simp only [stmt, if_true] at a b
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, En.vin, En.vout, st 0, mul_zero, zero_add,
        Nat.reduceDiv, Nat.reduceMod]
      omega
    | succ g ih =>
      have r := X.rel e he _ hg
      have a := r.bal; have b := r.chg; have c := r.vlt 0 (by omega); have d := r.vlt 1 (by omega)
      have l := (X.link he hg).1
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      simp only [stmt, prev, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at a b l
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * (g + 1) + 1),
        Finset.sum_range_succ (n := 2 * (g + 1))]
      rw [show 2 * g + 2 = 2 * (g + 1) from rfl] at i1 i2 i3
      generalize ∑ i ∈ Finset.range (2 * (g + 1)), e.vin i = A at *
      generalize ∑ i ∈ Finset.range (2 * (g + 1)), e.vout i = B at *
      simp only [En.vin, En.vout, st (g + 1)]
      omega
  have n2 : 0 < e.n := Nat.lt_of_lt_of_eq (Nat.succ_pos _) o.shape
  have n3 : e.n < 2 ^ 12 := o.few
  have g0 : 0 < groups e.n := half (i := 0) (by omega)
  have l := (X.link he g0).1
  obtain ⟨k1, k2, k3⟩ := key _ (prev_lt g0)
  have f1 := o.fee1
  have f2 := o.vbal
  have pv : prev e.n 0 < 2 ^ 11 := by simp only [prev, groups, if_true]; omega
  rw [l] at k3
  rcases Nat.mod_two_eq_zero_or_one e.n with c | c
  · rw [show 2 * prev e.n 0 + 2 = e.n by simp only [prev, groups, if_true]; omega] at k1 k2 k3
    omega
  · obtain ⟨z1, z2⟩ := X.off he (by unfold groups; omega)
    rw [show 2 * prev e.n 0 + 2 = e.n + 1 by simp only [prev, groups, if_true]; omega] at k1 k2 k3
    simp only [Finset.sum_range_succ, z1, z2] at k1 k2 k3
    omega

/-- Names. -/
theorem names_name {e} (he : e ∈ es) {i} {o : P.Opening} (hw : o.wide ⊆ C) (hs : o.short ⊆ C1)
    (h : Shows e.x.f i o) : e.real i ∧ e.op i = o := by
  obtain ⟨hi, g, hg, h⟩ := h
  have r := X.rel e he _ (half hi)
  have m1 : Call.nm (o.y g) ∈ C1 := hs (List.mem_map_of_mem (f := fun f => Call.nm (o.y f)) (List.mem_range.mpr hg))
  have m2 : Call.nf o.kx o.cm g ∈ C :=
    hw (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f) (List.mem_range.mpr hg)))
  have fin : ∀ f, (e.w (i / 2)).ycall (i % 2) f ∈ C → P.h ((e.w (i / 2)).ycall (i % 2) f) = o.y g → e.real i ∧ e.op i = o := by
    intro f hf ey
    have := X.nc.full hf m2 ey
    unfold Wit.ycall at this
    split_ifs at this with hr
    exact ⟨hr, opening_eq X.nc (X.opSub he hi) (fun _ hc => hw (List.mem_append_left _ hc)) (Call.nf.inj this).2.1⟩
  rcases h with h | h
  · have := Call.nm.inj (X.s1 _ (X.yMem he (half hi)).1 _ m1 ((X.tie0 he hi).symm.trans h))
    exact fin (P.ix e.x.f.sd.br e.x.f.l) (X.inSub he (half hi) (by simp [Wit.inCalls])) ((r.y0 _ (two i)).symm.trans this)
  · cases hp : P.pb e.x.f.sd.br e.x.f.l with
    | false => have := (X.ok he).one hp i hi; have := name_pos (P := P) (o.y g); unfold Opening.nf at h; omega
    | true =>
      have := Call.nm.inj (X.s1 _ (X.yMem he (half hi)).2 _ m1 ((X.tie1 he hp hi).symm.trans h))
      exact fin (P.ix e.x.f.sd.br e.x.f.l + 1) (X.inSub he (half hi) (by simp [Wit.inCalls])) ((r.y1 hp _ (two i)).symm.trans this)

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
def LeavesDiffer (es : List (En P)) (ms : List P.Mint) (t : ℕ) : Prop :=
  ∀ μ μ' : Mk es, μ.ok ms → μ'.ok ms → μ.t < t → μ'.t < t → μ.cm = μ'.cm → μ = μ'
omit X in
def SpentOnce (es : List (En P)) (t : ℕ) : Prop := ∀ k k' : Fin es.length, ∀ i i', es[k].x.t ≤ t → es[k'].x.t ≤ t →
  i < es[k].n → i' < es[k'].n → es[k].real i → es[k'].real i' → (es[k].op i).cm = (es[k'].op i').cm → k = k' ∧ i = i'

theorem window {t} (U : LeavesDiffer es ms t) {k k' : Fin es.length} {i i'} (ht : es[k'].x.t ≤ t) (hi : i < es[k].n)
    (hi' : i' < es[k'].n) (hr : es[k].real i) (hr' : es[k'].real i') (e : (es[k].op i).cm = (es[k'].op i').cm) :
    ¬ (k < k' ∨ (k = k' ∧ i < i')) := by
  intro lt
  obtain ⟨le, ps⟩ := X.order hi hi' lt
  have eo := opening_eq X.nc (X.opSub (mem k) hi) (X.opSub (mem k') hi') e
  obtain ⟨μ, hy, a1, a2, a3⟩ := X.leaf (mem k) hi hr
  obtain ⟨μ', hy', b1, b2, b3⟩ := X.leaf (mem k') hi' hr'
  have s := (X.ok (mem k)).since
  have s' := (X.ok (mem k')).since
  obtain rfl := U μ μ' hy hy' (by omega) (by omega) (a3.trans (e.trans b3.symm))
  have fl := X.files (mem k) hi hr
  have e1 : P.era μ.t ≤ P.era es[k].x.t := P.era_mono (by omega)
  have e2 : P.era es[k].x.t ≤ P.era es[k'].x.t := P.era_mono le
  obtain ⟨sh0, sh1⟩ := X.showsAll (mem k') hi' hr'
  by_cases c : P.era es[k].x.t < P.ix es[k'].x.f.sd.br es[k'].x.f.l
  · exact X.gap (mem k') hi' hr' (by omega) c
      (mem_F.mpr ⟨_, List.mem_map_of_mem (mem k), i, hi, rfl, by rw [fl, eo]⟩)
  · by_cases c' : P.era es[k].x.t = P.ix es[k'].x.f.sd.br es[k'].x.f.l
    · exact ps.1 ⟨c', by rw [fl, eo, c']; exact sh0.symm⟩
    · rcases era_window (P := P) s' (X.ok (mem k')).till with h | h
      · omega
      · have c'' : P.era es[k].x.t = P.ix es[k'].x.f.sd.br es[k'].x.f.l + 1 := by omega
        exact ps.2 ⟨h.1, c'', by rw [fl, eo, c'']; exact (sh1 h.1).symm⟩

theorem once_of {t} (U : LeavesDiffer es ms t) : SpentOnce es t := by
  intro k k' i i' ht ht' hi hi' hr hr' e
  have a := X.window U ht' hi hi' hr hr' e
  have b := X.window U ht hi' hi hr' hr e.symm
  simp only [not_or, not_and, not_lt] at a b
  have : k = k' := le_antisymm b.1 a.1
  exact ⟨this, le_antisymm (b.2 this.symm) (a.2 this)⟩

omit X in
theorem plan_c {e : En P} {i} {q : P.Plan} (h : e.plan (i / 2) = q) :
    (e.w (i / 2)).c (i % 2) = if i % 2 = 0 then q.c0 else q.c1 := by
  rcases Nat.mod_two_eq_zero_or_one i with c | c <;> rw [c, ← h] <;> rfl
/-- Two forms with one list a are one form. -/
theorem plan_once {t} (O : SpentOnce es t) {k k' : Fin es.length} (ht : es[k].x.t ≤ t) (ht' : es[k'].x.t ≤ t)
    (ea : es[k].x.f.sd.as = es[k'].x.f.sd.as) : k = k' := by
  have sm := fun {g} => X.same_a (mem k) (mem k') ea (g := g)
  by_cases hr : ∃ i < es[k].n, es[k].real i
  · obtain ⟨i, hi, hr⟩ := hr
    have c := (plan_c (sm (half hi))).trans (plan_c rfl).symm
    simp only [Wit.c, hr, if_true] at c
    split_ifs at c with hr'
    exact (O k k' i i ht ht' hi (lt_of_lt_of_eq hi (congrArg (·.n) (sm (half hi)))) hr hr' (Option.some.inj c)).1
  · have z : ∑ i ∈ Finset.range es[k].n, es[k].vin i = 0 := Finset.sum_eq_zero fun i hi =>
      (X.rel _ (mem k) _ (half (Finset.mem_range.mp hi))).dummy _ (two i) (by
        by_contra c; exact hr ⟨i, Finset.mem_range.mp hi, by simpa using c⟩)
    have b := X.balance (mem k)
    have f0 := (X.ok (mem k)).fee0
    rw [z] at b
    have ne := X.tr.funded _ (List.mem_map_of_mem (mem k)) (by omega)
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ne
    have id := congrArg (·.id) (sm (half (i := 0) (Nat.lt_of_lt_of_eq (Nat.succ_pos _) (X.ok (mem k)).shape)))
    simp only [Wit.plan, idOf, hd, List.head?_cons] at id
    have m1 : d ∈ P.tins es[k].x.f.sd.rest := by rw [hd]; simp
    have m2 : d ∈ P.tins es[k'].x.f.sd.rest := List.mem_of_mem_head? (by rw [← id]; simp)
    have pw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.pairwise_flatMap.mp X.tr.once).2)
    rcases lt_trichotomy k k' with c | c | c
    · exact absurd rfl (pw k k' k.2 k'.2 c d m1 d m2)
    · exact c
    · exact absurd rfl (pw k' k k'.2 k.2 c d m2 d m1)

/-- Leaves differ. -/
theorem differ (t : ℕ) : LeavesDiffer es ms t := by
  induction t with
  | zero => intro _ _ _ _ h; omega
  | succ t ih =>
    intro μ μ' h h' ht ht' e
    have c := X.nc _ (X.mkMem h) _ (X.mkMem h') e
    have al : ∀ z : Fin es.length × ℕ, z.2 < es[z.1].n → P.alc es[z.1].x.f.sd.as (z.2 / 2) ∈ C1 := fun z hz =>
      X.tieMem (mem _) (half hz) (by simp)
    rcases μ with z | m <;> rcases μ' with z' | m' <;> have c := Call.cm.inj c
    · have a := Call.bg.inj (X.s1 _ (al z h) _ (al z' h') (congrArg P.fmt c.2.1))
      have b := Call.bA.inj (X.s1 _ (X.tsub _ (mem z.1) (by simp [tieCalls])) _ (X.tsub _ (mem z'.1) (by simp [tieCalls]))
        (congrArg P.bits a.1))
      exact congrArg _ (Prod.ext (X.plan_once (X.once_of ih) (Nat.le_of_lt_succ ht) (Nat.le_of_lt_succ ht') b) (by omega))
    · cases X.s1 _ (al z h) _ (X.msub _ h').2 (congrArg P.fmt c.2.1)
    · cases X.s1 _ (X.msub _ h).2 _ (al z' h') (congrArg P.fmt c.2.1)
    · have a := Call.bm.inj (X.s1 _ (X.msub _ h).2 _ (X.msub _ h').2 (congrArg P.fmt c.2.1))
      exact congrArg _ (List.inj_on_of_nodup_map X.valid.places h h' (Prod.ext a.1 (by omega)))
theorem leaves_differ {μ μ' : Mk es} (h : μ.ok ms) (h' : μ'.ok ms) (e : μ.cm = μ'.cm) : μ = μ' :=
  X.differ (μ.t + μ'.t + 1) μ μ' h h' (by omega) (by omega) e
theorem spent_once {k k' : Fin es.length} {i i'} (hi : i < es[k].n) (hi' : i' < es[k'].n) (hr : es[k].real i)
    (hr' : es[k'].real i') (e : (es[k].op i).cm = (es[k'].op i').cm) : k = k' ∧ i = i' :=
  X.once_of (X.differ (es[k].x.t + es[k'].x.t)) k k' i i' (by omega) (by omega) hi hi' hr hr' e
theorem one_plan {k k' : Fin es.length} (ea : es[k].x.f.sd.as = es[k'].x.f.sd.as) : k = k' :=
  X.plan_once (X.once_of (X.differ (es[k].x.t + es[k'].x.t))) (by omega) (by omega) ea
end Ctx
end BranchLedgers.Par
