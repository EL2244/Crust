import BranchLedger.Steps
/-! The safety events and the seats, on witnesses. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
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

def outsL (es : List (En P)) : List (P.Cm × ℕ) := es.flatMap fun e => (List.range e.n).map fun j => (e.out j, e.vout j)
def insL (es : List (En P)) : List (P.Cm × ℕ) :=
  es.flatMap fun e => ((List.range e.n).filter fun i => ((e.w (i / 2)).ins (i % 2)).real).map fun i => ((e.op i).cm, e.vin i)
theorem pool_eq (es : List (En P)) (h : ∀ e ∈ es, (∀ i < e.n, ((e.w (i / 2)).ins (i % 2)).real = false → e.vin i = 0) ∧
    ((∑ i ∈ Finset.range e.n, e.vin i : ℕ) : ℤ) = (∑ i ∈ Finset.range e.n, e.vout i : ℕ) + e.x.f.fee + e.x.f.sd.vbal) :
    - ((chain es).map fun x => x.f.sd.vbal + (x.f.fee : ℤ)).sum =
      (((outsL es).map (·.2)).sum : ℕ) - (((insL es).map (·.2)).sum : ℕ) := by
  induction es with
  | nil => simp [outsL, insL]
  | cons e es ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨r, b⟩ := h e List.mem_cons_self
    have d := sum_filter (List.range e.n) (fun i => ((e.w (i / 2)).ins (i % 2)).real) e.vin fun i hi => r i (List.mem_range.mp hi)
    rw [sum_range] at d
    simp only [outsL, insL, List.map_cons, List.flatMap_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_map, Function.comp_def, Nat.cast_add] at ih ⊢
    rw [show (fun i => e.vin i) = e.vin from rfl, d, sum_range]
    omega
/-- Round the ring: rem falls from tm, one shift a seat, at distinct places set in acc and seated so far. -/
theorem count (G tm : ℕ) (acc rem : ℕ → ℕ) (s : ℕ → Option ℕ) (h : ∀ g < G,
    Step (if g = 0 then 0 else acc (g - 1)) (if g = 0 then tm else rem (g - 1)) (acc g) (rem g) (s g)) : ∀ g < G,
    ∃ S : Finset ℕ, (∀ p ∈ S, (acc g).testBit p = true ∧ ∃ i ≤ g, s i = some p) ∧ rem g = tm / 2 ^ S.card := by
  have step : ∀ g a0 r0 (S : Finset ℕ), Step a0 r0 (acc g) (rem g) (s g) → (∀ p ∈ S, a0.testBit p = true ∧ ∃ i ≤ g, s i = some p) →
      r0 = tm / 2 ^ S.card → ∃ S : Finset ℕ, (∀ p ∈ S, (acc g).testBit p = true ∧ ∃ i ≤ g, s i = some p) ∧
        rem g = tm / 2 ^ S.card := fun g a0 r0 S st a b => by
    cases hs : s g with
    | none => rw [hs] at st; exact ⟨S, st.1 ▸ a, st.2.trans b⟩
    | some p =>
      rw [hs] at st
      have np : p ∉ S := fun m => by simpa [st.1] using (a p m).1
      refine ⟨insert p S, fun q hq => ?_, by rw [Finset.card_insert_of_notMem np, st.2.2, b, Nat.div_div_eq_div_mul, pow_succ]⟩
      rw [st.2.1, Nat.testBit_or]
      rcases Finset.mem_insert.mp hq with rfl | m
      exacts [⟨by simp, g, le_rfl, hs⟩, ⟨by simp [(a q m).1], (a q m).2⟩]
  intro g
  induction g with
  | zero => exact fun hg => step 0 0 tm ∅ (h 0 hg) (by simp) (by simp)
  | succ g ih =>
    intro hg
    obtain ⟨S, a, b⟩ := ih (by omega)
    exact step _ _ _ S (h _ hg) (fun p hp => ⟨(a p hp).1, (a p hp).2.imp fun _ x => ⟨x.1.trans (Nat.le_succ _), x.2⟩⟩) b

namespace Ctx
variable {len : ℕ} {es : List (En P)} {ms : List P.Mint} {C C1 : List P.Cl} (X : Ctx len es ms C C1)
include X

/-- A real input is not live. -/
theorem not_live {e} (he : e ∈ es) {i} (hi : i < e.n) (hr : e.real i) : ¬ Live len (chain es) ms (e.op i) := by
  rintro ⟨β, h1, h2⟩
  obtain ⟨μ, hy, -, a2, a3⟩ := X.maker h1
  obtain ⟨μ', hy', b1, b2, b3⟩ := X.leaf he hi hr
  obtain rfl := X.leaves_differ hy hy' (a3.trans b3.symm)
  have s := (X.ok he).since
  have s' := (X.ok he).eras
  exact h2 (P.era e.x.t) (a2 ▸ P.era_mono (by omega)) (by omega)
    (mem_F.mpr ⟨_, List.mem_map_of_mem he, i, hi, rfl, X.files he hi hr⟩)

theorem no_sup {cl : List P.Opening} (hc : ∀ o ∈ cl, o.calls ⊆ C) (nd : cl.Nodup) (lv : ∀ o ∈ cl, Live len (chain es) ms o) :
    ((cl.map (·.v)).sum : ℕ) ≤ pool (chain es) (ms.filter (·.t + P.mat < len)) := by
  have mo : ∀ μ : Mk es, μ.ok ms → μ.t < len → ∀ o : P.Opening, o.calls ⊆ C → μ.cm = o.cm →
      (o.cm, o.v) ∈ (ms.filter (·.t + P.mat < len)).map (fun m => (m.cm, m.v)) ++ outsL es := fun μ h lt o ho e => by
    rw [← e, ← X.value h ho e]
    rcases μ with z | m
    exacts [List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem z.1, List.mem_map.mpr ⟨_, List.mem_range.mpr h, rfl⟩⟩),
      List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨h, decide_eq_true lt⟩, rfl⟩)]
  have mi : ∀ z ∈ insL es, ∃ e ∈ es, ∃ i < e.n, e.real i ∧ z = ((e.op i).cm, (e.op i).v) := by
    intro z hz
    obtain ⟨e, he, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact ⟨e, he, i, List.mem_range.mp h1, h2, rfl⟩
  have le := sum_le_of_sub (l := insL es ++ cl.map fun o => (o.cm, o.v)) (l' := (ms.filter (·.t + P.mat < len)).map (fun m => (m.cm, m.v)) ++ outsL es) (·.2)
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
        obtain ⟨y, hy, lt, -, e⟩ := X.leaf hx hi hr
        exact mo y hy (lt.trans ((X.ok hx).since.trans_lt (X.valid.below _ (List.mem_map_of_mem hx)))) _ (X.opSub hx hi) e,
      fun z hz => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hz
        obtain ⟨β, h1, -⟩ := lv o ho
        obtain ⟨y, hy, lt, -, e⟩ := X.maker h1
        exact mo y hy lt o (hc o ho) e⟩)
  have := pool_eq es fun e he => ⟨fun i hi => (X.rel e he _ (half hi)).dummy _ (two i), X.balance he⟩
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def] at le
  unfold pool
  omega

theorem no_dbl {V : View P} (e1 : V.ch = chain es) (e2 : V.ms = ms) (hw : ∀ o ∈ V.named, o.wide ⊆ C)
    (hs : ∀ o ∈ V.named, o.short ⊆ C1) : ¬ V.Dbl := by
  rw [View.Dbl, e1, e2]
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
    have := (X.same_m (mem m) (X.sSub (mem m')) (X.ok (mem m')).lam e).1
    obtain rfl := X.one_plan (congrArg (·.as) this)
    exact ne (Fin.ext (e1.symm.trans e1'))
  · refine nd ?_
    have : (chain es).flatMap (·.f.cms) = es.flatMap fun e => (List.range e.n).map e.out := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun e he => X.cms_eq he
    rw [this]
    refine List.nodup_append.mpr ⟨(List.Nodup.of_map _ X.valid.places).map_on fun m h m' h' e =>
      Sum.inr.inj (X.leaves_differ (μ := .inr m) (μ' := .inr m') h h' e), nodup_pos _ _ _ (fun _ => List.nodup_range)
      fun k k' j hj j' hj' e => Prod.mk.inj (Sum.inl.inj (X.leaves_differ (μ := .inl (k, j)) (μ' := .inl (k', j'))
        (List.mem_range.mp hj) (List.mem_range.mp hj') e)), fun a ha b hb e => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨k, rfl⟩ := index hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb'
    cases X.leaves_differ (μ := .inr m) (μ' := .inl (k, j)) hm (List.mem_range.mp hj) e

/-- The step against a log entry. -/
theorem logged {e} (he : e ∈ es) {r : P.Req} (h1 : r.wide ⊆ C) (h2 : r.short ⊆ C1) (em : P.tid e.x.f.sd = P.tid r.sd) :
    (e.x.f.sd = r.sd ∧ e.x.f.parts = r.parts) ∧ (∀ i < e.n, (e.w (i / 2)).c (i % 2) = r.c i) ∧ e.x.f.fee ≤ r.cap ∧
      e.x.f.l ≤ r.lmax ∧ e.x.f.cm0 = r.out e.x.f.fee 0 := by
  have sd := X.same_m he (List.append_subset.mp h2).1 rfl em
  have ea : e.x.f.sd.as = r.as := by rw [sd.1]; rfl
  have en : e.n = r.n := by rw [En.n, sd.1]; rfl
  have sm : ∀ g < groups e.n, e.plan g = r.plan g := fun g hg => plan_eq X.nc (X.planSub he hg)
    (fun _ hc => h1 (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr (en ▸ hg), hc⟩)) (X.port_B he hg
      (h2 (List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_range.mpr (en ▸ hg), rfl⟩))) (by simp [ea, Req.as, ← en, hg]))
  have g0 : 0 / 2 < groups e.n := half (Nat.lt_of_lt_of_eq (Nat.succ_pos _) (X.ok he).shape)
  have rl := X.rel e he 0 g0
  refine ⟨sd, fun i hi => (plan_c (sm _ (half hi))).trans ?_, rl.fee.trans_eq (congrArg (·.cap) (sm 0 g0)),
    rl.last.trans_eq (congrArg (·.lmax) (sm 0 g0)), (X.cm_eq he g0).trans ?_⟩
  · split_ifs <;> exact congrArg r.c (by omega)
  · have c : (e.w 0).v' 0 + e.x.f.fee = _ := rl.chg
    have w : (e.w 0).w = r.w := congrArg (·.w) (sm 0 g0)
    have ow : (e.w 0).ow 0 = r.ow 0 := congrArg (·.ow) (sm 0 g0)
    simp only [En.out, En.call, En.vout, Nat.zero_div, Nat.zero_mod, ow, ea, show (e.w 0).v' 0 = r.w - e.x.f.fee by omega]
    rfl
/-- Witnesses of a ring on a file's kd give at least t distinct places below N; each place with no raw entry has a group below R whose inner port is on that place's key. -/
theorem seats {e} (he : e ∈ es) {φ : P.File} (hφ : φ.calls ⊆ C) {g0} (h0 : g0 < groups e.n) (kd : (e.w g0).kd = φ.kd) :
    ∃ S : Finset ℕ, φ.t ≤ S.card ∧ ∀ p ∈ S, p < φ.N ∧
      (φ.raw p = none → ∃ g < groups e.n, g < e.x.f.sd.R ∧ ∃ k, (e.r g).1 = P.Lk k (φ.Y p)) := by
  have one : ∀ g < groups e.n, (e.w g).kd = (e.w 0).kd := fun g => by
    induction g with
    | zero => exact fun _ => rfl
    | succ g ih => exact fun hg => (X.link he hg).2.2.2.trans (ih (by omega))
  simp only [File.calls, List.cons_subset, List.append_subset] at hφ
  have po := fun g (hg : g < groups e.n) => Call.po.inj (X.nc.full (X.seatSub he hg (by simp [Wit.seatCalls])) hφ.1
    ((X.rel e he g hg).po.symm.trans ((one g hg).trans ((one g0 h0).symm.trans kd))))
  have z : 0 < groups e.n := by omega
  obtain ⟨S, a, b⟩ := count (groups e.n) (2 ^ φ.t - 1) (fun g => (e.w g).acc) (fun g => (e.w g).rem)
    (fun g => if (e.w g).seat.on then some (pos (e.w g).seat.path) else none) (fun g hg => by
      have := (X.rel e he g hg).step
      rw [(po g hg).2.2, (X.link he hg).2.1, (X.link he hg).2.2.1] at this
      by_cases c : g = 0 <;> simpa only [prev, c, if_true, if_false] using this) _ (prev_lt z)
  rw [← (X.link he z).2.2.1, (X.rel e he 0 z).close rfl] at b
  refine ⟨S, (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).mp (by
    have := (Nat.div_eq_zero_iff_lt (by positivity)).mp b.symm; omega), fun p hp => ?_⟩
  obtain ⟨-, g, hg, c⟩ := a p hp
  replace hg := hg.trans_lt (prev_lt z)
  have r := X.rel e he g hg
  have s := X.seatSub he hg
  simp only [Wit.seatCalls, List.cons_append, List.nil_append, List.cons_subset] at s
  split_ifs at c with on
  obtain ⟨l4, cl⟩ := r.seat on
  obtain ⟨q, ⟨lt, eq⟩, x, -⟩ := descend X.nc 2 φ.lf _ 0 _ 0 (by rw [l4, cl, (po g hg).1]; rfl) s.2.2.2.2.2
    (by rw [l4]; exact hφ.2.1)
  obtain rfl : q = p := by rw [eq, Option.some.inj c]; simp
  have m : ∀ c ∈ [φ.lc q, .vk (φ.Y q)], c ∈ C := fun c hc =>
    hφ.2.2 (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by rw [l4] at lt; omega), hc⟩)
  by_cases rw : q < φ.N ∧ φ.raw q ≠ none
  · exact ⟨rw.1, fun c => absurd c rw.2⟩
  have y := X.nc.full s.2.2.2.1 (m _ (by simp)) (x.trans (show φ.lf q = P.h (φ.lc q) by
    unfold File.lf; cases h : φ.raw q <;> simp_all [Option.filter, not_lt.mpr]))
  unfold File.lc at y
  split_ifs at y with n
  refine ⟨n, fun _ => ⟨g, hg, not_le.mp fun le => by simp [r.shown le] at on, (e.w g).seat.k, r.pc.trans ?_⟩⟩
  rw [Call.vk.inj (X.nc.full s.2.2.2.2.1 (m _ (by simp)) (Call.kd.inj y).1)]

variable {V : View P} (e0 : V.len = len) (e1 : V.ch = chain es) (e2 : V.ms = ms) (l1 : ∀ z ∈ V.lg, z.2.wide ⊆ C)
  (l2 : ∀ z ∈ V.lg, z.2.short ⊆ C1) (hw : ∀ o ∈ V.named, o.wide ⊆ C) (hs : ∀ o ∈ V.named, o.short ⊆ C1)
include e1 l1 l2 hw hs
include e0 e2 in
theorem no_dev : ¬ V.Dev := by
  rw [View.Dev, e0, e1, e2]
  rintro ⟨x, hx, z, hz, em, h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, sm, b, c, d⟩ := X.logged he (l1 z hz) (l2 z hz) em
  rcases h with h | h | h | h | ⟨o, ho, i, hi, h | h⟩
  · exact h.elim (· a.1) (· a.2)
  · omega
  · omega
  · exact h d
  · have ci := (sm i hi).trans h.1
    simp only [Wit.c] at ci
    split_ifs at ci with hr
    obtain rfl := opening_eq X.nc (X.opSub he hi) (fun _ hc => hw o ho (List.mem_append_left _ hc)) (Option.some.inj ci)
    exact h.2.elim (fun c => c (X.showsAll he hi hr)) (X.not_live he hi hr)
  · obtain ⟨hr, eo⟩ := X.names_name he (hw o ho) (hs o ho) h.1
    exact h.2 (by rw [← sm i hi, ← eo]; simp [Wit.c, hr])

theorem thf {Hon} (hf : ∀ φ ∈ V.files, φ.calls ⊆ C) (h : V.Thf Hon) : ∃ e ∈ es, ∃ g < groups e.n, g < e.x.f.sd.R ∧
    ∃ Y k, Hon Y ∧ (e.r g).1 = P.Lk k Y ∧ ∀ r, (Y, r) ∈ V.lg → P.tid r.sd ≠ P.tid e.x.f.sd := by
  obtain ⟨φ, hφ, o, ho, kd, x, hx, i, sh, few⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (e1 ▸ hx)
  obtain ⟨hr, eo⟩ := X.names_name he (hw o ho) (hs o ho) sh
  obtain ⟨S, t, a⟩ := X.seats he (hf φ hφ) (half sh.1) ((congrArg (·.kd) eo).trans kd)
  by_contra no
  refine absurd (few S fun p hp => ⟨(a p hp).1, or_iff_not_imp_left.mpr fun hon => by_contra fun c => ?_⟩) (not_lt.mpr t)
  obtain ⟨g, hg, lt, k, pc⟩ := (a p hp).2 (not_not.mp hon).1
  refine no ⟨e, he, g, hg, lt, _, k, (not_not.mp hon).2, pc, fun r m em => c ⟨r, m, em, ?_⟩⟩
  rw [← (X.logged he (l1 _ m) (l2 _ m) em.symm).2.1 i sh.1, ← eo]; simp [Wit.c, hr]
end Ctx
end BranchLedgers.Par
