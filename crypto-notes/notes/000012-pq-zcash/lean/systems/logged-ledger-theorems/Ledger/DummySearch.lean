import Ledger.HonestRelease
/-! The search for dummies, and Frz. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}

variable (P) in
def dname (s : P.K) (f : ℕ) : ℕ := P.name (P.h (.dm s f))
variable (P) in
/-- x may serve: its name of era e avoids A0 and, if p, its name of era e + 1 avoids A1. -/
def serves (e : ℕ) (p : Bool) (A0 A1 : List ℕ) (x : P.K) : Bool :=
  decide (P.dname x e ∉ A0 ∧ (p = true → P.dname x (e + 1) ∉ A1))
variable (P) in
/-- Slot by slot, the first of the coins seq i 0 .. seq i N that serves beside the earlier choices. -/
def pick (seq : ℕ → ℕ → P.K) (N e : ℕ) (p : Bool) (A0 A1 : List ℕ) : ℕ → Option (ℕ → P.K)
  | 0 => some fun i => seq i 0
  | m+1 => (pick seq N e p A0 A1 m).bind fun s =>
      ((List.range (N + 1)).find? fun t => P.serves e p (A0 ++ (List.range m).map fun i => P.dname (s i) e)
        (A1 ++ (List.range m).map fun i => P.dname (s i) (e + 1)) (seq m t)).map fun t => Function.update s m (seq m t)
variable (P) in
def dwide (seq : ℕ → ℕ → P.K) (n N e : ℕ) : List P.Cl :=
  (List.range n).flatMap fun i => (List.range (N + 1)).flatMap fun t => [.dm (seq i t) e, .dm (seq i t) (e + 1)]
variable (P) in
def dshort (seq : ℕ → ℕ → P.K) (n N e : ℕ) : List P.Cl := (P.dwide seq n N e).map fun c => .nm (P.h c)

/-- Each refused coin uses up a name. -/
theorem counting {K : Type} (g0 g1 : K → ℕ) (s : ℕ → K) (N : ℕ) (A0 A1 : List ℕ) (hN : A0.length + A1.length ≤ N)
    (i0 : ∀ t ≤ N, ∀ t' ≤ N, g0 (s t) = g0 (s t') → t = t') (i1 : ∀ t ≤ N, ∀ t' ≤ N, g1 (s t) = g1 (s t') → t = t') :
    ∃ t ≤ N, g0 (s t) ∉ A0 ∧ g1 (s t) ∉ A1 := by
  by_contra c
  push Not at c
  have a : ∀ (g : K → ℕ) (A : List ℕ), (∀ t ≤ N, ∀ t' ≤ N, g (s t) = g (s t') → t = t') →
      ((Finset.range (N + 1)).filter fun t => g (s t) ∈ A).card ≤ A.length := fun g A inj =>
    (Finset.card_le_card_of_injOn (fun t => g (s t)) (t := A.toFinset) (fun t ht => by simpa using (Finset.mem_filter.mp ht).2)
      fun t ht t' ht' e => inj t (by simp at ht; omega) t' (by simp at ht'; omega) e).trans (List.toFinset_card_le _)
  have b := Finset.card_le_card (s := Finset.range (N + 1)) (t := ((Finset.range (N + 1)).filter fun t => g0 (s t) ∈ A0) ∪
      (Finset.range (N + 1)).filter fun t => g1 (s t) ∈ A1) fun t ht => by
    have := c t (by simp at ht; omega)
    simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have d := Finset.card_union_le ((Finset.range (N + 1)).filter fun t => g0 (s t) ∈ A0)
    ((Finset.range (N + 1)).filter fun t => g1 (s t) ∈ A1)
  have := a g0 A0 i0
  have := a g1 A1 i1
  simp only [Finset.card_range] at b; omega

theorem pick_spec {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) (seq : ℕ → ℕ → P.K)
    (n N e : ℕ) (p : Bool) (A0 A1 : List ℕ) (hN : A0.length + A1.length + 2 * n ≤ N)
    (inj : ∀ i < n, ∀ t ≤ N, ∀ t' ≤ N, seq i t = seq i t' → t = t')
    (hw : P.dwide seq n N e ⊆ C) (hs : P.dshort seq n N e ⊆ C1) : ∀ m ≤ n, ∃ s, P.pick seq N e p A0 A1 m = some s ∧
      ∀ i < m, (P.dname (s i) e ∉ A0 ∧ ∀ j < i, P.dname (s j) e ≠ P.dname (s i) e) ∧
        (p = true → P.dname (s i) (e + 1) ∉ A1 ∧ ∀ j < i, P.dname (s j) (e + 1) ≠ P.dname (s i) (e + 1)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨_, rfl, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨s, hs', sp⟩ := ih (by omega)
    have ij : ∀ f, f = e ∨ f = e + 1 → ∀ t ≤ N, ∀ t' ≤ N, P.dname (seq m t) f = P.dname (seq m t') f → t = t' := by
      intro f hf t ht t' ht' x
      have mm : ∀ t ≤ N, Call.dm (seq m t) f ∈ P.dwide seq n N e := fun t ht =>
        List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), by
          rcases hf with rfl | rfl <;> simp⟩⟩
      exact inj m hm t ht t' ht' (Call.dm.inj (nc.full (hw (mm t ht)) (hw (mm t' ht')) (Call.nm.inj
        (s1 _ (hs (List.mem_map_of_mem (mm t ht))) _ (hs (List.mem_map_of_mem (mm t' ht'))) x)))).1
    obtain ⟨t, ht, g0, g1⟩ := counting (P.dname · e) (P.dname · (e + 1)) (seq m) N
      (A0 ++ (List.range m).map fun i => P.dname (s i) e) (A1 ++ (List.range m).map fun i => P.dname (s i) (e + 1))
      (by simp; omega) (ij e (Or.inl rfl)) (ij _ (Or.inr rfl))
    cases hf : (List.range (N + 1)).find? fun t => P.serves e p (A0 ++ (List.range m).map fun i => P.dname (s i) e)
        (A1 ++ (List.range m).map fun i => P.dname (s i) (e + 1)) (seq m t) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf t (List.mem_range.mpr (by omega)))
        (by simp only [serves, decide_eq_true_eq, not_not]; exact ⟨g0, fun _ => g1⟩)
    | some u =>
      have gu := List.find?_some hf
      simp only [serves, decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_range, not_or, not_exists, not_and] at gu
      refine ⟨Function.update s m (seq m u), by simp only [pick, hs', Option.bind_some, hf, Option.map_some], fun i hi => ?_⟩
      have lo : ∀ j < m, Function.update s m (seq m u) j = s j := fun j hj => Function.update_of_ne (by omega) _ _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
      · rw [lo i c]
        exact ⟨⟨(sp i c).1.1, fun j hj => lo j (by omega) ▸ (sp i c).1.2 j hj⟩,
          fun hp => ⟨((sp i c).2 hp).1, fun j hj => lo j (by omega) ▸ ((sp i c).2 hp).2 j hj⟩⟩
      · rw [Function.update_self]
        exact ⟨⟨gu.1.1, fun j hj => lo j hj ▸ gu.1.2 j hj⟩, fun hp => ⟨(gu.2 hp).1, fun j hj => lo j hj ▸ (gu.2 hp).2 j hj⟩⟩

/-- What the adversary names in Frz, with the host's coins. -/
structure Job (P : Par W) where
  r : P.Req
  (l fee : ℕ)
  (B1 B2 : List P.Mined)
  N : List P.Mint
  seq : ℕ → ℕ → P.K
  k : ℕ → P.K
  Yf : ℕ → P.Yt
namespace Job
variable (V : View P) (J : Job P)
def avoid (f : ℕ) : List ℕ := F V.ch f ++ (List.range J.r.n).filterMap fun i => (J.r.ins i).map fun z => z.nf f
def tries : ℕ := (J.avoid V (P.ix J.l)).length + (J.avoid V (P.ix J.l + 1)).length + 2 * J.r.n
def s : Option (ℕ → P.K) :=
  P.pick J.seq (J.tries V) (P.ix J.l) (P.pb J.l) (J.avoid V (P.ix J.l)) (J.avoid V (P.ix J.l + 1)) J.r.n
def wide : List P.Cl := P.dwide J.seq J.r.n (J.tries V) (P.ix J.l)
def short : List P.Cl := P.dshort J.seq J.r.n (J.tries V) (P.ix J.l)
def form (s : ℕ → P.K) : P.Form := J.r.form s J.l J.fee
def next (s : ℕ → P.K) : List P.Mined := V.ch ++ (J.B1 ++ ⟨V.len, J.form s⟩ :: J.B2)
/-- The premise of Frz. -/
structure Premise (Hon : P.Yt → Prop) : Prop where
  ready : Ready V.len V.ch V.ms J.r J.l J.fee
  eras : P.era V.len + 1 < 2 ^ P.dE
  named : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → z ∈ V.named ∧ J.r.file ∈ V.files
  unmoved : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ x ∈ V.ch, ∀ j, ∀ S : Finset ℕ,
    (∀ p ∈ S, p < J.r.file.N ∧ V.Moved Hon J.r.file x.f j z p) → S.card < J.r.file.t
  new : ∀ m ∈ J.N, m.t = V.len
/-- The search ends, the wallet's own witness of every group meets the statement that the next block derives, on the inner port of its
seat, Tie holds, and the native rules pass beside any further forms and mints. -/
def Succeeds : Prop := ∃ s, J.s V = some s ∧ (∀ g < groups J.r.n, (∃ w, Rel (stmt V.ch V.ms (J.form s)) g (J.r.ports s J.l g)
  (J.r.pc J.k J.Yf g) w ∧ w.Rng (J.form s) ∧ (∀ j, (w.ins j).real = false → (w.ins j).β = P.ix J.l) ∧
    w.From V.ch V.ms J.r s J.l J.fee g) ∧
    Tie (J.form s) g (J.r.ports s J.l g)) ∧
  (Beside V.len V.ch J.B1 J.B2 (V.ms ++ J.N) (J.form s) → Valid (V.len + 1) (J.next V s) (V.ms ++ J.N) ∧
    stmt (J.next V s) (V.ms ++ J.N) (J.form s) = stmt V.ch V.ms (J.form s))
/-- Frz, short of the provers and the seal. -/
def Frz (Hon : P.Yt → Prop) : Prop := J.Premise V Hon ∧ ¬ J.Succeeds V
/-- The part that the ledger sees: two different tries of one slot, within the search's tries, give the same coin. -/
def Repeat : Prop := ∃ i < J.r.n, ∃ t ≤ J.tries V, ∃ t' ≤ J.tries V, t ≠ t' ∧ J.seq i t = J.seq i t'
end Job

/-- Frz needs no witness of the chain: it is theft, a repeated coin, or a collision among clear calls. -/
theorem Fm.frz {G : Fm P} {V : View P} (va : Valid V.len V.ch V.ms) (ht : ∀ g, ∀ y ∈ F V.ch g, y ≤ P.top) (rg : V.Rng G)
    (J : Job P) {C C1 : List P.Cl} (nc : NC P (G.only C))
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) (G.only C1)) (hC : V.wide ++ J.wide V ⊆ C) (hC1 : V.short ++ J.short V ⊆ C1)
    (Hon) (h : J.Frz V Hon) : V.Thf Hon ∨ J.Repeat V := by
  by_contra c
  rw [not_or] at c
  rw [List.append_subset] at hC hC1
  obtain ⟨pm, no⟩ := h
  have e := G.eras pm.eras
  have il := ix_le (P := P) pm.ready.since
  have n1 : ∀ o ∈ V.named, o.wide ⊆ G.only C := fun o ho => G.sub_only (G.app (G.opening (rg.named o ho))
    (G.maps fun f hf => G.eras (List.mem_range.mp hf))) fun _ hc => hC.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, ho, hc⟩))
  have n2 : ∀ o ∈ V.named, o.short ⊆ G.only C1 := fun o ho => G.sub_only (G.maps fun _ _ => trivial)
    fun _ hc => hC1.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, ho, hc⟩))
  replace hC := G.sub_only (G.flat fun _ _ => G.flat fun _ _ => by
    simp only [All, List.forall_mem_cons, In]; exact ⟨by omega, by omega, by simp⟩) hC.2
  replace hC1 := G.sub_only (C := J.short V) (G.maps fun _ _ => trivial) hC1.2
  have un : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ x ∈ V.ch, ∀ j, ¬ Shows x.f j z := fun i hi z hz x hx j sh =>
    c.1 ⟨_, (pm.named i hi z hz).2, z, (pm.named i hi z hz).1, (pm.ready.ok.ins i z hz).2.1.trans pm.ready.seated.kd,
      x, hx, j, sh, pm.unmoved i hi z hz x hx j⟩
  obtain ⟨s, hs, sp⟩ := pick_spec nc s1 J.seq J.r.n (J.tries V) (P.ix J.l) (P.pb J.l) _ _ le_rfl
    (fun i hi t ht t' ht' e => by_contra fun ne => c.2 ⟨i, hi, t, ht, t', ht', ne, e⟩) hC hC1 J.r.n le_rfl
  have sp' : ∀ i < J.r.n, ∀ d, d = 0 ∨ (P.pb J.l = true ∧ d = 1) → P.dname (s i) (P.ix J.l + d) ∉ J.avoid V (P.ix J.l + d) ∧
      ∀ j < i, P.dname (s j) (P.ix J.l + d) ≠ P.dname (s i) (P.ix J.l + d) := by
    rintro i hi d (rfl | ⟨hp, rfl⟩)
    exacts [(sp i hi).1, (sp i hi).2 hp]
  have fr : Fresh V.ch J.r J.l s := by
    refine ⟨fun i hi hz d hd hm => (sp' i hi d hd).1 (List.mem_append_left _ (by simpa [Req.y, hz, dname] using hm)),
      fun i hi i' hi' ne hz d hd e => ?_⟩
    cases hz' : J.r.ins i' with
    | none =>
      simp only [Req.y, hz, hz', Option.elim] at e
      rcases lt_or_gt_of_ne ne with lt | lt
      exacts [(sp' i' hi' d hd).2 i lt e, (sp' i hi d hd).2 i' lt e.symm]
    | some z =>
      simp only [Req.y, hz, hz', Option.elim] at e
      exact (sp' i hi d hd).1 (List.mem_append_right _ (List.mem_filterMap.mpr ⟨i', List.mem_range.mpr hi', by
        rw [hz']; exact congrArg some e.symm⟩))
  refine no ⟨s, hs, fun g hg => ⟨witness_built va pm.ready pm.eras un G.top ht _ _ _ hg,
    tie_holds pm.ready.ok _ _ _ hg⟩, fun bs => ⟨block_passes nc s1 va pm.ready fr bs
    (fun i hi z hz => ⟨n1 _ (pm.named i hi z hz).1, n2 _ (pm.named i hi z hz).1⟩) un, ?_⟩⟩
  have ht : ∀ y ∈ J.B1 ++ ⟨V.len, J.form s⟩ :: J.B2, y.t = V.len := fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with h | rfl | h
    exacts [bs.height y (by simp [h]), rfl, bs.height y (by simp [h])]
  simp only [stmt, Job.next]
  rw [show (J.form s).l = J.l from rfl, pre_append _ _ pm.ready.since ht, (same_append _ _ _ _ ht pm.new).root pm.ready.since]
/-- Off Sup, the pool counter is not negative. -/
theorem View.pool_nonneg {V : View P} (h : ¬ V.Sup []) : 0 ≤ pool V.ch V.ms := not_lt.mp fun c => h ⟨.nil, by simp, by
  have := ((List.filter_sublist (l := V.ms) (p := (·.t + P.mat < V.len))).map (·.v)).sum_le_sum fun _ _ => Nat.zero_le _
  simp only [pool, List.map_nil, List.sum_nil] at c ⊢; omega⟩
/-- Off Thf, a named spend of a file with under t places not held lies in a form whose m a held key logged. -/
theorem View.logged {V : View P} {Hon} (nt : ¬ V.Thf Hon) {φ o x i} (hφ : φ ∈ V.files) (ho : o ∈ V.named) (kd : o.kd = φ.kd)
    (hx : x ∈ V.ch) (sh : Shows x.f i o) (few : ∀ S : Finset ℕ, (∀ p ∈ S, p < φ.N ∧ ¬ (φ.raw p = none ∧ Hon (φ.Y p))) → S.card < φ.t) :
    ∃ z ∈ V.lg, Hon z.1 ∧ P.tid x.f.sd = P.tid z.2.sd ∧ z.2.c i = some o.cm := by_contra fun no =>
  nt ⟨φ, hφ, o, ho, kd, x, hx, i, sh, fun S h => few S fun p hp => ⟨(h p hp).1, fun c => (h p hp).2.elim (· c)
    fun ⟨_, a, b, d⟩ => no ⟨_, a, c.2, b.symm, d⟩⟩⟩
/-- Off Dev, a mined form with a logged m has the parts and all outputs that the device built. -/
theorem View.as_logged {V : View P} (nd : ¬ V.Dev) {x z} (hx : x ∈ V.ch) (hz : z ∈ V.lg) (em : P.tid x.f.sd = P.tid z.2.sd) :
    x.f.parts = z.2.parts ∧ x.f.sd.as = z.2.as ∧ x.f.fee ≤ z.2.cap ∧
    x.f.cms = z.2.out x.f.fee 0 :: (List.range' 1 (z.2.n - 1)).map (z.2.out 0) := by
  have : ¬ _ := fun h => nd ⟨x, hx, z, hz, em, h⟩
  simp only [not_or, not_not, not_lt] at this
  exact ⟨this.1.2, by rw [this.1.1]; rfl, this.2.1, by rw [Form.cms, this.2.2.2.1, this.1.1]; rfl⟩
end WitnessLedger.Par
