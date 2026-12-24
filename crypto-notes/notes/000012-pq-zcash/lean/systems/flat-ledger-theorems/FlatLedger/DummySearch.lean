import FlatLedger.HonestRelease
/-! The search for dummies, and the main theorem on witnesses for a whole view. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.Par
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

/-- What the adversary names in Frz, with the host's coins and the device's signature. -/
structure Job (P : Par W) where
  b : ℕ
  r : P.Req
  (l fee : ℕ)
  (B1 B2 : List P.Mined)
  seq : ℕ → ℕ → P.K
  (k ν : P.K)
  wd : ℕ → P.K
  /-- the key under which the host proves: the account's, or a throwaway key if no input is real -/
  vk : P.VK
  uw : W
  σ : P.Sig
namespace Job
variable (V : View P) (J : Job P)
def avoid (f : ℕ) : List ℕ := F V.ch f ++ (List.range J.r.n).filterMap fun i => (J.r.ins i).map fun z => ((V.A J.b).op z).nf f
def N : ℕ := (J.avoid V (P.ix J.l)).length + (J.avoid V (P.ix J.l + 1)).length + 2 * J.r.n
def s : Option (ℕ → P.K) :=
  P.pick J.seq (J.N V) (P.ix J.l) (P.pb J.l) (J.avoid V (P.ix J.l)) (J.avoid V (P.ix J.l + 1)) J.r.n
def wide : List P.Cl := P.dwide J.seq J.r.n (J.N V) (P.ix J.l)
def short : List P.Cl := P.dshort J.seq J.r.n (J.N V) (P.ix J.l)
def form (s : ℕ → P.K) : P.Form := J.r.form (V.A J.b) s J.l J.fee
def ports (s : ℕ → P.K) : P.Ports := J.r.ports (V.A J.b) s J.l J.σ J.k J.ν J.wd
def next (s : ℕ → P.K) : List P.Mined := V.ch ++ (J.B1 ++ ⟨V.len, J.form V s⟩ :: J.B2)
/-- The premise of Frz. -/
structure Premise (Rev : ℕ → Prop) : Prop where
  acct : J.b < V.U ∧ ¬ Rev J.b
  ready : Ready V.len V.ch (V.A J.b) J.r J.l J.fee
  eras : P.era V.len + 1 < 2 ^ P.dE
  named : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → (V.A J.b).op z ∈ V.named
  unlisted : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ r', (J.b, r') ∈ V.lg → ∀ x ∈ V.ch,
    P.tid (r'.sd (V.A J.b)) = P.tid x.f.sd → ∀ j < r'.n, (r'.plan (V.A J.b)).c j ≠ some ((V.A J.b).op z).cm
  key : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → P.kd J.vk J.uw = (V.A J.b).kd
  signed : P.Ver J.vk (P.tid (J.r.sd (V.A J.b))) J.σ
/-- The search ends, the host's own witness serves for the statement that the next block derives, Tie holds, and the
native rules pass beside any further forms. -/
def Succeeds : Prop := ∃ s, J.s V = some s ∧ (∃ w, Rel (stmt V.ch (J.form V s)) (J.ports V s) w ∧ w.Rng (J.form V s) ∧
    w.Host V.ch (V.A J.b) J.r J.l J.fee J.vk J.uw J.σ J.k s) ∧
  Tie (J.form V s) (J.ports V s) ∧ (Beside V.len V.ch J.B1 J.B2 (J.form V s) →
    Valid (V.len + 1) (J.next V s) ∧ stmt (J.next V s) (J.form V s) = stmt V.ch (J.form V s))
/-- Frz, short of the provers' caps. -/
def Frz (Rev : ℕ → Prop) : Prop := J.Premise V Rev ∧ ¬ J.Succeeds V
/-- The part that the ledger sees: two candidate coins of one slot repeat. -/
def Repeat : Prop := ∃ i < J.r.n, ∃ t ≤ J.N V, ∃ t' ≤ J.N V, t ≠ t' ∧ J.seq i t = J.seq i t'
end Job

namespace View
variable {V : View P} {ws : List P.Wit}
theorem entries (ch : List P.Mined) {it : List (P.Mined × P.Ports)} {ws : List P.Wit}
    (h : List.Forall₂ (fun x w => Rel (stmt ch x.1.f) x.2 w) it ws) :
    ∃ es : List (En P), es.map (fun e => (e.x, e.q)) = it ∧ es.map (fun e => (e.x, e.w)) = (it.map (·.1)).zip ws ∧
      ∀ e ∈ es, Rel (stmt ch e.x.f) e.q e.w := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons x w _ _ h _ ih =>
    obtain ⟨es, a, b, c⟩ := ih
    exact ⟨⟨x.1, x.2, w⟩ :: es, by simp [a], by simp [b], List.forall_mem_cons.mpr ⟨h, c⟩⟩

theorem ctx (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) : ∃ es, Ctx V.len es C C1 ∧ chain es = V.ch ∧ (∀ e ∈ es, (e.x, e.q) ∈ V.items) ∧
      (∀ z ∈ V.lg, (z.2.plan (V.A z.1)).calls ⊆ C) ∧
      (∀ z ∈ V.lg, [Call.tx (z.2.sd (V.A z.1)), .nm (z.2.plan (V.A z.1)).B] ⊆ C1) ∧
      (∀ o ∈ V.named, o.wide ⊆ C) ∧ (∀ o ∈ V.named, o.short ⊆ C1) ∧ ∀ b < V.U, P.kcalls (V.A b).vk (V.A b).uw ⊆ C := by
  obtain ⟨es, a, b, c⟩ := entries _ hw
  have e : chain es = V.ch := by rw [View.ch, ← a, List.map_map]; rfl
  have it : ∀ e ∈ es, (e.x, e.q) ∈ V.items := fun e he => a ▸ List.mem_map_of_mem (f := fun e : En P => (e.x, e.q)) he
  simp only [all, wide, short, List.append_subset] at hC hC1
  have fm : ∀ {α : Type} {l : List α} {f : α → List P.Cl} {D : List P.Cl}, l.flatMap f ⊆ D → ∀ x ∈ l, f x ⊆ D :=
    fun h x hx _ hc => h (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
  refine ⟨es, ⟨e ▸ cl.valid, e ▸ cl.tr, e ▸ c, fun x hx => cl.tie _ (it x hx), nc, s1, fun x hx => ?_, fun x hx => ?_,
    fun x hx => fm hC1.1.1 _ (it x hx)⟩, e, it, fm hC.1.1.1.2, fm hC1.1.2, fm hC.1.2, fm hC1.2,
    fun b hb => fm hC.1.1.2 b (List.mem_range.mpr hb)⟩
  · exact fm hC.2 (x.x, x.w) (by rw [View.ch, ← b]; exact List.mem_map_of_mem (f := fun e : En P => (e.x, e.w)) hx)
  · rw [e]; exact fm hC.1.1.1.1 x.x (e ▸ List.mem_map_of_mem hx)

/-- The main theorem on witnesses, first three events: Sup for any claims among the named openings. -/
theorem three (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) :
    (∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named := by
  obtain ⟨es, X, e, -, l1, l2, n1, n2, -⟩ := ctx cl hw nc s1 hC hC1
  rw [← e]
  exact ⟨fun c hc => X.no_sup fun o ho _ h => n1 o (hc ho) (List.mem_append_left _ h), X.no_dbl n1 n2, X.no_dev l1 l2 n1 n2⟩

theorem thf (cl : V.Clean) (hw : V.Wits ws) {C C1 : List P.Cl} (nc : NC P C) (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1)
    (hC : V.all ws ⊆ C) (hC1 : V.short ⊆ C1) (Rev : ℕ → Prop) :
    (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) := by
  obtain ⟨es, X, e, it, l1, l2, n1, n2, kc⟩ := ctx cl hw nc s1 hC hC1
  refine ⟨fun h => by_contra fun c => X.no_lost l1 l2 cl.approved c (e ▸ h), ?_⟩
  rintro ⟨b, hb, nr, o, ho, x, hx, i, h⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (e ▸ hx : x ∈ chain es)
  exact ⟨b, hb, nr, o, ho, _, it y hy, i, h.2.1.1, X.thf_forge l1 l2 hy (n1 o ho) (n2 o ho) (kc b hb) h⟩

theorem filed_le (cl : V.Clean) : ∀ g, ∀ y ∈ F V.ch g, y ≤ P.top := fun g y hy => by
  obtain ⟨x, hx, i, hi, -, rfl⟩ := mem_F.mp hy
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have ti := cl.tie it hit
  unfold filed; split_ifs
  · exact (ti.n0 i hi).trans_le (name_lt _).le
  · cases hp : P.pb it.1.f.l with
    | false => exact ((cl.valid.each _ hx).one hp i hi).trans_le (Nat.zero_le _)
    | true => exact (ti.n1 hp i hi).trans_le (name_lt _).le

theorem frz (top : P.top < 2 ^ 256) (rg : ∀ o ∈ V.named, o.Rng) (cl : V.Clean) (hw : V.Wits ws) (J : Job P) {C C1 : List P.Cl} (nc : NC P C)
    (s1 : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1) (hC : V.all ws ++ J.wide V ⊆ C) (hC1 : V.short ++ J.short V ⊆ C1)
    (Rev : ℕ → Prop) (h : J.Frz V Rev) : V.Forge Rev ∨ J.Repeat V := by
  by_contra c
  rw [not_or] at c
  rw [List.append_subset] at hC hC1
  obtain ⟨pm, no⟩ := h
  obtain ⟨-, -, -, -, -, -, n1, n2, -⟩ := ctx cl hw nc s1 hC.1 hC1.1
  have un : ∀ i < J.r.n, ∀ z, J.r.ins i = some z → ∀ x ∈ V.ch, ∀ j, ¬ Shows x.f j ((V.A J.b).op z) :=
    fun i hi z hz x hx j sh => c.1 ((thf cl hw nc s1 hC.1 hC1.1 Rev).2 ⟨J.b, pm.acct.1, pm.acct.2, _, pm.named i hi z hz,
      x, hx, j, rfl, sh, fun ⟨r', a, b, d, d'⟩ => pm.unlisted i hi z hz r' a x hx b j d d'⟩)
  obtain ⟨s, hs, sp⟩ := pick_spec nc s1 J.seq J.r.n (J.N V) (P.ix J.l) (P.pb J.l) _ _ le_rfl
    (fun i hi t ht t' ht' e => by_contra fun ne => c.2 ⟨i, hi, t, ht, t', ht', ne, e⟩) hC.2 hC1.2 J.r.n le_rfl
  have sp' : ∀ i < J.r.n, ∀ d, d = 0 ∨ (P.pb J.l = true ∧ d = 1) → P.dname (s i) (P.ix J.l + d) ∉ J.avoid V (P.ix J.l + d) ∧
      ∀ j < i, P.dname (s j) (P.ix J.l + d) ≠ P.dname (s i) (P.ix J.l + d) := by
    rintro i hi d (rfl | ⟨hp, rfl⟩)
    exacts [(sp i hi).1, (sp i hi).2 hp]
  have fr : Fresh V.ch (V.A J.b) J.r J.l s := by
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
  obtain ⟨⟨w, w1, w2, w3⟩, t⟩ := witness_exists cl.valid pm.ready pm.eras un J.vk J.uw J.σ pm.key pm.signed s J.k J.ν J.wd
  refine no ⟨s, hs, ⟨w, w1, w2 top (filed_le cl) fun i hi z hz => rg _ (pm.named i hi z hz), w3⟩, t, fun bs => ⟨block_passes nc s1 cl.valid pm.ready fr bs
    (fun i hi z hz => ⟨n1 _ (pm.named i hi z hz), n2 _ (pm.named i hi z hz)⟩) un, ?_⟩⟩
  have := pre_append V.ch (J.B1 ++ ⟨V.len, J.form V s⟩ :: J.B2) pm.ready.since fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with h | rfl | h
    exacts [bs.height y (by simp [h]), rfl, bs.height y (by simp [h])]
  simp only [stmt, Job.next]
  rw [show (J.form V s).l = J.l from rfl, this]
end View

/-- The request "fillers, w = v" on the notes zs. -/
def sweep (n : ℕ) (rest : P.Rest) (θ : P.K) (cap lmax : ℕ) (zs : List P.InR) (ow : ℕ → W) (ent : ℕ → P.Ent) : P.Req :=
  ⟨n, 0, rest, θ, (zs.map (·.v)).sum, cap, lmax, fun i => zs[i]?, fun j => .fill (ow j) (ent j)⟩
theorem sweep_ok {n rest θ cap lmax} {zs : List P.InR} {ow ent} (two : 2 ≤ n) (few : zs.length ≤ n)
    (v : (zs.map (·.v)).sum < 2 ^ 51) (c : cap ≤ (zs.map (·.v)).sum) (lm : lmax < 2 ^ 56) :
    (sweep n rest θ cap lmax zs ow ent).Ok := by
  have s : ∑ i ∈ Finset.range n, zs[i]?.elim 0 (·.v) = (zs.map (·.v)).sum := by
    rw [← TapeTheorems.Ledger.sum_index]
    exact (Finset.sum_subset (Finset.range_mono few) fun i _ h => by rw [List.getElem?_eq_none (by simpa using h)]; rfl).symm
  refine ⟨two, c, v, lm, by simp [sweep], fun i hi => lt_of_le_of_lt ?_ v, fun _ _ => by simp [sweep, Out.v], ?_⟩
  · rw [← s]; exact Finset.single_le_sum (f := fun i => zs[i]?.elim 0 (·.v)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  · simp only [sweep, Req.vin, s, Out.v]; simp
/-- Off Dev, a live note is listed in no entry whose m is mined. -/
theorem live_unlisted {A : ℕ → P.Acct} {lg : Log P} {ch named} (nd : ¬ Dev A lg ch named) {o} (ho : o ∈ named)
    (lv : Live ch o) {b r} (hr : (b, r) ∈ lg) {x} (hx : x ∈ ch) (em : P.tid (r.sd (A b)) = P.tid x.f.sd) {j} (hj : j < r.n) :
    (r.plan (A b)).c j ≠ some o.cm := fun c => nd ⟨x, hx, _, hr, em.symm, by
  by_cases e : x.f.sd = r.sd (A b)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨o, ho, j, by rw [e]; exact hj, Or.inl ⟨c, Or.inr lv⟩⟩)))
  · exact Or.inl e⟩
/-- What Scan credits is a leaf of the chain, in range. -/
theorem scan_sound {A : P.Acct} {ch : List P.Mined} {z} (h : z ∈ A.scan ch) :
    z.v < 2 ^ 51 ∧ ∃ β, (A.op z).cm ∈ notes ch β := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  have := of_decide_eq_true (List.mem_filter.mp h).2
  exact ⟨this.1, _, mem_notes.mpr ⟨x, hx, rfl, List.mem_of_getElem? this.2⟩⟩
end FlatLedger.Par
