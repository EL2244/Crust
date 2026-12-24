import Premises.Lost
/-! carried and once on witnesses. The conclusion of the release statement, no forgery and no pair are hypotheses. -/
set_option linter.deprecated false
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}
theorem tn_inj {C} (hC : NC P C) (tr) (f g : ℕ → W) : ∀ d p, P.tn tr f d p = P.tn tr g d p → P.tcalls tr f d p ⊆ C →
    P.tcalls tr g d p ⊆ C → ∀ q, q / 2 ^ d = p → f q = g q := by
  intro d
  induction d with
  | zero => intro p e _ _ q h; simp only [pow_zero, Nat.div_one] at h; subst h; exact e
  | succ d ih =>
    intro p e a b q h
    simp only [tcalls, List.cons_subset, List.append_subset] at a b
    have c := Call.nd.inj (hC.full a.1 b.1 e)
    have : q / 2 ^ d = 2 * p ∨ q / 2 ^ d = 2 * p + 1 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at h; omega
    rcases this with k | k
    exacts [ih _ c.2.2.1 a.2.1 b.2.1 q k, ih _ c.2.2.2 a.2.2 b.2.2 q k]
abbrev tree (ch : List P.Mined) (ms : List P.Mint) (l : ℕ) := P.tcalls 0 (nleaf ch ms l) (P.dT + P.dP) 0
/-- One root at l, one leaf at each place below l. No validity is used. -/
theorem leaf_move {C} (hC : NC P C) {ch ch' : List P.Mined} {ms ms' l t i c} (e : root ch ms l = root ch' ms' l) (a : tree ch ms l ⊆ C)
    (b : tree ch' ms' l ⊆ C) (lt : t < l) (er : P.era t < 2 ^ P.dE) (hi : i < 2 ^ P.dP) (h : (born ch ms t)[i]? = some c) :
    (born ch' ms' t)[i]? = some c := by
  have p2 : 0 < 2 ^ P.dP := by positivity
  have d1 : (t * 2 ^ P.dP + i) / 2 ^ P.dP = t := by
    rw [add_comm, Nat.add_mul_div_right _ _ p2, Nat.div_eq_of_lt hi, zero_add]
  have d2 : (t * 2 ^ P.dP + i) % 2 ^ P.dP = i := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have d3 : t * 2 ^ P.dP + i < (t + 1) * 2 ^ P.dP := by rw [add_mul]; omega
  have d4 : t + 1 ≤ 2 ^ P.dE * P.E := (Nat.div_lt_iff_lt_mul P.E_pos).mp er
  have := tn_inj hC 0 _ _ _ _ e a b (t * 2 ^ P.dP + i)
    (Nat.div_eq_of_lt (d3.trans_le ((Nat.mul_le_mul_right _ (d4.trans P.fitT)).trans_eq (pow_add _ _ _).symm)))
  simp only [nleaf, leafAt, d1, d2, if_pos (d3.trans_le (Nat.mul_le_mul_right _ lt)), h] at this
  cases hy : (born ch' ms' t)[i]? with
  | none => rw [hy] at this; exact absurd this (P.leaf_ne _ _)
  | some y =>
    rw [hy] at this
    have x := er.trans_le P.X_ge
    rw [(P.leaf_inj _ _ _ _ x x this).1]
variable {C C1 : List P.Cl} {n n' : ℕ} {es es' : List (En P)} {ms ms' : List P.Mint}
/-- The maker of a change leaf on another chain has the same list. -/
theorem twin (Z : Ctx n es ms C C1) (X : Ctx n' es' ms' C C1) {e} (he : e ∈ es) {l β} (h : Leaf (chain es') ms' l e.x.f.cm0 β) :
    ∃ e' ∈ es', e'.x.t < l ∧ e'.x.f.sd.as = e.x.f.sd.as := by
  obtain ⟨μ, ok, lt, -, c⟩ := X.maker h
  have g : 0 / 2 < groups e.n := half (lt_of_lt_of_le two_pos (Z.ok he).two)
  have c := X.nc _ (X.mkMem ok) _ (Z.outMem he g) (c.trans (Z.cm_eq he g))
  have al : P.alc e.x.f.sd.as (0 / 2) ∈ C1 := Z.tieMem he g (by simp)
  rcases μ with z | m <;> have c := Call.cm.inj c
  · have a := Call.bg.inj (X.s1 _ (X.tieMem (Ctx.mem z.1) (half ok) List.mem_cons_self) _ al (congrArg P.fmt c.2.1))
    exact ⟨_, Ctx.mem z.1, lt, Call.bA.inj (X.s1 _ (X.tsub _ (Ctx.mem z.1) (by simp [tieCalls])) _ (Z.tsub _ he (by simp [tieCalls]))
      (congrArg P.bits a.1))⟩
  · cases X.s1 _ (X.msub _ ok).2 _ al (congrArg P.fmt c.2.1)
/-- No forgery on this chain: the negation of Fg. -/
def NoFg (es : List (En P)) (Hon : P.Yt → Prop) (lg : Log P) : Prop := ∀ e ∈ es, ∀ g < groups e.n, g < e.x.f.sd.R → ∀ Y k, Hon Y →
  (e.r g).1 = P.Lk k Y → ∃ r, (Y, r) ∈ lg ∧ P.tid r.sd = P.tid e.x.f.sd
/-- p lies on a policy with under t places not held. -/
structure Guarded (p : P.Req) (Hon : P.Yt → Prop) (lg : Log P) (C C1 : List P.Cl) : Prop where
  kd : p.kd = p.file.kd
  calls : p.file.calls ⊆ C
  few : ∀ S : Finset ℕ, (∀ q ∈ S, q < p.file.N ∧ ¬ (p.file.raw q = none ∧ Hon (p.file.Y q))) → S.card < p.file.t
  log : ∀ z ∈ lg, z.2.wide ⊆ C ∧ z.2.short ⊆ C1
  /-- Premise: one request a ring over ALL presses of held keys, whoever asks -/
  one : ∀ z ∈ lg, Hon z.1 → z.2.as = p.as → z.2.sd = p.sd
/-- A release as its host made it: anchor and root, on a chain. -/
def Only (es : List (En P)) (ms : List P.Mint) (p : P.Req) (Rl : ℕ → W → Prop) : Prop :=
  ∀ e ∈ es, e.x.f.sd.as = p.as → e.x.f.sd = p.sd ∧ Rl e.x.f.l (root (chain es) ms e.x.f.l)
theorem Guarded.is {p : P.Req} {Hon lg} (G : Guarded p Hon lg C C1) (X : Ctx n es ms C C1) (nf : NoFg es Hon lg) (ok : p.Ok)
    (h1 : p.wide ⊆ C) (h2 : p.short ⊆ C1) {e} (he : e ∈ es) (ea : e.x.f.sd.as = p.as) : e.x.f.sd = p.sd := by
  have g : 0 < groups e.n := half (i := 0) (lt_of_lt_of_le two_pos (X.ok he).two)
  have g' : 0 < groups p.n := half (i := 0) (lt_of_lt_of_le two_pos ok.two)
  have pl : e.plan 0 = p.plan 0 := plan_eq X.nc (X.planSub he g) (fun _ c => h1 (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr g', c⟩))
    (X.port_B he g (h2 (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr g', rfl⟩))) (by simp [ea, Req.as, g']))
  obtain ⟨S, t, a⟩ := X.seats he G.calls g ((congrArg (·.kd) pl).trans G.kd)
  by_contra c
  refine absurd (G.few S fun q hq => ⟨(a q hq).1, fun h => c ?_⟩) (not_lt.mpr t)
  obtain ⟨j, hj, lt, k, pc⟩ := (a q hq).2 h.1
  obtain ⟨r, lg, em⟩ := nf e he j hj lt _ k h.2 pc
  have sd := (X.logged he (G.log _ lg).1 (G.log _ lg).2 em.symm).1.1
  rw [sd] at ea ⊢
  exact G.one _ lg h.2 ea
/-- A bundle with p's signed data has p's change, credited with its true records. -/
theorem credited (Z : Wal P) {par kd vr iv sr} {p : P.Req} (X : Ctx n es ms C C1) (ok : p.Ok) (h1 : p.wide ⊆ C) (h2 : p.short ⊆ C1)
    (k : Z.Kept par kd vr p iv sr) {e} (he : e ∈ es) (sd : e.x.f.sd = p.sd) : ∃ o, Z.Pass0 par kd vr e.x.f o iv p.w sr := by
  obtain ⟨⟨-, a⟩, -, d, -, c⟩ := X.logged he h1 h2 (congrArg P.tid sd)
  have b : e.x.f.sd.as = p.as := by rw [sd]; rfl
  refine ⟨_, _, _, a ▸ k.1, Z.cut_enc0 _ _, rfl, ?_, (Z.i3 ..).symm, d.trans ok.cap, ok.wlt, rfl, ?_⟩
  · rw [b, Z.i4, Z.zw_wz _ ok.wlt]
  · rw [b, c]; simp [Req.out, Opening.cm, Opening.ow, k.2]
/-- Through a third view Y that need not be valid: Z meets Y at l, Y meets X at l0 ≤ l. -/
theorem carried (Z : Ctx n es ms C C1) (X : Ctx n' es' ms' C C1) {Y my l l0} (le : l0 ≤ l) (r1 : root (chain es) ms l = root Y my l)
    (r2 : root Y my l0 = root (chain es') ms' l0) (t1 : tree (chain es) ms l ⊆ C) (t2 : tree Y my l ⊆ C) (t3 : tree Y my l0 ⊆ C)
    (t4 : tree (chain es') ms' l0 ⊆ C) {e} (he : e ∈ es) (lt : e.x.t < l0) : ∃ e' ∈ es', e'.x.t < l0 ∧ e'.x.f.sd.as = e.x.f.sd.as := by
  have m : e.x ∈ chain es := List.mem_map_of_mem he
  have : e.x.f.cm0 ∈ born (chain es) ms e.x.t := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e.x, List.mem_filter.mpr ⟨m, by simp⟩, List.mem_cons_self⟩)
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem this
  have b := (hi.trans_le (born_length Z.valid (Z.valid.below _ m))).trans P.fitP
  have er : P.era e.x.t < 2 ^ P.dE := Nat.lt_of_succ_lt (Z.ok he).eras
  have := leaf_move Z.nc r2 t3 t4 lt er b (leaf_move Z.nc r1 t1 t2 (lt.trans_le le) er b ((List.getElem?_eq_getElem hi).trans (congrArg _ ei)))
  exact twin Z X he ⟨_, lt, rfl, List.mem_of_getElem? this⟩
/-- The three kinds of p. Rp lists its releases, by the host or a copy, at any time. -/
inductive Kind (p : P.Req) (hs nr : ℕ) (es es' : List (En P)) (ms ms' : List P.Mint) (C C1 : List P.Cl) : Prop
  | near (Hon lg) (G : Guarded p Hon lg C C1) (a : NoFg es Hon lg) (b : NoFg es' Hon lg) (l : p.lmax ≤ hs + nr)
  | deposit (Rp) (a : Only es ms p Rp) (b : Only es' ms' p Rp) (l : p.lmax ≤ hs + nr)
  /-- Premise: no host or copy releases a far p past h* -/
  | far (Rp) (a : Only es ms p Rp) (b : Only es' ms' p Rp) (l : ∀ l rt, Rp l rt → l ≤ hs)
/-- es is the chain that holds p and q, es' the view scanned. Parameters: nr = 2048, Λ ≤ 4096, wait 6144. -/
theorem once (Z : Ctx n es ms C C1) (X : Ctx n' es' ms' C C1) (A : Wal P) {hs nr l0 : ℕ} (wait : hs + nr + P.Λ ≤ l0)
    (scanned : A.Pr → W → A.Vr → Prop) (Shown : P.Rest → A.Sr → Prop)
    (rows : ∀ par kd vr, scanned par kd vr → ∀ e ∈ es', e.x.t < l0 → ∀ o iv w sr, A.Pass0 par kd vr e.x.f o iv w sr → Shown e.x.f.sd.rest sr)
    (t4 : tree (chain es') ms' l0 ⊆ C) {q : P.Req} {Rq} (priv : Only es ms q Rq)
    -- Premise: every release of q, a copy's too, proves on a view whose own root at l0 is the scanned one
    (rule : ∀ l rt, Rq l rt → l0 ≤ l ∧ ∃ Y my, rt = root Y my l ∧ root Y my l0 = root (chain es') ms' l0 ∧ tree Y my l ⊆ C ∧ tree Y my l0 ⊆ C)
    {p : P.Req} (ok : p.Ok) (h1 : p.wide ⊆ C) (h2 : p.short ⊆ C1) {par kd vr iv sr} (k : A.Kept par kd vr p iv sr)
    -- Premise: p's own account and text are among those scanned
    (own : scanned par kd vr) (kind : Kind p hs nr es es' ms ms' C C1)
    {eq ep} (hq : eq ∈ es) (mq : eq.x.f.sd.as = q.as) (hp : ep ∈ es) (mp : ep.x.f.sd.as = p.as) : Shown p.rest sr := by
  obtain ⟨le, Y, my, r1, r2, t2, t3⟩ := rule _ _ (priv eq hq mq).2
  have lm : ep.x.f.sd = p.sd → ep.x.f.l ≤ p.lmax := fun s => (Z.logged hp h1 h2 (congrArg P.tid s)).2.2.2.1
  have key : ep.x.f.l ≤ hs + nr ∧ ∀ e ∈ es', e.x.f.sd.as = p.as → e.x.f.sd = p.sd := by
    rcases kind with ⟨_, _, G, a, b, l⟩ | ⟨_, a, b, l⟩ | ⟨_, a, b, l⟩
    · exact ⟨(lm (G.is Z a ok h1 h2 hp mp)).trans l, fun e he => G.is X b ok h1 h2 he⟩
    · exact ⟨(lm (a ep hp mp).1).trans l, fun e he h => (b e he h).1⟩
    · exact ⟨(l _ _ (a ep hp mp).2).trans (Nat.le_add_right _ _), fun e he h => (b e he h).1⟩
  have till := (Z.ok hp).till
  obtain ⟨e, he, lt, ea⟩ := carried Z X le r1 r2 (fun _ c => Z.vsub eq hq (List.mem_append_left _ c)) t2 t3 t4 hp (by omega)
  have sd := key.2 e he (ea.trans mp)
  obtain ⟨o, h⟩ := credited A X ok h1 h2 k he sd
  have := rows _ _ _ own e he lt _ _ _ _ h
  rwa [sd] at this
/-- The rows of a wallet that shows what its trials pass below l0, and nothing else. -/
def Rows (A : Wal P) (scanned : A.Pr → W → A.Vr → Prop) (es' : List (En P)) (l0 : ℕ) (r : P.Rest) (s : A.Sr) : Prop :=
  ∃ par kd vr, scanned par kd vr ∧ ∃ e ∈ es', e.x.t < l0 ∧ e.x.f.sd.rest = r ∧ ∃ o iv w, A.Pass0 par kd vr e.x.f o iv w s
/-- The hypotheses of `once` other than the wait, in its order. -/
structure OnceHyp (n n' : ℕ) (es es' : List (En P)) (ms ms' : List P.Mint) (C C1 : List P.Cl) (A : Wal P) (hs nr l0 : ℕ)
    (scanned : A.Pr → W → A.Vr → Prop) (Shown : P.Rest → A.Sr → Prop) (q : P.Req) (Rq : ℕ → W → Prop) (p : P.Req)
    (par : A.Pr) (kd : W) (vr : A.Vr) (iv : A.Iv) (sr : A.Sr) (eq ep : En P) : Prop where
  Z : Ctx n es ms C C1
  X : Ctx n' es' ms' C C1
  rows : ∀ par kd vr, scanned par kd vr → ∀ e ∈ es', e.x.t < l0 → ∀ o iv w sr, A.Pass0 par kd vr e.x.f o iv w sr → Shown e.x.f.sd.rest sr
  t4 : tree (chain es') ms' l0 ⊆ C
  priv : Only es ms q Rq
  rule : ∀ l rt, Rq l rt → l0 ≤ l ∧ ∃ Y my, rt = root Y my l ∧ root Y my l0 = root (chain es') ms' l0 ∧ tree Y my l ⊆ C ∧ tree Y my l0 ⊆ C
  ok : p.Ok
  h1 : p.wide ⊆ C
  h2 : p.short ⊆ C1
  k : A.Kept par kd vr p iv sr
  own : scanned par kd vr
  kind : Kind p hs nr es es' ms ms' C C1
  hq : eq ∈ es
  mq : eq.x.f.sd.as = q.as
  hp : ep ∈ es
  mp : ep.x.f.sd.as = p.as
theorem OnceHyp.once {A : Wal P} {hs nr l0 scanned Shown q Rq p par kd vr iv sr eq ep}
    (h : OnceHyp n n' es es' ms ms' C C1 A hs nr l0 scanned Shown q Rq p par kd vr iv sr eq ep) (wait : hs + nr + P.Λ ≤ l0) : Shown p.rest sr :=
  Par.once h.Z h.X A wait scanned Shown h.rows h.t4 h.priv h.rule h.ok h.h1 h.h2 h.k h.own h.kind h.hq h.mq h.hp h.mp
theorem rows_rows (A : Wal P) (scanned) (es' : List (En P)) (l0 : ℕ) : ∀ par kd vr, scanned par kd vr → ∀ e ∈ es', e.x.t < l0 →
    ∀ o iv w sr, A.Pass0 par kd vr e.x.f o iv w sr → Rows A scanned es' l0 e.x.f.sd.rest sr :=
  fun par kd vr s e m lt o iv w _ h => ⟨par, kd, vr, s, e, m, lt, rfl, o, iv, w, h⟩
theorem wait_suffices (life : P.Λ ≤ 4096) {hs l0 : ℕ} (wait : hs + 6144 ≤ l0) : hs + 2048 + P.Λ ≤ l0 := by omega
end WitnessLedger.Par
#print axioms WitnessLedger.Par.carried
#print axioms WitnessLedger.Par.Guarded.is
#print axioms WitnessLedger.Par.once
#print axioms WitnessLedger.Par.OnceHyp.once
