import PrunedLedger.LeakVerdicts
/-! Release: which nodes are known on both sides, and which are new on both -/
namespace PrunedLedger
open Hide Classical
variable {U : Nat} {P : Rows} {E : Env U T} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat}
  {R : Rec U} {sh o : Sh} {s π} {h : Hon U T} {G : Entry U T → Prop} {D : List (Id U × Nat)}
  {ans : List Nat} {n : T → T}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem rid_ent {e e' : Entry U T} {a b a' b'} {k k' : Key} (ok : k.Ok (P.of e.q.ext) e.q.n) (ok' : k'.Ok (P.of e'.q.ext) e'.q.n)
    (t : (rid E e a b k).tag ≠ .nf) (g : rid E e a b k = rid E e' a' b' k') : e = e' := by
  have f : ∀ {e : Entry U T} {a b} {k : Key}, k.Ok (P.of e.q.ext) e.q.n → (rid E e a b k).tag ≠ .nf →
      ∀ e', (rid E e a b k).Wf (· = e') → e = e' := by
    intro e a b k ok t e' w
    cases k with
    | A => exact w
    | cms => exact w.1
    | tg pl b =>
      rcases ord_cases (E := E) e ok with ⟨i, x, _, c⟩ | ⟨i, y, a, c⟩
      · rw [rid_in c] at t; exact absurd rfl t
      · rw [rid_out c] at w; split at w; exacts [w, w.1]
  exact f ok t e' (g ▸ rid_wf rfl ok')
theorem rid_tag {e : Entry U T} {a b} {k : Key} (ok : k.Ok (P.of e.q.ext) e.q.n) :
    (rid E e a b k).tag ∉ [Tag.key, .co, .pk, .ot] := by
  cases k with
  | tg pl b =>
    rcases ord_cases (E := E) e ok with ⟨i, x, _, c⟩ | ⟨i, y, a, c⟩
    · simp [rid_in c, Id.tag]
    · rw [rid_out c]; split <;> simp [Id.tag]
  | _ => simp [rid, Id.tag]
theorem rid_tg {e : Entry U T} (nd : (e.q.ins.map fun x => (x.1, x.2.rcm, x.2.ψ)).Nodup) {a f a' f' pl b}
    {k' : Key} (ok : pl < e.q.n) (ok' : k'.Ok (P.of e.q.ext) e.q.n) (g : rid E e a f (.tg pl b) = rid E e a' f' k') :
    ∃ b', k' = .tg pl b' ∧ if (rid E e a f (.tg pl b)).tag = .nf then a + b.toNat = a' + b'.toNat else b = b' := by
  rcases ord_cases (E := E) e ok with ⟨i, x, d, c⟩ | ⟨i, y, d, c⟩
  · rw [rid_in c] at g ⊢
    cases k' <;> try cases g
    rename_i pl' b'
    rcases ord_cases (E := E) e ok' with ⟨i', x', d', c'⟩ | ⟨i', y', d', c'⟩
    · rw [rid_in c'] at g; simp only [Id.nf.injEq] at g
      obtain rfl : i = i' := (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 d).1) nd).1
        (by simp [d, d', g])
      exact ⟨b', by rw [← ord_idx c, ← ord_idx c'], by simp [Id.tag, g]⟩
    · rw [rid_out c'] at g; split at g <;> cases g
  · rw [rid_out c] at g ⊢
    cases k' <;> try (cases b <;> cases g; done)
    rename_i pl' b'
    rcases ord_cases (E := E) e ok' with ⟨i', x', d', c'⟩ | ⟨i', y', d', c'⟩
    · rw [rid_in c'] at g; split at g <;> cases g
    · rw [rid_out c'] at g
      obtain ⟨rfl, rfl⟩ : b = b' ∧ i = i' := by cases b <;> cases b' <;> simp_all
      exact ⟨b, by rw [← ord_idx c, ← ord_idx c'], by cases b <;> simp [Id.tag]⟩
theorem rid_inj {e : Entry U T} (nd : (e.q.ins.map fun x => (x.1, x.2.rcm, x.2.ψ)).Nodup) {a f} {k k' : Key}
    (ok : k.Ok (P.of e.q.ext) e.q.n) (ok' : k'.Ok (P.of e.q.ext) e.q.n) (g : rid E e a f k = rid E e a f k') : k = k' := by
  have t : ∀ {pl b} {k' : Key}, pl < e.q.n → k'.Ok (P.of e.q.ext) e.q.n → rid E e a f (.tg pl b) = rid E e a f k' →
      .tg pl b = k' := by
    intro pl b k' ok ok' g
    obtain ⟨b', rfl, c⟩ := rid_tg nd ok ok' g
    split at c <;> cases b <;> cases b' <;> simp_all
  cases k <;> cases k' <;> first | exact t ok ok' g | exact (t ok' ok g.symm).symm | (cases g <;> rfl)

variable {B : Box} {pl} {σ : Hid (Hon U T) (Id U)} {cm : Note Nat → Nat} {p ep fee : Nat} {e : Entry U T}
/-- the rule on nullifiers for a release of p at ep -/
def Once (R : Rec U) (s : Bool) (p ep : Nat) : Prop :=
  ((R.ins s p).map fun y => R.key s y.1 y.2.1 y.2.2).Nodup ∧
    ∀ y ∈ R.ins s p, R.Unshown s (some p) y ep ∧ R.Unshown s (some p) y (ep + 1)
theorem Rd.nd (X : Rd P S rs ω R sh o s π h D ans n) (O : Once R s p ep) (m : h.plans[p]? = some e) :
    (e.q.ins.map fun x => (x.1, x.2.rcm, x.2.ψ)).Nodup := by
  obtain ⟨i1, i2⟩ := X.l.ins X.k m
  rw [i1, List.map_map]
  refine O.1.of_map.map_on fun y hy y' hy' g => List.inj_on_of_nodup_map O.1 hy hy' ?_
  simp only [Function.comp, Prod.mk.injEq] at g
  exact ((X.nid (f := 0) (f' := 0) (i2 y hy).2 (i2 y' hy').2).1
    (.inl (by simp only [PrunedLedger.nid, g, (i2 y hy).1, (i2 y' hy').1]))).1
theorem Eqv.tag {x y : Id U} (q : Eqv n x y) : x.tag = y.tag := by
  rcases q with rfl | ⟨_, _, _, _, _, _, _, rfl, rfl, -⟩ <;> rfl
theorem Rd.rid_eq (X : Rd P S rs ω R sh o s π h D ans n) (O : Once R s p ep) (m : h.plans[p]? = some e)
    {k k' : Key} {a f} (ok : k.Ok (P.of e.q.ext) e.q.n) (ok' : k'.Ok (P.of e.q.ext) e.q.n)
    (q : Eqv n (rid ET e ep fee k) (rid ET e a f k')) : rid ET e ep fee k = rid ET e a f k' := by
  by_cases t : (rid ET e ep fee k).tag = .nf
  swap; exact q.eq (.inl t)
  obtain ⟨y, hy, b, g⟩ := X.l.rid_nf X.k m ok t
  obtain ⟨y', hy', b', g'⟩ := X.l.rid_nf X.k m ok' (q.tag ▸ t)
  rw [g, g'] at q ⊢
  have := (X.nid ((X.l.ins X.k m).2 y hy).2 ((X.l.ins X.k m).2 y' hy').2).1 q
  rw [List.inj_on_of_nodup_map O.1 hy hy' this.1, this.2]
theorem Inv.inD (I : Inv P ET ω R B pl σ) (X : Rd P S rs ω R sh o σ.s σ.π σ.h D ans n) (O : Once R σ.s p ep)
    (m : σ.h.plans[p]? = some e) {k : Key} (ok : k.Ok (P.of e.q.ext) e.q.n) {z} (mz : z ∈ σ.D)
    (q : Eqv n (rid ET e ep fee k) z.1) : z.1 = rid ET e ep fee k ∧
    ((∃ r ∈ R.rels, r.1 = p ∧ ∃ k' : Key, k'.Ok (P.of e.q.ext) e.q.n ∧ z.1 = rid ET e r.2.e r.2.fee k') ∨
      ∃ o ∈ R.opened, o.p = p ∧ z.1 = psId P e (o.at σ.s)) := by
  have un : (rid ET e ep fee k).tag = .nf → ∃ y f, (R.note σ.s y.2.2).isSome ∧
      rid ET e ep fee k = nid P ET σ.h y f ∧ R.Unshown σ.s (some p) y f := fun t => by
    obtain ⟨y, hy, b, g⟩ := X.l.rid_nf X.k m ok t
    exact ⟨y, _, ((X.l.ins X.k m).2 y hy).2, g, by cases b; exacts [(O.2 y hy).1, (O.2 y hy).2]⟩
  rcases I.src z mz with t | ⟨l, hl, g⟩ | ⟨r, hr, e', m', k', ok', g⟩ | ⟨op, ho, e', m', g⟩
  · exact absurd (q.tag ▸ t) (rid_tag ok)
  · obtain ⟨y, f, v, g', u⟩ := un (by rw [q.tag, g]; rfl)
    have := (X.nid v (X.k.lst l hl _)).1 (g' ▸ g ▸ q)
    exact absurd this.1.symm (u.1 l hl this.2.symm)
  · have rp : r.1 = p := by
      by_cases t : (rid ET e ep fee k).tag = .nf
      · obtain ⟨y, f, v, g', u⟩ := un t
        obtain ⟨y', hy', b', g2⟩ := X.l.rid_nf X.k m' ok' (g ▸ q.tag ▸ t)
        have := (X.nid v ((X.l.ins X.k m').2 y' hy').2).1 (g' ▸ g2 ▸ g ▸ q)
        by_contra c
        exact u.2 r hr (by simpa using c) (by cases b' <;> simp [this.2]) y' hy' this.1.symm
      · obtain rfl := rid_ent ok ok' t ((q.eq (.inl t)).trans g); exact X.l.idx m' m
    subst rp; cases m.symm.trans m'
    exact ⟨g.trans (X.rid_eq O m ok ok' (g ▸ q)).symm, .inl ⟨r, hr, rfl, k', ok', g⟩⟩
  · have := q.eq (.inr (by rw [g]; cases op.at σ.s <;> simp [psId, Id.tag]))
    obtain rfl : e' = e := by
      have w : (psId P e' (op.at σ.s)).Wf (· = e) := g ▸ this ▸ rid_wf rfl ok
      cases h : op.at σ.s <;> rw [h] at w <;> exact w
    exact ⟨this.symm, .inr ⟨op, ho, X.l.idx m' m, g⟩⟩

def New (D : List (Id U × Nat)) (x : Id U) : Prop :=
  (∀ v, (x, v) ∉ D) ∧ ∀ e i y v c, x = .cm e i y v → (rcId e i, c) ∉ D
theorem Val.ext {x v} {d : List (Id U × Nat)} (a : Val P E ω D ans x v) (w : ∀ z ∈ d, New D z.1) :
    Val P E ω (d ++ D) ans x v := by
  rcases a with a | ⟨a, no, e, i, y, u, a', b, c, rfl, h1, h2, h3, g⟩
  · exact .inl (List.mem_append_right _ a)
  · exact .inr ⟨a, fun u m => (List.mem_append.1 m).elim (fun m => (w _ m).2 _ _ _ _ _ rfl h3) (no u),
      e, i, y, u, a', b, c, rfl, h1.imp_right fun ⟨x, k, s, t⟩ => ⟨x, k, s, List.mem_append_right _ t⟩,
      List.mem_append_right _ h2, List.mem_append_right _ h3, g⟩
theorem Know.ext {d : List (Id U × Nat)} (W : Know P R s h D) (t : ∀ z ∈ d, z.1.tag ∉ [Tag.key, .co, .pk, .ot]) :
    Know P R s h (d ++ D) :=
  ⟨fun a k v m => (List.mem_append.1 m).elim (fun m => absurd (by simp [Id.tag]) (t _ m)) (W.pkS a k v),
   fun x m a k g => List.mem_append_right _ (W.pkC x m a k g),
   fun p e i v g m => (List.mem_append.1 m).elim
     (fun m => absurd (by simp [(rc_wf (G := fun _ => True) trivial).2]) (t _ m)) (W.rcS p e i v g),
   fun o m e g => (W.rcC o m e g).imp (List.mem_append_right _) (List.mem_append_right _),
   fun e m => (W.msk e m).imp fun _ => List.mem_append_right _, W.ots' fun _ => List.mem_append_right _⟩
/-- the cm of an opened note that was not drawn -/
theorem open_val (hP : P.Ok) (k : RecOk P R sh o) {op} (ho : op ∈ R.opened) {ch ℓ} : ∃ v, ∀ σ n e y u,
    Pre P S rs ω R B pl cm (.release op.p ch ℓ fee) σ → σ.Fix ω tt n → σ.h.plans[op.p]? = some e →
    ∀ κ : Key, κ.Ok (P.of e.q.ext) e.q.n → rid ET e ep fee κ = .cm e (op.at σ.s) y u → (∀ v, (rid ET e ep fee κ, v) ∉ σ.D) →
    Val P ET ω σ.D σ.ans (rid ET e ep fee κ) v := by
  obtain ⟨x, hx, a, u0, g⟩ := k.opd op ho
  refine ⟨cmω ω a (if op.i.isSome then u0 else u0 - fee) op.ψ op.rcm, fun σ n e y u p F m κ ok q no => ?_⟩
  have X := p.1.rd hP k F
  obtain ⟨y0, g1, g2⟩ := g σ.s
  obtain ⟨m1, m2⟩ := X.l.makes hP k m ep fee
  obtain ⟨-, f1, f2, -⟩ := m2 κ ok _ _ _ _ q
  have f3 := (X.l.made hP k (fee := fee) hx m g1).2.2
  have f4 := f2.symm.trans f3
  simp only [Note.mk.injEq, Option.isSome_map, and_true] at f4
  obtain ⟨rfl, rfl⟩ := f4
  obtain ⟨b1, b2⟩ := X.W.rcC op ho e m
  have V : ∀ l, _ ∈ l → Val P ET ω σ.D l (rid ET e ep fee κ) _ := fun l a =>
    .inr ⟨a, no, _, _, _, _, _, _, _, q, X.W.pk_w g2, b2, b1, rfl⟩
  refine V _ ?_
  rcases X.view (m1 _ f1).1 with ⟨z, -, a', c⟩ | ⟨_, _, _, _, _, -, -, -, c, -, d⟩
  · obtain ⟨t1, t2⟩ := p.2 σ.s _ (List.mem_append_right _ f1) z a'
    have := (X.C.cm_plain c).trans (t2 n F)
    rw [f2, cm_tm, ← q, X.C.valw (rid_wf (List.mem_of_getElem? m) ok) (V _ (.head []))] at this
    exact (Tm.w.inj this) ▸ t1
  · rw [← (Note.mk.inj (f2.symm.trans c)).2.2.2] at d
    exact absurd (isW_iff.2 ⟨_, X.C.hit b1⟩) d
/-- the state before the shows; kv are the kinds if a second epoch shows them -/
def Pre1 (P : Rows) (S : Setup) (rs : List Nat) (ω : K Tag Nat → Nat) (R : Rec U) (B : Box)
    (pl : Nat → Nat → Nat) (cm : Note Nat → Nat) (p : Nat) (ch : Chain) (ℓ fee : Nat) (kv : List Bool)
    (σ : Hid (Hon U T) (Id U)) : Prop := Pre P S rs ω R B pl cm (.release p ch ℓ fee) σ ∧
  ((∃ r ∈ R.rels, r.1 = p ∧ r.2.e ≠ PrunedLedger.ep P ℓ) → ∀ e, σ.h.plans[p]? = some e →
    kv = (e.ord (envT S rs)).map fun z => decide (z.2 < e.q.ins.length))
theorem classify (hP : P.Ok) (k : RecOk P R sh o) {ch ℓ kv n0} (O : ∀ s, Once R s p (PrunedLedger.ep P ℓ)) (κ : Key) :
    ∃ v : Option Nat, ∀ σ n e, Pre1 P S rs ω R B pl cm p ch ℓ fee kv σ → σ.Fix ω tt n → σ.h.plans[p]? = some e →
      e.q.c (P.of e.q.ext) = n0 → fee ≤ e.q.w → κ.Ok (P.of e.q.ext) e.q.n → match v with
      | some v => Val P ET ω σ.D σ.ans (rid ET e (PrunedLedger.ep P ℓ) fee κ) v
      | none => New σ.D (rid ET e (PrunedLedger.ep P ℓ) fee κ) := by
  have inD := fun σ n e (p : Pre1 P S rs ω R B pl cm p ch ℓ fee kv σ) F m ok v
      (mz : (rid ET e (PrunedLedger.ep P ℓ) fee κ, v) ∈ σ.D) =>
    (p.1.1.inD (n := n) (fee := fee) (p.1.1.rd hP k F) (O _) m ok mz (.inl rfl)).2
  cases κ with
  | A j =>
    by_cases c : ∃ r ∈ R.rels, r.1 = p
    · obtain ⟨r, hr, rfl⟩ := c; exact ⟨some _, fun σ n e p F m _ _ ok => p.1.1.rel r hr e m _ ok⟩
    by_cases d : ∃ o ∈ R.opened, o.p = p ∧ o.i = none ∧ j = n0 - 1
    · obtain ⟨op, ho, rfl, i, rfl⟩ := d
      refine ⟨some op.ψ, fun σ n e p F m t _ ok => .inl ?_⟩
      have := (p.1.1.know.rcC op ho e m).2; simp only [Opd.at, i] at this; exact t ▸ this
    refine ⟨none, fun σ n e p F m t _ ok => ⟨fun v mz => ?_, fun _ _ _ _ _ g => nomatch g⟩⟩
    rcases inD σ n e p F m ok v mz with ⟨r, hr, g, -⟩ | ⟨op, ho, g, q⟩
    · exact c ⟨r, hr, g⟩
    · cases i : op.i <;> simp only [Opd.at, i] at q <;> cases q
      exact d ⟨op, ho, g, i, t ▸ rfl⟩
  | cms =>
    by_cases c : ∃ r ∈ R.rels, r.1 = p ∧ r.2.fee = fee
    · obtain ⟨r, hr, rfl, rfl⟩ := c; exact ⟨some _, fun σ n e p F m _ _ ok => p.1.1.rel r hr e m _ ok⟩
    have no : ∀ σ n e, Pre1 P S rs ω R B pl cm p ch ℓ fee kv σ → σ.Fix ω tt n → σ.h.plans[p]? = some e →
        fee ≤ e.q.w → ∀ v, (rid ET e (PrunedLedger.ep P ℓ) fee .cms, v) ∉ σ.D := by
      intro σ n e p F m le v mz
      rcases inD σ n e p F m trivial v mz with ⟨r, hr, rfl, k', ok', q⟩ | ⟨op, ho, g, q⟩
      · obtain ⟨e', m', -, -, le'⟩ := p.1.1.link.rel k hr; cases m.symm.trans m'
        cases k' with
        | A => cases q
        | cms => simp only [rid, Id.cm.injEq] at q; exact c ⟨r, hr, rfl, by omega⟩
        | tg => obtain ⟨_, g, -⟩ := rid_tg (P := P) (k' := .cms) (a' := 0) ((p.1.1.rd hP k F).nd (O _) m) ok' trivial q.symm; cases g
      · cases i : op.at σ.s <;> rw [i] at q <;> cases q
    by_cases d : ∃ o ∈ R.opened, o.p = p ∧ o.i = none
    · obtain ⟨op, ho, rfl, i⟩ := d
      obtain ⟨v, g⟩ := open_val (ep := PrunedLedger.ep P ℓ) hP k ho
      exact ⟨some v, fun σ n e p F m _ le ok => g σ n e _ _ p.1 F m _ ok (by simp only [Opd.at, i]; rfl)
        (no σ n e p F m le)⟩
    refine ⟨none, fun σ n e p F m _ le ok => ⟨no σ n e p F m le, fun _ _ _ _ _ g mz => ?_⟩⟩
    cases g
    obtain ⟨op, ho, a, b⟩ := p.1.1.know.rcS _ _ _ _ m mz
    exact d ⟨op, ho, a, by simpa using b⟩
  | tg q b =>
    by_cases c : ∃ r ∈ R.rels, r.1 = p ∧ r.2.e = PrunedLedger.ep P ℓ
    · obtain ⟨r, hr, rfl, g⟩ := c
      exact ⟨some _, fun σ n e p F m _ _ ok => g ▸ p.1.1.rel r hr e m _ ok⟩
    by_cases c' : ∃ r ∈ R.rels, r.1 = p
    · obtain ⟨r, hr, rfl⟩ := c'
      have kind : ∀ σ e, Pre1 P S rs ω R B pl cm r.1 ch ℓ fee kv σ → σ.h.plans[r.1]? = some e → q < e.q.n →
          (kv[q]? ≠ some false ∧ ∃ i x, (e.ord ET)[q]? = some (.inl x, i)) ∨
          (kv[q]? = some false ∧ ∃ i x, (e.ord ET)[q]? = some (.inr x, e.q.ins.length + i)) := by
        intro σ e p m ok
        rw [p.2 ⟨r, hr, rfl, fun g => c ⟨r, hr, rfl, g⟩⟩ e m]
        rcases ord_cases (E := ET) e ok with ⟨i, x, a, c⟩ | ⟨i, y, a, c⟩
        · exact .inl ⟨by simpa [c] using (List.getElem?_eq_some_iff.1 a).1, i, x, c⟩
        · exact .inr ⟨by simp [c], i, y, c⟩
      by_cases d : kv[q]? = some false
      · refine ⟨some (word r.2 (.tg q b)), fun σ n e p F m _ _ ok => ?_⟩
        obtain ⟨_, i, x, g⟩ := (kind σ e p m ok).resolve_left fun a => a.1 d
        have := p.1.1.rel r hr e m (.tg q b) ok; rwa [rid_out g] at this ⊢
      by_cases d' : ∃ r' ∈ R.rels, r'.1 = r.1 ∧ ∃ b' : Bool, PrunedLedger.ep P ℓ + b.toNat = r'.2.e + b'.toNat
      · obtain ⟨r', hr', t, b', u⟩ := d'
        refine ⟨some (word r'.2 (.tg q b')), fun σ n e p F m _ _ ok => ?_⟩
        obtain ⟨_, i, x, g⟩ := (kind σ e p m ok).resolve_right fun a => d a.1
        have := p.1.1.rel r' hr' e (t ▸ m) (.tg q b') ok; rw [rid_in g] at this ⊢; exact u ▸ this
      refine ⟨none, fun σ n e p F m _ _ ok => ?_⟩
      obtain ⟨_, i, x, g⟩ := (kind σ e p m ok).resolve_right fun a => d a.1
      refine ⟨fun v mz => ?_, fun _ _ _ _ _ t => by rw [rid_in g] at t; cases t⟩
      rcases inD σ n e p F m ok v mz with ⟨r', hr', t, k', ok', u⟩ | ⟨op, ho, -, u⟩
      · obtain ⟨b', -, w⟩ := rid_tg (f := fee) ((p.1.1.rd hP k F).nd (O _) m) ok ok' u
        rw [rid_in g] at w; exact d' ⟨r', hr', t, b', w⟩
      · rw [rid_in g] at u; cases i : op.at σ.s <;> rw [i] at u <;> cases u
    by_cases d : ∃ o ∈ R.opened, o.p = p ∧ ∃ i, o.i = some i ∧ pl p (i false) = q
    · obtain ⟨op, ho, rfl, i, hi, rfl⟩ := d
      have at' : ∀ σ e, Pre1 P S rs ω R B pl cm op.p ch ℓ fee kv σ → σ.h.plans[op.p]? = some e →
          ∃ y, (e.ord ET)[pl op.p (i false)]? = some (.inr y, e.q.ins.length + i σ.s) := by
        intro σ e p m
        obtain ⟨x, hx, a, u0, g⟩ := k.opd op ho
        obtain ⟨y0, g1, -⟩ := g σ.s
        have := (p.1.1.link.made hP k (fee := fee) hx m g1).2.1
        simp only [Opd.at, hi] at this
        obtain ⟨q, g⟩ := ord_out (E := ET) this
        exact ⟨_, by rw [← p.1.1.plc op ho i hi e m, ord_idx g]; exact g⟩
      cases b
      · obtain ⟨v, g⟩ := open_val (ep := PrunedLedger.ep P ℓ) hP k ho
        refine ⟨some v, fun σ n e p F m _ _ ok => ?_⟩
        obtain ⟨y, a⟩ := at' σ e p m
        refine g σ n e _ _ p.1 F m _ ok (by simp only [Opd.at, hi]; exact rid_out a) fun v mz => ?_
        rcases inD σ n e p F m ok v mz with ⟨r, hr, g, -⟩ | ⟨op, ho, -, u⟩
        · exact c' ⟨r, hr, g⟩
        · rw [rid_out a] at u; cases i : op.at σ.s <;> rw [i] at u <;> cases u
      · refine ⟨some op.ψ, fun σ n e p F m _ _ ok => .inl ?_⟩
        obtain ⟨y, a⟩ := at' σ e p m
        have := (p.1.1.know.rcC op ho e m).2; simp only [Opd.at, hi] at this
        rw [rid_out a]; exact this
    refine ⟨none, fun σ n e z F m _ _ ok => ?_⟩
    rcases ord_cases (E := ET) e ok with ⟨i, x, -, g⟩ | ⟨i, y, -, g⟩
    · refine ⟨fun v mz => ?_, fun _ _ _ _ _ t => by rw [rid_in g] at t; cases t⟩
      rcases inD σ n e z F m ok v mz with ⟨r, hr, g, -⟩ | ⟨op, ho, -, u⟩
      · exact c' ⟨r, hr, g⟩
      · rw [rid_in g] at u; cases i : op.at σ.s <;> rw [i] at u <;> cases u
    · have no : ∀ op ∈ R.opened, op.p = p → op.at σ.s ≠ some i := by
        rintro op ho rfl t
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 t
        exact d ⟨op, ho, rfl, j, hj, by rw [← z.1.1.plc op ho j hj e m]; exact ord_idx g⟩
      refine ⟨fun v mz => ?_, fun _ _ _ _ _ t mz => ?_⟩
      · rcases inD σ n e z F m ok v mz with ⟨r, hr, g, -⟩ | ⟨op, ho, t, u⟩
        · exact c' ⟨r, hr, g⟩
        · rw [rid_out g] at u
          cases j : op.at σ.s <;> rw [j] at u <;> cases b <;> cases u
          exact no op ho t j
      · rw [rid_out g] at t; cases b <;> cases t
        obtain ⟨op, ho, a, b⟩ := z.1.1.know.rcS _ _ _ _ m mz
        exact no op ho a b
end PrunedLedger
