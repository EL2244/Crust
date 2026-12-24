import PrunedLedger.LinkedSafeAccounts
import PrunedLedger.LinkedQuorum
import PrunedLedger.HonestLocality
namespace PrunedLedger.M.LinkedOwners
variable {T : Table} {H H' : Hash Nat} {S : Scheme Nat} {G : Tokens} {ch : WChain} {ev : Nat × WForm → Ev}
  {runs : List Press} {lost : Row → Nat × Nat → Prop} {os : List OwnNamed}
theorem listed (k : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (hH : Inj H) {Y e runs lost A β} {N N' : Full Nat}
    (r : RingB T H Y) (p : Files T H S G Y.eff e) (ok : ∀ R ∈ runs, R.Ok T H) (nf : NoForg T H S G runs lost A Y.eff e)
    (sf : A.Safe lost) (o : N.Of H (A.avk H) β) (m : N' ∈ Y.ins) (q : N'.pk H = N.pk H) : ∃ R ∈ runs, R.avk = A.avk H ∧
      Truth H R.toRun Y ∧ Obeys (T.parOf Y.eff) H R.toRun Y ∧ R.Lists (N'.note H) := by
  unfold Files NoForg at *; split at p <;> rename_i u <;> simp only [u, if_true, if_false] at nf
  swap; · exact M.listed k hl hH r p ok nf sf o m q
  obtain ⟨j, hj, m'⟩ := mem_Yins.1 m
  obtain ⟨l, nd, ln, g⟩ := LinkedMode.linked_authority k hH Y e.2 runs lost A β N 0 0 j r p ok (nf j hj) hj (.inl ⟨o, N', m', .inl q⟩)
  by_contra c
  refine sf ⟨l, nd, ln, fun π hπ => (g π hπ).imp fun y a => ⟨a.1, a.2.resolve_right ?_⟩⟩
  rintro ⟨R, hR, -, ef, a⟩
  obtain ⟨⟨t, b, lo, hi⟩, -⟩ := authority_display k hH Y R R r (ok R hR) (by rw [ef])
  exact c ⟨R, hR, a, t, b, (Truth.lists t (ok R hR).2.2.1 lo hi m).1⟩
theorem files_loc {x e} (h : Agree H H' (evCalls T H x e)) : Files T H S G x e → Files T H' S G x e := by
  unfold Files evCalls at *; split <;> simp only [*, if_true, if_false] at h
  exacts [(LinkedMode.loc h).2.1, (Ev.loc h).pass]
theorem noForg_loc {x e A lost} (h : Agree H H' (evCalls T H x e)) (r : ∀ R ∈ runs, Agree H H' (R.calls T H)) :
    NoForg T H S G runs lost A x e → NoForg T H' S G runs lost A x e := by
  unfold NoForg evCalls at *; split <;> simp only [*, if_true, if_false] at h
  swap; · exact M.noForg_loc h r
  exact fun e j hj y m n q => let ⟨R, hR, u, w⟩ := e j hj y m n ((LinkedMode.loc (P := T.P) h).2.2 j hj |>.2 y q); ⟨R, hR, u, by
    rw [(LinkedMode.loc (P := T.P) (G := G) h).1, ← w, Eff.s, (Press.loc (r R hR)).1.tx]; exact (ag_cons.1 (ag_cons.1 (r R hR)).2).1⟩
section
variable (k : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (hH : Inj H)
include k hl hH
theorem Honest.listed (h : Honest T H S G ch ev runs os) {o} (ho : o ∈ os) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) (q : N.pk H = o.1.pk H) (g : Fine T H S G ev runs lost o x) : ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
      Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2 ∧ R.Lists (N.note H) :=
  have n := h.1.ins_n hx m
  LinkedOwners.listed k hl hH (h.1.form k hx n).1 (h.2.1 x hx n) h.2.2.1 g.2 g.1 (h.2.2.2 o ho) m q
theorem approved (h : Honest T H S G ch ev runs os) {o} (ho : o ∈ os) {x} (hx : x ∈ forms ch)
    (m : o.1 ∈ x.2.ins) (g : Fine T H S G ev runs lost o x) : Approved T H ch runs o x.2 :=
  ⟨let ⟨R, a, b⟩ := h.listed k hl hH ho hx m rfl g; ⟨_, List.mem_map_of_mem a, b⟩,
    count_one (f := fun y : Nat × WForm => y.2.eff.tx H) ((h.1.far k hH).imp fun c e => c (.inr (.inr e))) hx⟩
theorem spend_approved {r ℓ Y} : SpendApproved T H S G ch ev runs lost os r ℓ Y := by
  intro h
  refine ⟨fun o ho l => ?_, fun A hin x hx m => ?_⟩
  · by_cases s : o.1 ∈ spent ch
    · obtain ⟨x, hx, m⟩ := mem_spent.1 s; exact .inr ⟨x, hx, m, approved k hl hH h ho hx m⟩
    · exact .inl ((h.1.credited_iff k hH).2 ⟨leaf_made_form k hH ch _ h.1 l, s⟩)
  · refine (meet_shared_input k hH r ch ℓ Y h.1 A x hx (.inl m)).imp_left ?_
    rintro ⟨N, a, b⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hin N a)
    exact ⟨o, ho, a, b, approved k hl hH h ho hx b⟩
theorem foreign_spend : ForeignSpend T H S G ch ev runs lost os := by
  unfold ForeignSpend
  intro fo held h fi hin
  refine ⟨h.1.held_value_sum k hH fo held fun x hx N n => ?_, fun x hx nf => ?_⟩
  · by_cases c : fo x = true
    · rw [c]; simp only [held, Bool.not_true, decide_eq_false_iff_not, List.mem_map, Full.tri_inj hH]
      rintro ⟨o, ho, rfl⟩
      obtain ⟨R, hR, _, e, _⟩ := h.listed k hl hH ho hx n rfl (fi o ho x hx n)
      simp only [fo, decide_eq_true_eq] at c
      exact c R hR (by rw [e.1])
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 (hin x hx c N n)
      simp only [c, held, Bool.not_false, decide_eq_true_eq]
      exact List.mem_map.2 ⟨o, ho, by rw [← e]⟩
  · simp only [fo, decide_eq_true_eq, not_forall, not_not] at nf
    obtain ⟨R, hR, e⟩ := nf
    exact ⟨R, hR, h.1.run k hH hx (h.2.2.1 R hR) e⟩
theorem nf_listed {o f} : NfListed T H S G ch ev runs lost o f := by
  intro h x hx m g
  have B := h.1.base k hH
  obtain ⟨N', m', e⟩ := (B.pairs x hx).nf hH m
  obtain ⟨e1, e2, e3, e4⟩ := (Full.mk_inj hH).1 e
  have pk : N'.pk H = o.1.pk H := (Full.pk_inj hH).2 ⟨e2.symm, e1.symm⟩
  obtain ⟨R, hR, a, t, _, l⟩ := h.listed k hl hH (.head _) hx m' pk g
  refine ⟨R, hR, a, t.1, N'.v, by simpa only [Full.note, pk, e3, e4] using l, fun lf => ?_⟩
  rw [h.1.mk_inj k hH (leaf_made_form k hH ch _ h.1 lf) (B.spent_made k hH (mem_spent.2 ⟨x, hx, m'⟩)) e]
end
structure HonL (T : Table) (H H' : Hash Nat) (S G ch ev) (runs : List Press) (lost) (os : List OwnNamed) (fs) : Prop where
  c : ChL T H H' ch
  r : ∀ R ∈ runs, Agree H H' (R.calls T H)
  o : ∀ o ∈ os, FullL H H' o.1 fs ∧ o.2.1.avk H' = o.2.1.avk H
  hon : Honest T H S G ch ev runs os → Honest T H' S G ch ev runs os
  fine : ∀ o, ∀ x ∈ forms ch, x.2.eff.n ≠ 0 → Fine T H S G ev runs lost o x → Fine T H' S G ev runs lost o x
  app : Honest T H S G ch ev runs os → ∀ o ∈ os, ∀ x ∈ forms ch, Approved T H' ch runs o x.2 →
    Approved T H ch runs o x.2
theorem hon_loc (k : T.Ok) {fs} (h : Agree H H' (honCalls T H ch ev runs os fs)) : HonL T H H' S G ch ev runs lost os fs := by
  simp only [honCalls, OwnNamed.calls, ag_append, ag_flat, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨⟨⟨v, s⟩, r⟩, o⟩ := h
  have v := chain_loc v; have a := fun x hx => Roster.loc (o x hx).1; have o := fun x hx => Own.loc (o x hx).2
  refine ⟨v, r, fun x hx => ⟨(o x hx).2, a x hx⟩, fun ⟨w, b, c, d⟩ => ⟨v.wd w,
    fun x hx n => files_loc (s x ⟨hx, n⟩) (b x hx n), fun R hR => (Press.loc (r R hR)).2.1 (c R hR),
    fun y hy => a y hy ▸ (o y hy).1.2 (d y hy)⟩, fun _ x hx n => .imp_right (noForg_loc (s x ⟨hx, n⟩) r), ?_⟩
  rintro ⟨w, -, c, -⟩ y hy x hx ⟨⟨_, hR, e, t, b, l⟩, n⟩
  obtain ⟨R, m, rfl⟩ := List.mem_map.1 hR
  have := w.disp k v hx (r R m) (c R m) ⟨t, b⟩
  refine ⟨⟨_, hR, e.trans (a y hy), this.1, this.2, by rwa [(o y hy).2.note] at l⟩, ?_⟩
  rw [← n]; congr 1
  exact List.filter_congr fun u hu => by rw [(v.f u hu).tx, (v.f x hx).tx]
theorem loc_spend_approved (k : T.Ok) (i : Inj H') {r ℓ Y} (h : Agree H H' (honCalls T H ch ev runs os (epochs T.P ch) ++
    formCalls T H (T.par r) ch.pub Y)) (c : SpendApproved T H' S G ch ev runs lost os r ℓ Y) :
    SpendApproved T H S G ch ev runs lost os r ℓ Y := by
  have l := hon_loc (S := S) (G := G) (lost := lost) k (ag_append.1 h).1
  intro a
  obtain ⟨c, d⟩ := c (l.hon a)
  refine ⟨fun o ho q => (c o ho (by rwa [(l.o o ho).1.cm])).imp
    (cred_loc k i (l.c.wd a.1).wv (l.o o ho).1 (by rw [epochs_pub])).1
      fun ⟨x, hx, m, p⟩ => ⟨x, hx, m, fun g => l.app a o ho x hx (p (l.fine o x hx (a.1.ins_n hx m) g))⟩,
    fun b i x hx m => (d (at_loc l.c (ag_append.1 h).2 b) i x hx m).imp_left
      fun ⟨o, ho, p, m, p'⟩ => ⟨o, ho, p, m, fun g => l.app a o ho x hx (p' (l.fine o x hx (a.1.ins_n hx m) g))⟩⟩
theorem loc_foreign_spend (k : T.Ok) (h : Agree H H' (honCalls T H ch ev runs os []))
    (c : ForeignSpend T H' S G ch ev runs lost os) : ForeignSpend T H S G ch ev runs lost os := by
  have l := hon_loc (S := S) (G := G) (lost := lost) k h
  have fo : ∀ x ∈ forms ch, decide (∀ R ∈ runs, R.eff.tx H' ≠ x.2.eff.tx H') =
      decide (∀ R ∈ runs, R.eff.tx H ≠ x.2.eff.tx H) := fun x hx =>
    decide_eq_decide.2 (forall₂_congr fun R hR => by rw [(Press.loc (l.r R hR)).1.tx, (l.c.f x hx).tx])
  have mk : ∀ p : Nat × WForm → Bool, ((forms ch).filter p).flatMap (·.2.makes H') = ((forms ch).filter p).flatMap (·.2.makes H) :=
    fun p => List.flatMap_congr fun x hx => (l.c.f x (List.mem_filter.1 hx).1).makes
  intro a fi d
  obtain ⟨e, g⟩ := c (l.hon a) (fun o ho x hx n => l.fine o x hx (a.1.ins_n hx n) (fi o ho x hx n)) fun x hx k => d x hx (by simpa only [fo x hx] using k)
  refine ⟨?_, fun x hx q => ?_⟩
  · simp only [mk, l.c.unspent k a.1, List.map_congr_left fun o ho => (l.o o ho).1.tri] at e
    rw [List.filter_congr fo, List.filter_congr fun x hx => congrArg not (fo x hx)] at e
    exact e
  · obtain ⟨R, hR, t⟩ := g x hx (by simpa only [fo x hx] using q)
    exact ⟨R, hR, a.1.disp k l.c hx (l.r R hR) (a.2.2.1 R hR) t⟩
theorem loc_nf_listed (k : T.Ok) {o f} (h : Agree H H' (honCalls T H ch ev runs [o] [f]))
    (c : NfListed T H' S G ch ev runs lost o f) : NfListed T H S G ch ev runs lost o f := by
  have l := hon_loc (S := S) (G := G) (lost := lost) k h
  have g := l.o o (by simp)
  intro a x hx m fi
  have := c (l.hon a) x hx
  rw [g.1.nf _ (by simp), g.1.note, g.1.cm, g.2] at this
  refine this m (l.fine o x hx (fun n => ?_) fi)
  rcases a.1.2.2 x hx with q | q
  · simp [Form.shows, (q.facts (P := T.P)).2.2.2.1] at m
  · have := q.1.1.1; omega
end PrunedLedger.M.LinkedOwners
