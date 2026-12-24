import PrunedLedger.AuthorityLocality
import PrunedLedger.SafeAccountClaims
import PrunedLedger.SupplyLocality
import Ledger.ApprovalCounts
namespace PrunedLedger.M
variable {T : Table} {H H' : Hash Nat} {S : Scheme Nat} {G : Tokens} {ch : WChain} {ev : Nat × WForm → Ev}
  {runs : List Press} {lost : Row → Nat × Nat → Prop} {os : List OwnNamed}
theorem Wd.form (k : T.Ok) (W : Wd T H ch) {x} (hx : x ∈ forms ch) (n : x.2.eff.n ≠ 0) :
    RingB T H x.2 ∧ T.parOf x.2.eff = T.at x.1 ∧ Pub T x.1 x.2.toForm := by
  obtain ⟨p, c⟩ := (W.2.2 x hx).resolve_left fun m => n (m.facts (P := T.P)).2.1
  obtain ⟨a, b⟩ := k.n7 p.2.2.2.1
  have e : T.parOf x.2.eff = T.at x.1 := congrArg T.par b
  exact ⟨⟨a, e ▸ c.w.ring p.1⟩, e, p⟩
theorem Wd.ins_n (W : Wd T H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) : x.2.eff.n ≠ 0 := by
  rcases W.2.2 x hx with a | a
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, s, v⟩ := a.facts (P := T.P)
    rw [← spends_fst v, s] at m; cases m
  · have := a.1.1.1; omega
theorem Press.Ok.n (k : T.Ok) {R : Press} (o : R.Ok T H) : R.eff.n ≠ 0 := by
  rw [o.2.2.2.1.2.2.1]; exact Nat.mul_ne_zero (k.parOf o.1).C.ne' (by have := o.2.2.2.2.2.2; omega)
theorem Wd.run (k : T.Ok) (hH : Inj H) (W : Wd T H ch) {x} (hx : x ∈ forms ch) {R : Press} (o : R.Ok T H)
    (e : R.eff.tx H = x.2.eff.tx H) : Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2 :=
  have := (authority_display k hH x.2 R R (W.form k hx ((Eff.tx_inj hH).1 e ▸ o.n k)).1 o e).1; ⟨this.1, this.2.1⟩
section
variable (k : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (hH : Inj H)
include k hl hH
theorem Honest.listed (h : Honest T H S G ch ev runs os) {o} (ho : o ∈ os) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) (q : N.pk H = o.1.pk H) (g : Fine T H S G ev runs lost o x) : ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
      Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2 ∧ R.Lists (N.note H) :=
  have n := h.1.ins_n hx m
  M.listed k hl hH (h.1.form k hx n).1 (h.2.1 x hx n) h.2.2.1 g.2 g.1 (h.2.2.2 o ho) m q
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
theorem Wd.disp (k : T.Ok) (W : Wd T H ch) (f : ChL T H H' ch) {x} (hx : x ∈ forms ch) {R : Press}
    (r : Agree H H' (R.calls T H)) (o : R.Ok T H) (c : Truth H' R.toRun x.2 ∧ Obeys T.P H' R.toRun x.2) :
    Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2 := by
  have e := (W.form k hx (c.1.1 ▸ o.n k)).2.1
  rw [← c.1.1] at e
  exact disp_loc (P := T.at x.1) (e ▸ (Press.loc r).1) (f.f x hx) (e ▸ o.run) c
theorem Wd.run' (k : T.Ok) (W : Wd T H ch) {R : Press} {D} (c : Clean H D) (s : calls T H ch ++ R.calls T H ⊆ D)
    {x} (hx : x ∈ forms ch) (o : R.Ok T H) (e : R.eff.tx H = x.2.eff.tx H) :
    Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2 := by
  obtain ⟨H', i, g⟩ := transfer (c.mono s)
  have f := chain_loc (ag_append.1 g).1; have r := Press.loc (ag_append.1 g).2
  exact W.disp k f hx (ag_append.1 g).2 o ((f.wd W).run k i hx (r.2.1 o) (by rwa [r.1.tx, (f.f x hx).tx]))
theorem seen_tx_match (k : T.Ok) {R : Press} (cl : Clean H (calls T H ch ++ R.calls T H)) : SeenTxMatch T H ch R := by
  intro W ok y hy e
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  obtain ⟨t, o⟩ := W.run' k cl (fun _ a => a) hx ok e
  obtain ⟨r, q, p⟩ := W.form k hx (t.1 ▸ ok.n k)
  have r := q ▸ r.2
  refine ⟨t.1, t.1 ▸ (k.n7 p.2.2.2.1).2.symm, t.1 ▸ p.2.2.2.2.resolve_left, fun c hc => ?_⟩
  obtain ⟨o1, o2, -⟩ := o.1 _ (zip_fst hc)
  obtain ⟨t1, -, -, t4⟩ := t.2 c hc
  have lt : c.2 < x.2.eff.c := t.1 ▸ ok.2.2.2.1.2.1 ▸ (On.range ok.2.2.1 hc).2
  refine ⟨fun a ha hs => ?_, fun f hf => ?_, o2, ?_, t4, by
    rw [r.cellPairs lt]; simpa using congrArg List.length t1⟩
  · rw [r.cellPairs lt]
    have g := congrArg (·[a.2]?) t1
    simp only [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 ha, Option.map_some] at g ⊢
    obtain ⟨b, hb, g⟩ := Option.map_eq_some_iff.1 g.symm
    simp only [Prod.mk.injEq] at g
    rw [hb, show a.1.N.ψ = (a.1.N.tri H).ψ from rfl, ← g.2]
    cases b with
    | spend => exact absurd g.1.symm hs
    | out => rfl
  · have : c.2 = x.2.eff.c - 1 := by
      have := t4.1 (by rw [Option.mem_def] at hf; simp [hf]); omega
    obtain ⟨a, b, d, _⟩ := o1 f hf
    exact ⟨by rw [this, ← a]; exact b, d⟩
  · exact (Nat.div_lt_iff_lt_mul (k.E ▸ Nat.two_pow_pos _)).1 (by have := p.2.1; simp only at *; omega)
theorem pw_two {α} {r : α → α → Prop} : ∀ {l : List α} {a b}, l.Pairwise r → a ∈ l → b ∈ l → a ≠ b → r a b ∨ r b a
  | x :: l, a, b, h, m, m', n => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 m with rfl | p <;> rcases List.mem_cons.1 m' with rfl | q
    exacts [absurd rfl n, .inl (h.1 _ q), .inr (h.1 _ p), pw_two h.2 p q n]
theorem owners_no_double (k : T.Ok) {R R' : Press} (cl : Clean H (calls T H ch ++ R.calls T H ++ R'.calls T H ++
    R.nameCalls H ++ R'.nameCalls H)) : OwnersNoDouble T H ch R R' := by
  rintro W o o' ne ⟨w, a, a'⟩ ⟨⟨x, hx, e⟩, y, hy, e'⟩
  obtain ⟨x, hx', rfl⟩ := of_mem_pub hx; obtain ⟨y, hy', rfl⟩ := of_mem_pub hy
  obtain ⟨t, b⟩ := W.run' k cl (by intro; simp; tauto) hx' o e.symm
  obtain ⟨t', b'⟩ := W.run' k cl (by intro; simp; tauto) hy' o' e'.symm
  have i := (b.2 o.2.2.2.1.1 (t.1 ▸ o.2.2.2.1.2.1)).2.1
  have i' := (b'.2 o'.2.2.2.1.1 (t'.1 ▸ o'.2.2.2.1.2.1)).2.1
  obtain ⟨u, m, rfl⟩ := List.mem_map.1 a; obtain ⟨u', m', q⟩ := List.mem_map.1 a'
  obtain rfl : u' = u := (Prod.mk.inj (cl.1 (.nm, u') (List.mem_append_right _ (List.mem_map_of_mem m')) (.nm, u)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))) q)).2
  have nd : ((spent ch).map (·.cm H)).Nodup := by
    obtain ⟨H', j, g⟩ := transfer (cl.mono (D := calls T H ch) (by intro; simp; tauto))
    have f := chain_loc g
    rw [← List.map_congr_left fun N hN => (f.spent N hN).1]
    exact (balance_form k j ch [] (f.wd W)).2.2.1.1
  have sp : ∀ {R : Press} {Y : WForm}, Y.ins.map (·.note H) = (R.acts.filter (·.spend)).map (·.N) → u' ∈ R.nameArgs H →
      (R.eff.id ≠ 0 ∧ u' = [R.eff.id]) ∨ ∃ c ∈ Y.ins.map (·.cm H), u' = [0, c] := by
    intro R Y i m
    refine (List.mem_append.1 m).imp (by split <;> simp [*]) fun m => ?_
    obtain ⟨a, m2, rfl⟩ := List.mem_map.1 m
    obtain ⟨N, n, g⟩ := List.mem_map.1 (i ▸ List.mem_map_of_mem (f := DAct.N) m2)
    exact ⟨_, List.mem_map_of_mem n, by rw [← g]; rfl⟩
  rcases sp i m with ⟨n, rfl⟩ | ⟨c, n, rfl⟩ <;> rcases sp i' m' with ⟨n', g⟩ | ⟨c', n', g⟩ <;> simp at g
  · rw [t.1] at n g; rw [t'.1] at n' g
    exact (pw_two W.2.1 hx hy fun q => ne (by rw [← e, ← e', q])).elim (· n g) (· n' g.symm)
  · rw [spent, List.map_flatMap, List.Nodup, List.pairwise_flatMap] at nd
    exact (pw_two nd.2 hx' hy' fun q => ne (by rw [← e, ← e', q])).elim (· _ n _ n' g) (· _ n' _ n g.symm)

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
    fun x hx n => (Ev.loc (s x ⟨hx, n⟩)).pass (b x hx n), fun R hR => (Press.loc (r R hR)).2.1 (c R hR),
    fun y hy => a y hy ▸ (o y hy).1.2 (d y hy)⟩, fun _ x hx n => .imp_right (noForg_loc (s x ⟨hx, n⟩) r), ?_⟩
  rintro ⟨w, -, c, -⟩ y hy x hx ⟨⟨_, hR, e, t, b, l⟩, n⟩
  obtain ⟨R, m, rfl⟩ := List.mem_map.1 hR
  have := w.disp k v hx (r R m) (c R m) ⟨t, b⟩
  refine ⟨⟨_, hR, e.trans (a y hy), this.1, this.2, by rwa [(o y hy).2.note] at l⟩, ?_⟩
  rw [← n]; congr 1
  exact List.filter_congr fun u hu => by rw [(v.f u hu).tx, (v.f x hx).tx]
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
end PrunedLedger.M
