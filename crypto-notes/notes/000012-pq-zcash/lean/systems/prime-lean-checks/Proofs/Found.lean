import Proofs.SafetyTheorem
import Proofs.ArchiveHistoryLaws
import Proofs.Wire
import LedgerSpec.ScanDelivery
/-! Found. -/
set_option linter.deprecated false
namespace PrimeDesign.ScanRecords
variable {E : Env} {Q : Kem} {a : Acct} {avk : W}
abbrev A : Ev → Prop := fun _ => True
theorem hsA {t l w} : Hs E A t l w ↔ E.H (t, l) = w := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem okA {α : Type} {p : Pg α} {x} (h : p.run E = some x) : Ok E A p x := ⟨h, fun _ _ => trivial⟩
def try2 (Q : Kem) (a : Acct) (x : Eff) (ik t : W) (e : List W) (i : Nat) (K : W) : Pg (List Note) := do
  let w := (e.getD · 0); let k ← F K 2 [w 0, (pack x.memo).getD 1 0]; let j := w 2 ^^^ (← F k 3); let pk := (← a.addr j).2.2
  let r := w 3 ^^^ (← F k 4 [pk]); let v := w 4 ^^^ (← F r 5); let o := Note.mk pk v.toNat t (← F r 7 [v, w 6 ^^^ (← F r 6)])
  pure (if w 1 = (← F k 12) ∧ Q.ix ik j = i ∧ j.toNat < 2 ^ 128 ∧ w 5 ^^^ (← F r 13) = pk then [o] else [])
def try1 (Q : Kem) (a : Acct) (x : Eff) (ik t : W) (e : List W) (i : Nat) : Pg (List (List Note)) := do
  (Q.dec (← keys Q a i).2 (e.getD 0 0)).toList.mapM (try2 Q a x ik t e i)
theorem try_run (h1 : Ok E A a.avk avk) (x ik t e i) : ∃ l, Ok E A (try1 Q a x ik t e i) l := by
  obtain ⟨k, hk⟩ : ∃ k, Ok E A (keys Q a i) k := by simp only [keys, F, ok_bind, ok_pure, ok_h, hsA]; exact ⟨_, _, rfl, _, rfl, rfl⟩
  obtain ⟨l, hl⟩ := All2.of_forall (l := (Q.dec k.2 (e.getD 0 0)).toList) (R := fun K m => Ok E A (try2 Q a x ik t e i K) m) fun K _ => by
    simp only [try2, F, Acct.addr, ok_bind, ok_pure, ok_h, hsA]
    exact ⟨_, _, rfl, _, rfl, _, ⟨_, h1, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩
  exact ⟨l, ok_bind.mpr ⟨k, hk, ok_mapM.mpr hl⟩⟩
theorem record_run (h1 : Ok E A a.avk avk) (x t) : ∃ n, Ok E A (record a x t) n := by
  simp only [record, F, Acct.addr, ok_bind, ok_pure, ok_h, hsA]
  exact ⟨_, _, rfl, _, rfl, _, ⟨_, h1, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, _, rfl, _, rfl, rfl⟩
theorem xx (a b : W) : a ^^^ b ^^^ b = a := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem try_hit {x : Eff} {u : Payee} {es q k ik t} (h1 : Ok E A (u.entry Q ((pack x.memo).getD 1 0)) es) (h2 : Ok E A (a.addr u.j) q) (h3 : q.2.2 = u.pk)
    (h4 : Ok E A (keys Q a (Q.ix ik u.j)) k) (h5 : Q.dec k.2 (Q.enc u.ek u.mu).1 = some (Q.enc u.ek u.mu).2) (h6 : u.v < 2 ^ 256) (h7 : u.j.toNat < 2 ^ 128) :
    Ok E A (try1 Q a x ik t es.1 (Q.ix ik u.j)) [[⟨u.pk, u.v, t, es.2⟩]] := by
  simp only [Payee.entry, F, ok_bind, ok_pure, ok_h, hsA] at h1
  obtain ⟨k0, a0, k12, a12, k3, a3, k4, a4, k5, a5, k13, a13, k6, a6, k7, a7, rfl⟩ := h1
  refine ok_bind.mpr ⟨k, h4, ?_⟩
  rw [List.getD_cons_zero, h5]
  refine ok_mapM.mpr (.cons ?_ .nil)
  simp only [try2, F, ok_bind, ok_pure, ok_h, hsA, List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨k0, a0, k3, a3, q, by rw [xx]; exact h2, k4, h3 ▸ a4, k5, by rw [xx]; exact a5, k6, by rw [xx]; exact a6, k7, by rw [xx, xx, xx]; exact a7,
    k12, a12, k13, by rw [xx]; exact a13, ?_⟩
  rw [xx, xx, xx, h3, num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h6, if_pos ⟨rfl, rfl, h7, rfl⟩]
theorem scan_has (h1 : Ok E A a.avk avk) (b : Body) (y : Nat) {o : Note} {cm t} (ht : Ok E A b.eff.txid t) (h2 : Ok E A o.cm cm) (h3 : cm ∈ b.words)
    (h4 : (∃ e ∈ entries b.eff, ∃ i < Q.g, Ok E A (try1 Q a b.eff (E.H (.wf, [a.vr, 0])) t e i) [[o]]) ∨
      Ok E A (mark a b.eff) true ∧ ∃ n, ∃ e ∈ [y, y - 1], ∃ u, Ok E A (record a b.eff 1) n ∧ Ok E A ((n.at t).change b.fee e) u ∧ Ok E A u.cm b.chg ∧
        (o = u ∨ ∃ n, Ok E A (record a b.eff 0) n ∧ n.at t = o)) : ∃ s ∈ (scan Q a b y).run E, o ∈ s := by
  obtain ⟨ins, a1⟩ := All2.of_forall (l := entries b.eff) fun e _ => All2.of_forall (l := List.range Q.g) fun i _ =>
    try_run (Q := Q) h1 b.eff (E.H (.wf, [a.vr, 0])) t e i
  obtain ⟨n0, a2⟩ := record_run h1 b.eff 0
  obtain ⟨n1, a3⟩ := record_run h1 b.eff 1
  obtain ⟨cs, a4⟩ := All2.of_forall (l := [y, y - 1]) (R := fun e o => Ok E A ((n1.at t).change b.fee e) o) fun e _ =>
    ⟨_, ok_bind.mpr ⟨_, ok_h.mpr (hsA.mpr rfl), ok_pure.mpr rfl⟩⟩
  have cms := fun l => All2.of_forall (l := l) (R := fun (o : Note) w => Ok E A o.cm w) fun _ _ => ⟨_, ok_h.mpr (hsA.mpr rfl)⟩
  obtain ⟨mk, a6⟩ : ∃ m, Ok E A (mark a b.eff) m := by simp only [mark, F, ok_bind, ok_pure, ok_h, hsA]; exact ⟨_, _, rfl, _, rfl, rfl⟩
  obtain ⟨ws, a7⟩ := cms cs
  obtain ⟨ms, a5⟩ := cms (ins.flatten.flatten.flatten ++ if mk ∧ b.chg ∈ ws then n0.at t :: cs else [])
  refine ⟨_, (ok_bind.mpr ⟨_, ok_h.mpr (hsA.mpr rfl), ok_bind.mpr ⟨t, ht, ok_bind.mpr ⟨ins, ok_mapM.mpr (a1.imp fun _ _ => ok_mapM.mpr), ok_bind.mpr ⟨n1, a3,
    ok_bind.mpr ⟨cs, ok_mapM.mpr a4, ok_bind.mpr ⟨n0, a2, ok_bind.mpr ⟨mk, a6, ok_bind.mpr ⟨ws, ok_mapM.mpr a7,
    ok_bind.mpr ⟨ms, ok_mapM.mpr a5, ok_pure.mpr rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩ : Ok E A (scan Q a b y) _).1, ?_⟩
  obtain ⟨w, _, b1, b2, _⟩ := a5.left o (List.mem_append.mpr (h4.imp (fun ⟨e, he, i, hi, h⟩ => by
      obtain ⟨l, c1, c2, _⟩ := a1.left e he
      obtain ⟨m, c3, c4, _⟩ := c2.left i (List.mem_range.mpr hi)
      exact List.mem_flatten.mpr ⟨[o], List.mem_flatten.mpr ⟨m, List.mem_flatten.mpr ⟨l, c1, c3⟩, h.fn c4 ▸ List.mem_cons_self⟩, List.mem_cons_self⟩)
    fun ⟨m, n, e, he, u, c1, c2, c5, c6⟩ => by
      cases c1.fn a3; obtain ⟨_, c3, c4, _⟩ := a4.left e he; cases c2.fn c4
      obtain ⟨_, c7, c8, _⟩ := a7.left u c3
      rw [if_pos ⟨a6.fn m, c5.fn c8 ▸ c7⟩]
      rcases c6 with rfl | ⟨n, c6, rfl⟩
      · exact List.mem_cons_of_mem _ c3
      · exact c6.fn a2 ▸ List.mem_cons_self))
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨b2, decide_eq_true (b1.fn h2 ▸ h3)⟩, rfl⟩
variable {c : Cfg} {C C' : Ev → Prop} {N r Bk P} {g : Page}
theorem built_open {G x l} (h1 : Ok E C (built Q G x l) ()) : ∃ es n0 n1, All2 (fun (u : Payee) e => Ok E C (u.entry Q ((pack x.memo).getD 1 0)) e) l es ∧
    Ok E C (record G.acct x 0) n0 ∧ Ok E C (record G.acct x 1) n1 ∧ Ok E C (mark G.acct x) true ∧ es.map (·.1) ⊆ entries x ∧ (∀ u ∈ l, u.j.toNat < 2 ^ 128) ∧
    ∀ y ∈ G.items, (y.role = .fee → y.o.at 0 = n1) ∧ (y.role = .out → y.o.v = 0 ∨ y.o.at 0 = n0 ∨ y.own = none ∧ y.o.at 0 ∈ (l.zip es).map fun u => ⟨u.1.pk, u.1.v, 0, u.2.2⟩) := by
  simp only [built, ok_bind, ok_need, ok_mapM] at h1
  obtain ⟨es, b1, n0, b2, n1, b3, _, b4, rfl, b5⟩ := h1
  exact ⟨es, n0, n1, b1, b2, b3, b4, b5⟩
theorem record_addr {x t n} (h1 : Ok E C (record a x t) n) : ∃ j : W, ∃ q, Ok E C (a.addr j) q ∧ 2 ^ 128 ≤ j.toNat ∧ q.2.2 = n.pk := by
  simp only [record, ok_bind, ok_pure] at h1
  obtain ⟨_, _, w, _, q, h, _, _, _, _, rfl⟩ := h1
  exact ⟨_, q, h, by rw [BitVec.toNat_or]; exact Nat.le_trans (by decide +kernel) Nat.right_le_or, rfl⟩
/-- A note made in g by line u is found by whoever holds its string. -/
theorem line_has (F : PageF c E C g) {u : Payee} {e} (h1 : Ok E C' (u.entry Q ((pack g.b.eff.memo).getD 1 0)) e) (h2 : e.1 ∈ entries g.b.eff) (h3 : u.j.toNat < 2 ^ 128)
    {o} (ho : o ∈ g.made c) (h4 : (u.pk, u.v, e.2) = (o.1.pk, o.1.v, o.1.rcm)) {q k} (hi : Q.ix (E.H (.wf, [a.vr, 0])) u.j < Q.g) (d1 : (a.addr u.j).run E = some q)
    (d2 : q.2.2 = u.pk) (d3 : (keys Q a (Q.ix (E.H (.wf, [a.vr, 0])) u.j)).run E = some k) (d4 : Q.dec k.2 (Q.enc u.ek u.mu).1 = some (Q.enc u.ek u.mu).2) :
    ∃ s ∈ (scan Q a g.b (c.ep g.ht)).run E, o.1 ∈ s := by
  obtain ⟨_, av, _⟩ := ok_bind.mp (okA d1)
  obtain ⟨cm, c1, c2⟩ := (F.of_made ho).2
  have v : o.1.v ≤ MAX := by
    rcases (mem_made.mp ho).2 with h | ⟨y, hy, _, h⟩
    · have := F.chg'.1; have := F.fee.2; rw [h]; omega
    · exact h ▸ F.wf hy
  have t := F.t.2 o ho
  obtain ⟨⟨pk, w, s, m⟩, _⟩ := o
  cases h4; cases t
  exact scan_has av _ _ (okA F.t.1.1) (okA c2.1) c1 (.inl ⟨_, h2, _, hi, try_hit (okA h1.1) (okA d1) d2 (okA d3) d4 (Nat.lt_of_le_of_lt v (by decide)) h3⟩)
/-- The change, and an output that is the record's, are found by the payer. -/
theorem own_has (X : Ctx c E C N r Bk P) (hg : g ∈ P) {n0 n1} (b2 : Ok E C' (record a g.b.eff 0) n0) (b3 : Ok E C' (record a g.b.eff 1) n1)
    (b4 : Ok E C' (mark a g.b.eff) true) (k : n1.at g.t = g.cap) {o} (ho : o ∈ (g.made c).map (·.1)) (h : o = g.chg ∨ n0.at g.t = o) :
    ∃ s ∈ (scan Q a g.b (c.ep g.ht)).run E, o ∈ s := by
  have F := X.pf hg
  obtain ⟨_, _, ha, _⟩ := record_addr b2
  obtain ⟨_, av, _⟩ := ok_bind.mp (okA ha.1)
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
  obtain ⟨cm, c1, c2⟩ := (F.of_made ho').2
  have ok := okA (X.ok g hg).1
  simp only [Page.ok, ok_bind, ok_need] at ok
  obtain ⟨_, _, _, _, _, _, _, d1, _, _, _, _, _, _, _, rfl, _⟩ := ok
  exact scan_has av _ _ (okA F.t.1.1) (okA c2.1) c1 (.inr ⟨okA b4.1, n1, g.e, by have := F.cg.2; simp only [List.mem_cons]; omega, g.chg, okA b3.1, k ▸ d1,
    okA F.chg.1, h.imp_right fun h => ⟨n0, okA b2.1, h⟩⟩)
theorem found_of {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) : Found hist := fun Q c E acc bs D N r hc hw hx => by
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => ?_
  obtain ⟨Bk, P, X⟩ := ctx_of (h1 c hc) (step_ok c _ hc) (good_of n1 n2) (ok_self hw) hx
  have f := funds_ok c _ _ _ _ _ _ X
  refine ⟨P, f, fun p hp l wh hb g hg e => ?_⟩
  intro Has
  obtain ⟨_, w2, w3, _⟩ := (AuthorityProofs.kept_ok c _ _ _ _ _ _ X f).whole p hp g hg wh e
  rw [List.map_map] at w2 w3
  rw [e] at hb ⊢
  obtain ⟨es, n0, n1, b1, b2, b3, b4, b5, b6, b7⟩ := built_open (okA hb)
  have k : n1.at g.t = g.cap := by
    obtain ⟨y, m, k⟩ := List.mem_map.mp (w3 ▸ List.mem_cons_self : g.cap ∈ _)
    rw [← (b7 y (List.mem_filter.mp m).1).1 (of_decide_eq_true (List.mem_filter.mp m).2)]; exact k
  have own := fun {o} => own_has (Q := Q) X hg b2 b3 b4 k (o := o)
  have chg := own List.mem_cons_self (.inl rfl)
  refine ⟨chg, fun y hy ro ow => ((b7 y hy).2 ro).imp_right fun h => own (List.mem_cons_of_mem _
    (w2.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, decide_eq_true ro⟩)))) (.inr (by rw [← Or.resolve_right h fun h => ow h.1]; rfl)), fun o ho => ⟨?_, fun u ⟨hu, j⟩ a q k => ?_⟩⟩
  rotate_left
  · obtain ⟨w, hw, d, _⟩ := b1.left u hu
    rw [d.1] at j
    exact line_has (X.pf hg) d (b5 (List.mem_map_of_mem hw)) (b6 _ hu) ho (Option.some.inj j)
  rcases List.mem_cons.mp ho with rfl | ho'
  · exact .inr (.inl chg)
  obtain ⟨y, m, k⟩ := List.mem_map.mp (w2.subset (List.mem_map_of_mem ho'))
  rcases (b7 y (List.mem_filter.mp m).1).2 (of_decide_eq_true (List.mem_filter.mp m).2) with h | h | ⟨_, h⟩
  · exact .inl (k ▸ h)
  · exact .inr (.inl (own (List.mem_map_of_mem ho) (.inr (by rw [← h]; exact k))))
  · obtain ⟨u, hu, h⟩ := List.mem_map.mp h
    exact .inr (.inr ⟨u.1, (List.of_mem_zip hu).1, by rw [(b1.zip u hu).1, ← k]; exact congrArg (fun n : Note => some (n.pk, n.v, n.rcm)) h⟩)
theorem record_lt {x t n} (h1 : Ok E C (record a x t) n) : n.v < 2 ^ 256 := by
  simp only [record, ok_bind, ok_pure] at h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h1; exact BitVec.isLt _
theorem scan_open {b y s} (h1 : Ok E C (scan Q a b y) s) : ∀ o ∈ s, (∃ cm ∈ b.words, Ok E C o.cm cm) ∧ o.v < 2 ^ 256 ∧ ∃ j, ∃ q ∈ (a.addr j).run E, q.2.2 = o.pk := by
  simp only [scan, Note.change, ok_bind, ok_pure, ok_mapM] at h1
  obtain ⟨ik, _, t, _, ins, a1, n1, a3, cs, a4, n0, a2, _, _, _, _, ms, a5, rfl⟩ := h1
  intro o ho
  obtain ⟨⟨o', w⟩, m, rfl⟩ := List.mem_map.mp ho
  obtain ⟨m1, m2⟩ := List.mem_filter.mp m
  refine ⟨⟨w, of_decide_eq_true m2, a5.zip _ m1⟩, ?_⟩
  rcases List.mem_append.mp (List.of_mem_zip m1).1 with h | h
  · obtain ⟨l1, h1, h⟩ := List.mem_flatten.mp h
    obtain ⟨l2, h2, h1⟩ := List.mem_flatten.mp h1
    obtain ⟨l3, h3, h2⟩ := List.mem_flatten.mp h2
    obtain ⟨_, _, b1, _⟩ := a1.right _ h3
    obtain ⟨_, _, ⟨_, _, b2⟩, _⟩ := b1.right _ h2
    obtain ⟨_, _, ⟨_, _, _, _, q, b3, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, _⟩ := b2.right _ h1
    cases List.mem_singleton.mp (List.mem_ite_nil_right.mp h).2
    exact ⟨BitVec.isLt _, _, q, b3.1, rfl⟩
  · rcases List.mem_cons.mp (List.mem_ite_nil_right.mp h).2 with rfl | h
    · obtain ⟨j, q, b1, _, b2⟩ := record_addr a2; exact ⟨(record_lt a2 :), j, q, b1.1, b2⟩
    · obtain ⟨j, q, b1, _, b2⟩ := record_addr a3
      obtain ⟨_, _, ⟨_, _, rfl⟩, _⟩ := a4.right _ h
      exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (record_lt a3 :), j, q, b1.1, b2⟩
theorem finds : Finds := fun Q c E L g a y h s hs => Classical.or_iff_not_imp_left.mpr fun n => .inr fun o ho => by
  obtain ⟨⟨cm, c1, c2⟩, lt, ad⟩ := scan_open (ok_self hs) o ho
  have F : PageF c E (· ∈ L) g := page_f ⟨h.1, fun _ m => h.2 m⟩
  have inj : ∀ {t l}, Hs E (· ∈ L) t l cm → (t, l) = (Tag.cm, [o.rcm, o.pk, num o.v, o.psi]) := fun k => Classical.byContradiction fun d =>
    n ⟨_, List.mem_append_left _ k.1, .inr ⟨_, List.mem_append_right _ (ok_h.mp c2).1, d, k.2.trans (ok_h.mp c2).2.symm⟩⟩
  have eq : ∀ u : Note, u.v ≤ MAX → Ok E (· ∈ L) u.cm cm → u = o := fun u v k => by
    have e := inj (ok_h.mp k)
    simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e
    have := num_inj (Nat.lt_of_le_of_lt v (by decide)) lt e.2.2.1
    cases u; cases o; simp_all
  refine ⟨List.mem_map.mpr ⟨(o, c.ep g.ht), mem_made.mpr ⟨rfl, (F.words.mp c1).imp
    (fun e : cm = g.b.chg => (eq _ (F.chg'.1 ▸ Nat.le_trans (Nat.sub_le _ _) F.fee.2) (e ▸ F.chg)).symm) fun ⟨u, hu, k⟩ => ?_⟩, rfl⟩, ad⟩
  rcases k.kind with ⟨_, _, _, _, k⟩ | ⟨hs, k | k⟩
  · cases inj k
  · exact ⟨u, hu, hs, eq _ (F.wf hu) k⟩
  · cases inj k
theorem memo_any : ∀ ws : List W, ∃ s : Str, s.length = 32 * ws.length ∧ (List.range ws.length).map (fun i => num (val ((s.drop (32 * i)).take 32))) = ws
  | [] => ⟨[], rfl, rfl⟩
  | w :: ws => by
    obtain ⟨s, h1, h2⟩ := memo_any ws
    refine ⟨Wire.le 32 w.toNat ++ s, by rw [List.length_append, Wire.le_len, h1, List.length_cons]; omega, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.drop_zero, List.take_left' (Wire.le_len _ _), Wire.val_le _ _ w.isLt]
    refine congr (congrArg _ (by simp [num])) (Eq.trans (List.map_congr_left fun i _ => ?_) h2)
    rw [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_comm, ← List.drop_drop, List.drop_left' (Wire.le_len _ _)]
end PrimeDesign.ScanRecords
