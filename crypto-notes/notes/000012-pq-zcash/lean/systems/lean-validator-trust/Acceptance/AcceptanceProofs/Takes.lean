import Acceptance.AcceptanceProofs.Join
import Acceptance.AcceptanceProofs.LeafInterface
import Acceptance.WalletRows.Payer
import Authority.AuthorityProofs.SealItem
import Validator.ValidatorProofs.SetUpTest
/-! The honest run, and Takes. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
variable {c : Cfg} {nf : Nets Lib} {g : Log}
theorem wd_eq {n} {s : Str} (h : s.length = n) : (wdOf n s).1 = s := List.take_left' h
attribute [local irreducible] Reach callsR press grpQ Wal.led sealV asOf fill in
/-- **The honest run**: payer, press, closer. -/
theorem closer (ld : LedBack) (it : ItemG) (nd : NeedsG bitOf) (w : Wallet) (z tn : Wd 32) (L) (y : w.Y = vk z) (n1 : New Sq g) (n2 : New Sr g) : let fl := nf.k0
    ∃ cl : PX × List Str → Q Str, (∀ x, (cl x).Bare) ∧ (fl.Full → fl.fixedCan → fl.tb.full fl.x.ap.hm → w.wal.Ok c nf (2 ^ 20) →
      let t := (payQ c nf w).bind fun x => press fl.x.ap.dev 0 fl.x.ap.hm z tn w.Y L x.2 fun y => .done (x.1, y)
      (t.bind fun x => (cl x).bind fun s => .done (x, s)).Goes (fun _ => True) (fun o h _ => t.run h = some o.1 ∧ (∃ ch : Chain,
        (ch.mints = [w.wal.mint c] ∧ ch.forms = [w.wal.form c]) ∧ parse c (PX.wrap o.1 o.2) = some ch ∧ parse c (PX.wrap o.1 []) = some ch) ∧
        ∃ R : Report, (∀ r, nf.ok theM c r → theV.run c nf r h (PX.wrap o.1 o.2) = some R) ∧
          ∀ s ∈ R.seals, ∀ h' a, h.Le h' → s.Read theU h' a → a ∈ PX.calls o.1) (2 ^ 43 + 2 ^ 40) g [] (1 / 2)) := by
  intro fl
  have : ∀ x i, ∃ t : Q Str, t.Bare ∧ (Reach Sg (fun h => ∃ s, Shut fl (PX.calls x) i s h) (2 ^ 33 + 2 ^ 43) g (1 / 4) → ∀ h ms, Grow (¬ Sg ·) g h →
      t.Goes Sg (fun o h' _ => ∃ k, Shut fl (PX.calls x) i o k ∧ k.Le h') (2 ^ 33 + 2 ^ 43) h ms (1 / 4)) := fun x i =>
    (Classical.em _).elim (fun r => r.tree.imp fun _ => .imp_right fun a _ => a) fun r => ⟨.done [], trivial, r.elim⟩
  choose B b hB using this
  refine ⟨fun x => acQ fl.aty (PX.st x) fun ac => B x ⟨(PX.st x).cut, x.1.u.2.1, ac⟩, fun x => acQ_bare fun _ => b _ _, fun F x2 fu ok => ?_⟩
  intro t
  obtain ⟨⟨x1, -⟩, ⟨x3, -⟩, -⟩ := id F
  simp only [Files.fixed, Files.fixedCan, PFile.fixedOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at x1 x2 x3
  have lk' : w.wal.k.length = 32 := rfl
  have one : t.Goes (¬ Sg ·) (fun x h _ => (x.1.T = fl.tb ∧ Shape c fl x.1.x ∧ ∃ ch : Chain, (ch.mints = [w.wal.mint c] ∧ ch.forms = [w.wal.form c]) ∧
      ∀ k, h.Le k → Blocks c nf (2 ^ 20) ch x.1.x x.1.bl k) ∧ ∃ o i e,
      (x.1.u.1.length = 420 ∧ (PX.st x).as.length = 180) ∧ octet h [PX.st x] 0 = some o ∧ fl.tb.coins 0 o.ans = some x.1.u.2.1 ∧
      mkItem c fl h 0 x.1.u.2.1 (PX.st x) = some i ∧ MadeBy fl i x.1.u.2.2 e ∧ x.2 = e.reply (apPlaces (i.ac.drop 1232))) (2 ^ 30 + 2 ^ 31) g [] (1 / 8) := by
    simp only [t, payQ, Q.bind_assoc, Q.bind, y]
    refine (ld c nf w.wal _ fl.x.ap.hm g [] ok).sure (fun p v => not_not.2 (v.elim (· ▸ by decide) (· ▸ by decide))) (by norm_num) fun u h ms l _ ⟨a, sh, ch, cm, bl⟩ => ?_
    have s := sh.1.2.1
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
    refine (it _ c fl u.1 _ _ z tn L _ h ms ⟨x1.1.1.1.1.1, x1.1.1.1.2, x3.1.1.1.1.1.1, x2.2⟩ (nd c fl w.wal u.1 z fu a sh y z.2) sh
      (n1.ext l fun p (u : _ = _) v => by rw [Sa, u] at v; revert v; decide) ⟨wd_eq x2.1.1, wd_eq s.2.1, rfl⟩).mono (fun _ => not_not.2) ?_
    rintro ⟨_, r⟩ k _ l' _ ⟨v, o, i, e, rfl, q⟩
    exact ⟨⟨rfl, sh, ch, cm, fun j m => bl j (l'.1.trans m)⟩, o, i, e, (show w.wal.Y = vk z from y) ▸ q⟩
  refine (one.ran.bind (n' := 2 ^ 33 + 2 ^ 43 + 11 + 0) (ε' := 1 / 4 + 0) (fun _ _ => trivial) (by norm_num)
    fun x h ms l _ ⟨⟨⟨tb, sh, ch, cm, bl⟩, o, i, e, ln, e1, e2, e3, md, rp⟩, rn⟩ => ?_).le (by norm_num) (by norm_num)
  have p : (PX.st x).g < (PX.st x).R := sh.2.2.2.2.1.trans_lt sh.2.2.2.2.2.1
  have s := sh.1.2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
  obtain ⟨ac, e4, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e3).2
  refine Q.Goes.bind (acQ_goes (x := PX.st x) (Φ := fun s k _ => ∃ k', Shut fl (PX.calls x) ⟨(PX.st x).cut, x.1.u.2.1, ac⟩ s k' ∧ k'.Le k) ⟨x2.1.1, s.2.1, ln.2, sh.2.2.2.2.1.trans_lt (by decide)⟩
    fun h2 ac' l2 e5 => ?_) (fun _ => id) le_rfl fun sl k _ l3 _ ⟨k', ⟨v1, zs, v2, v3⟩, l4⟩ => .here ?_
  · have e6 := (Sq.item' c fl _ _ _).mono l2.1 e3
    rw [mkItem, if_pos p, e5, if_pos (Option.ite_none_right_eq_some.1 e3).1] at e6
    cases e6
    refine (hB x _ ?_ h2 ms (l.trans (l2.mono fun q (u : _ = _) v => v (u ▸ by decide)))).mono (fun _ _ => trivial) fun _ _ _ _ _ => id
    rw [PX.calls, tb]
    exact (congrArg (fun y => Reach Sg (fun h => ∃ s, Shut fl (_ :: (callsR _ _ _ _ y).map _) _ s h) _ g _) rp).mpr
      (shut_ok F x2.1.1 (decide_eq_true p) sh.2.2.2.1 sh.2.2.2.2.2.2.2.1 md n2)
  · have v2 : (sealV theM fl k _ _).toOption = _ := (Sq.seal' theM fl _ _).1.mono l4 (congrArg Except.toOption v2)
    obtain ⟨R, r1, r2⟩ := accepts (M := theM) (z := zs) (bl k l3.1) sh ln v1 ((Sq.ite (Sq.map _ (Sq.rnds' _ _ _ _ _)) (Sq.const _)).mono l3.1 e1) e2
      ((Sq.item' c fl _ _ _).mono l3.1 e3) (by revert v2; cases sealV theM fl k _ _ <;> rintro ⟨⟩; rfl)
    have q := fun s u => (bl k l3.1 _ _ s ln.1 ln.2 u).choose_spec.choose_spec.choose_spec.2.2.2.2.2
    exact ⟨t.run_mono l3.1 rn, ⟨ch, cm, q _ v1, q [] (Nat.zero_le _)⟩, R, r2, r1 ▸ List.forall_mem_singleton.2 fun h' a u => v3 h' a (l4.trans u)⟩
theorem takes0 {V : Validator} {r t} (g0 : List (Pt × Ans)) {T n} (e : T = n + g0.length) {Φ : Out V → Report → Log → Prop}
    (h : t.Goes (fun _ => True) (fun o h _ => ∀ k, h.Le k → ∃ R, V.run o.c o.files r k o.bs = some R ∧ Φ o R k) n (g0.lookup ·) [] (1 / 2)) :
    let P : Play V 0 := ⟨r, nofun, g0.foldr (fun y t => .ask y.1 none fun _ => t) t⟩
    let p := fun E : Tape T → Prop => Pr fun ω : Tape T => E fun j => (g0[j.1]?).elim (ω j) (·.2)
    ¬ p (fun ω => ∃ o R, P.Ends ω o R ∧ Φ o R (P.G ω T)) < 1 / 2 - p P.Stall := by
  intro P p
  have a := Q.Goes.after g0 (fun _ => none) e h
  rw [Law.P_not] at a
  have k : ∀ ω : Tape T, Won (fun o h => ∀ k, h.Le k → ∃ R, V.run o.c o.files r k o.bs = some R ∧ Φ o R k) (P.st (.ofFn ω)) →
      (∃ o R, P.Ends ω o R ∧ Φ o R (P.G ω T)) ∨ P.Stall ω := by
    rintro ω (x | ⟨o, g, t, y, l⟩)
    · refine .inr (Pair.mono (fun _ ⟨n, m, e⟩ => ?_) x)
      obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
      exact ⟨_, (P.marks_iff ω _).2 ⟨_, m'⟩, e⟩
    simp only [Play.Ends, P.G_st ω T le_rfl, Play.take_all]
    exact .inl ⟨o, (y _ l).imp fun _ => .imp_left (⟨(go_step _ P.t.init).trans t, ·⟩)⟩
  exact not_lt.2 (sub_le_iff_le_add.2 (le_trans (le_trans (by norm_num) (sub_le_comm.1 a)) ((mean_eq _ _ _).symm.trans_le
    (Pr_or fun ω : Tape T => k fun j => (g0[j.1]?).elim (ω j) (·.2)))))
theorem vk_48 (z : Str) : (vk z).length = 48 := by
  have : ∀ x, (aes z x).length = 16 := aes_len z
  simp [vk, List.range_succ, this]
theorem run_out {f : Raws} {D r bs R h k} (a : f.check c g = some D) (b : theV.run c f.load r h bs = some R) (l : g.Le h) (m : h.Le k) :
    theU.run c f r k bs = some (R.wider D) := (Sq.allU c f r bs).mono m (Option.bind_eq_some_iff.2 ⟨D, (Sq.check' c f).mono l a, congrArg (Option.map _) b⟩)
def WalOk : Prop := ∀ c (nf : Nets Lib) (w : Wallet), ∀ e ∈ rdy c nf, e.1 ≤ w.fee ∧ w.t ≤ e.2 → w.Fits c → w.Y.length = 48 → w.wal.Ok c nf (2 ^ 20) ∧
  ∀ bs, ∀ ch ∈ parse c bs, ch.mints = [w.wal.mint c] ∧ ch.forms = [w.wal.form c] → w.Paid c bs
theorem takes_gen {W : Warden} (Full : W.Files → Prop) (few : ∀ c f, Pr (fun r => ((∃ e, e ∈ W.ready c f r) ∧ ∃ g, W.run c f r g [] ≠ none) ∧ ¬ Full f) ≤ 1 / 2 ^ 110)
    (core : ∀ c f (w : Wallet) (z tn : Wd 32) L g, w.Fits c → w.Y = vk z → New Sq g → New Sr g → ∃ cl : W.X × List Str → Q Str, (∀ x, (cl x).Bare) ∧
      ∀ r, ∀ e ∈ W.ready c f r, e.1 ≤ w.fee ∧ w.t ≤ e.2 → W.run c f r g [] ≠ none → Full f →
      ∀ t, t = (W.pay c f w).bind (fun x => press (W.dev (W.hm f)) 0 (W.hm f) z tn w.Y L x.2 fun y => .done (x.1, y)) →
      (t.bind fun x => (cl x).bind fun s => .done (x, s)).Goes (fun _ => True) (fun o h _ => ∀ k, h.Le k → ∃ R, W.run c f r k (W.wrap o.1 o.2) = some R ∧
        t.run k = some o.1 ∧ w.Paid c (W.wrap o.1 o.2) ∧ parse c (W.wrap o.1 o.2) = parse c (W.wrap o.1 []) ∧ ∀ s ∈ R.seals, ∀ a, s.Read W.1 k a → a ∈ W.calls o.1)
        (2 ^ 43 + 2 ^ 40) g [] (1 / 2)) : Takes W := fun c f w z tn L g0 fit y l n => by
  have nw : ∀ S : Pt → Prop, (∀ p, S p → ¬ if p[0]! < 32 then p[0]! ≠ 4 else p[5]! ≠ 2) → New S (g0.lookup ·) := fun S h p s => by_contra fun u => by
    obtain ⟨a, u⟩ := Option.ne_none_iff_exists'.1 u
    obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 u
    exact h p s (n (p, a) (m ▸ List.mem_append_right _ (.head _)))
  obtain ⟨cl, bare, go⟩ := core c f w z tn L _ fit y (nw _ fun p (s : _ = _) => by rw [s]; exact (· rfl)) (nw _ fun p s => by rw [if_neg s.1]; exact (· s.2))
  choose B hB using fun x => (bare x).pg (β := Out W.1)
  have hT : 2 ^ 43 + 2 ^ 40 ≤ 2 ^ 44 - g0.length ∧ 2 ^ 44 = 2 ^ 44 - g0.length + g0.length := by omega
  generalize 2 ^ 43 + 2 ^ 40 = m at go hT
  revert hT
  generalize 2 ^ 44 = T
  intro hT
  refine ⟨B, le_trans (Pr_le fun r ⟨⟨e, re, u⟩, ne, lt⟩ => ⟨⟨⟨e, re⟩, _, ne⟩, fun F => ?_⟩) (few c f)⟩
  replace go := go r e re u ne F _ rfl
  simp only [hB] at lt
  generalize Q.bind (W.pay c f w) _ = t at go lt
  let Φ := fun (o : Out W.1) (R : Report) k => ∃ x ∈ t.run k, w.Paid c o.bs ∧ parse c o.bs = parse c (W.wrap x []) ∧ ∀ s ∈ R.seals, ∀ a, s.Read W.1 k a → a ∈ W.calls x
  refine takes0 g0 hT.2 (Φ := Φ) ?_ (lt_of_le_of_lt (Pr_le fun ω ⟨o, R, a, x, i, j⟩ => ⟨o, R, x, i, a, j⟩) lt)
  have := go.bind (f := fun o => .done (⟨c, f, W.wrap o.1 o.2, ⟨[], [], [], []⟩⟩ : Out W.1)) (n' := 0) (fun _ => id) le_rfl fun o h _ _ _ a =>
    .here (Φ := fun o h _ => ∀ k, h.Le k → ∃ R, W.run o.c o.files r k o.bs = some R ∧ Φ o R k) fun k l2 => (a k l2).imp fun _ => .imp_right fun b => ⟨o.1, b⟩
  simp only [Q.bind_assoc, Q.bind] at this
  exact this.le hT.1 (add_zero _).le
theorem ok0 {f : Raws} {r bs} (ne : theU.run c f r g bs ≠ none) : (∃ D, f.check c g = some D) ∧ f.load.ok theM c r ∧ f.load.k0.fixedCan ∧ f.load.k0.tests r := by
  obtain ⟨_, ne⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨D, _, ck, ne, -⟩ := run_in ne
  have ok := (run_ok ne).1
  exact ⟨⟨D, ck⟩, ok, (ok_on (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).2 _ (.head _))).imp_right (· 0 (Nat.zero_le _))⟩
attribute [local irreducible] ApTab.test ApTab.can ApTab.dev in
theorem dev_eq {fl : Files Lib} (h : fl.fixedCan) : devOf fl.x.ap.hm = fl.x.ap.dev := by
  obtain ⟨f2, f3⟩ := Bool.and_eq_true_iff.1 h
  rw [devOf, ← (of_decide_eq_true f2).2, if_pos f3]
attribute [local irreducible] rdy Tables.full Files.fixedCoins Files.agree3 Files.tests payQ press parse PX.wrap PX.calls Raws.check devOf Q.Goes in
theorem takes_of (ld : LedBack) (wk : WalOk) (it : ItemG) (nd : NeedsG bitOf) : Takes (mkZ theP) := by
  refine takes_gen (W := mkZ theP) (fun f : Raws => f.load.k0.Full) (fun c (f : Raws) => le_trans (Pr_le fun r ⟨⟨⟨e, re⟩, g, ne⟩, n⟩ => ⟨?_, n⟩)
    ((fullA f.load.k0).trans (by norm_num))) fun c (f : Raws) w z tn L g fit y n1 n2 => (closer (c := c) (nf := f.load) ld it nd w z tn L y n1 n2).imp fun cl =>
      .imp_right fun go r e re u ne F t (et : t = (payQ c f.load w).bind fun x => press (devOf f.b0.k.hm) 0 f.b0.k.hm z tn w.Y L x.2 fun y => .done (x.1, y)) => ?_
  all_goals
    obtain ⟨re, rd⟩ := Option.ite_none_right_eq_some.1 re
    simp only [Bool.and_eq_true] at re
    obtain ⟨⟨D, ck⟩, ok, f2, ts⟩ := ok0 ne
  swap
  · exact ⟨ts, re.1.2, re.2⟩
  obtain ⟨w1, w2⟩ := wk c _ w e rd u fit (y ▸ vk_48 _)
  replace go := go F f2 re.1.1 w1
  rw [← show f.load.k0.x.ap.hm = f.b0.k.hm from (lib_eq _).1, dev_eq f2] at et
  subst et
  exact go.mono (fun _ => id) fun o h _ l1 _ ⟨a1, ⟨ch, a2, a3, a4⟩, R, a5, a6⟩ k l2 =>
    ⟨_, run_out ck (a5 r ok) l1.1 l2, Q.run_mono l2 _ a1, w2 _ ch a3 a2, a3.trans a4.symm,
      fun s m a => a6 s m k a l2⟩
end ByteValidator
#print axioms ByteValidator.takes_of
