import NextBlock.Proofs.CloserThaws
import Acceptance.Main
/-! Takes of the statement with the closer as code: close reads files, payer's result and reply; ok is one more test of the files.
Empty where no wallet fits. close may mark (closeZ does not). The prototype's device refuses the payer's request (k = 0). -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
def TakesBy (W : Warden) (ok : W.Files → Bool) (close : W.Files → W.X × List Str → Q Str) : Prop :=
  ∀ c files (w : Wallet) (z tn : Wd 32) L (g0 : List (Pt × Ans)), w.Fits c → w.Y = vk z → g0.length ≤ 2 ^ 40 →
  (∀ y ∈ g0, if y.1[0]! < 32 then y.1[0]! ≠ 4 else y.1[5]! ≠ 2) → ok files → Pr (fun r =>
    let t := (W.pay c files w).bind fun x => press (W.dev (W.hm files)) 0 (W.hm files) z tn w.Y L x.2 fun y => .done (x.1, y)
    let P : Play W.1 0 := ⟨r, nofun, g0.foldr (fun y t => .ask y.1 none fun _ => t) (t.bind fun x =>
      (close files x).bind fun s => .done ⟨c, files, W.wrap x s, ⟨[], [], [], []⟩⟩)⟩
    let p := fun E : Tape (2 ^ 46) → Prop => Pr fun ω : Tape (2 ^ 46) => E fun j => (g0[j.1]?).elim (ω j) (·.2)
    (∃ e ∈ W.ready c files r, e.1 ≤ w.fee ∧ w.t ≤ e.2) ∧ W.run c files r (g0.lookup ·) [] ≠ none ∧
    p (fun ω => ∃ o R, P.Ends ω o R ∧ w.Paid c o.bs) < 3 / 4 - p P.Stall) ≤ 1 / 2 ^ 110

/-! Proof. -/
variable {α β : Type} {g : Log}
theorem Pg.Ends.goes {Φ : α → Log → Prop} {ms} : ∀ {t : Pg 0 α} {n g}, t.Ends Φ n g → (t.play (·.u.elim0) .done).Goes (fun _ => True) (fun x h _ => Φ x h) n g ms 0
  | .out _, _, _, u => .here u
  | .ask .., _ + 1, _, u => .ask trivial fun a h x y => (List.append_nil ms).symm ▸ goes (u.2 a h x.1 y)
/-- t, hearing g where it speaks. -/
def Q.hear (g : Log) : Q α → Q α
  | .done a => .done a
  | .ask p m k => .ask p m fun a => hear g (k ((g p).getD a))
theorem hear_run : ∀ (l : List Ans) (t : Q α) (h : Log) ms, (l.foldl Ms.step ⟨t, fun p => (g p).or (h p), ms⟩).g = fun p => (g p).or ((l.foldl Ms.step ⟨t.hear g, h, ms⟩).g p)
  | [], _, _, _ => rfl
  | a :: l, t, h, ms => by
    have e : ∀ q, (fun x => if x = q then some (((g q).or (h q)).getD a) else (g x).or (h x)) = fun x => (g x).or (if x = q then some ((h q).getD a) else h x) := fun q =>
      funext fun x => by split; exacts [by subst x; cases g q <;> rfl, rfl]
    cases t with
    | done x => exact (congrArg (fun u => (l.foldl Ms.step ⟨.done x, u, _⟩).g) (e [])).trans (hear_run l _ _ _)
    | ask p m k => exact (congrArg₂ (fun y u => (l.foldl Ms.step ⟨k y, u, _⟩).g) (show ((g p).or (h p)).getD a = (g p).getD ((h p).getD a) by cases g p <;> rfl) (e p)).trans (hear_run l _ _ _)
theorem after_pre {t : Q α} {n ε} {E : Ms α → Prop} : ∀ (g0 : List (Pt × Ans)) {T} (g : Log), T = n + g0.length →
    (U (Tape n)).P (fun ω => E ((List.ofFn ω).foldl Ms.step ⟨t, fun p => (g p).or (g0.lookup p), []⟩)) ≤ ε →
    (U (Tape T)).P (fun ω => E ((List.ofFn fun j : Fin T => (g0[j.1]?).elim (ω j) (·.2)).foldl Ms.step ⟨g0.foldr (fun y t => .ask y.1 none fun _ => t) t, g, []⟩)) ≤ ε
  | [], _, g, rfl, x => by simpa using x
  | y :: g0, _ + 1, g, e, x => by
    simp only [P_cons, List.ofFn_succ, Fin.cons_succ, List.foldl_cons, Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some,
      List.foldr_cons, Ms.step, Q.hd, Q.nx, Option.map_none, Option.toList_none, List.append_nil]
    refine Law.E_le _ fun _ => after_pre g0 _ (Nat.succ.inj e) ((congrArg (fun u => (U (Tape n)).P (fun ω => E ((List.ofFn ω).foldl Ms.step ⟨t, u, []⟩)) ≤ ε) (funext fun p => ?_)).mp x)
    rw [List.lookup_cons]
    by_cases c : p = y.1
    · subst c; cases g y.1 <;> simp
    · rw [beq_false_of_ne c]; exact congrArg (Option.or · _) (if_neg c).symm
theorem dead_after {V : Validator} (t : Q (Out V)) (nw : New Sr g) (n) : (U (Tape n)).P (fun ω => DeadP ((List.ofFn ω).foldl Ms.step ⟨t, g, []⟩).g) ≤ n * (1 / 2 ^ 200) := by
  let P : Play V 0 := ⟨fun _ => 0, nofun, t.hear g⟩
  refine le_trans (Law.P_mono _ fun ω x => ?_) (deadG_rare P.ask0 n)
  rw [← P.G_eq, P.G_st ω n le_rfl, Play.take_all]
  rw [show g = fun p => (g p).or none from funext fun _ => Option.or_none.symm, hear_run] at x
  refine DeadG.mono _ _ (fun p a e => ?_) x
  obtain ⟨u, e⟩ := Option.ite_none_right_eq_some.1 e
  exact (congrArg (Option.or · _) (nw p ⟨not_lt.2 u.1, u.2⟩)).symm.trans e
theorem by_gen {W : Warden} {ok close} (Full : W.Files → Prop) (few : ∀ c f, Pr (fun r => ((∃ e, e ∈ W.ready c f r) ∧ ∃ g, W.run c f r g [] ≠ none) ∧ ¬ Full f) ≤ 1 / 2 ^ 110)
    (core : ∀ c f (w : Wallet) (z tn : Wd 32) L g, w.Fits c → w.Y = vk z → New Sq g → ok f → ∀ r, ∀ e ∈ W.ready c f r, e.1 ≤ w.fee ∧ w.t ≤ e.2 → W.run c f r g [] ≠ none → Full f →
      ∀ t, t = (W.pay c f w).bind (fun x => press (W.dev (W.hm f)) 0 (W.hm f) z tn w.Y L x.2 fun y => .done (x.1, y)) →
      (t.bind fun x => (close f x).bind fun s => .done (W.wrap x s)).Goes (fun _ => True) (fun bs h _ => DeadP h ∨ ∀ k, h.Le k → ∃ R, W.run c f r k bs = some R ∧ w.Paid c bs)
        (2 ^ 45 + 2 ^ 40) g [] (1 / 8)) : TakesBy W ok close := fun c f w z tn L g0 fit y l n o => by
  have nw : ∀ S : Pt → Prop, (∀ p, S p → ¬ if p[0]! < 32 then p[0]! ≠ 4 else p[5]! ≠ 2) → New S (g0.lookup ·) := fun S h p s => by_contra fun u => by
    obtain ⟨a, u⟩ := Option.ne_none_iff_exists'.1 u
    obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 u
    exact h p s (n (p, a) (m ▸ List.mem_append_right _ (.head _)))
  have go := core c f w z tn L _ fit y (nw _ fun p (s : _ = _) => by rw [s]; exact (· rfl)) o
  have hT : ∃ m, 2 ^ 45 + 2 ^ 40 ≤ m ∧ m ≤ 2 ^ 47 ∧ 2 ^ 46 = m + g0.length := ⟨2 ^ 46 - g0.length, by omega⟩
  revert hT
  generalize 2 ^ 46 = T
  rintro ⟨m, m1, m2, m3⟩
  refine le_trans (Pr_le fun r ⟨⟨e, re, u⟩, ne, lt⟩ => ⟨⟨⟨e, re⟩, _, ne⟩, fun F => ?_⟩) (few c f)
  have a := ((go r e re u ne F _ rfl).le m1 le_rfl).bind (f := fun bs => .done (⟨c, f, bs, ⟨[], [], [], []⟩⟩ : Out W.1)) (n' := 0) (fun _ => id) le_rfl fun _ _ _ _ _ v =>
    .here (Φ := fun (o : Out W.1) h _ => DeadP h ∨ ∀ k, h.Le k → ∃ R, W.run o.c o.files r k o.bs = some R ∧ w.Paid c o.bs) v
  generalize Q.bind (W.pay c f w) _ = t at a lt
  simp only [Q.bind_assoc, Q.bind] at a
  generalize Q.bind t _ = t at a lt
  replace a := Q.Goes.after g0 (fun _ => none) m3 a
  have b := after_pre (E := fun s => DeadP s.g) g0 (fun _ => none) m3 (dead_after t (nw _ fun p s => by rw [if_neg s.1]; exact (· s.2)) m)
  have : (m : ℝ) ≤ 2 ^ 47 := by exact_mod_cast m2
  rw [Law.P_not] at a
  generalize hP : Play.mk (V := W.1) r _ _ = P at lt
  rw [show Ms.mk _ (fun _ => none) [] = P.t.init from hP ▸ rfl] at a b
  have k := Pr_or (A := fun ω : Tape T => DeadP (P.st (.ofFn fun j => (g0[j.1]?).elim (ω j) (·.2))).g) (B := fun ω => let ω := fun j => (g0[j.1]?).elim (ω j) (·.2)
      (∃ o R, P.Ends ω o R ∧ w.Paid c o.bs) ∨ P.Stall ω) (E := fun ω => Won (fun (o : Out W.1) h => DeadP h ∨ ∀ k, h.Le k → ∃ R, W.run o.c o.files r k o.bs = some R ∧ w.Paid c o.bs)
        (P.st (.ofFn fun j => (g0[j.1]?).elim (ω j) (·.2)))) (by
    rintro ω (x | ⟨o, g, t, y | y, l⟩)
    · refine .inr (.inr (Pair.mono (fun _ ⟨n, m, e⟩ => ?_) x))
      obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
      exact ⟨_, (P.marks_iff _ _).2 ⟨_, m'⟩, e⟩
    · exact .inl (y.mono l)
    · simp only [Play.Ends, P.G_st _ T le_rfl, Play.take_all, show P.r = r from hP ▸ rfl]
      exact .inr (.inl ⟨o, (y _ l).imp fun _ => .imp_left (⟨(go_step _ P.t.init).trans t, ·⟩)⟩))
  have := ((mean_eq _ inferInstance _).symm.trans_le k).trans (add_le_add ((mean_eq _ _ _).trans_le b) (Pr_or fun _ => id))
  have := (sub_le_comm.1 a).trans this
  beta_reduce at lt
  linarith
attribute [local irreducible] shutP Held.lay Pg.Ends Pg.play press grpQ Wal.led sealV asOf fill Raws.of DeadP in
theorem by_core (sh : ShutS) {c f} (w : Wallet) (z tn : Wd 32) (L) (y : w.Y = vk z) (n1 : New Sq g) : let nf := (Raws.of f).load; let fl := nf.k0
    fl.coversBoth → fl.Full → fl.fixedCan → fl.tb.full fl.x.ap.hm → w.wal.Ok c nf (2 ^ 20) →
    let t := (payQ c nf w).bind fun x => press fl.x.ap.dev 0 fl.x.ap.hm z tn w.Y L x.2 fun y => .done (x.1, y)
    (t.bind fun x => (closeZ f x).bind fun s => .done (PX.wrap x s)).Goes (fun _ => True) (fun bs h _ => DeadP h ∨ (∃ ch ∈ parse c bs,
      ch.mints = [w.wal.mint c] ∧ ch.forms = [w.wal.form c]) ∧ ∃ R, ∀ r, nf.ok theM c r → theV.run c nf r h bs = some R) (2 ^ 45 + 2 ^ 40) g [] (1 / 8) := by
  intro nf fl cv F x2 fu ok t
  have ld := ledBack; have it := @item_goes; have nd := needs_of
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
  refine (one.bind (n' := 0 + 11 + 2 ^ 45 + 0) (ε' := 0 + 0) (fun _ _ => trivial) (by norm_num)
    fun x h ms l _ ⟨⟨tb, sp, ch, cm, bl⟩, o, i, e, ln, e1, e2, e3, md, rp⟩ => ?_).le (by norm_num) (by norm_num)
  have p : (PX.st x).g < (PX.st x).R := sp.2.2.2.2.1.trans_lt sp.2.2.2.2.2.1
  have s := sp.1.2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
  obtain ⟨ac, e4, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e3).2
  rw [if_pos p] at e4
  have s0 : (PX.st x).cut.step = 0 := sp.2.2.2.1
  refine Q.Goes.bind (Φ := fun s k _ => DeadP k ∨ s.length ≤ 2 ^ 20 ∧ ∃ z, sealV theM fl k #[⟨(PX.st x).cut, x.1.u.2.1, ac⟩] ([0], s) = .ok z)
    ((acQ_goes (x := PX.st x) (e := .done) (Φ := fun a _ _ => a = ac) ⟨x2.1.1, s.2.1, ln.2, sp.2.2.2.2.1.trans_lt (by decide)⟩ fun h2 _ l2 e5 =>
      .here (Option.some.inj (e5.symm.trans (ac_up l2.1 e4)))).sure (fun _ => id) le_rfl fun _ _ _ _ _ a => a.symm ▸ (sh fl _ _ (fun _ => _) _ _ cv x2.1.1 (by decide)
        sp.2.2.2.2.2.2.2.1 (List.forall_mem_singleton.2 ⟨rfl, ?_⟩)).goes) (fun _ => id) le_rfl fun sl k _ l3 _ v => .here (v.imp_right fun ⟨v1, zs, v2⟩ => ?_)
  · show HeldAs fl ⟨(PX.st x).cut, x.1.u.2.1, ac⟩ _
    rw [HeldAs, s0]
    exact ⟨⟨Nat.zero_le _, F⟩, ⟨rfl, rfl⟩, e, md.two, fun _ => rp⟩
  · exact ⟨⟨ch, (bl k l3.1 _ _ sl ln.1 ln.2 v1).choose_spec.choose_spec.choose_spec.2.2.2.2.2, cm⟩, (accepts (M := theM) (z := zs) (bl k l3.1) sp ln v1
      ((Sq.ite (Sq.map _ (Sq.rnds' _ _ _ _ _)) (Sq.const _)).mono l3.1 e1) e2 ((Sq.item' c fl _ _ _).mono l3.1 e3) v2).imp fun _ => And.right⟩
attribute [local irreducible] rdy Tables.full Files.fixedCoins Files.agree3 Files.tests payQ press parse PX.wrap Raws.check devOf Q.Goes closeZ Raws.of Files.coversBoth in
theorem takesBy_of (sh : ShutS) : TakesBy theZ (fun f => (Raws.of f).load.k0.coversBoth) closeZ := by
  refine by_gen (W := theZ) (fun f => (Raws.of f).load.k0.Full) (fun c f => le_trans (Pr_le fun r ⟨⟨⟨e, re⟩, g, ne⟩, n⟩ => ⟨?_, n⟩) ((fullA (Raws.of f).load.k0).trans (by norm_num)))
    fun c f w z tn L g fit y n1 cv r e re u ne F t (et : t = (payQ c (Raws.of f).load w).bind fun x =>
      press (devOf (Raws.of f).b0.k.hm) 0 (Raws.of f).b0.k.hm z tn w.Y L x.2 fun y => .done (x.1, y)) => ?_
  all_goals
    obtain ⟨re, rd⟩ := Option.ite_none_right_eq_some.1 re
    simp only [Bool.and_eq_true] at re
    obtain ⟨⟨D, ck⟩, ok, f2, ts⟩ := ok0 (f := Raws.of f) ne
  swap
  · exact ⟨ts, re.1.2, re.2⟩
  have o := wal_ok rd u fit (y ▸ vk_48 _)
  rw [← show (Raws.of f).load.k0.x.ap.hm = (Raws.of f).b0.k.hm from (lib_eq _).1, dev_eq f2] at et
  subst et
  exact (by_core sh w z tn L y n1 cv F f2 re.1.1 o).mono (fun _ => id) fun _ h _ l1 _ => .imp_right fun ⟨⟨_, a, b⟩, _, d⟩ k l2 =>
    ⟨_, run_out ck (d r ok) l1.1 l2, wal_paid (o.net.2.2.2.2.1.trans_lt (o.net.2.2.2.2.2.trans (by decide))) a b⟩
end ByteValidator
#print axioms ByteValidator.takesBy_of
