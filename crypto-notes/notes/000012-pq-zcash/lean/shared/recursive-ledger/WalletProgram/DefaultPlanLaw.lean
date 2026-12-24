import WalletProgram.PlanFeeLaws
import WalletProgram.PlanSourceLaws
import WalletProgram.QuietLaws
/-! LawD on linkK, default plans of pool acts: the anchor is pinned, the fee doubles. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool}
theorem x1_open {o : Ops W} {P Au low ks x q z ln p} (h : ChainCircuits.build o P Au low (fun _ => true) ks x q z [] ln = some p) : p.q.hd.till ≠ 0 → p.dr.x1 + 1 = 0 := by
  obtain ⟨d, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨e, b, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨u, c, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [draft_eq] at b; obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 b).2
  obtain ⟨_, -, c⟩ := Option.bind_eq_some_iff.1 c; obtain ⟨_, -, c⟩ := Option.bind_eq_some_iff.1 c; cases c; intro n; show bX1 _ _ _ + 1 = 0; rw [bX1, if_pos (.inr n)]; decide
variable (cf) in
/-- the standard context -/
structure Clock : Prop where (life : cf.life = {}) (g : cf.d.P.g = 8) (d : cf.d.P.D = 8) (m : 0 < cf.m) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b) (nb : cf.d.nb (cf.d.sel false).P.branch = false)
variable (cf) in
def calmK (en : Nat) : Prop := 96 ≤ en ∧ en < 2 ^ 32 ∧ en + 6 ≤ cf.d.hs.exp (cf.d.P.x (en - 56)) ∧ ∀ l, en ≤ l + 39 → l ≤ en → cf.d.hi l = cf.d.hi en ∧ FixedLane.cz.branch (l + 1) = FixedLane.cz.branch (en + 1)
variable (cf) in
def bpK (p : Pl) (f : Nat) : Bool := (WalletRules.bump cf.m p.u p.cap f).isSome
variable (cf) in
structure Short (p : Pl) (l : Nat) : Prop where
  (plan : ∃ y ∈ p.plan, y.dr.x1 + 1 = 0 ∧ cf.d.nb y.q.hd.branch = cf.d.hi l) (till : p.till = (l - 10) / 8 * 8 + 56) (y : p.y = l + 1) (sec : ∀ s ∈ p.sec, s.exp = p.till + 1) (fee : p.fee0 cf ≠ 0) (pure : ∀ s ∈ p.sec, s.ins = [])
theorem law_pool {k i y lg v x g a ch ins pl co p} (f) (is : ConsentProgram.Is (linkK cf X st) k i y false lg v x) (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : Pl.plan p ≠ none ∧ Pl.redo cf p f = none :=
  have n : Pl.plan p ≠ none := fun e => nomatch (is_kind is).1 ((kind_plan b).1 e); ⟨n, Option.eq_none_iff_forall_ne_some.2 fun _ e => n (redo_spec e).1⟩
theorem law_word {k i y ln lg v x} (h : (linkK cf X st).act k i y ln lg v = some x) : Act.again x = false ∧ ∀ p, Act.again (Pl.same cf p x) = false ∧ Act.aid (Pl.same cf p x) = Act.aid x := by
  replace h : actK .. = _ := h; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem law_time (t n z) : t ≤ WalletRules.due t n z ∧ n ≤ WalletRules.due t n z ∧ WalletRules.due t n z ≤ if n ≤ t then t + 90000 else n + 150000 := by unfold WalletRules.due WalletRules.slot Relay.up; split <;> omega
theorem law_leave {p : Pl} (n : p.plan ≠ none) (l v a) (h : p.leave cf l v a = true) : a = p.aim cf l v := ((lawF cf true).4 h).resolve_left n
theorem law_need {k : Ks} (h : ∀ a ∈ k, a.t ≤ 1) (p) : need k p = 1 := by unfold need; cases e : k[p.act.acct]?; rfl; exact Nat.max_eq_left (h _ (mem_of_getElem? e))
theorem law_rounds (eo : cf.d.eo = false) (p) : rounds cf p = false ∧ bpK cf p 0 = false := ⟨by simp [rounds, eo], rfl⟩
/-- a streaming host finds nothing under its birthday -/
theorem born_lt {g k} : ∀ {c}, (viewOf (S := ((linkK cf X true).env g).sys) k (ConsentProgram.keptOf (linkK cf X true) (readK cf X true) g k c)).held ≠ [] → g.born < c.length := fun {c} n => Nat.lt_of_not_le fun l => by
  obtain ⟨e, q⟩ := exists_mem_of_ne_nil _ n; obtain ⟨⟨y, m, s⟩, -⟩ := (held_spec _ _).1 e q; unfold ConsentProgram.keptOf at m; rw [if_pos rfl, ch_eq] at m; obtain ⟨b, r, sf, rfl⟩ := mem_thin.1 m
  have := sf.length_le; cases (blank (cf := cf) (X := X) (st := true) (g := g) (ks := k) (b := b) (c := r) (by simp at this ⊢; omega)).1.sub' s
variable (c : Clock cf)
include c
theorem short_of {k i y v x g a ch ins pl co p} (is : ConsentProgram.Is (linkK cf X st) k i y false false v x) (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : Short cf p ch.length := by
  have n := (law_pool 0 is b).1; have hi := (built_hi c.nb b).2; have lf : Act.life x = 40 := (is_kind is).2.2.1; have sn := (Option.filter_eq_some_iff.1 b).2
  have co : Act.coins x = false := by
    obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; have m0 := Option.mem_def.1 m0; simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m0; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := m0
    simp only [Act.coins, Bool.false_eq_true, ite_false]; split <;> rfl
  obtain ⟨rfl, py, -, mi, ak, -, ⟨-, e, -⟩ | ⟨-, bq, z, _, as, se, -, -, -, s, _, -, e, -⟩⟩ := build_act (build_sane (cf := cf.for _ _) b).1; exact absurd e n
  simp only [Pl.sane, Pl.plain, Pl.mock, e, Option.map_some, Option.bind_some, head?_cons, Option.all_some, Bool.and_eq_true, beq_iff_eq, Option.all_eq_true, py, Nat.add_sub_cancel] at sn; obtain ⟨-, -, -, ⟨⟨u1, u2⟩, u3, u4⟩, -⟩ := sn
  have tl : ((Pl.act p).span cf ch.length).1 = (ch.length - 10) / 8 * 8 + 56 := by rw [Act.span, lf, c.life]; rfl
  erw [tl] at u3 u4; refine ⟨⟨_, e, ?_, hi _ e⟩, u3, py, fun s m => by rw [u4 s m, u3]; rfl, ?_, ?_⟩
  · have t0 : z.q.hd.till ≠ 0 := fun w => by rw [Pl.till, e] at u3; have : z.q.hd.till.toNat = _ := u3; rw [w] at this; cases this
    rcases s with s | ⟨-, s⟩ <;> obtain ⟨r, s1, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨q, s2, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨p0, s3, s⟩ := Option.bind_eq_some_iff.1 s <;>
      obtain ⟨_, -, s⟩ := Option.bind_eq_some_iff.1 s <;> obtain ⟨_, -, s⟩ := Option.bind_eq_some_iff.1 s <;> cases s <;> exact (x1_open s3 t0 :)
  all_goals simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at as; obtain ⟨_, -, _, gu, rfl⟩ := as
  · have gu := gd gu; simp only [Bool.and_eq_true, decide_eq_true_eq] at gu; have w := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos c.m (WalletRules.u_pos _)) (Nat.two_pow_pos _)) (Nat.le_trans gu.1.1.1.1.1.1.1 (Nat.min_le_left ..))
    have z := Nat.mul_pos c.m (u1 ▸ WalletRules.u_pos _ : 0 < Pl.u p); replace u2 : Pl.cap p = min _ (4 * cf.m * Pl.u p) := u2; rw [Nat.mul_assoc] at u2; simp only [Pl.fee0, e, Relay.feeAt, u2]; omega
  · have z : coinsOf ins = [] := by rw [coinsOf, filterMap_eq_nil_iff.2 fun n m => by have := mi n m; cases n; rfl; simp [Act.mine, co] at this]; exact mergeSort_nil
    intro s m; rw [se] at m; dsimp only at m; split at m <;> cases m; rw [z]; rfl
theorem law_fee {k i y v x g a ch ins pl co p g' o k' c' sg fee n f w} (is : ConsentProgram.Is (linkK cf X st) k i y false false v x) (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p)
    (pv : ((linkK cf X st).fn g').prove o k' c' p sg fee n = some f) (e : isF w f = true) (z : ConsentProgram.Fee (E := env cf st) p fee) : (formK cf w).fee (setup cf X) = fee ∧ (bpK cf p fee = false → 4 * cf.m * ((formK cf w).tx (setup cf X)).u (setup cf X) ≤ fee ∨ y.cap < 2 * fee) := by
  have bt : ∃ x0, (linkK cf X st).act k i y false false v = some x0 ∧ (x = x0 ∨ ∃ q, x = Pl.same cf q x0) := by
    clear b; induction is with
    | act h => exact ⟨_, h, .inl rfl⟩ | redo i b r => cases (law_pool _ i b).2.symm.trans r
    | same _ _ _ _ j => obtain ⟨_, h, rfl | ⟨_, rfl⟩⟩ := j <;> exact ⟨_, h, .inr ⟨_, rfl⟩⟩
  obtain ⟨_, a0, hx⟩ := bt; have n := (law_pool 0 is b).1; obtain ⟨t, s, _, _, f1, f2, -, ⟨f3, -⟩, -, ⟨f4, f5⟩, -, ⟨-, f6⟩, -⟩ := cls_one ⟨_, _, _, _, _, _, _, _, _, _, a0, hx, b, rfl⟩ n ⟨_, _, _, _, _, _, pv, e⟩
  obtain ⟨_, -, -, ⟨r, -⟩ | ⟨_, _, _, _, _, -, -, -, -, r⟩⟩ := prove_inv (cf := cf.for _ _) pv; exact absurd r n
  obtain ⟨_, -, r⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨_, r, -⟩ := Option.bind_eq_some_iff.1 r; have r := of_decide_eq_true (Bool.and_eq_true_iff.1 (gd r)).1; obtain ⟨⟨_, _, _⟩, f0, ⟨⟩⟩ := Option.map_eq_some_iff.1 f1; dsimp only at f3 f6
  refine ⟨?_, fun h => ?_⟩
  · simp only [OnceLinks.Form.fee, OnceLinks.Form.tx, OnceLinks.Tx.pub, f0, f2, f3, Option.map_some, Option.getD_some, UInt64.toNat_ofNat', Nat.mod_eq_of_lt r]; cases s; rfl; simp [(f6 _ rfl).2]
  · have iv {fee} (z : ConsentProgram.Fee (E := env cf st) p fee) : fee = Pl.cap p ∧ fee ≤ cf.m * Pl.u p ∨ fee = cf.m * Pl.u p ∨ fee = 2 * (cf.m * Pl.u p) ∨ fee = 4 * (cf.m * Pl.u p) := by
      induction z with
      | first => show Pl.fee0 cf p = _ ∧ Pl.fee0 cf p ≤ _ ∨ Pl.fee0 cf p = _ ∨ _; unfold Pl.fee0; split; simp only [Relay.feeAt]; omega; exact absurd ‹_› n
      | bump _ r _ j => have r := retry_bump r; unfold WalletRules.retry at r; split at r; cases r; split at r; cases r; split at r <;> cases r; rename_i r; split at r; swap; cases r; obtain ⟨r, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 r; have := j (by omega); omega
    have iv := iv z; have z := (short_of c is b).fee; rw [← f4]; rw [Nat.mul_assoc] at f5 ⊢; simp only [bpK, WalletRules.bump, f5] at h iv; unfold Pl.fee0 at z; split at z; swap; exact absurd ‹_› n; simp only [Relay.feeAt, f5] at z; split at h; cases h; omega
variable {p : Pl} {l0 en : Nat} (s : Short cf p l0) (k : calmK cf en) (w : en ≤ l0 + 39)
include s k w
theorem calm_exp : en + 6 ≤ cf.d.hs.exp (cf.d.P.x ((l0 - 10) / 8 * 8)) := Nat.le_trans k.2.2.1 (c.mono _ _ (Nat.div_le_div_right (by have := k.1; omega)))
theorem short_lives {l} (a : l0 ≤ l) (b : l ≤ en) : l ≤ p.till ∧ p.lives cf l = true := by
  obtain ⟨y, m, x1, hi⟩ := s.plan; have t := s.till; have := k.1; have := k.2.1; have h := (k.2.2.2 l (by omega) b).1.trans (k.2.2.2 l0 w (by omega)).1.symm
  have : y.dr.x1.toNat = 2 ^ 64 - 1 := by have := congrArg UInt64.toNat x1; have := y.dr.x1.toNat_lt; simp only [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero] at *; omega
  have := Nat.le_trans k.2.2.1 (c.mono _ y.dr.x1.toNat (Nat.le_trans (Nat.div_le_self ..) (by omega)))
  refine ⟨by omega, ?_⟩; simp only [Pl.lives, Pl.hi, Option.mem_def.1 m, hi, h, Option.all_some, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨by cases cf.d.hi l0 <;> rfl, Nat.le_trans (by omega) this⟩, fun z u => by rw [s.sec z u]; omega⟩
theorem law_aim {l m} (a : l0 ≤ l ∧ l + 7 ≤ en) (b : l0 ≤ m ∧ m + 7 ≤ en) : let n := p.aim cf l none; (n ≠ 0 ∧ n ≤ l) ∧ (p.leave cf m none n = true ∧ p.may cf none m n = true) ∧ (p.leave cf m (n, true) n = true ∧ p.may cf n m n = true) ∧
    ∀ f u s, p.retry cf f [u] m s n = if m < s + 4 then .wait else if decide (436 < u) && bpK cf p f then .bump (2 * f) else .resend := by
  obtain ⟨y, hy, x1, hi⟩ := s.plan; have hy := Option.mem_def.1 hy; have t := s.till; have := k.1; have ex := calm_exp c s k w; have mg : HostTiming.margin cf.d.P = 6 := if_pos c.g
  have pin j (u : l0 ≤ j ∧ j + 7 ≤ en) : HostTiming.targetT cf.d.P cf.d.hs cf.life (fun _ => false) j p.till none = (l0 - 10) / 8 * 8 := by
    rw [c.life, HostTiming.targetT, if_pos]; rw [t]; rfl; simp only [HostTiming.pinned, t, c.d, mg, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨rfl, ⟨⟨⟨rfl, by omega⟩, by omega⟩, by omega⟩, Nat.le_trans (by omega) ex⟩
  have e : p.aim cf l none = (l0 - 10) / 8 * 8 := by rw [Pl.aim, hy]; exact pin l a
  have gr : (l0 - 10) / 8 * 8 ≤ HostTiming.grid cf.d.P (cf.d.P.ancAt m) := by simp only [HostTiming.grid, Par.ancAt, c.g, c.d]; split <;> omega
  have h := k.2.2.2 m (by omega) (by omega); have h0 := k.2.2.2 l0 w (by omega); have pm := pin m b; rw [e]; dsimp only; clear pin e; generalize eb : (l0 - 10) / 8 * 8 = n at *
  have e6 : m + 6 ≤ cf.d.hs.exp (cf.d.P.x n) := Nat.le_trans (by omega) ex; have e0 := Nat.le_of_add_right_le e6
  have lv : WalletRules.lives m (p.last cf n) = true := by
    rw [WalletRules.lives, Pl.last, hy, if_neg (by omega), decide_eq_true_eq]; cases u : p.sec <;> simp only [Option.toList, map_cons, map_nil, cons_append, nil_append, foldl_cons, foldl_nil, Nat.le_min, e6, and_true]; omega; rw [s.sec _ u]; omega
  have my f : p.may cf f m n = true := by
    simp only [Pl.may, Pl.hi, hy, hi, x1, s.y, h.1, h0.1, h.2, h0.2, gr, Option.all_some, beq_self_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_or, or_true, and_true, true_and]; exact ⟨⟨.inr (by omega), by omega⟩, e0⟩
  refine ⟨by omega, ⟨?_, my _⟩, ⟨?_, my _⟩, fun f u j => ?_⟩
  · simp only [Pl.leave, lv, kept, Option.filter_none, HostTiming.leaveT, pm, mg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_self_eq_true, true_and]; exact .inr ⟨e6, .inr (by omega)⟩
  · have : kept cf m (n, true) = some (n, true) := Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true e6⟩
    simp only [Pl.leave, lv, this, HostTiming.leaveT, HostTiming.targetT, HostTiming.target, mg, e0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨trivial, .inr ⟨⟨by simp, e6⟩, .inr (by omega)⟩⟩
  · simp only [Pl.retry, WalletRules.retry, lv, bpK, WalletRules.fullSince]; by_cases z : m < j + 4; simp [z]
    simp only [take_of_length_le (show [u].length ≤ min 8 (m - j) by simp; omega)]; unfold WalletRules.bump; by_cases 436 < u <;> by_cases 0 < f ∧ 2 * f ≤ min p.cap (4 * (cf.m * p.u)) <;> simp [*]
omit c s k w
variable (cf X st) in
def jobC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs :=
  { X := Y.st.flatMap fun s => s.2.s.core.toList.flatMap fun k => Y.word.flatMap fun co => ([] :: Y.blk.map fun x => x.2.1 :: x.1).flatMap fun c =>
      Y.st.flatMap fun t => t.2.s.pend.map fun q => .host "job" [saltOf cf k.k co, q.rid, HushGames.tipOf (N := netW cf X) c] }
theorem jobC_wf (Y) : (jobC cf X st Y).Wf (setup cf X) := ⟨nofun, nofun, nofun, by simp only [jobC, forall_mem_flatMap, forall_mem_map]; intros; rfl⟩
theorem law_job {U : Univ (linkK cf X st).prog} {Y a} (i : U.In Y) (s : (jobC cf X st Y).Sub a) (gd : OnceLinks.Good (setup cf X) a) {j} :
    let J x := (∃ g, ∃ h : ConsentProgram.Host (linkK cf X st) g, U.st ⟨g, h⟩ ∧ ∃ q ∈ h.s.pend, q.rid = x) ∧
      ∃ g k co c, U.host g k ∧ U.word co ∧ U.ch c ∧ j = hh "job" [saltOf cf k co, x, HushGames.tipOf (N := netW cf X) c]; ∀ {x y}, J x → J y → y = x := by
  intro J; have f x : J x → ∃ u v, OnceLinks.Call.host "job" [u, x, v] ∈ a.list ∧ hh "job" [u, x, v] = j := fun ⟨⟨_, _, u, q, m, e⟩, _, _, _, c, ⟨_, v, ⟨k, n, r⟩, _⟩, w, z, ej⟩ => ⟨_, _, s.list (mem_append_right _ (mem_flatMap.2 ⟨_, i.st v,
    mem_flatMap.2 ⟨k, Option.mem_toList.2 n, mem_flatMap.2 ⟨_, i.word w, mem_flatMap.2 ⟨c, by cases c; exact .head _; obtain ⟨⟨_, _, b, -⟩, -⟩ := z; exact .tail _ (mem_map.2 ⟨_, i.blk b, rfl⟩), mem_flatMap.2 ⟨_, i.st u, mem_map.2 ⟨q, m, by rw [e, r]⟩⟩⟩⟩⟩⟩)), ej.symm⟩
  intro x y p q; obtain ⟨_, _, p, e⟩ := f x p; obtain ⟨_, _, q, e'⟩ := f y q; cases gd.same _ p _ q j rfl (congrArg some e) (congrArg some e'); rfl
variable (cf X st) in
def ridC (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := { X := Y.word.flatMap fun co => Y.st.flatMap fun t => t.2.s.pend.map fun q => .host "file" [co, Pl.txid cf q.plan] }
theorem ridC_wf (Y) : (ridC cf X st Y).Wf (setup cf X) := ⟨nofun, nofun, nofun, by simp only [ridC, forall_mem_flatMap, forall_mem_map]; intros; rfl⟩
/-- a file's name gives its txid -/
theorem law_file {U : Univ (linkK cf X st).prog} {Y a} (i : U.In Y) (s : (ridC cf X st Y).Sub a) (gd : OnceLinks.Good (setup cf X) a) {k p co k' p' co'} (h : U.plan k p) (w : U.word co) (h' : U.plan k' p') (w' : U.word co')
    (e : hh "file" [co, Pl.txid cf p] = hh "file" [co', Pl.txid cf p']) : Pl.txid cf p = Pl.txid cf p' := by
  have f {k p co} : U.plan k p → U.word co → OnceLinks.Call.host "file" [co, Pl.txid cf p] ∈ a.list := fun ⟨_, _, u, _, ⟨q, m, e⟩, _⟩ w => s.list (mem_append_right _ (mem_flatMap.2 ⟨_, i.word w, mem_flatMap.2 ⟨_, i.st u, mem_map.2 ⟨q, m, by rw [e]⟩⟩⟩))
  exact (cons.inj (cons.inj (OnceLinks.Call.host.inj (gd.same _ (f h w) _ (f h' w') _ rfl (congrArg some e) rfl)).2).2).1
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_aim
#print axioms WalletNet.PlanLaws.law_fee
#print axioms WalletNet.PlanLaws.law_job
