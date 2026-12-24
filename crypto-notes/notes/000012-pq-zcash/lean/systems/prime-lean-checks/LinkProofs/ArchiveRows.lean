import LinkProofs.FundsRows
import LinkProofs.ArchiveFromCalls
import LinkTest.AnchorRows
/-! Gadgets and rows of the epoch history. -/
namespace PrimeDesign.CircuitLink.FundsRows
open FileCalls
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
theorem borrow_ok (o : X.Ok y) {a b c} (hc : Bit (ev y c)) : Sp (alu X a (add b (X.k (-1))) c) fun r => Bit (ev y r.2) ∧
    ∃ s, s < 2 ^ 64 ∧ s + 2 ^ 64 * (ev y r.2).toNat + (ev y b).toNat + 1 = (ev y a).toNat + 2 ^ 64 + (ev y c).toNat := (alu_ok o hc).mono fun r h =>
  ⟨h.1, _, (ev y r.1).isLt, by have := h.2; have := (ev y b).isLt; rw [ev_add, ev_k o, not_nat] at *; omega⟩
theorem less4_ok (o : X.Ok y) {x u} : Sp (less4 X x u) fun _ => x.val y < u.val y :=
  (borrow_ok o (.inr (ev_k o 1))).bind fun _ ⟨b1, _, _, h1⟩ => (borrow_ok o b1).bind fun _ ⟨b2, _, _, h2⟩ => (borrow_ok o b2).bind fun _ ⟨b3, _, _, h3⟩ =>
    (borrow_ok o b3).bind fun _ ⟨_, _, _, h4⟩ => (eq1_ok o).mono fun _ z => by
      rw [ev_k o, show (1 : K).toNat = 1 from rfl] at h1; rw [z, ev_nil, show (0 : K).toNat = 0 from rfl] at h4
      rw [BitVec.lt_def, Dv.val, Dv.val, w4_nat, w4_nat]; omega
theorem em_hs (w : Wd X y E C) : Hs E C .em [] (swap (hx X.z .em [0])) := by
  obtain ⟨_, _, h⟩ := ok_bind.mp w.fix; obtain ⟨_, _, h⟩ := ok_bind.mp h; obtain ⟨_, h, _⟩ := ok_bind.mp h
  exact ⟨(ok_h.mp h).1, w.fr _ _ fr_em⟩
theorem ne_em (o : X.Ok y) {x : Dv} (h : (x.add (X.cw (hx X.z .em [0]))).val y ≠ 0) : x.w y ≠ swap (hx X.z .em [0]) := fun e =>
  h (by rw [val_add, val_cw o, swap_inj e, xs])
/-- a is a position under the tree root r. -/
def Under (E : Env) (C : Ev → Prop) (a r : W) : Prop := ∀ b, Hs E C .zb [r] b → ∃ wt, Ok E C ((histFile cf).lift none wt a) b
theorem under_of (w : Wd X y E C) {x : Dv} {l} (ne : (x.add (X.cw (hx X.z .em [0]))).val y ≠ 0) (h : Path X y .ys (x.val y) l) (hl : l.length = 20) :
    Under E C (x.w y) (swap (topOf y (x.val y) l)) := fun _ hb =>
  let ⟨_, _, e, k⟩ := path_any w fr2 h; ⟨_, lift_of (c := cf) (e.trans hl) (em_hs w) (ne_em w.toOk ne) k hb⟩
theorem last_any {p : List (Form × Dv × Dv × Dv)} {n} (h : p.length = n + 1) (d : Dv) (x : W) : ((outs p).getLastD d).val y = topOf y x p := by
  obtain ⟨q, p, rfl⟩ := List.exists_cons_of_length_eq_add_one h
  rw [last_top, top_cons, top_cons]
theorem above_ok (w : Wd X y E C) {x} : Sp (above X x) fun r => Under E C (x.w y) (r.w y) := (nzd_ok w.toOk).bind fun _ ne => (hh_ok w.toOk).bind <| by
  rintro ⟨u, q⟩ ⟨⟨a, _, (rfl : u = _), b, _, rfl, rfl⟩, k⟩
  refine (gate_ok w.toOk).bind fun g (hg : _ ∨ _ ∧ g.2.val y = (a.add b).val y) => (eqd_ok w.toOk).bind fun _ (e : (a.add g.2).val y = x.val y) =>
    (climb_ok w.toOk).bind fun p (hp : _ ∧ Path X y .ys (q.val y) p) => Sp.pure ?_
  have := under_of w (l := (g.1, a, b, q) :: p) ne ⟨?_, k, hp.2⟩ (congrArg (· + 1) hp.1)
  · rw [top_cons, ← last_any hp.1 d0] at this; exact this
  · rw [val_add] at e
    exact hg.imp (fun h => ⟨h.1, by rw [← e, h.2, xz]⟩) fun h => ⟨h.1, by rw [← e, h.2, val_add, ← BitVec.xor_assoc, xs, zx]⟩
def Anc (y : Tab) (E : Env) (C : Ev → Prop) (q : Dv × Dv × Dv) (t : Dv) : Prop := Hs E C .zb [q.1.w y] (q.2.1.w y) ∧ q.2.2 = t
theorem anchorG_ok (w : Wd X y E C) {t} : Sp (anchorG X t) (Anc y E C · t) := (hw_ok w).bind <| by
  rintro ⟨u, q⟩ ⟨⟨a, _, (rfl : u = _), rfl⟩, k⟩; exact Sp.pure ⟨k, rfl⟩
/-- Whatever lifts moves from a to b. -/
def Moves (E : Env) (C : Ev → Prop) (a b : W) : Prop := ∀ (f : W → O) ⦃base⦄, Lifts f → Der E C base (f a) → Der E C base (f b)
theorem Under.moves {a r b} (h : Under E C a r) (hb : Hs E C .zb [r] b) : Moves E C a b := fun _ _ hf d => let ⟨_, k⟩ := h b hb; der_lift hf d k
theorem liftUnder_ok (w : Wd X y E C) {a q t} (hq : Anc y E C q t) : Sp (liftUnder X a q) fun _ => Moves E C (a.w y) (t.w y) :=
  (above_ok w).bind fun _ h => (eqd_ok w.toOk).bind fun _ e => (eqd_ok w.toOk).mono fun _ e' => h.moves (by rw [weq e, ← hq.2, ← weq e']; exact hq.1)
theorem tieb (o : X.Ok y) {g : Form} {a b : Dv} : Sp (dot0 X [(g, a.add b)]) fun _ => ev y g = 1 → a.val y = b.val y := (dot0_ok o).mono fun _ h e => by
  have := h (List.forall_mem_singleton.mpr (.inr e))
  simp only [List.foldr, e, ite_true, val_add] at this
  exact x1 ((BitVec.xor_zero).symm.trans this)
theorem liftOrSame_ok (w : Wd X y E C) {a q t} (hq : Anc y E C q t) : Sp (liftOrSame X a q) fun _ => Moves E C (a.w y) (t.w y) :=
  (above_ok w).bind fun r h => (bitOn_ok w.toOk).bind fun b hb => (dot0_ok w.toOk).bind fun _ k => (tieb w.toOk).mono fun _ e => by
    have n : ev y (add b (X.k 1)) = ev y b ^^^ 1 := by rw [ev_add, ev_k w.toOk]
    have := k (by simp only [List.forall_mem_cons, n]; refine ⟨hb, ?_, nofun⟩; rcases hb with u | u <;> rw [u]; exacts [.inr rfl, .inl rfl])
    simp only [List.foldr, n, val_add] at this
    rcases hb with u | u <;> rw [u] at this
    · rw [if_neg k01, if_pos (by decide), xz, zx] at this; rw [weq (x1 this), hq.2]; exact fun _ _ _ d => d
    · rw [if_pos rfl, if_neg (by decide), xz, xz] at this; exact h.moves (by rw [weq (x1 this), ← hq.2, ← weq (e u)]; exact hq.1)
theorem fileLeaf_ok (w : Wd X y E C) : Sp (fileLeaf X) fun q => Lf E C (q.1.val y) (q.2.1.val y) (q.2.2.w y) := (hh_ok w.toOk).bind <| by
  rintro ⟨u, q⟩ ⟨⟨a, _, (rfl : u = _), b, _, rfl, rfl⟩, k⟩
  exact (up_ok w).bind fun r ⟨i, s, h1, _, h3⟩ => Sp.pure ⟨_, i, s, by omega, k.hs w (fr_yl _ _), h3⟩
def HistoryGadgets.Ok (y : Tab) (E : Env) (C : Ev → Prop) (k : Lk) : Prop := Lf E C (k.z.val y) (k.z'.val y) (k.root.w y) ∧
  (nt y k.e < 2 ^ 63 → nt y k.n = nt y k.e + 1 ∧ Ep E C (nt y k.e) (k.lo.w y) (k.root.w y) (k.hi.w y))
theorem ez_hs (w : Wd X y E C) {a b c d o : Dv} {n} (h : Cl X y .ez [a.val y, b.val y, c.val y, d.val y] (o.val y)) (hb : b.val y = n) :
    Hs E C .ez [a.w y, n, c.w y, d.w y] (o.w y) := h.hs w (by rw [fr_ez, sw, sw, sw, hb])
theorem look_ok (w : Wd X y E C) : Sp (look X) (HistoryGadgets.Ok y E C) := (fileLeaf_ok w).bind fun q hq => (hh_ok w.toOk).bind <| by
  rintro ⟨u, t⟩ ⟨⟨f, _, (rfl : u = _), e, _, rfl, _, rfl, lo, _, rfl, rfl⟩, k⟩
  refine (isInt_ok w.toOk).bind fun _ (i1 : e.val y = num (nt y e.a)) => (plus_ok w.toOk).bind fun n (hn : ev y n = ev y e.a + _) => (h1_cl w.toOk).bind fun hi k2 =>
    Sp.pure (show HistoryGadgets.Ok y E C ⟨q.1, q.2.1, q.2.2, lo, hi, e.a, n⟩ from ⟨hq, fun h => ?_⟩)
  rw [ev_k w.toOk] at hn
  have hn : nt y n = nt y e.a + 1 := succ_nat hn h
  exact ⟨hn, _, _, ez_hs w (a := f) (c := q.2.2) (d := lo) (o := t) k i1, c2 w (a := t) (b := int n) k2 (by rw [val_intA]; exact congrArg num hn) fr_ep⟩
attribute [local irreducible] swap Dv.w Dv.val ev
theorem HistoryGadgets.Ok.ep {k : Lk} (h : HistoryGadgets.Ok y E C k) (he : nt y k.e < cf.emax) : Ep E C (nt y k.e) (k.lo.w y) (k.root.w y) (k.hi.w y) := (h.2 (Nat.lt_trans he (by decide))).2
/-- x is absent from epoch e, between lo and hi. -/
def Abs (E : Env) (C : Ev → Prop) (x : W) (e : Nat) (lo hi : W) : Prop := x ≠ 0 ∧ e < cf.emax ∧ ∃ wt, Ok E C ((histFile cf).absent none wt x) ⟨e, lo, hi⟩
theorem gap_ok (o : X.Ok y) {x k} (h : HistoryGadgets.Ok y E C k) : Sp (gap X x k) fun _ => nt y k.e < cf.emax → Abs E C (x.w y) (nt y k.e) (k.lo.w y) (k.hi.w y) :=
  (less4_ok o).bind fun _ h1 => (less4_ok o).mono fun _ h2 he => by
    rw [← sw x] at h1 h2; exact ⟨gap_ne h1, he, look_of (ab := true) he (h.ep he) h.1 ⟨h1, h2⟩⟩
theorem der_uinit {x e lo hi s0 s} (h : Abs E C x e lo hi) (h0 : Hs E C .s0 [num e] s0) (hq : Hs E C .sq [s0, x] s) : Der E C base (.seg lo e (e + 1) hi s) :=
  let ⟨z, he, wt, ha⟩ := h; .n0 (.clearOpen wt x) (ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨_, ha, ok_bind.mpr ⟨(), ok_need.mpr ⟨z, he⟩,
    ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr h0, chain_one.mpr hq⟩, ok_pure.mpr rfl⟩⟩⟩⟩)
theorem der_unext {x lo es en hi s hi' s'} (dl : Der E C base (.seg lo es en hi s)) (h : Abs E C x en hi hi') (hq : Hs E C .sq [s, x] s') : Der E C base (.seg lo es (en + 1) hi' s') :=
  let ⟨z, he, wt, ha⟩ := h; .n1 (.clearExtend wt x) dl (ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨_, ha, ok_bind.mpr ⟨(), ok_need.mpr ⟨z, he, rfl, rfl⟩,
    ok_bind.mpr ⟨_, chain_one.mpr hq, ok_pure.mpr rfl⟩⟩⟩⟩)
theorem der_own {id pk v mk x e lo hi} (d : Der E C base (.secret id pk v mk)) (hx : Ok E C (nf mk e) x) (h : Abs E C x e lo hi) :
    Der E C base (.clearHd id lo e (e + 1) hi) := let ⟨_, he, wt, ha⟩ := h
  .n1 (.own wt e) d (ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨_, hx, ok_bind.mpr ⟨_, ha, ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, he⟩, ok_pure.mpr rfl⟩⟩⟩⟩)
theorem der_old {cm lo e en hi r z'} (d : Der E C base (.clearHd cm lo e en hi)) (hn : en = e + 1) (he : e < cf.emax) (h1 : Ep E C e lo r hi)
    (h2 : Lf E C (swap cm) z' r) (z : cm ≠ 0) : Der E C base (.liveHd cm en hi) := let ⟨wt, ha⟩ := look_of (ab := false) he h1 h2 ⟨rfl, z⟩
  .n1 (.oldOpen wt) d (ok_bind.mpr ⟨_, ok_pure.mpr rfl, ok_bind.mpr ⟨_, ha, ok_bind.mpr ⟨(), ok_need.mpr ⟨rfl, hn, he⟩, ok_pure.mpr rfl⟩⟩⟩)
theorem sq_ok (w : Wd X y E C) {a} : Sp (hh X .sq [some a, none]) fun s => Hs E C .sq [a.w y, s.1[1]!.w y] (s.2.w y) := (hw_ok w).mono <| by
  rintro ⟨u, q⟩ ⟨⟨_, (rfl : u = _), b, _, rfl, rfl⟩, k⟩; exact k
theorem next_ok (o : X.Ok y) {e} (h : nt y e < 2 ^ 20) : Sp (plus X e (X.k 1)) fun n => nt y n = nt y e + 1 := (plus_ok o).mono fun _ hn => by
  rw [ev_k o] at hn; exact succ_nat hn (Nat.lt_trans h (by decide))
theorem fileOpen_ok : Rule.Sound (r0 fileOpen) := fun _ _ _ _ _ _ _ _ w _ _ _ => (look_ok w).bind fun k hk => (lec_ok w.toOk).bind fun _ (le : _ ≤ 1048574) =>
  (s0_ok w).bind fun _ h0 => (sq_ok w).bind fun _ hq => (gap_ok w.toOk hk).bind fun _ g => (next_ok w.toOk (by omega)).bind fun _ hn =>
    seg_out w.toOk (by omega) (by omega) (by rw [hn]; exact der_uinit (g (Nat.lt_succ_of_le le)) h0 hq)
theorem fileNext_ok : Rule.Sound (r1 8 fileNext) := fun _ _ _ _ _ _ _ _ w _ hl _ => (look_ok w).bind fun k hk => (lec_ok w.toOk).bind fun _ (le : _ ≤ 1048574) =>
  (eqd_ok w.toOk).bind fun _ e1 => (eq1_ok w.toOk).bind fun _ e2 => (sq_ok w).bind fun _ hq => (gap_ok w.toOk hk).bind fun _ g =>
    (next_ok w.toOk (by omega)).bind fun _ hn => by
    obtain ⟨b, _, dl⟩ := g8 (hl (by decide))
    rw [← weq e1, ← nte e2] at dl
    exact seg_out w.toOk b (by omega) (by rw [hn]; exact der_unext dl (g (Nat.lt_succ_of_le le)) hq)
theorem fileMember_ok : Rule.Sound (r1 10 fileMember) := fun X y E C base l r o w _ hl _ => by
  have k := w.toOk
  obtain ⟨⟨b1, b2, z, c⟩, dl⟩ := g10 (hl (by decide))
  refine (look_ok w).bind fun q hq => (lec_ok k).bind fun _ (le : _ ≤ 1048574) => (eqd_ok k).bind fun _ e1 => (eqd_ok k).bind fun _ e2 => (eq1_ok k).bind fun _ e3 =>
    (eqd_ok k).bind fun _ e4 => (next_ok k b1).bind fun _ hn => (eq1_ok k).bind fun _ e5 => lvOut_ok k b2 ?_
  have p := hq.ep (Nat.lt_succ_of_le le); have f := hq.1
  rw [weq e2, weq e4, nte e3] at p; rw [e1, ← c, ← sw l.c] at f; rw [← c] at z; rw [nte e5] at hn; rw [nte e3] at le
  exact der_old dl hn (Nat.lt_succ_of_le le) p f (w_ne z)
theorem lift_core {t : K} (f : Tab → HF → W → O) (hf : ∀ y x, Lifts (f y x)) (ho : ∀ y (x : HF) (b : Dv), ev y x.t = t → (HF.val y { x with b := b }).obj = f y x (b.w y))
    (fit : ∀ y (x : HF) (b : Dv), ev y x.t = t → (x.val y).Fit → (HF.val y { x with b := b }).Fit) (h1 : t ≠ 0 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 17 := by decide) :
    Rule.Sound (r1 t liftRow) := fun X y E C base l r o w _ hl _ => (anchorG_ok w).bind fun q hq => (liftUnder_ok w hq).bind fun _ h => by
  obtain ⟨tl, fl, _, dl⟩ := hl h1.1
  refine has_of (x := { l with b := o.b }) w.toOk tl (fit y l _ tl fl) ?_ h1.2
  rw [ho y l _ tl]; rw [show (l.val y).obj = _ from ho y l l.b tl] at dl
  exact h _ (hf y l) dl
theorem lift14_ok : Rule.Sound (r1 14 liftRow) := lift_core (fun y x a => .act a (.ofNat 72 (nt y x.i + 2 ^ 64 * nt y x.j)) (x.c.w y)) (fun _ _ _ _ _ => rfl)
  (fun _ _ _ h => o14 h) fun _ _ _ h _ => fit0 (t := 14) h
theorem lift18_ok : Rule.Sound (r1 18 liftRow) := lift_core (fun y x a => .bun a (x.d.w y) (x.c.w y)) (fun _ _ _ _ _ => rfl) (fun _ _ _ h => o18 h) fun _ _ _ h _ => fit0 (t := 18) h
theorem lift15_ok : Rule.Sound (r1 15 liftRow) := lift_core (fun y x a => .stamp a (x.c.w y)) (fun _ _ _ _ _ => rfl) (fun _ _ _ h => o15 h) fun _ _ _ h _ => fit0 (t := 15) h
theorem lift11_ok : Rule.Sound (r1 11 liftRow) := lift_core (fun y x a => .liveHd (x.c.w y) (nt y x.i) a) (fun _ _ _ _ _ => rfl) (fun _ _ _ h => o11 h)
  fun y x b h f => (fit11 (x := HF.val y { x with b := b }) h).mpr (id (α := (ev y x.i).toNat < 2 ^ 20) ((fit11 (x := x.val y) h).mp f))
theorem shutRow_ok : Rule.Sound (r1 11 shutRow) := fun X y E C base l r o w _ hl _ => (hh_ok w.toOk).bind <| by
  rintro ⟨u, q⟩ ⟨⟨_, (rfl : u = _), _, rfl, f, _, rfl, lo, _, rfl, rfl⟩, k⟩
  obtain ⟨b, dl⟩ := g11 (hl (by decide))
  exact lvOut_ok (a := q) w.toOk b (der_lift (f := .liveHd _ _) (wt := .shut _ _ _) (fun _ _ _ => rfl) dl
    (shut_of (Nat.le_of_lt_succ b) (ez_hs w (a := l.b) (b := int l.i) (c := f) (d := lo) k (val_intA _))))
theorem payIn_ok (w : Wd X y E C) {q s t} (hq : Anc y E C q t) (hs : ∀ x ∈ s, ev y x.t = 11 ∧ Has E C base (x.val y)) : Sp (payIn X q s) fun r =>
    r.1.w y ≠ 0 ∧ nt y r.2 ≤ MAX ∧ Der E C base (.loose (.act (t.w y) (.ofNat 72 (nt y r.2)) 0) [.word (r.1.w y)]) := by
  cases s with
  | some s => exact (oldIn_ok w).bind fun d hd => (liftOrSame_ok w hq).bind fun _ m => Sp.pure ⟨hd.1, hd.2.1, hd.2.2 _ _ (m (.liveHd _ _) (fun _ _ _ => rfl) (g11 (hs s rfl)).2)⟩
  | none =>
    refine (note_ok w).bind fun n hn => (peek_ok w.toOk).bind fun _ _ => (nfs_ok w).bind fun f hf => (spendG_ok w).bind fun d hd => (mem_ok w).bind fun m ⟨_, _, _, hm⟩ => (eqd_ok w.toOk).bind fun _ e =>
      (st_ok w).bind fun _ ⟨_, ht⟩ => (liftUnder_ok w hq).bind fun _ mv => Sp.pure ⟨hd.1, hn.2.1, ?_⟩
    rw [weq e] at hm
    have := der_born (hn.2.2.2 base) (Nat.le_of_lt hf.1) (hm (w_ne hn.2.2.1) 0 [] _ (Nat.zero_le _) (ok_pure.mpr rfl)) ht
    exact hd.2 base _ _ _ _ hn.1 (der_bind (mv (.liveHd _ _) (fun _ _ _ => rfl) this) (hn.2.2.2 base) hn.2.1 hf)
theorem pay_net {a b s t : K} (e1 : s = MX + a) (e2 : t = s + b) (l1 : a.toNat ≤ MAX) (l2 : b.toNat ≤ MAX) :
    ((BitVec.ofNat 72 a.toNat + .ofNat 72 b.toNat).toNat + MAX) % 2 ^ 72 = t.toNat % 2 ^ 72 := by
  have m : MAX ≤ 2 ^ 60 := by decide
  have z : MX.toNat = MAX := rfl
  have e1 := add_nat e1 (by omega); have e2 := add_nat e2 (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; generalize MAX = M at *; omega
theorem bun0 (k : X.Ok y) {o} {a A : Dv} (d : Der E C base (.bun (a.w y) 0 (A.w y))) : Sp (bunOut X o a A d0) fun _ => Has E C base (o.val y) :=
  bunOut_ok k (by rw [w_d0]; exact d)
theorem payTwo_core (w : Wd X y E C) {o l r} (hl : ∀ x ∈ l, ev y x.t = 11 ∧ Has E C base (x.val y)) (hr : ∀ x ∈ r, ev y x.t = 11 ∧ Has E C base (x.val y)) :
    Sp (payTwo X o l r) fun _ => Has E C base (o.val y) := by
  have k := w.toOk
  refine (anchorG_ok w).bind fun q hq => (payIn_ok w hq hl).bind fun a ha => (payIn_ok w hq hr).bind fun b hb => (twoOut_ok w).bind fun t ⟨n3, z, ht⟩ =>
    (plus_ok k).bind fun s h1 => (plus_ok k).bind fun u h2 => (eq1_ok k).bind fun _ e2 => (oneChunk_ok w (by rw [List.length_map] at n3; simp [n3])).bind fun n hn => bun0 k ?_
  rw [ev_k k] at h1; rw [e2] at h2
  exact hn (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨ha.1.symm, hb.1.symm, z⟩)
    (ht base _ _ _ _ (pay_net h1 h2 ha.2.1 hb.2.1) (by exact Nat.le_refl 2) (der_acts ha.2.2 hb.2.2 (by simp))) rfl
theorem payTwoNew_ok : Rule.Sound (r0 (payTwo · · none none)) := fun _ _ _ _ _ _ _ _ w _ _ _ => payTwo_core w (fun _ h => by cases h) fun _ h => by cases h
theorem payTwoMix_ok : Rule.Sound (r1 11 fun X l o => payTwo X o l none) := fun _ _ _ _ _ _ _ _ w _ hl _ =>
  payTwo_core w (fun _ h => by cases h; exact hl (show (11 : K) ≠ 0 by decide)) fun _ h => by cases h
theorem payTwoOld_ok : Rule.Sound ⟨11, 11, fun X l r o => payTwo X o l r⟩ := fun _ _ _ _ _ _ _ _ w _ hl hr =>
  payTwo_core w (fun _ h => by cases h; exact hl (show (11 : K) ≠ 0 by decide)) fun _ h => by cases h; exact hr (show (11 : K) ≠ 0 by decide)
theorem tickGather_ok : Rule.Sound ⟨15, 15, tickGather⟩ := fun X y E C base l r o w _ hl hr => (anchorG_ok w).bind fun q hq => (liftUnder_ok w hq).bind fun _ m =>
  Sp.seek.bind fun _ _ => by
  obtain ⟨tl, _, _, dl⟩ := hl (by decide)
  obtain ⟨tr, _, _, dr⟩ := hr (by decide)
  rw [o15 tl] at dl; rw [o15 tr] at dr
  exact gather_core w (r := { r with b := o.b }) dl (m (.stamp · _) (fun _ _ _ => rfl) dr)
theorem payOld_ok : Rule.Sound (r1 14 payOld) := fun X y E C base l r o w _ hl _ => by
  have k := w.toOk
  obtain ⟨tl, _, _, dl⟩ := hl (by decide)
  rw [o14 tl] at dl
  refine (left_ok w).bind fun s ⟨lL, fin⟩ => (anchorG_ok w).bind fun q hq => (liftOrSame_ok w hq).bind fun _ m => (twoOut_ok w).bind fun t ⟨_, _, ht⟩ =>
    (net_ok k).bind fun _ hn => (extra_ok k).bind fun _ ex => bun0 k ?_
  exact fin ex (ht base _ _ _ _ hn (by simp) ((m (.act · _ _) (fun _ _ _ => rfl) dl).loose lL)) rfl
end PrimeDesign.CircuitLink.FundsRows
