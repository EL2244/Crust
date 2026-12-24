import WalletProgram.DebtOneInput
/-! Debts through one input: opened, kept, paid. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {Y : Sync U} {O : Owe E Y} {κ} {w v z : World P} {h g : Host P} {a b : Arm N} {d : O.T} {i p k n m : Nat} {bk : Bool} {co : N.I} {X X' : Nat → Xs P} {x : In N P.Msg P.Req P.Rep}
attribute [local irreducible] close feed emit answer
variable (O κ) in
/-- the setting of one input -/
structure Sx (i : Nat) (co : N.I) (x : In N P.Msg P.Req P.Rep) (w v : World P) (h g : Host P) (n m : Nat) : Prop where
  (fed : Fed i co x w v h g) (he : Heard U w.chains x) (bs : Bs E Y w h) (p0 : Pot Y κ w h n) (p1 : Pot Y κ v g m) (stp : Stp Y w x h g n m) (cx : Cx U w.chains w.best) (le : Le w v)
  (same : v.now = w.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.acts = w.acts) (b0 : O.Base w h) (b1 : O.Base v g) (u : U.st h.st ∧ U.word co ∧ U.Inp v) (gr : h.grp = none) (cs : .consent ∉ v.alarm)
variable (O) in
structure Tr (w : World P) (x : In N P.Msg P.Req P.Rep) (h g : Host P) (d : O.T) (t t' : Nat) (φ ψ : Phs) (c c' : Chain N) : Prop where
  (t0 : t' = t ∨ t' = w.best.length) (ch : c <:+ c' ∧ c' <:+ w.best ∧ Y.Lit h.st c ∧ h.kn w.best.length) (fix : g.on = h.on ∧ g.beat = h.beat ∧ g.passes = h.passes)
  ask : ∀ r, ψ = .ask r → φ = ψ ∧ ∀ y, x = .rep 0 (O.q d) (some y) → ¬O.Yes d y
  sn : x = .tick → O.Seen g.st w.now
  tick : x = .tick → Y.On h.st w.now → ∀ u r, ψ = .due u r → 1000 * w.now ≤ u
theorem Sx.ug (s : Sx O κ i co x w v h g n m) : U.st g.st := (s.u.2.2.st g (by simp [s.fed.snaps])).1
theorem Sx.fin (s : Sx O κ i co x w v h g n m) {hs al g0 u l sn fl Z Z' ψ c} (e : v = { u with snaps := sn, files := fl }) (t : Xt i { w with hosts := hs, alarm := al } u g0 g l) (k0 : g0.ln.know = h.ln.know ∧ g0.shown = h.shown) (y : Dr O w i h.own d k bk) (o : Dh O w h a d Z)
    (r : ∀ r ∈ l, r.id ≠ a.id) (tb : The g.armed b) (q : { b with t0 := a.t0, top := a.top } = a) (nm : b.t0 ≤ w.best.length ∧ N.pace * (w.best.length - b.t0) + min g.passes N.pace < N.pace * (lim P b.top + 1))
    (ph : O.Ph d g.st w.now (sigOk E w [·]) b.top ψ ∧ Y.Lit g.st c ∧ c <:+ w.best ∧ O.l0 d ≤ c.length ∧ (w.now ≤ g.beat + 7 → Tm w.best.length g b ψ) ∧ Z' ψ c) : Dr O v i g.own d k bk ∧ Dh O v g b d Z' := by
  obtain ⟨e1, -, e3, -⟩ := s.same; have f := s.fed
  refine ⟨f.cfg.1 ▸ y.app s.le (t := l) (e ▸ t.recs) (fun j u => ⟨(t.nw j u).1, fun z => r j u (z.1.trans o.arm.1.symm)⟩) (f.rest.1 ▸ id) (f.rest.2.1 ▸ Nat.le_refl _), tb, by have := o.arm; rwa [← q] at this,
    ⟨t.kn (k0.1 ▸ o.hst.1), f.fix.2.1 ▸ o.hst.2.1, t.sh (k0.2 ▸ o.hst.2.2.1), by simpa only [Host.kn, f.cfg, e3] using o.hst.2.2.2⟩, e3 ▸ ⟨o.num.1, o.num.2.1, nm⟩, f.st ▸ f.fix.1 ▸ (O.seen co x s.bs.v).1 _ o.sn, e3 ▸ o.due, ψ, c, ?_⟩
  rw [e1, e3]; exact ⟨O.mono (Nat.le_refl _) s.le.sig' ph.1, ph.2⟩
theorem Sx.held (s : Sx O κ i co x w v h g n m) {hs al g0 sn fl Z} {Z' : Nat → Phs → Chain N → Prop} (e : v = { (P.step h.st w.now co x).2.foldl (emit E i co) { w with hosts := hs, alarm := al } with snaps := sn, files := fl }) (a0 : hs[i]? = some g0)
    (k0 : g0.st = g.st ∧ g0.grp = h.grp ∧ g0.ln.know = h.ln.know ∧ g0.shown = h.shown) (t : The g0.armed a) (y : Dr O w i h.own d k bk) (o : Dh O w h a d Z) (aw : w.now ≤ h.last + N.gap) (bw : w.now ≤ h.beat + N.gap) (ip : Inp U w (O.id d) (sigOk E w [·]) x)
    (fk : P.tip g.st = P.tip h.st ∨ (w.chain (P.tip g.st)).all fun c => under c w.best || (h.shown.bind (w.chain ·.1)).all (weight c ≤ weight ·)) (cb : ∀ t φ ψ c c', Tr O w x h g d a.t0 t φ ψ c c' → Z φ c → Z' t ψ c') :
    ∃ b : Arm N, b.id = a.id ∧ Dr O v i g.own d k bk ∧ Dh O v g b d (Z' b.t0) := by
  obtain ⟨φ, c, p1, p2, p3, p4, p5, p6⟩ := o.ph; have cx := s.cx; have f := s.fed; have mc := cx.sfx _ cx.best c p3; have uq {a b} (x : a ∈ w.chains) (y : b ∈ w.chains) := cx.uq a b (cx.ch a x) (cx.ch b y)
  obtain ⟨c', m', l', s1, s2⟩ : ∃ c' ∈ w.chains, Y.Lit g.st c' ∧ c <:+ c' ∧ c' <:+ w.best := by
    rcases s.stp.lit c p2 with ⟨c', a1, a2, a3⟩ | a1; rotate_left; exact ⟨c, mc, a1.1, suffix_rfl, p3⟩
    suffices c' <:+ w.best from ⟨c', a1, a3, suffix_of_suffix_length_le p3 this (by omega), this⟩
    rw [(Y.lit a3).1, (Y.lit p2).1, chain_eq cx.uq cx.ch a1] at fk; rcases fk with fk | fk; cases uq a1 mc fk; omega
    rcases Bool.or_eq_true_iff.1 fk with fk | fk; exact under_sfx cx.uq (cx.ch _ a1) (cx.ch _ cx.best) fk
    obtain ⟨sh, q⟩ := Option.isSome_iff_exists.1 o.hst.2.2.1; obtain ⟨-, -, c1, b1, b2, c2, b3, b4, b5⟩ := s.p0.sh sh q; cases uq b3 mc ((Y.lit b4).1.symm.trans (Y.lit p2).1)
    simp only [q, Option.bind_some, ← b2, chain_eq cx.uq cx.ch b1, Option.all_some, decide_eq_true_eq, Y.wt (cx.ch _ a1) (cx.ch _ b1)] at fk; rcases b5 with _ | ⟨rfl, -⟩ <;> omega
  have fx : g.on = h.on ∧ g.beat = h.beat ∧ g.passes = h.passes := ⟨f.fix.2.1, f.fix.1, by have := f.fair; rw [if_neg (by omega)] at this; exact (Prod.mk.inj this).2⟩
  have st := O.step co x s.b0 s.gr cx s.bs.v s.p0.g s.u.1 (f.st ▸ s.ug) s.u.2.1 s.he p1 p2 (f.st ▸ l') (f.st ▸ O.post s.b1 (s.same.2.1 ▸ m') l') (by have := s.p1.g; simpa only [Host.tri, f.cfg, s.same, f.st] using this) s1 s2 o.due o.num.2.1 (s.bs.cf.2.2 ▸ o.hst.2.2.2) o.sn bw ip
  rw [← f.st] at st; have n0 : 0 ∈ a.ms ∧ g0.grp = none ∧ g0.shown.isSome ∧ _ := ⟨o.arm.2.2.2, k0.2.1.trans s.gr, k0.2.2.2 ▸ o.hst.2.2.1, by have := s.cs; rwa [e] at this⟩
  have gv := f.new; rw [e] at gv; have cl := s1.length_le; have cl' := s2.length_le; have nm := o.num; have bt := s.bs.num.2
  rcases st with ⟨fm, ψ, a1, ⟨sg, a2, a3⟩, a4, a5, a6, a7, a8⟩ | ⟨a1, ψ, a2, a3, a4, a5⟩
  · obtain ⟨_, _, ac⟩ := y.act
    obtain ⟨g', l, b1, b2, b3⟩ := emits_sent (w := { w with hosts := hs, alarm := al }) a0 t n0 o.arm.2.2.1 (o.arm.1 ▸ y.asked) (fun j q => o.arm.1 ▸ O.one s.b1 (o.due _ suffix_rfl (by omega)) (by
      have ⟨r, u, t⟩ := any_eq_true.1 y.asked; obtain ⟨r', u', t'⟩ := s.le.mem u; exact any_eq_true.2 ⟨r', u', by rwa [show r'.use = r.use from congrArg (·.use) t'.1, show r'.id = r.id from congrArg (·.id) t'.1, show r'.q = r.q from congrArg (·.q) t'.1]⟩) (e ▸ q)) a1 (by
        show goodF E w ((w.chain _).getD []) fm a = true; rw [k0.1, (Y.lit l').1, chain_eq cx.uq cx.ch m']; simp only [goodF, valid, a2, o.arm.1, ac, Option.any_some, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.false_eq_true, false_or, or_assoc]
        exact ⟨all_eq_true.2 fun z u => by simpa [sigOk] using a3 z u, by simpa only [Bool.not_eq_true] using a8⟩)
    cases gv.symm.trans b1.new; have := lim_pos Y (max a.top (N.fee fm))
    exact ⟨{ a with top := max a.top (N.fee fm), t0 := w.best.length }, rfl, s.fin e b1 k0.2.2 y o b3 b2 rfl ⟨Nat.le_refl _, by simp only [Nat.sub_self]; omega⟩ ⟨a7, l', s2, by omega, tm_top rfl (O.cap a7 l').2.1 cl' (fx.2.1 ▸ bt) a6,
      cb _ _ _ _ _ ⟨.inr rfl, ⟨s1, s2, p2, o.hst.2.2.2⟩, fx, fun r q => absurd q (a5 r), f.st ▸ (O.seen co x s.bs.v).2, fun _ _ => a6⟩ p6⟩⟩
  · obtain ⟨g', l, b1, b2, -, b3, -⟩ := emits_still (w := { w with hosts := hs, alarm := al }) _ a0 t (.inr n0) (sends_nil (fun o u => by simp [Sends, filterMap_eq_nil_iff.1 a1 o u]) o.arm.2.2.1)
    cases gv.symm.trans b1.new
    refine ⟨a, rfl, s.fin e b1 k0.2.2 y o b3 b2 rfl (fx.2.2 ▸ nm.2.2) ⟨a2, l', s2, by omega, fun q => ?_, cb _ _ _ _ _ ⟨.inl rfl, ⟨s1, s2, p2, o.hst.2.2.2⟩, fx, fun r q => ⟨(a3.resolve_right fun z => z.2.1 r q).symm, fun z u j => a4 z u j r q⟩, f.st ▸ (O.seen co x s.bs.v).2,
      fun u j s r q => a3.elim (fun z => Nat.le_of_lt (a5 u j s r (z ▸ q) z)) (·.1 s r q)⟩ p6⟩⟩
    rw [fx.2.1] at q; have tm := p5 q; unfold Tm at tm ⊢; rw [fx.2.1, fx.2.2]; rcases a3 with rfl | ⟨c1, -, c2 | ⟨u, r, c2, c3⟩⟩; exact tm
    · have := (cost_new (N := N) (p := min h.passes N.pace) q cl' ψ).1; have := (cost_new (N := N) (p := min h.passes N.pace) q cl' φ).2; exact ⟨by omega, fun u r e => by have := c1 u r e; omega⟩
    · have := tm.2 u r c2; omega
end LedgerRules.HushGames
