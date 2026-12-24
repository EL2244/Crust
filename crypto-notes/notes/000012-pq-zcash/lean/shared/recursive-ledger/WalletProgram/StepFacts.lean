import WalletProgram.ProgramStepInvariant
/-! The invariant after a program step; facts about outputs that hold at the end of the world's step. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL sigOk weight)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {g : Cfg N}
variable (Λ : Laws L S U G) {w : World L.prog} {e : HE L.prog} {h0 b b' : Host L g} {V V' : List E.I} {x co i hs sg pf c nw}
theorem Mic.sig (μ : Mic S U G w e b V c i b' V') : b'.s.sig = (step c b.s i).1.sig := μ.em.2.1.sig
theorem Mic.kv (μ : Mic S U G w e b V c i b' V') : (LedgerRules.ConsentProgram.wk c b.s).sig.kv = b.s.sig.kv := (congrArg Sig.kv μ.wk.1 :)
theorem Mic.seen (μ : Mic S U G w e b V c i b' V') : b'.s.seen = 1000 * w.now := ((congrArg (·.2.2.1) μ.em.2.1.misc).trans step_seen).trans μ.now
theorem Mic.nil (μ : Mic S U G w e b V c i b' V') (m : M S U G w e b V) (n : (LedgerRules.ConsentProgram.wk c b.s).core = none) : (if slept c b.s then [] else V) = [] ∧ (LedgerRules.ConsentProgram.wk c b.s).pend = [] :=
  have z := m.nil (kv_none.1 (μ.kv ▸ kv_none.2 n)); ⟨by simp [z.1], map_eq_nil_iff.1 (wk_pl.1.trans (by simp [State.sig, z.2.1]))⟩
/-- for inputs other than rescan: keys stay; the View moves on chain inputs only -/
theorem Mic.key (μ : Mic S U G w e b V c i b' V') (n : i ≠ .user .rescan) : ∀ k ∈ b.s.sig.kv, ∃ k' ∈ b'.s.sig.kv, k'.1 = k.1 ∧
    (k' = k ∧ b'.s.sig.top = b.s.sig.top ∧ (b'.s.synced = true → b.s.synced = true) ∨ i.chain = true ∧ Moved c i b.s.sig b'.s.sig k k') := fun k u => by
  obtain ⟨k', a, p, q⟩ := μ.st.key k (μ.kv ▸ u); rw [← μ.sig] at a q; refine ⟨k', a, p, ?_⟩
  rcases q with ⟨q, r, s⟩ | q | q; exact .inl ⟨q, r.trans ((congrArg Sig.top μ.wk.1 :)), fun t => ((congrArg Sig.synced μ.wk.1 :)).symm.trans (s t)⟩; rw [μ.wk.1] at q; exact .inr q; exact absurd q.1 n
include Λ
theorem Mic.m (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (a : Al h0 (1000 * w.now) b x i hs sg) (ca : c.a = L.ora b.e hs sg pf) (μ : Mic S U G w e b V c i b' V') : M S U G w e b' V' := by
  have sm := μ.em.2.1; obtain ⟨_, _, o, f, _, _, fm, -, ok, fd, -⟩ := step_misc (c := c) (s := b.s) i; have mi := sm.misc.trans fm.1; have nw : c.now / 1000 = w.now := by rw [μ.now]; omega
  have one {α} {o : Option α} {a} (u : a ∈ o) {p : α → Prop} (h : p a) : ∀ y ∈ o, p y := fun _ v => by cases u.symm.trans v; exact h
  suffices _ ∧ _ ∧ _ from ⟨μ.em.1, fun n => by
      have n' := kv_none.1 (μ.sig ▸ kv_none.2 n); have n0 : (LedgerRules.ConsentProgram.wk c b.s).core = none := by cases z : (LedgerRules.ConsentProgram.wk c b.s).core; rfl; obtain ⟨_, u, -⟩ := μ.st.key _ (kv_mem z); simp [State.sig, n'] at u
      have y := fm.2.2.1 n' (μ.nil m n0).2
      exact ⟨μ.st.nil (μ.nil m) n', map_eq_nil_iff.1 ((congrArg Sig.pl μ.sig).trans (by simp [State.sig, y.1])),
        (congrArg Sig.load μ.sig).trans (y.2.trans (((congrArg Sig.load μ.wk.1 :)).trans (sm.rest.1 ▸ (m.nil (kv_none.1 (μ.kv ▸ kv_none.2 n0))).2.2)))⟩,
    sm.rest.1 ▸ m.fs, this.1, sm.rest.2.2.2 ▸ m.hs, by rw [μ.seen, cx.last]; exact Nat.le_refl _, fun n => by
      rw [show b'.s.ok = o from congrArg (·.2.2.2.1) mi] at n ⊢; rcases ok with rfl | ⟨rfl, _, rfl⟩
      · rcases μ.wk.2.1 with z | z; rw [z] at n ⊢; exact m.ok n; exact absurd z.1 n
      · cases a; simp_all; exact ⟨_, cx.stale rfl, Nat.le_of_eq nw⟩; simp_all,
    this.2.1, fun n => fd.elim (fun z => m.found (μ.wk.2.2.symm.trans (z.symm.trans ((congrArg (·.2.2.2.2.1) mi).symm.trans n)))) id, this.2.2, (m.cd.step fun k u => let ⟨y, p, q, _⟩ := μ.st.key k u; ⟨y, p, q⟩).of μ.sig, sm.rest.2.1 ▸ m.via⟩
  cases z : b.s.sig.kv with
  | none =>
    have n := kv_none.1 z; refine ⟨fun k u => ?_, fun k u => ?_, fun s u => by obtain ⟨_, t, -⟩ := m.shown s u; simp [z] at t⟩ <;> rw [μ.sig] at u <;> obtain ⟨k0, t, rfl⟩ := Option.map_eq_some_iff.1 u <;>
      obtain ⟨p, -, q, -, r⟩ := μ.st.boot (kv_none.1 (μ.kv.trans z)) k0 t <;> have tm : k0.time = 0 := p ▸ rfl
    · refine ⟨r, ?_, (absurd tm ·)⟩; rw [show (LedgerRules.ConsentProgram.wk c b.s).load = _ from ((congrArg Sig.load μ.wk.1 :)).trans (m.nil n).2.2] at p; have n0 := cx.ci.sfx _ cx.ci.best [] nil_suffix
      dsimp only; rw [p]; cases y : L.load g b.fs k0.k; exact ⟨[], n0, Λ.C.gen.symm, trivial⟩; exact (load_ok Λ m.fs n0 r _ y).1.2
    · rw [μ.sig]; refine ⟨fun s => q.trans (if_neg (by simpa using s)), fun s => ?_, fun _ => (absurd tm ·)⟩; rw [if_pos s] at q; simp only [Sig.mx, State.sig, t, q, Option.map_some, Option.getD_some]; omega
  | some k0 =>
    obtain ⟨k, u, p, ⟨rfl, q, r⟩ | ⟨-, ⟨y, wk, tp, tm, raw, src⟩, mv⟩⟩ := μ.key a.no.1 k0 z
    · have mx : b'.s.sig.mx = b.s.sig.mx := by simp only [Sig.mx, q, z, Option.mem_def.1 u]
      exact ⟨one u (m.key _ z), one u (by rw [mx, q]; exact (m.top _ z).imp_right (.imp_right fun s t => s (r t))), fun s t => by
        obtain ⟨_, t1, t2⟩ := m.shown s t; cases z.symm.trans t1; unfold Gots; rw [mx]; exact ⟨k, u, t2⟩⟩
    · obtain ⟨r1, r2⟩ := a.raw cx m src; rw [ca] at wk; obtain ⟨bl, d, s1, s2, s3, s4, -⟩ := hdr_true Λ cx.wi cx.own (r1 (by simpa using (Λ.C.work ..).symm.trans wk)) r2
      obtain ⟨t1, t2, t3, t4, t5⟩ := mv (m.top _ z).1 (m.top _ z).2.1; have ky := m.key _ z; rw [← tp] at s3; rw [← tm] at s4
      refine ⟨one u ⟨p ▸ ky.1, ⟨_, s1, s3.symm, trivial⟩, fun _ => ⟨t5.elim (by omega) fun t => t.1 ▸ (ky.2.2 t.2).1, _, s1, s3.symm, bl, rfl, s2⟩⟩, one u ⟨t1, t2, fun s _ => t4 s⟩, fun s t => ?_⟩
      obtain ⟨_, v1, v2, v3, d', v4, v5, v6⟩ := m.shown s t; cases z.symm.trans v1
      exact ⟨k, u, s4, fun y v => let ⟨d, y1, y2, y3⟩ := v3 y v; ⟨d, y1, y2, by omega⟩, d', v4, v5, Nat.le_trans v6 t3⟩
omit Λ
def Lit (w : World L.prog) (s : State (L.env g)) (k : E.K × View (L.env g).sys × Nat × Nat) : Prop := k ∈ s.sig.kv ∧ s.synced = true ∧ s.seen = 1000 * w.now ∧ k.2.2.1 ≠ 0 ∧ clock w.now s.ok ≤ k.2.2.2 + 900 ∧ k.2.1.young (clock w.now s.ok) = true
def Req.key : Req E → Prop | .shw .. | .press .. => False | _ => True
variable (U G) in
/-- x: the world's input, none at boot -/
inductive Fact (w : World L.prog) (e : HE L.prog) (x : Option (GIn L)) (h : Host L g) : GOut L → Prop
  | dull {y} : Dull y → Fact w e x h y
  | key {m r} : r.key → m < (L.env g).n → e.shown = none → (∀ k ∈ h.s.sig.kv, k.2.2.1 = 0) → (∀ y ∈ x, ∃ m q r, y = .rep m q r) → Fact w e x h (.ask m 0 (g.grp, r))
  | keep {r} : (∃ y ∈ e.g G, y.key w = some (N.many r)) → Fact w e x h (.keep r)
  | shw {i s j ag hd k d y z co} : x = some (.act i (.addr s j) ag hd) → Lit w h.s k → L.choice k.1 s j = some y → E.addr k.1 k.2.1.chain.length k.2.1.tip y co = some ((L.fn g).cdAcct d, z) →
      (g.me, d) ∈ h.s.cards → Fact w e x h (.ask g.me i (g.grp, .shw d z))
  | press {k p m d a rd} : Lit w h.s k → p ∈ h.s.sig.pl → (m, d) ∈ h.s.cards → (L.fn g).cdAcct d = E.acct p.2.2 → Fact w e x h (.ask m (L.unaid p.2.1) (g.grp, .press p.1 (E.req a k.1 p.2.2 rd d)))
  | send {k p s f l} : Lit w h.s k → p ∈ h.s.sig.pl → N.txid (N.tx f) = L.up (E.txid p.2.2) → Sgn U G w k.1 p.2.2 l → E.need k.1 p.2.2 ≤ l.length → Fact w e x h (.send s f)
  | job {k p d j y} : Lit w h.s k → p ∈ h.s.sig.pl → (p.2.1, d) ∈ h.via → Fact w e x h (.job d (j, y, E.txid p.2.2))
  | «show» {k} {l : List E.Q} : Lit w h.s k → (∀ p, p ∈ l.map (·.id) ↔ p ∈ h.s.sig.pl) → (∀ i p a b c d f, x ≠ some (.act i (.pay p a b c) d f)) → Fact w e x h (.show (L.up k.2.1.tip) (L.held k.1 (k.2.1.held.map (·.x))) (L.sent k.1 k.2.1.chain)
      ((l.map (·.aid)).eraseDups.map fun y => (L.unaid y, fate (E := E) k.2.1.mined l y)) (L.lines k.1 (k.2.1.held.map (·.x)) k.2.1.chain))
theorem Mic.lit (μ : Mic S U G w e b V c i b' V') {k V} (o : Op (TU S U g) c (step c b.s i).1.sig V k) : Lit w b'.s (k.k, k.v, k.time, k.got) := by
  have f := o.2.2.1; rw [← μ.sig] at o f; simp only [St.fresh, Bool.and_eq_true, decide_eq_true_eq, Sig.t, μ.now, Nat.mul_div_cancel_left _ (show 0 < 1000 by decide)] at f
  exact ⟨o.2.1, o.2.2.2.1, μ.seen, f.1.1, f.1.2, f.2⟩
/-- while something of weight is out, the step is no chain input, moves no tip and drops no waiver or card -/
theorem Mic.stay (μ : Mic S U G w e b V c i b' V') (a : Al h0 nw b x i hs sg) (o : h0.out = []) {y k} (u : y ∈ b.out) (n : ¬Dull y) (l : Lit w b.s k) :
    Lit w b'.s k ∧ b.s.sig.pl ⊆ b'.s.sig.pl ∧ b.s.cards ⊆ b'.s.cards ∧ i.chain = false := by
  obtain ⟨_, _, ok, _, sy, cs, fm, ⟨-, s1, s2⟩, s3, -⟩ := step_misc (c := c) (s := b.s) i; have mi := μ.em.2.1.misc.trans fm.1
  have ch : ¬i.chain = true := fun t => by
    cases i <;> cases t <;> cases a
    case blocks.refl.blocks z => subst z; simp [o] at u
    case feed.refl.feed => have t := ‹_ ∨ b.s.synced = false›; exact t.elim (fun z => n (z y u)) fun z => nomatch z.symm.trans l.2.1
    all_goals simp_all
  obtain ⟨_, p, -, ⟨rfl, -⟩ | q⟩ := μ.key a.no.1 k l.1; rotate_left; exact absurd q.1 ch
  have e1 : b'.s.ok = b.s.ok := (show _ = ok from congrArg (·.2.2.2.1) mi).trans (s3.elim (·.trans (μ.wk.2.1.resolve_right fun z => z.2 (l.2.2.1.trans μ.now.symm))) fun ⟨_, _, z⟩ => by subst z; cases a <;> simp_all)
  refine ⟨⟨p, (show _ = sy from congrArg (·.2.2.2.2.2.2) mi).trans (((s1.resolve_right (·.elim ch a.no.1)).trans ((congrArg Sig.synced μ.wk.1 :))).trans l.2.1), μ.seen, e1 ▸ l.2.2.2⟩, fun z t => ?_, ?_, by simpa using ch⟩
  · obtain ⟨q, t', rfl⟩ := mem_map.1 (wk_pl (c := c).1 ▸ t); exact μ.sig ▸ (μ.st.keeps (fun z => nomatch (μ.kv.symm.trans (kv_none.2 z)).symm.trans l.1) q t').resolve_right (ch ·.1)
  · rw [show b'.s.cards = cs from congrArg (·.2.2.2.2.2.1) mi, ← show (LedgerRules.ConsentProgram.wk c b.s).cards = b.s.cards from congrArg Sig.cards μ.wk.1]
    refine s2.resolve_right fun ⟨_, z⟩ => ?_; subst z; cases a; exact n (‹∀ o ∈ _, _› y u); simp_all; simp_all
theorem Mic.cold (μ : Mic S U G w e b V c i b' V') (z : b.s.sig.kv = none) : ∀ k ∈ b'.s.sig.kv, k.2.2.1 = 0 := fun k u => by
  rw [μ.sig] at u; obtain ⟨k0, t, rfl⟩ := Option.map_eq_some_iff.1 u; exact (μ.st.boot (kv_none.1 (μ.kv.trans z)) k0 t).1 ▸ rfl
theorem Mic.plan (μ : Mic S U G w e b V c i b' V') (a : Al h0 nw b x i hs sg) {y l co q} (u : .planned y l co q ∈ (step c b.s i).2) : ∃ i p a b c d f, x = .act i (.pay p a b c) d f := by
  rcases ((μ.st.outs _ u).resolve_left id).2.1 with ⟨_, rfl, -⟩ | ⟨_, -, rfl, -⟩ <;> cases a <;> simp_all
include Λ
theorem Mic.fact (cx : Cx U G w e h0 x co) (m : M S U G w e b V) (m' : M S U G w e b' V') (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V')
    (f : ∀ y ∈ b.out, Fact U G w e x b y) : ∀ y ∈ b'.out, Fact U G w e x b' y := fun y u => by
  obtain ⟨-, sm, l, eo, gn, -⟩ := μ.em; rcases mem_append.1 (eo ▸ u) with u | u
  · have st {k} := μ.stay (k := k) a cx.out u
    cases f y u with
    | dull d => exact .dull d | keep d => exact .keep d
    | key p q r s t =>
      refine .key p q r (fun k v => ?_) t; cases z : b.s.sig.kv; exact μ.cold z k v
      obtain ⟨_, v', -, ⟨rfl, -⟩ | ⟨ch, -⟩⟩ := μ.key a.no.1 _ z; cases v.symm.trans v'; exact s _ z
      obtain ⟨_, _, _, rfl⟩ := t _ rfl; cases i <;> cases ch <;> cases a <;> simp_all
    | shw p q r s t => exact .shw p (st id q).1 r s ((st id q).2.2.1 t)
    | press p q r s => exact .press (st id p).1 ((st id p).2.1 q) ((st id p).2.2.1 r) s
    | send p q r s t => exact .send (st id p).1 ((st id p).2.1 q) r s t
    | job p q r => exact .job (st id p).1 ((st id p).2.1 q) (sm.rest.2.1 ▸ r)
    | «show» p q r =>
      refine .show (st id p).1 (fun z => (q z).trans ⟨fun v => (st id p).2.1 v, fun v => ?_⟩) r
      refine (μ.st.news (fun z => nomatch (μ.kv.symm.trans (kv_none.2 z)).symm.trans p.1) z (μ.sig ▸ v)).elim (wk_pl.1 ▸ ·) fun ⟨_, _, _, t, _⟩ => ?_
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := μ.plan a t; exact absurd rfl (r _ _ _ _ _ _ _)
  obtain ⟨o, mo, gn⟩ := gn y u; have sp := μ.st.outs o mo
  have part {n r} (p : Req.key r) (q : n < (L.env g).n) (t : (LedgerRules.ConsentProgram.wk c b.s).found = true ∧ (LedgerRules.ConsentProgram.wk c b.s).en.ros = none ∧ ∃ m b x, i = .part m b x) : Fact U G w e x b' (.ask n 0 (g.grp, r)) := by
    have z : b.s.sig.kv = none := by
      cases z : b.s.sig.kv; rfl; obtain ⟨r, v, -⟩ := m.inv.sig.en.keys (m.found (μ.wk.2.2 ▸ t.1)) _ (Option.mem_map_of_mem _ z)
      exact nomatch (((congrArg (·.en.ros) μ.wk.1 :)).symm.trans t.2.1).symm.trans (m.inv.sig.en.ros r v)
    refine .key p q (by cases v : e.shown; rfl; obtain ⟨_, t, -⟩ := m.shown _ v; simp [z] at t) (μ.cold z) fun _ v => ?_
    cases v; obtain ⟨_, _, _, rfl⟩ := t.2.2; cases a; exact ⟨_, _, _, rfl⟩; simp_all
  cases gn with
  | dull d => exact .dull d
  | ones => exact absurd (sp.resolve_left id) a.no.2
  | leaf => exact absurd (sp.resolve_left id).2 a.no.2
  | share => exact part trivial (sp.resolve_left id).1 (sp.resolve_left id).2
  | enrol => exact part trivial (sp.resolve_left id).1 ((sp.resolve_left id).2.2.resolve_left a.no.2)
  | serv z => exact nomatch (Λ.X.serv _).symm.trans z
  | job p q => obtain ⟨k, _, _, _, op, -⟩ := sp.resolve_right id; exact .job (μ.lit op) p.1 (look q)
  | pack =>
    obtain ⟨k, _, _, _, op, -, ac, is, -, -, -, -, -, -, _, _, _, _, _, -, pv, nd, fi⟩ := pack_spec (TU_truth Λ) (sp.resolve_right id)
    exact .send (μ.lit op) (μ.sig ▸ ac.1) (Λ.P.form pv is) fi.2 nd
  | press p =>
    obtain ⟨k, q, d, rd, op, hq, er, -, -, -, md, ac, rfl⟩ := sp.resolve_right id; cases m'.inv.sig.fn _ (μ.sig ▸ hq.1.1) _ p er
    exact .press (μ.lit op) p (μ.sig ▸ md : _ ∈ b'.s.sig.cards) ac
  | shw =>
    obtain ⟨t, rfl, k, z, rfl, op, md, ad⟩ := sp.resolve_left id; cases a; simp_all; rotate_left; simp_all
    have ck := ‹b.s.core = some _›; have ch := ‹L.choice _ _ _ = _›; have id := ‹b.id = _›; have : k.k = St.k _ := congrArg (·.1) (Option.some.inj (op.2.1.symm.trans (μ.kv.trans (kv_mem ck))))
    rw [sm.rest.2.2.1.trans id]; exact .shw rfl (μ.lit (t ▸ op)) (this ▸ ch) ad ((μ.sig.trans t) ▸ md : _ ∈ b'.s.sig.cards)
  | keep =>
    obtain ⟨n, cs, q, -⟩ := sp.resolve_left id; obtain ⟨k, ck⟩ := Option.isSome_iff_exists.1 cs; have ky := (m'.keys Λ cx.wi cx.own (μ.sig ▸ kv_mem ck)).2
    cases z : e.g G; (have := cx.own.cfg; simp only [HE.cfg, z] at this; subst this; exact absurd rfl n)
    exact .keep ⟨_, z, ky _ z _ ((congrArg (·.en.file) μ.sig).trans q)⟩
  | bal p =>
    obtain ⟨q, r⟩ := sp.resolve_right id; obtain ⟨k, op, rfl⟩ := r _ rfl; have lt := μ.lit op; cases lt.1.symm.trans p
    refine .show lt (by rw [q, μ.sig]; exact fun _ => .rfl) fun _ _ _ _ _ _ _ z => ?_; cases z; have mo := (step_out mo).resolve_right nofun
    cases a
    case lost => simpa using dull (c := c) (.inl ⟨_, rfl⟩) _ mo
    case doubt => simpa using dull (.inr (.inr ⟨_, rfl⟩)) _ mo
    case plain => have t := ‹(∀ _, _ ≠ _) ∧ _›; exact t.2.1 _ _ _ _ _ _ _ rfl
    case word => have t := ‹_ = User.pay _ ∨ _›; exact word_nb (t.imp (⟨_, ·⟩) fun ⟨_, _, _, t⟩ => ⟨_, t⟩) _ mo
    all_goals simp_all
/-- One step of the world, with any further invariant Q of the program steps -/
theorem pstep {Q : Host L g → List E.I → Prop} (cx : Cx U G w e h0 x co) (m : M S U G w e h0 V) (ini : ∀ b : Host L g, b.s = h0.s → b.fs = h0.fs → (∀ y ∈ b.out, Dull y) → Q b V)
    (run : ∀ {b V i hs sg pf c b' V'}, M S U G w e b V → (∀ y ∈ b.out, Fact U G w e x b y) → Q b V → Al h0 (1000 * w.now) b x i hs sg → c = LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf) →
      Mic S U G w e b V c i b' V' → M S U G w e b' V' → Q b' V') : let h := h0.step (1000 * w.now) co x; ∃ V, M S U G w e h V ∧ (∀ y ∈ h.out, Fact U G w e x h y) ∧ Q h V := by
  have i0 (b : Host L g) (p : b.s = h0.s) (q : b.fs = h0.fs) (r : ∀ y ∈ b.out, Dull y) (s : b.hs ⊆ e.heard) (t) : ∃ V, (M S U G w e b V ∧ (∀ y ∈ b.out, Fact U G w e x b y) ∧ Q b V) ∧ ∀ k ∈ h0.s.core, ∃ y ∈ b.s.sig.kv, y.1 = k.k :=
    ⟨V, ⟨⟨p ▸ m.inv, p ▸ q ▸ m.nil, q ▸ m.fs, p ▸ m.key, s, p ▸ m.seen, p ▸ m.ok, p ▸ m.top, p ▸ m.found, p ▸ m.shown, p ▸ m.cd, t⟩, fun y u => .dull (r y u), ini b p q r⟩, fun _ u => ⟨_, p ▸ kv_mem u, rfl⟩⟩
  refine (step_ind (Q := fun b => ∃ V, (M S U G w e b V ∧ (∀ y ∈ b.out, Fact U G w e x b y) ∧ Q b V) ∧ ∀ k ∈ h0.s.core, ∃ y ∈ b.s.sig.kv, y.1 = k.k) cx.out (i0 _ rfl rfl (by simp [cx.out]) m.hs m.via)
    (fun b p q r s t => i0 b p q r (fun y u => (s y u).elim (m.hs ·) fun ⟨_, _, _, _, z, v⟩ => (cx.net z).2 v) fun y u => (t y u).elim (m.via y) fun ⟨_, _, _, _, _, _, z, v⟩ => ⟨_, _, _, _, cx.act z, v⟩)
    (fun b i hs sg pf ⟨V, ⟨p, q, r⟩, s⟩ a => ?_) fun b j ⟨V, ⟨p, _⟩, s⟩ a z u => ?_).imp fun _ => (·.1)
  · obtain ⟨V', μ⟩ := mic Λ cx p s a pf; have m' := μ.m Λ cx p a rfl
    exact ⟨V', ⟨m', μ.fact Λ cx p m' a q, run p q r a rfl μ m'⟩, fun k u => let ⟨y, v, t⟩ := s k u; let ⟨z, v', t', _⟩ := μ.key a.no.1 y v; ⟨z, v', t'.trans t⟩⟩
  · obtain ⟨V', μ⟩ := mic Λ cx p s a.1 []; obtain ⟨k, ck⟩ := a.2; obtain ⟨y, v, -⟩ := s k ck
    exact (μ.st.news (fun z => nomatch (μ.kv.symm.trans (kv_none.2 z)).symm.trans v) z (μ.sig ▸ u)).elim (wk_pl.1 ▸ ·) fun ⟨_, _, _, t, _⟩ => by
      rcases ((μ.st.outs _ t).resolve_left id).2.1 with ⟨_, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩
end LedgerRules.ConsentProgram
