import WalletProgram.PickFunction
import WalletProgram.FileRetention
import WalletProgram.OnceGame
/-! QUIET, equal picks: the host's side. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre Hon)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
structure LawPk : Prop where
  key : ∀ g x i l n, (L.fn g).key x i l n ≠ none      -- no coin in the order
  act : ∀ {k i y ln lg v x}, L.act k i y ln lg v = some x → E.again x = false ∧ ∃ z ∈ S.ks k, N.avk z = y.src
  lab : ∀ {p p' q q' l l' a t t' n n' y y'}, Drew U G p q (.enrol l a t n) y → Drew U G p' q' (.enrol l' a t' n') y' → l = l'
  /-- a mined plan's inputs are not held -/
  spent : ∀ {g k c p}, U.host g k → (∀ z ∈ S.ks k, Hon U G z) → U.ch c → Born S g k c → U.plan k p → FndA L S U k p → L.up (E.txid p) ∈ mined c →
    ∀ e ∈ (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).held, E.nid e.x ∉ E.ins p
def Pkd (w : World L.prog) {g} (h : Host L g) (k : E.K × View (L.env g).sys × Nat × Nat) (p : Fi E) : Prop := ∃ i y ln lg v x pf, w.acts[i]? = some (.pay y ln lg v) ∧ p.2.1 = L.aid i ∧ L.act k.1 i y ln lg v.isSome = some x ∧
  (∀ f ∈ h.s.sig.pl, f ≠ p → ∃ y ∈ h.s.sig.pl, y ≠ p ∧ y.2.1 = f.2.1 ∧ Alive y.2.2 (k.2.1.chain.length - E.fin)) ∧
  ((∀ f ∈ h.s.sig.pl, f ≠ p → f.2.1 ≠ p.2.1 ∧ ∀ e ∈ k.2.1.held, E.nid e.x ∉ E.ins f.2.2) → (E.ins p.2.2).Perm ((pkView (E := L.env g) k.2.1 x (E.parked (L.ora h.e [] [] pf) k.1 k.2.1.chain)).map E.nid))
def QP (w : World L.prog) (e : HE L.prog) {g} (h : Host L g) : Prop := ∀ k ∈ h.s.sig.kv, ∀ p ∈ h.s.sig.pl, Old w e p ∨ Pkd w h k p
variable {S U G} (Λ : Laws L S U G) (Ρ : LawPk S U G) {A : Prop} {w v : World L.prog} {V V' : List E.I} {g : Cfg N} {e e' : HE L.prog} {h0 b b' : Host L g} {x co i hs sg pf c}
theorem QP.to (a : Le w v) (s : e'.st = e.st) (m : e'.mix = e.mix) (k : e.know ⊆ e'.know) (h : QP w e e.st.2) : QP v e' e'.st.2 := by
  rw [s]; exact fun y u p t => (h y u p t).imp (.to a m k) fun ⟨i, y, a1, a2, a3, x, z, p, r⟩ => ⟨i, y, a1, a2, a3, x, z, a.act p, r⟩
include Λ Ρ
theorem QP.run (cx : Cx U G w e h0 x co) (n0 : ∀ j y ag hd, x = .act j y ag hd → h0.s.sig.kv ≠ none) (m : M S U G w e b V) (a : Al h0 (1000 * w.now) b x i hs sg) (ec : c = LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf))
    (eb : b' = b.run (1000 * w.now) co (L.ora · hs sg pf) i) (μ : Mic S U G w e b V c i b' V') (h : QO S U A w e h0 x b V) (h' : QO S U A w e h0 x b' V') (kp : Kp b) : QP w e b' := fun k u p t => by
  obtain ⟨⟨_, _, _, _, _, _, _, rfl, ⟨o, o1, o2⟩, p, p1, p2⟩, -⟩ | ⟨old, D⟩ := h.pl
  · cases a with
    | lost d => exact absurd (d o o1) o2
    | word _ _ _ d => exact d.elim (fun d => absurd (d o o1) o2) fun d => absurd p2 (d p p1)
    | doubt d => obtain ⟨q, u, rfl⟩ := mem_map.1 p1; exact absurd p2 (d q u)
    | feed _ d => simp at d
    | plain d => exact absurd rfl (d.2.1 _ _ _ _ _ _ _)
  obtain ⟨⟨j, y, ln, lg, v, ag, hd, rfl, -⟩, -⟩ | ⟨o, -⟩ := h'.pl; rotate_left; exact .inl (o k u p t)
  have d1 := (D _ _ _ _ _ _ _ rfl).1; obtain ⟨k0, z⟩ := Option.ne_none_iff_exists'.1 (d1 ▸ n0 _ _ _ _ rfl); have nn : (wk c b.s).core ≠ none := fun t => nomatch (kv_none.2 t).symm.trans (μ.kv.trans z)
  by_cases n2 : p ∈ b.s.sig.pl; exact .inl (old _ z p n2)
  obtain ⟨y0, ins, q, t1, rfl, -⟩ := (μ.st.news nn p (μ.sig ▸ t)).resolve_left (n2 <| wk_pl.1 ▸ ·)
  obtain ⟨_, u', -, ⟨rfl, -⟩ | mv⟩ := μ.key a.no.1 k0 z; rotate_left; exact absurd rfl (a.chain mv.1 _ _ _ _)
  cases u.symm.trans u'
  have up : b.s.sig.pl ⊆ b'.s.sig.pl := fun p s => by obtain ⟨q, s', rfl⟩ := wk_mem (c := c) s; exact μ.sig ▸ (μ.st.keeps nn q s').resolve_right fun s => a.chain s.1 _ _ _ _ rfl
  obtain ⟨-, sy, -, k1, op, pl⟩ := (μ.st.outs _ t1).resolve_left id; cases op.2.1.symm.trans (μ.kv.trans z); have is := Mic.is Λ cx m a d1 z sy
  obtain ⟨M, -, bd, ai, -⟩ := plan_spec (TU_truth Λ) op.1 pl; have ax := (Λ.P.aid is).1
  obtain ⟨_, lo, sb, lw⟩ := step_beat (c := c) (s := b.s) (i := i); have so := congrArg (·.2) sb; dsimp only at so; clear sb
  cases a with
  | @word _ _ _ _ _ _ _ k2 x1 u0 ck ac s =>
    have e2 : k2.k = k1.k := congrArg (·.1) (Option.some.inj ((kv_mem ck).symm.trans (d1.symm.trans z))); rw [e2] at ac; have s' : (∃ x, u0 = .pay x) ∨ ∃ j, u0 = .go .redo j := s.imp (⟨_, ·⟩) fun ⟨_, _, _, t⟩ => ⟨_, t⟩
    have t2 := (mem_append.1 (so ▸ t1)).resolve_right (lw _)
    have sh : ∀ o ∈ (step c b.s (.user u0)).2, o.low ∨ o = .planned y0 ins c.co q ∨ ∃ m r z, o = .press m q.rid r z := by
      rw [so]
      rcases word_outO s' with (v | ⟨_, _, _, _, -, v⟩) | ⟨v, -⟩; exact (v _ t2).elim; rotate_left; exact absurd t2 (v _ _ _ _)
      rcases v _ t2 with s | s | ⟨_, _, _, s⟩ <;> cases s; exact fun o s => (mem_append.1 s).elim (v o) fun s => .inl (lw o s)
    have ee : b'.e = b.e := by subst eb ec; exact emits_e _ sh
    refine .inr ⟨j, y, ln, lg, v, x1, pf, cx.act rfl, ai.trans ax, ac, fun f s n => ?_, fun cl => ?_⟩
    · obtain ⟨y, y1, y2⟩ := kp _ z (op.view (TU_truth Λ)).choose_spec.2.2.1 f ((μ.st.news nn f (μ.sig ▸ s)).elim (wk_pl.1 ▸ ·) fun ⟨_, _, _, s1, s2, _⟩ => by rcases sh _ s1 with s | s | ⟨_, _, _, s⟩ <;> cases s; exact absurd s2 n)
      exact ⟨y, up y1, fun r => n2 (r ▸ y1), y2⟩
    have cl (f) (s : f ∈ (wk c b.s).pend) := cl _ (up (mem_wk s)) fun r => n2 (r ▸ mem_wk s)
    have : y0 = x1 := by
      rcases s with rfl | ⟨f, f1, f2, -⟩; rotate_left; (obtain ⟨f', f3, f4⟩ := wk_mem (c := c) (mem_map_of_mem f1); exact absurd ((congrArg (·.2.1) f4).trans (f2.trans (ai.trans ax).symm)) (cl f' f3).1)
      rcases sy with ⟨_, ⟨⟩, rfl | ⟨f, f1, f2, -⟩⟩ | ⟨_, _, ⟨⟩, -⟩; rfl; exact absurd (f2.trans ((Λ.P.aid (.act ac)).1.trans (ai.trans ax).symm)) (cl f f1).1
    subst this; obtain ⟨k3, on, _, t3⟩ := word_pay s' t2; obtain ⟨rfl, pp⟩ := pay_pick t3
    have e3 := Option.some.inj ((kv_mem (Option.filter_eq_some_iff.1 on).1).symm.trans op.2.1); simp only [Prod.mk.injEq] at e3; rw [e3.1, e3.2.1] at pp
    have := pp (Ρ.key g _) (Ρ.act ac).1 fun f s => ⟨ai ▸ (cl f s).1, fun e t => by simpa [meets] using (cl f s).2 e t⟩
    rw [ee]; subst ec; exact this ▸ (Λ.P.ins bd).1
  | _ => rcases sy with ⟨_, s, -⟩ | ⟨_, -, s, -⟩ <;> simp_all
theorem QP.step {h b : HushGames.Host L.prog} {x co} (j : J S U G w h.e V) (k : KO S U A w h.e []) (kp : Kp h.st.2) (pre : Pre G w h x) (bk : Book G w h x b) : let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x; QP w b.e t ∧ Kp t := fun cx m => by
  have od {p} (o : Old w h.e p) : Old w b.e p := by unfold Old; rw [bk.e]; exact o
  have ol (y u z s) := od ((k.pl y u z s).resolve_right fun ⟨⟨_, r, _⟩, _⟩ => nomatch r)
  have n0 : ∀ j y ag hd, x = .act j y ag hd → h.st.2.s.sig.kv ≠ none := by
    rintro _ _ _ _ rfl n; obtain ⟨s, u⟩ := Option.isSome_iff_exists.1 pre.2.2.1; obtain ⟨k0, u, -⟩ := j.m.shown s u; exact nomatch n.symm.trans u
  obtain ⟨V', -, -, q⟩ := pstep' Λ (Q := fun t V => QO S U False w b.e _ x t V ∧ QP w b.e t ∧ Kp t) cx m
    (fun t p q d => ⟨⟨by rw [p, q]; exact k.fa, by rw [p, q]; exact fun n f u y s => od (k.fs n f u y s), .inr ⟨by rw [p]; exact ol, by
      rintro i _ _ _ _ _ _ rfl; exact ⟨p ▸ rfl, d, p ▸ fun _ => id, nofun, .inl (p ▸ k.sure)⟩⟩⟩, fun y u z s => .inl (ol y (p ▸ u) z (p ▸ s)), by unfold Kp; rw [p]; exact kp⟩)
    fun m1 _ q a ec eb μ m2 => have q' := q.1.mic Λ cx (by
      rintro _ _ _ _ _ _ _ rfl; refine ⟨⟨_, bk.armed⟩, n0 _ _ _ _ rfl, fun k0 u d d1 d2 => ?_⟩
      have := pre.2.2.2; rwa [tip_kv (s := h.st) u, ← d2, HushGames.chain_eq Λ.uq cx.wi.ch d1] at this) m.inv.sig.fn m1 m2 a μ
    ⟨q', QP.run Λ Ρ cx n0 m1 a ec eb μ q.1 q' q.2.2, q.2.2.run Λ m1 a μ⟩
  exact q.2
/-- QP on top of a plug that keeps KO -/
def plugP (p : Plug S U G) (ko : ∀ {w e V}, p.R w e V → KO S U A w e []) : Plug S U G := { p with
  K := fun w e V l => (p.K w e V l ∧ QP w e e.st.2) ∧ Kp e.st.2
  R := fun w e V => p.R w e V ∧ Kp e.st.2
  rle := fun a b c => .imp_left (p.rle a b c)
  disk := fun j r => p.disk j r.1
  eqv := fun a => ⟨(p.eqv a).1, .imp_left (.imp (p.eqv a).2 (.to a.le rfl rfl fun _ => id))⟩
  boot := fun a1 a2 a3 n a5 a6 a7 a8 f o h x y => ⟨⟨p.boot a1 a2 a3 n a5 a6 a7 a8 f o (h.imp_right fun ⟨s, V, a, b, c⟩ => ⟨s, V, a, b.1, c⟩) x y, fun _ u => nomatch (kv_none.2 n).symm.trans u⟩, fun _ u => nomatch (kv_none.2 n).symm.trans u⟩
  step := fun a1 a2 a3 a4 j r a7 a8 cx m => let ⟨V, a, b, c⟩ := p.step a1 a2 a3 a4 j r.1 a7 a8 cx m; have q := QP.step Λ Ρ j (ko r.1) r.2 a7 a8 cx m; ⟨V, a, b, fun x y => ⟨⟨c x y, q.1⟩, q.2⟩⟩
  emit := fun {_ w i co h _ _ y _} a l f c g k => let ⟨x, z⟩ := p.emit a l f c g k.1.1; ⟨x, fun t u => by
    obtain ⟨_, p, q, -⟩ := ((HushGames.emit_ef a.at' _).1.get a.at').1; cases p.symm.trans u; refine ⟨⟨z t u, QP.to (e := h.e) (HushGames.emit_fm ..).le (congrArg HE.st q :) (congrArg HE.mix q :) (show h.ln.know ⊆ t.ln.know from ?_) k.1.2⟩, by rw [show t.e.st = _ from (congrArg HE.st q :)]; exact k.2⟩
    by_cases n : ∀ m j q, y ≠ .ask m j q; exact (HushGames.emit_once a.at' n).2.2 t u ▸ fun _ => id
    simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n; unfold HushGames.emit at u; rw [a.at'] at u; exact ((HushGames.ask_once a.at').2.2 t u).1⟩
  done := fun k => ⟨p.done k.1.1, k.2⟩ }
end LedgerRules.ConsentProgram
