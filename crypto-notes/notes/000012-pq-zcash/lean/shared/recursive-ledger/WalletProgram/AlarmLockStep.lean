import WalletProgram.OnceGame
import WalletProgram.AlarmLockFlags
import WalletProgram.AlarmRings
/-! LIVE, lock clause: the program's step. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre Sup Two)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) {w v : World L.prog} {V V' : List E.I} {g : Cfg N} {e e' : HE L.prog} {h0 b b' : Host L g} {x co i hs sg c}
def Mem (s : State E) (p : Fi E) : Prop := ¬All (fun q _ _ => q ≠ p) s
theorem All.and {P Q} {s : State E} (a : All P s) (b : All Q s) : All (fun p x y => P p x y ∧ Q p x y) s := ⟨fun q u => ⟨a.1 q u, b.1 q u⟩, fun n k d u q v => ⟨a.2 n k d u q v, b.2 n k d u q v⟩⟩
theorem All.mem (s : State E) : All (fun p _ _ => Mem s p) s := ⟨fun q u a => a.1 q u rfl, fun n k d u q v a => a.2 n k d u q v rfl⟩
theorem All.at {P} {s : State E} (a : All P s) {p} (m : Mem s p) : ∃ x y, P p x y := Classical.byContradiction fun n => m (a.mono fun _ x y t e => n ⟨x, y, e ▸ t⟩)
theorem Mem.pl {s : State E} {p} (m : p ∈ s.sig.pl) : Mem s p := let ⟨q, u, e⟩ := mem_map.1 m; fun a => a.1 q u e
theorem Mem.pl' {s : State E} {p} (m : Mem s p) (k : s.core ≠ none) : p ∈ s.sig.pl := Classical.byContradiction fun n => m ⟨fun q u e => n (e ▸ mem_map_of_mem u), (absurd · k)⟩
def Shr (p q : Fi E) : Prop := ∃ j ∈ E.ins p.2.2, j ∈ E.ins q.2.2
/-- why a file may be stopped; Rf below: a refused request that names file j -/
def Stp (w : World L.prog) (e : HE L.prog) (p : Fi E) : Prop := (L.nm p).1 ∈ e.stop ∨ Sup w e.know (L.nm p) ((E.ins p.2.2).map L.up) ∨ Two w (L.nm p).1
def Rf (w : World L.prog) (j : E.I) : Prop := ∃ t ∈ w.recs, t.ans = some none ∧ ∃ r y, t.q = (r, .press j y)
def Fl (w : World L.prog) (e : HE L.prog) (Pn : Fi E → Prop) (p : Fi E) (a b : Bool) : Prop := (a = true → Stp w e p ∨ Pn p) ∧ (b = true → Rf w p.1)
theorem Fl.mo {Pn} {Q : Fi E → Prop} : Mono (E := L.env g) fun p a b => Fl w e Pn p a b ∧ Q p := fun _ _ _ t => ⟨⟨⟨nofun, t.1.2⟩, t.2⟩, ⟨t.1.1, nofun⟩, t.2⟩
def Ns (b : Host L g) : GOut L → Prop
  | .ask _ _ (_, .press r _) => ∃ k ∈ b.s.sig.kv, ∃ p ∈ b.s.sig.pl, p.1 = r ∧ (r, false) ∈ b.s.sig.st ∧ Alive p.2.2 k.2.1.chain.length
  | .send _ f => ∃ p ∈ b.s.sig.pl, (p.1, false) ∈ b.s.sig.st ∧ N.txid (N.tx f) = L.up (E.txid p.2.2) | _ => True
/-- Nk: new in this step -/
structure QV (A : Prop) (w : World L.prog) (e : HE L.prog) (Nk : Fi E → Prop) (s : State (L.env g)) : Prop where
  fl : All (E := L.env g) (fun p x y => Fl w e (fun p => ∃ n ∈ s.sig.pl, Nk n ∧ n ≠ p ∧ (p.2.1 = n.2.1 ∨ Shr (E := E) p n)) p x y) s
  ds : ∀ p q, Mem s p → Mem s q → E.txid p.2.2 = E.txid q.2.2 → p = q
  lk : ∀ k ∈ s.sig.kv, ∀ p ∈ s.sig.pl, L.nm p ∈ e.know ∨ (A → ∀ y ∈ e.know, y.1 ≠ (L.nm p).1) ∧ ∀ f : E.Q, f.id ∈ s.sig.pl → f.aid ≠ p.2.1 → Shr f.id p → k.2.1.void f = true ∨ Stp w e f.id ∨ Rf w f.rid
  fk : A → Fun e.know
def KV (A : Prop) (w : World L.prog) (e : HE L.prog) (l : List (GOut L)) : Prop := (e.mix = false → QV A w e (L.nm · ∉ e.know) e.st.2.s) ∧ ∀ y ∈ l, Ns e.st.2 y
/-- the pick takes no input of a file that is not loose -/
def Lock (E : Env) : Prop := ∀ (c : Ctx E) s k x n, (askOf c s k x).ok n = true → ∀ q ∈ s.pend, q.aid ≠ E.aid x → E.nid n.x ∈ E.ins q.plan → k.v.void q = true ∨ q.stop = true ∨ q.nay = true
theorem lock_ok : Lock E := fun c s k x n o q m a u => by
  simp only [askOf, Bool.and_eq_true, all_eq_true] at o; have := o.2 q m; simp only [a, meets, decide_false, Bool.false_or, Bool.or_eq_true, loose, all_eq_true] at this
  refine (this.resolve_right (by simpa using u)).elim (fun t => ?_) .inl; have := t q m; simp only [View.lapsed, Bool.or_eq_true, Bool.and_eq_true] at this; grind
theorem alive' {v : View (L.env g).sys} {q : E.Q} (n : v.void q = false) : Alive q.plan v.chain.length := by
  simp only [View.void, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at n; exact ⟨by have := n.1.2; omega, n.2⟩
theorem Ns.dull {y} (d : Dull y) : Ns b y := by cases y <;> first | trivial | exact d.elim
theorem Mic.all {P} (μ : Mic S U G w e b V c i b' V') (mo : Mono P) (a : All (E := L.env g) P (step c b.s i).1) : All (E := L.env g) P b'.s := by obtain ⟨_, _, _, t⟩ := μ.eq; rw [t]; exact All.emits (E := E) (L := L) mo _ (h := { b with s := (step c b.s i).1 }) a
def Pay? (x : GIn L) : Prop := ∃ j y a c d ag hd, x = .act j (.pay y a c d) ag hd
include Λ
theorem Mic.ns (o : h0.out = []) (m : M S U G w e b V) (m' : M S U G w e b' V') (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V') (f : ∀ y ∈ b.out, Fact U G w e x b y)
    (d : Pay? x ∨ (∃ j, x = .drop j) → ∀ y ∈ b.out, Dull y) (n : ∀ y ∈ b.out, Ns b y) : ∀ y ∈ b'.out, Ns b' y := fun y u => by
  obtain ⟨-, sm, l, eo, gn, -⟩ := μ.em; rcases mem_append.1 (eo ▸ u) with u | u
  · by_cases dy : Dull y; exact .dull dy
    have st {k p} (lt : Lit w b.s k) (t : p ∈ b.s.sig.pl) (s : (p.1, false) ∈ b.s.sig.st) : k ∈ b'.s.sig.kv ∧ p ∈ b'.s.sig.pl ∧ (p.1, false) ∈ b'.s.sig.st := by
      obtain ⟨s1, s2, -⟩ := μ.stay a o u dy lt; refine ⟨s1.1, s2 t, ?_⟩; obtain ⟨q, q1, rfl⟩ := mem_map.1 (s2 t)
      have mo : Mono (E := L.env g) fun p a _ => p.1 = q.rid → a = false := fun _ _ _ t => ⟨fun _ => rfl, t⟩
      refine mem_map.2 ⟨q, q1, Prod.ext rfl ((μ.all mo (All.step mo ⟨fun z t r => congrArg (·.2) (m.inv.sig.fs _ (mem_map_of_mem t) _ s r), fun t => nomatch (kv_none.2 t).symm.trans lt.1⟩ ?_ (fun _ _ _ _ _ _ _ _ => id) ?_)).1 q q1 rfl)⟩
      · rintro _ rfl; cases a; exact absurd (d (.inl ⟨_, _, _, _, _, _, _, rfl⟩) y u) dy; exact absurd (d (.inr ⟨_, rfl⟩) y u) dy; simp_all
      · cases a <;> first | exact id | exact absurd (d (.inl ⟨_, _, _, _, _, _, _, rfl⟩) y u) dy | skip
        rename_i t; rcases t with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact id
    have n := n y u; cases f y u with
    | dull t => exact absurd t dy
    | @key _ r p => cases r <;> first | trivial | exact p.elim
    | press lt => obtain ⟨k, k1, p, p1, p2, p3, p4⟩ := n; cases lt.1.symm.trans k1; rw [← p2] at p3 ⊢; exact have := st lt p1 p3; ⟨_, this.1, p, this.2.1, rfl, this.2.2, p4⟩
    | send lt => obtain ⟨p, p1, p2, p3⟩ := n; exact have := st lt p1 p2; ⟨p, this.2.1, this.2.2, p3⟩
    | _ => trivial
  obtain ⟨o, mo, gn⟩ := gn y u; have sp := μ.st.outs o mo
  cases gn with
  | dull d => exact .dull d
  | pack =>
    obtain ⟨k, _, _, _, op, -, ac, is, -, -, -, -, -, -, _, _, _, _, _, -, pv, nd, fi⟩ := pack_spec (TU_truth Λ) (sp.resolve_right id)
    exact ⟨_, μ.sig ▸ ac.1, μ.sig ▸ ac.2.1, Λ.P.form pv is⟩
  | press p =>
    obtain ⟨k, q, d, rd, op, hq, er, s, -, du, -⟩ := sp.resolve_right id
    exact ⟨_, (μ.lit op).1, q.id, μ.sig ▸ hq.1.1, er, by rw [μ.sig, ← er, ← s]; exact hq.1.2, alive' ((Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.1 du).2)⟩
  | _ => trivial
omit Λ in
def Nn (h0 : Host L g) (n : Fi E) : Prop := (∀ p ∈ h0.s.sig.pl, E.txid p.2.2 ≠ E.txid n.2.2) ∧ ∀ k ∈ h0.s.sig.kv, k.2.1.ids.size = h0.s.sig.mx ∧ ∃ q : E.Q, q.id = n ∧ k.2.1.void q = false
theorem QV.mic {A} (cx : Cx U G w e h0 x co) (fz : A → ∀ j a g hd, x = .act j a g hd → ∀ y ∈ e.know, y.1 ≠ j) (m : M S U G w e b V) (a : Al h0 (1000 * w.now) b x i hs sg) (μ : Mic S U G w e b V c i b' V') (px : Pay? x) {k} (z : k ∈ b.s.sig.kv) (kv : b.s.sig.kv = h0.s.sig.kv) (tp : b.s.sig.top = h0.s.sig.top)
    (p1 : b.s.sig.pl ⊆ h0.s.sig.pl) (p2 : h0.s.sig.pl ⊆ b.s.sig.pl) : (b'.s.sig.kv = h0.s.sig.kv ∧ b'.s.sig.top = h0.s.sig.top) ∧ h0.s.sig.pl ⊆ b'.s.sig.pl ∧ ((∀ p ∈ b.s.sig.pl, L.nm p ∈ e.know) → QV A w e (Nn h0) b.s → QV A w e (Nn h0) b'.s) := by
  obtain ⟨j, y, a1, a2, a3, ag, hd, rfl⟩ := px; have nn : (wk c b.s).core ≠ none := fun t => nomatch (kv_none.2 t).symm.trans (μ.kv.trans z)
  obtain ⟨k', u, -, mv⟩ := μ.key a.no.1 k z; obtain ⟨rfl, t0, -⟩ := mv.resolve_right fun s => a.chain s.1 _ _ _ _ rfl
  have up : b.s.sig.pl ⊆ b'.s.sig.pl := fun p s => by obtain ⟨q, s', rfl⟩ := wk_mem (c := c) s; exact μ.sig ▸ (μ.st.keeps nn q s').resolve_right fun s => a.chain s.1 _ _ _ _ rfl
  refine ⟨⟨u.trans (z.symm.trans kv), t0.trans tp⟩, p2.trans up, fun kn q => ?_⟩; have n0 : b.s.core ≠ none := fun t => nomatch (kv_none.2 t).symm.trans z
  have a0 : All (E := L.env g) (fun p x y => Fl w e (fun _ => False) p x y ∧ p ∈ b.s.sig.pl) b.s := (q.fl.and (All.mem _)).mono fun p x y t => ⟨⟨fun s => (t.1.1 s).imp_right fun ⟨n, n1, n2, _⟩ => n2.1 n (p1 n1) rfl, t.1.2⟩, t.2.pl' n0⟩
  have same (t : All (E := L.env g) (fun p x y => Fl w e (fun _ => False) p x y ∧ p ∈ b.s.sig.pl) (step c b.s i).1) : QV A w e (Nn h0) b'.s := have t := μ.all Fl.mo t
    have r {p} (s : Mem b'.s p) : p ∈ b.s.sig.pl := let ⟨_, _, s⟩ := t.at s; s.2
    ⟨t.mono fun _ _ _ s => ⟨fun o => .inl ((s.1.1 o).resolve_right id), s.1.2⟩, fun _ _ s o => q.ds _ _ (.pl (r s)) (.pl (r o)), fun _ _ p s => .inl (kn p (r (.pl s))), q.fk⟩
  by_cases wd : i.word; rotate_left
  · refine same (a0.step Fl.mo ?_ ?_ wd)
    · rintro _ rfl; cases a <;> simp_all
    · rintro _ _ rfl; cases a; have t := ‹(∀ _, _ ≠ _) ∧ _›; exact absurd rfl (t.2.1 _ _ _ _ _ _ _)
  obtain ⟨t, rfl, s⟩ : ∃ u, i = .user u ∧ ((∃ x, u = .pay x) ∨ ∃ j, u = .go .redo j) := by
    cases a <;> first | exact wd.elim | skip
    · have s := ‹_ = User.pay _ ∨ _›; exact ⟨_, rfl, s.imp (⟨_, ·⟩) fun ⟨_, _, _, t⟩ => ⟨_, t⟩⟩
    · have d := ‹(∀ _, _ ≠ _) ∧ _›; exact absurd rfl (d.2.1 _ _ _ _ _ _ _)
  obtain ⟨_, lo, sb, lw⟩ := step_beat (c := c) (s := b.s) (i := .user t); have aw := a0.wk (c := c)
  rcases aw.word (c := c) Fl.mo s with r | ⟨f, f1, r⟩ | ⟨x0, ins, n, n1, n4, n2, r⟩
  · exact same (sb ▸ r)
  · refine same (sb ▸ r.mono fun p x y o => o.elim id fun ⟨o, o1, o2⟩ => ⟨⟨fun _ => .inl (.inr (.inl (.inl ⟨(L.nm f.id).2, fun s => o2 ?_, by have := kn _ (mem_wk f1); unfold Link.nm at this ⊢; rwa [o1]⟩))), o.1.2⟩, o.2⟩)
    exact congrArg Prod.fst (q.ds _ _ (.pl o.2) (.pl (mem_wk f1)) (up_inj Λ s).symm)
  have t1 : .planned x0 ins c.co n ∈ (step c b.s (.user t)).2 := sb ▸ mem_append_left _ n1
  obtain ⟨-, -, -, k1, op, pl⟩ := (μ.st.outs _ t1).resolve_left id; cases op.2.1.symm.trans (μ.kv.trans z)
  obtain ⟨M, tk, bd, ai, -⟩ := plan_spec (TU_truth Λ) op.1 pl; have pi := (Λ.P.ins bd).1
  have n3 (p) (s : p ∈ b.s.sig.pl) : E.txid p.2.2 ≠ E.txid n.plan := by obtain ⟨f, f1, rfl⟩ := wk_mem (c := c) s; exact n2 f f1
  have r : All (E := L.env g) (fun p x y => Fl w e (fun p => n.id ≠ p ∧ (p.2.1 = n.aid ∨ Shr p n.id)) p x y ∧ (p ∈ b.s.sig.pl ∨ p = n.id)) b'.s := μ.all Fl.mo (sb ▸ r.mono fun p x y o => by
    rcases o with o | ⟨o, o1⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨⟨fun s => .inl ((o.1.1 s).resolve_right id), o.1.2⟩, .inl o.2⟩
    · exact ⟨⟨fun _ => .inr ⟨fun s => n3 p o.2 (s ▸ rfl), o1.imp_right fun ⟨t, s1, s2⟩ => ⟨_, s2, pi.symm.subset (mem_map_of_mem s1)⟩⟩, o.1.2⟩, .inl o.2⟩
    · exact ⟨⟨nofun, nofun⟩, .inr rfl⟩)
  have two {p} (s : Mem b'.s p) : p ∈ b.s.sig.pl ∨ p = n.id := let ⟨_, _, s⟩ := r.at s; s.2
  have nb : n.id ∈ b'.s.sig.pl ∧ Nn h0 n.id := by
    have : n.id ∈ (step c b.s (.user t)).1.sig.pl := sb ▸ n4
    refine ⟨μ.sig ▸ this, fun p s => n3 p (p2 s), fun _ o => ?_⟩; cases o.symm.trans (kv.symm.trans z)
    obtain ⟨_, _, q', -, e1, _, _, _, t3⟩ := (μ.st.news nn _ this).resolve_left fun s => n3 _ (wk_pl.1 ▸ s) rfl
    obtain ⟨k2, q2, _, _, op2, hq, er, -, -, du, -⟩ := (μ.st.outs _ t3).resolve_right id; have := μ.st.inv.sig.fn _ hq.1.1 _ this (er.trans (congrArg (·.1) e1).symm)
    have ek : k2.v = k1.v := congrArg (·.2.1) (Option.some.inj (op2.2.1.symm.trans (μ.sig ▸ u)))
    exact ⟨((m.top _ z).2.2 ((congrArg Sig.synced μ.wk.1).symm.trans op.2.2.2.1) (op.view (TU_truth Λ)).choose_spec.2.2.1).trans (by simp only [Sig.mx, kv, tp]), q2, this, ek ▸ (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.1 du).2⟩
  refine ⟨r.mono fun p x y o => ⟨fun s => (o.1.1 s).imp_right fun s => ⟨_, nb.1, nb.2, s⟩, o.1.2⟩, fun p p' s s' t => ?_, fun _ o p s => (two (.pl s)).imp (kn p) ?_, q.fk⟩
  · rcases two s with s | rfl <;> rcases two s' with s' | rfl; exact q.ds _ _ (.pl s) (.pl s') t; exact absurd t (n3 _ s); exact absurd t.symm (n3 _ s'); rfl
  rintro rfl; refine ⟨fun t => by obtain ⟨-, -, _, _, _, _, _, _, _, s1, s2⟩ := μ.new Λ cx m a (fun _ => kv) t1 z; exact fun y o r => fz t _ _ _ _ s1 y o (r.trans s2), ?_⟩
  rintro f f1 f2 ⟨j, j1, j2⟩; cases o.symm.trans u; obtain ⟨f', f5, f6⟩ := wk_mem (c := c) ((two (.pl f1)).resolve_right fun s => f2 (congrArg (·.2.1) s))
  have e1 : f'.aid = f.aid := congrArg (·.2.1) f6; have e2 : f'.plan = f.plan := congrArg (·.2.2) f6; have e3 : f'.rid = f.rid := congrArg (·.1) f6
  obtain ⟨l0, _, _, pk, rfl, -⟩ := pl; obtain ⟨_, s1, rfl⟩ := mem_map.1 (pi.subset j2); obtain ⟨en, s2, rfl⟩ := mem_map.1 s1
  refine (lock_ok (E := L.env g) _ _ _ _ _ ((pick_spec (Tk_truth (TU_truth Λ) _) op.1 tk pk).2.1 en s2).2.1 f' f5 (fun s => f2 (e1.symm.trans (s.trans ai.symm))) (e2 ▸ j1)).imp (fun s => ?_) (.imp (fun s => f6 ▸ ((aw.1 f' f5).1.1 s).resolve_right id) fun s => e3 ▸ (aw.1 f' f5).1.2 s)
  simpa only [View.void, e2] using s
end LedgerRules.ConsentProgram
