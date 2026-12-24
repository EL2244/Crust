import WalletProgram.WireFormsFees
import WalletProgram.QuietProgramStep
/-! What leaves was made by the own prover, for a signed file. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre sigOk)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (C : E.I → Prop)
variable (L) in
/-- made under a coin of which C holds -/
def Sal (k : E.K) (wi : E.Wi) : Prop := ∃ q a f b rd co, C co ∧ (L.make a k q f b rd co).1 = some wi
def YW (g : Cfg N) (w : World L.prog) (k : E.K) (Z : E.P → Prop) (z : E.I → E.P → Prop) : Wp (L.env g) := ⟨fun wi => Wire L S U (Bx G w) k Z wi ∧ Sal L C k wi, Fee (E := E), z, fun _ _ _ _ _ => .first, .bump⟩
def SndZ (w : World L.prog) {g} (h : Host L g) (Z : E.K → E.P → Prop) (f : N.Form) : Prop := ∃ k ∈ h.s.sig.kv, ∃ (q : E.Q) (wi fm an sg fee pv : _), f = L.form wi ∧ q.id ∈ h.s.sig.pl ∧ (L.env g).known (k.2.1.chain.length + 1) = true ∧ k.2.1.due q = true ∧
  E.may q.plan q.first k.2.1.chain.length an = true ∧ E.leave k.2.1.chain.length q.plan pv an = true ∧ an ≠ 0 ∧ k.2.1.ancs[an - 1]? = some (E.anc fm) ∧
  Prv L S U k.1 q.plan sg fee an fm ∧ Sgd L U (Bx G w) k.1 q.plan sg ∧ E.is wi fm = true ∧ Wire L S U (Bx G w) k.1 (Z k.1) wi ∧ Sal L C k.1 wi
def FW (w : World L.prog) (f : L.File) : Prop := ∀ q ∈ f.2.2.2.1, Lq (YW S U G C _ w f.2.1 (U.plan f.2.1) fun _ => U.plan f.2.1) q
structure KZ (w : World L.prog) {g} (h : Host L g) (Z : E.K → E.P → Prop) (l : List (GOut L)) : Prop where
  fs : ∀ f ∈ h.fs, FW S U G C w f
  st : ∀ k ∈ h.s.sig.kv, Wr (YW S U G C g w k.1 (Z k.1) fun _ => Z k.1) h.s
  out : ∀ s f, .send s f ∈ l → SndZ S U G C w h Z f
/-- K of the plug; R = KW .. [], F = FW -/
def KW (w : World L.prog) (e : HE L.prog) (l : List (GOut L)) : Prop := KZ S U G C w e.st.2 U.plan l
variable {S U G C} (Λ : Laws L S U G) {g : Cfg N} {w v : World L.prog} {e : HE L.prog} {h0 h b b' : Host L g} {V V' : List E.I} {x co i hs sg pf c}
theorem SndZ.snd {f} : SndZ S U G C w h U.plan f → Snd S U G w h f := fun ⟨k, a, q, wi, fm, an, sg, fee, pv, p1, p2, p3, p4, p5, p6, p7, p8, p9, pa, pb, pc, _⟩ => ⟨k, a, q, wi, fm, an, sg, fee, pv, p1, p2, p3, p4, p5, p6, p7, p8, p9, pa, pb, pc⟩
theorem Sgd.le (a : Le w v) {k p l} (h : Sgd L U (Bx G w) k p l) : Sgd L U (Bx G v) k p l := ⟨h.1, h.2.1, fun y m => let ⟨e, s, pf, rd, d, g, n, t, z, r⟩ := h.2.2 y m; ⟨e, s, pf, rd, d, g, n, t, fun u o => a.sig (z u o), r⟩⟩
theorem Wire.to (a : Le w v) {k Z Z' wi} (z : ∀ p, Z p → Z' p) : Wire L S U (Bx G w) k Z wi → Wire L S U (Bx G v) k Z' wi := fun ⟨q, a1, a2, a3, a4, a5, a6, p1, p2, p3, p4, p5⟩ => ⟨q, a1, a2, a3, a4, a5, a6, p1, z _ p2, p3, p4.le a, p5⟩
theorem Lq.to (a : Le w v) {g' k Z Z' y y'} {q : E.Q} (z : ∀ p, Z p → Z' p) (h : Lq (YW S U G C g w k Z y) q) (t : y q.rid q.plan → y' q.rid q.plan) : Lq (YW S U G C g' v k Z' y') q := ⟨fun x u => (h.1 x u).imp_left (.to a z), h.2.1, t h.2.2⟩
theorem Wr.to (a : Le w v) {k Z Z' y y' s} (z : ∀ p, Z p → Z' p) (h : Wr (YW S U G C g w k Z y) s) (t : ∀ q ∈ s.pend ++ s.held.map (·.2.q), y q.rid q.plan → y' q.rid q.plan) : Wr (YW S U G C g v k Z' y') s :=
  ⟨fun q u => (h.1 q u).to a z (t q (mem_append_left _ u)), fun q u => ⟨fun x o => ((h.2 q u).1 x o).imp_left (.to a z), (h.2 q u).2.1, t _ (mem_append_right _ (mem_map_of_mem u)) (h.2 q u).2.2⟩⟩
theorem FW.le (a : Le w v) {f} (h : FW S U G C w f) : FW S U G C v f := fun q u => (h q u).to a (fun _ => id) id
theorem SndZ.to (a : Le w v) {Z Z' f} (z : ∀ k ∈ b.s.sig.kv, k ∈ b'.s.sig.kv ∧ b.s.sig.pl ⊆ b'.s.sig.pl ∧ ∀ p, Z k.1 p → Z' k.1 p) : SndZ S U G C w b Z f → SndZ S U G C v b' Z' f :=
  fun ⟨k, u, q, wi, fm, an, sg, fee, pv, p1, p2, p3, p4, p5, p6, p7, p8, p9, pa, pb, pc, pd⟩ => ⟨k, (z k u).1, q, wi, fm, an, sg, fee, pv, p1, (z k u).2.1 p2, p3, p4, p5, p6, p7, p8, p9, pa.le a, pb, pc.to a (z k u).2.2, pd⟩
theorem KZ.to (a : Le w v) {Z Z' l l'} (k : KZ S U G C w b Z l) (s : b'.s = b.s ∧ b'.fs = b.fs) (z : ∀ k ∈ b.s.sig.kv, ∀ p, Z k.1 p → Z' k.1 p) (o : ∀ s f, .send s f ∈ l' → .send s f ∈ l) : KZ S U G C v b' Z' l' :=
  ⟨s.2 ▸ fun f u => (k.fs f u).le a, s.1 ▸ fun y u => (k.st y u).to a (z y u) fun _ _ => z y u _, fun _ _ u => (k.out _ _ (o _ _ u)).to a fun y t => ⟨s.1 ▸ t, s.1 ▸ fun _ => id, z y t⟩⟩
theorem KW.to (a : Le w v) {e' l l'} (k : KW S U G C w e l) (s : e'.st = e.st) (o : l' ⊆ l) : KW S U G C v e' l' := by unfold KW; rw [s]; exact KZ.to a k ⟨rfl, rfl⟩ (fun _ _ _ => id) fun _ _ u => o u
theorem KW.disk {l} (k : KW S U G C w e l) : ∀ f ∈ (L.prog.disk e.st).1, FW S U G C w f := fun f u => by
  unfold KW at k; generalize e.st = s at k u; obtain ⟨g, h⟩ := s; simp only [Link.prog, State.disk] at u k; cases c : h.s.core <;> rw [c] at u; exact k.fs f u
  cases mem_singleton.1 u; exact (k.st _ (kv_mem c)).1
theorem KW.boot (n : e.st.2.s.core = none) (f : ∀ f ∈ e.st.2.fs, FW S U G C w f) (o : ∀ y ∈ e.st.2.out, Fact U G w e none e.st.2 y) (a c) : KW S U G C w { e with got := a, gots := c } e.st.2.out :=
  have z := kv_none.2 n; ⟨f, fun _ u => (nomatch z.symm.trans u), fun _ _ u => by cases o _ u with | dull d => exact d.elim | send p => exact nomatch z.symm.trans p.1⟩
theorem KW.emit {j co y l} {t : HushGames.Host L.prog} (a : w.hosts[j]? = some t) (k : KW S U G C w t.e (y :: l)) : ∀ u ∈ (HushGames.emit G j co w y).hosts[j]?, KW S U G C (HushGames.emit G j co w y) u.e l := fun u m => by
  obtain ⟨_, p, q, -⟩ := ((HushGames.emit_ef (E := G) (co := co) a y).1.get a).1; cases p.symm.trans m; exact k.to (HushGames.emit_fm ..).le (congrArg HE.st q :) (subset_cons_self ..)
theorem emits_wr {Y : Wp (L.env g)} (fn : Y.Fn) {now a k} : ∀ (os : List _) {h : Host L g}, Wr Y h.s → h.s.core = some k → h.s.seen = now →
    (∀ j q an f b rd a wi, .make j q an f b rd ∈ os → (L.make a k.k q f b rd co).1 = some wi → Y.w wi) → Wr Y (os.foldl (Host.emit · now co a) h).s
  | [], _, j, _, _, _ => j
  | o :: os, h, j, ck, e, m => by
    have t := emit_misc (co := co) (a := a) e o; refine emits_wr fn os ?_ (t.2.trans ck) ((congrArg (·.2.2.1) t.1).trans e) fun _ _ _ _ _ _ _ _ u => m _ _ _ _ _ _ _ _ (mem_cons_of_mem _ u)
    clear t; cases o <;> simp only [Host.emit]
    case make => rw [ck]; exact (step_wo j (by simp [ck]) (.made ..) fn (fun _ _ _ u => m _ _ _ _ _ _ _ _ mem_cons_self (by injection u)) fun _ t => nomatch t).1
    case bal n v l => cases v <;> exact j
    all_goals first | exact j | (split <;> exact j)
def Zb (U : Univ L.prog) (x : GIn L) (b : Host L g) (k : E.K) (p : E.P) : Prop := U.plan k p ∨ (∃ j y ag hd, x = .act j y ag hd) ∧ ∃ f ∈ b.s.sig.pl, f.2.2 = p
include Λ
theorem made_prv {k} {q : E.Q} {m} (hk : U.host g k) (a : MadeOk (TU S U g) (XO S U G w e g) V k q m) : m.an ≠ 0 ∧ Prv L S U k q.plan q.sigs q.fee m.an m.w ∧ Sgd L U (Bx G w) k q.plan q.sigs := by
  obtain ⟨-, fi, nd, k0, U0, n, a, co, k1, r0, rfl, md⟩ := a; have t := Tk_truth (E := L.env g) (TU_truth Λ) k0.k; obtain ⟨L0, x0⟩ := tip_true t r0; have o := out_eq (made_eq md).1; have p := o.2.1
  rw [(cache t r0 x0).1, viewOf_eq] at p; obtain ⟨M0, tk, rfl⟩ := Option.map_eq_some_iff.1 x0; obtain ⟨d, ch, -, rfl⟩ := TU_inv tk
  exact ⟨o.2.2.1, ⟨g, a, d, hk, ch, p⟩, nd, fi.2.1, fun y u => let ⟨e, s, pf, rd, d, g, n, t, z, r⟩ := fi.2.2 y u; ⟨e, s, pf, rd, d, g, n, t, fun u o => by simpa [Bx, sigOk] using all_eq_true.1 z u o, r⟩⟩
theorem KZ.run (cx : Cx U G w e h0 x co) (cc : C co) (m : M S U G w e b V) (m' : M S U G w e b' V') (ft : ∀ y ∈ b.out, Fact U G w e x b y) (a : Al h0 (1000 * w.now) b x i hs sg) (ec : c = LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf))
    (eb : b' = b.run (1000 * w.now) co (L.ora · hs sg pf) i) (μ : Mic S U G w e b V c i b' V') (h : KZ S U G C w b (Zb U x b) b.out) : KZ S U G C w b' (Zb U x b') b'.out := by
  obtain ⟨-, sm, l, eo, gn, -⟩ := μ.em; have fs : b'.fs = b.fs := sm.rest.1; have sg := μ.sig
  have kp {k} (z : k ∈ b.s.sig.kv) (n : ¬i.chain = true) : b.s.sig.pl ⊆ b'.s.sig.pl := fun p t => by
    obtain ⟨q, t', rfl⟩ := mem_map.1 (wk_pl (c := c).1 ▸ t); exact sg ▸ (μ.st.keeps (fun t => nomatch (μ.kv.symm.trans (kv_none.2 t)).symm.trans z) q t').resolve_right (n ·.1)
  have zb {k k'} (z : k ∈ b.s.sig.kv) (p) : Zb U x b k' p → Zb U x b' k' p := .imp_right fun ⟨⟨j, y, ag, hd, t⟩, f, u, r⟩ => ⟨⟨j, y, ag, hd, t⟩, f, kp z (a.chain · _ _ _ _ t) u, r⟩
  have fn {pl : List (Fi E)} (f : Fun pl) {k Z} : (YW S U G C g w k Z fun r p => ∃ a, (r, a, p) ∈ pl).Fn := fun _ _ _ ⟨_, p⟩ ⟨_, q⟩ => congrArg (·.2.2) (f _ p _ q rfl)
  have key : ∀ k ∈ (step c b.s i).1.core, ∃ pl, Fun pl ∧ (∀ f ∈ pl, Zb U x b' k.k f.2.2) ∧ Wo (YW S U G C g w k.k (Zb U x b' k.k) fun r p => ∃ a, (r, a, p) ∈ pl) (step c b.s i) := fun k ck => by
    cases z : b.s.sig.kv with
    | none =>
      have n := kv_none.1 (μ.kv.trans z); obtain ⟨-, q, -, -, hk⟩ := μ.st.boot n k ck; rw [show (wk c b.s).load = _ from (congrArg Sig.load μ.wk.1).trans (m.nil (kv_none.1 z)).2.2] at q
      have vn : V' = [] := by
        have y := μ.nil m n; rcases μ.st.word with ⟨t, -⟩ | ⟨-, t⟩ | ⟨_, -, ⟨t, -⟩ | ⟨_, _, t⟩, -⟩; exact t.trans y.1; exact t; simp [y.2] at t
        obtain ⟨-, -, -, _, o, -⟩ := (μ.st.outs _ t).resolve_left id; exact nomatch (kv_none.2 n).symm.trans o.2.1
      have lq : ∀ y ∈ (step c b.s i).1.pend, Lq (YW S U G C g w k.k (U.plan k.k) fun _ => U.plan k.k) y := by
        rw [q]; refine forall_mem_map.2 fun y u => shut_lq _ ?_; cases t : L.load g b.fs k.k <;> rw [t] at u; cases u
        obtain ⟨-, f, f1, f2, f3, -⟩ := load_ok Λ m.fs (cx.ci.sfx _ cx.ci.best [] nil_suffix) hk _ t; exact f2 ▸ h.fs f f1 y (f3 ▸ u)
      refine ⟨_, μ.st.inv.sig.fn, forall_mem_map.2 fun y u => .inl (lq y u).2.2, ⟨fun y u => (lq y u).to (.refl w) (fun _ => .inl) fun _ => ⟨_, mem_map_of_mem u⟩, fun y u => ?_⟩, fun o u => ?_⟩
      · obtain ⟨_, -, -, t, -⟩ := μ.st.inv.held y u; exact nomatch vn ▸ t.1
      · have := μ.st.outs o u; cases o <;> try trivial
        · obtain ⟨_, -, -, -, _, _, -, t, -⟩ := this.resolve_right id; exact nomatch vn ▸ t.1
        · obtain ⟨_, -, _, t, -⟩ := this.resolve_right id; exact nomatch vn ▸ t.1
    | some k0 =>
      obtain ⟨_, u, p, -⟩ := μ.key a.no.1 k0 z; cases (kv_mem ck).symm.trans (sg ▸ u); have j := h.st k0 z; rw [← p] at j; have nn : b.s.core ≠ none := fun t => nomatch (kv_none.2 t).symm.trans z
      have old : ∀ f ∈ b.s.sig.pl, Zb U x b' k.k f.2.2 := forall_mem_map.2 fun y t => zb z _ (j.1 y t).2.2
      have up {pl} (s : b.s.sig.pl ⊆ pl) : Wr (YW S U G C g w k.k (Zb U x b' k.k) fun r p => ∃ a, (r, a, p) ∈ pl) b.s := j.to (.refl w) (zb z) fun q t _ => ⟨_, s ((mem_append.1 t).elim mem_map_of_mem fun t => by
        obtain ⟨y, t', rfl⟩ := mem_map.1 t; exact (m.inv.held y t').choose_spec.2.1)⟩
      have md : ∀ j w k, i ≠ .made j w k := by rintro _ _ _ rfl; cases a; simp_all
      by_cases ch : i.chain = true
      · exact ⟨_, m.inv.sig.fn, old, step_wo (up fun _ => id) nn i (fn m.inv.sig.fn) (fun _ _ _ t => absurd t (md _ _ _)) (by rintro _ rfl; cases ch)⟩
      · refine ⟨_, m'.inv.sig.fn, fun f t => ?_, step_wo (up (kp z ch)) nn i (fn m'.inv.sig.fn) (fun _ _ _ t => absurd t (md _ _ _)) fun _ _ y t => ⟨y.aid, by rw [sg]; exact mem_map_of_mem t⟩⟩
        refine (μ.st.news (fun t => nomatch (μ.kv.symm.trans (kv_none.2 t)).symm.trans z) f (sg ▸ t)).elim (fun o => old f (wk_pl.1 ▸ o)) fun ⟨_, _, _, o, _⟩ => ?_
        obtain ⟨_, _, _, _, _, _, _, o⟩ := μ.plan a o; exact .inr ⟨⟨_, _, _, _, o⟩, f, t, rfl⟩
  refine ⟨fs ▸ h.fs, fun k u => ?_, fun s f u => (mem_append.1 (eo ▸ u)).elim (fun u => ?_) fun u => ?_⟩
  · have hk := (m'.key k u).1; rw [sg] at u; obtain ⟨k0, ck, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨pl, f1, f2, f3⟩ := key k0 ck
    refine Wr.to (.refl w) (fun _ => id) (y := fun r p => ∃ a, (r, a, p) ∈ pl) ?_ fun _ _ ⟨_, t⟩ => f2 _ t; generalize Zb U x b' k0.k = Z at *; subst eb ec
    refine emits_wr (fn f1) _ f3.1 ck step_seen fun _ q _ _ _ _ _ wi o t => ?_
    obtain ⟨_, y, mm, mo, rfl, rfl⟩ := (μ.st.outs _ o).resolve_right id; cases u.symm.trans y; obtain ⟨-, p1, p2⟩ := made_prv Λ hk mo; obtain ⟨p3, _, p4⟩ := f3.2 _ o
    exact ⟨⟨q, _, _, _, _, _, _, t, f2 _ p4, p1, p2, p3⟩, q, _, _, _, _, _, cc, t⟩
  · refine (h.out s f u).to (.refl w) fun k t => ?_
    cases ft _ u with | dull d => exact d.elim | send p => cases p.1.symm.trans t; have := μ.stay a cx.out u id p; exact ⟨this.1.1, this.2.1, zb t⟩
  · obtain ⟨o, mo, y⟩ := gn _ u; cases y with | dull d => exact d.elim | pack =>
    obtain ⟨k, op, hq, -, q0, mm, e1, mk, is, lv, le⟩ := (μ.st.outs _ mo).resolve_right id; have u := sg ▸ op.2.1; obtain ⟨p0, p1, p2⟩ := made_prv Λ (m'.key _ u).1 mk
    obtain ⟨k0, ck, e0⟩ := Option.map_eq_some_iff.1 op.2.1; obtain ⟨pl, -, -, f3⟩ := key k0 ck; rw [show k0.k = k.k from congrArg (·.1) e0] at f3; rw [show q0.plan = _ from congrArg (·.2.2) e1] at p1 p2
    simp only [St.leave, St.gate, Bool.and_eq_true, decide_eq_true_eq] at lv
    exact ⟨_, u, _, _, _, _, _, _, _, rfl, sg ▸ hq.1.1, op.2.2.2.2, lv.1.1.1.2, lv.1.1.2, le, p0, lv.2, p1, p2, is, f3.2 _ mo⟩
/-- pstep, with the host after a program step by name -/
theorem pstep' {Q : Host L g → List E.I → Prop} (cx : Cx U G w e h0 x co) (m : M S U G w e h0 V) (ini : ∀ b : Host L g, b.s = h0.s → b.fs = h0.fs → (∀ y ∈ b.out, Dull y) → Q b V)
    (run : ∀ {b V i hs sg pf c b' V'}, M S U G w e b V → (∀ y ∈ b.out, Fact U G w e x b y) → Q b V → Al h0 (1000 * w.now) b x i hs sg → c = LedgerRules.ConsentProgram.cx b (1000 * w.now) co (L.ora · hs sg pf) →
      b' = b.run (1000 * w.now) co (L.ora · hs sg pf) i → Mic S U G w e b V c i b' V' → M S U G w e b' V' → Q b' V') : let h := h0.step (1000 * w.now) co x; ∃ V, M S U G w e h V ∧ (∀ y ∈ h.out, Fact U G w e x h y) ∧ Q h V := by
  have i0 (b : Host L g) (p : b.s = h0.s) (q : b.fs = h0.fs) (r : ∀ y ∈ b.out, Dull y) (s : b.hs ⊆ e.heard) (t) : ∃ V, (M S U G w e b V ∧ (∀ y ∈ b.out, Fact U G w e x b y) ∧ Q b V) ∧ ∀ k ∈ h0.s.core, ∃ y ∈ b.s.sig.kv, y.1 = k.k :=
    ⟨V, ⟨⟨p ▸ m.inv, p ▸ q ▸ m.nil, q ▸ m.fs, p ▸ m.key, s, p ▸ m.seen, p ▸ m.ok, p ▸ m.top, p ▸ m.found, p ▸ m.shown, p ▸ m.cd, t⟩, fun y u => .dull (r y u), ini b p q r⟩, fun _ u => ⟨_, p ▸ kv_mem u, rfl⟩⟩
  refine (step_ind (Q := fun b => ∃ V, (M S U G w e b V ∧ (∀ y ∈ b.out, Fact U G w e x b y) ∧ Q b V) ∧ ∀ k ∈ h0.s.core, ∃ y ∈ b.s.sig.kv, y.1 = k.k) cx.out (i0 _ rfl rfl (by simp [cx.out]) m.hs m.via)
    (fun b p q r s t => i0 b p q r (fun y u => (s y u).elim (m.hs ·) fun ⟨_, _, _, _, z, v⟩ => (cx.net z).2 v) fun y u => (t y u).elim (m.via y) fun ⟨_, _, _, _, _, _, z, v⟩ => ⟨_, _, _, _, cx.act z, v⟩)
    (fun b i hs sg pf ⟨V, ⟨p, q, r⟩, s⟩ a => ?_) fun b j ⟨V, ⟨p, _⟩, s⟩ a z u => ?_).imp fun _ => (·.1)
  · obtain ⟨V', μ⟩ := mic Λ cx p s a pf; have m' := μ.m Λ cx p a rfl
    exact ⟨V', ⟨m', μ.fact Λ cx p m' a q, run p q r a rfl rfl μ m'⟩, fun k u => let ⟨y, v, t⟩ := s k u; let ⟨z, v', t', _⟩ := μ.key a.no.1 y v; ⟨z, v', t'.trans t⟩⟩
  · obtain ⟨V', μ⟩ := mic Λ cx p s a.1 []; obtain ⟨k, ck⟩ := a.2; obtain ⟨y, v, -⟩ := s k ck
    exact (μ.st.news (fun z => nomatch (μ.kv.symm.trans (kv_none.2 z)).symm.trans v) z (μ.sig ▸ u)).elim (wk_pl.1 ▸ ·) fun ⟨_, _, _, t, _⟩ => by
      rcases ((μ.st.outs _ t).resolve_left id).2.1 with ⟨_, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩
theorem KZ.stp (cx : Cx U G w e h0 x co) (cc : C co) (m : M S U G w e h0 V) (k : KZ S U G C w h0 U.plan []) : let t := h0.step (1000 * w.now) co x; KZ S U G C w t U.plan t.out := by
  obtain ⟨_, m', -, q⟩ := pstep' Λ (Q := fun b _ => KZ S U G C w b (Zb U x b) b.out) cx m (fun b p q r => k.to (.refl w) ⟨p, q⟩ (fun _ _ _ => .inl) fun _ _ u => (r _ u).elim) fun m f q a ec eb μ m' => q.run Λ cx cc m m' f a ec eb μ
  refine q.to (.refl w) ⟨rfl, rfl⟩ (fun y u p z => z.elim id fun ⟨_, f, t, r⟩ => ?_) fun _ _ => id
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, o, -⟩ := m'.blt u t; obtain ⟨k0, ck, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨y, t', rfl⟩ := mem_map.1 t
  exact ⟨g, _, cx.u1, ⟨k0, ck, rfl⟩, ⟨y, t', r⟩, _, _, _, _, _, _, _, r ▸ o⟩
theorem KW.step {h b : HushGames.Host L.prog} {x co} (cc : C co) (k : KW S U G C w h.e []) : let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x; ∀ a c, KW S U G C w { b.e with st := ⟨_, t⟩, got := a, gots := c } t.out :=
  fun cx m _ _ => KZ.stp Λ cx cc m ⟨k.fs, k.st, nofun⟩
end LedgerRules.ConsentProgram
