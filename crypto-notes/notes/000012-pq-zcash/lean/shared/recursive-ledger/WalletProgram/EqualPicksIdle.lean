import WalletProgram.EqualPicksHost
import WalletProgram.RecordInduction
import WalletProgram.QuietInvariantPlug
/-! QUIET, equal picks, for copies with no open plan. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N}
/-- Picks, where all that the line asked for before is mined on the chain held -/
def PicksS (w : World P) : Prop := ∀ s ∈ w.recs, ∀ r ∈ w.recs, s.use = true → s.key ≠ none → r.key = s.key → r.id = s.id → r.know = s.know → (∀ y ∈ s.know, y.2 ∈ mined s.seen) → (P.ins r.q).Perm (P.ins s.q)
/-- an honest device drew a request for x whose end lies fin blocks below height l -/
def Ended (w : World P) (l : Nat) (x : N.I) : Prop := ∃ u ∈ w.recs, u.use = true ∧ P.about u.q = x ∧ ∃ z n, u.scr = some (.pay z n) ∧ z.till + N.fin < l
/-- Picks, where each earlier request is mined, or all requests of its act have ended -/
def PicksT (w : World P) : Prop := ∀ s ∈ w.recs, ∀ r ∈ w.recs, s.use = true → s.key ≠ none → r.key = s.key → r.id = s.id → r.know = s.know →
  (∀ y ∈ s.know, y.2 ∈ mined s.seen ∨ ∀ z ∈ s.know, z.1 = y.1 → Ended w s.seen.length z.2) → (P.ins r.q).Perm (P.ins s.q)
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre Hon Play emit actOf)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
/-- the engine of a synced host on an unmixed line whose advice was never lost or edited, at this tip -/
def Eng (e : L.Eg) (t : N.I) : Prop := ∃ z, Play U G z ∧ ∃ s ∈ z.snaps, s.ln.mix = false ∧ s.ln.cold = false ∧ s.st.2.e = e ∧ s.st.2.s.synced = true ∧ ∃ k ∈ s.st.2.s.sig.kv, k.2.2.1 ≠ 0 ∧ L.up k.2.1.tip = t
/-- such engines park alike -/
def LawE : Prop := ∀ {e e' t}, Eng U G e t → Eng U G e' t → ∀ pf pf', E.parked (L.ora e [] [] pf) = E.parked (L.ora e' [] [] pf')
def pkI (g : Cfg N) (k : E.K) (c : Chain N) (x : E.Act) (π : E.K → List E.B → E.N → Nat → Bool) : List N.I := let v := viewOf (S := (L.env g).sys) k (keptOf L S g k c); ((pkView (E := L.env g) v x (π k v.chain)).map E.nid).map L.up
def Stl (c : Chain N) (kn : List (Nat × N.I)) : Prop := ∀ y ∈ kn, y.2 ∈ mined c ∨ ∀ z ∈ kn, z.1 = y.1 → ∀ k p, U.plan k p → L.up (E.txid p) = z.2 → ¬Alive p (c.length - E.fin)
def PR (w : World L.prog) (id : Nat) (q : L.prog.Req) (kn : List (Nat × N.I)) (c : Chain N) (t : Option N.I) (bn : Option Nat) : Prop := (∃ a j, w.acts[id]? = some (.addr a j)) ∨ ∃ g k y ln lg v x e pf, w.acts[id]? = some (.pay y ln lg v) ∧
  L.act k id y ln lg v.isSome = some x ∧ U.host g k ∧ Crd U G k ∧ (∃ u h, Le u w ∧ WInv U G u ∧ Own G u h g ∧ S.ks k = (h.accs G u).map (·.1)) ∧ U.ch c ∧ t = some (HushGames.tipOf c) ∧ bn = some g.born ∧ Eng U G e (HushGames.tipOf c) ∧
  (Stl U c kn → (L.prog.ins q).Perm (pkI (L := L) S g k c x (E.parked (L.ora e [] [] pf))))
def IP (w : World L.prog) : Prop := ∀ r ∈ w.recs, r.lie = false → ∀ κ ∈ r.key, PR S U G w r.id r.q r.know r.seen κ.1.head? κ.2.2.2.2.head?
variable {S U G} (Λ : Laws L S U G) (Sg : LawS S U G) (Ρ : LawPk S U G) {A : Prop} {w v u : World L.prog}
theorem PR.le (a : Le w v) {i q k c t b} : PR S U G w i q k c t b → PR S U G v i q k c t b := .imp (fun ⟨x, j, h⟩ => ⟨x, j, a.act h⟩)
  fun ⟨g, k, y, a1, a2, a3, x, e, pf, p1, p2, p3, p4, ⟨u, h, p5, p6⟩, r⟩ => ⟨g, k, y, a1, a2, a3, x, e, pf, a.act p1, p2, p3, p4, ⟨u, h, p5.trans a, p6⟩, r⟩
theorem IP.to (a : Le w v) (i : IP S U G w) (n : ∀ r ∈ v.recs, (∃ s ∈ w.recs, s.le r) ∨ (r.lie = false → ∀ κ ∈ r.key, PR S U G w r.id r.q r.know r.seen κ.1.head? κ.2.2.2.2.head?)) : IP S U G v := fun r m l κ t => .le a <| (n r m).elim (fun ⟨s, p, q⟩ => by
  have e := q.k; simp only [Prod.mk.injEq] at e; simp only [e]; exact i s p ((congrArg (·.lie) q.1).symm.trans l) κ ((congrArg (·.key) q.1).symm.trans t)) (· l κ t)
include Λ
theorem pkI_cfg {g k c x π} : pkI (L := L) S g k c x π = pkI (L := L) S ⟨g.grp, g.born, 0, 0⟩ k c x π := by
  have : ∀ c, chOf L S g c = chOf L S ⟨g.grp, g.born, 0, 0⟩ c := fun c => by induction c with | nil => rfl | cons b c i => simp only [chOf, i, Λ.X.blk g]
  simp only [pkI, keptOf, this]; rfl
include Ρ
/-- an account has one host setting -/
theorem one_host (i : WInv U G w) {e e' : HE L.prog} {g g'} (o : Own G w e g) (o' : Own G w e' g') {a a'} (m : a ∈ e.accs G w) (m' : a' ∈ e'.accs G w) (h : N.avk a.1 = N.avk a'.1) : e.accs G w = e'.accs G w ∧ g.grp = g'.grp := by
  have hk := i.hon (OnceProperty.accs_sub o m); have k := Λ.A.avk hk (i.hon (OnceProperty.accs_sub o' m')) h; have f := i.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f
  have one {p a} (m : a ∈ HushGames.ones G p) : Λ.A.n a.1 = 1 ∧ Λ.A.Own p a.1 0 := by simp only [HushGames.ones, mem_flatMap, mem_map, mem_range, Option.mem_toList] at m; obtain ⟨_, x, _, y, rfl⟩ := m; exact (Λ.A.one x y).2
  have many {x a} (mx : x ∈ G.grps) (m : a ∈ HushGames.shared w x) : 2 ≤ Λ.A.n a.1 ∧ ∃ p q t n y, Drew U G p q (.enrol x.label (N.avk a.1) t n) y := by
    obtain ⟨_, b, rfl⟩ := mem_map.1 m; obtain ⟨p, -, _, c, -⟩ := HushGames.key_inv (Option.mem_toList.1 b); obtain ⟨q, t, n, y, d, ⟨x', mx', l, -, -, rfl⟩, z⟩ := i.joined c; obtain ⟨R, r, v, -, x2, -⟩ := Λ.A.many d
    rw [r] at z; cases z; exact ⟨x2 ▸ (f.2 _ mx').1.2, p, q, t, _, y, v ▸ d⟩
  rw [o.cfg, o'.cfg]; unfold HE.accs HE.cfg at *; cases x : e.g G <;> cases x' : e'.g G <;> simp only [x, x', Option.elim] at m m' ⊢
  · rw [(Λ.A.own hk (one m).2).2.1 (k ▸ (one m').2)]; exact ⟨rfl, trivial⟩
  · have := (one m).1; have := (many (e'.mem x') m').1; rw [← k] at this; omega
  · have := (one m').1; have := (many (e.mem x) m).1; rw [k] at this; omega
  · obtain ⟨-, _, _, _, _, _, d⟩ := many (e.mem x) m; obtain ⟨-, _, _, _, _, _, d'⟩ := many (e'.mem x') m'; rw [HushGames.nodup_inj f.1.2 _ (e.mem x) _ (e'.mem x') (Ρ.lab d (h ▸ d'))]; exact ⟨rfl, rfl⟩
omit Ρ in
theorem accs_eq {e : HE L.prog} (x : Le u w) (a : WInv U G u) (b : WInv U G w) {y} (m : y ∈ e.accs G u) : e.accs G u = e.accs G w := by
  unfold HE.accs at *; cases o : e.g G; rfl; rw [o] at m; obtain ⟨_, s, -⟩ := mem_map.1 m; have s := Option.mem_toList.1 s; simp only [Option.elim, HushGames.shared, s, HushGames.key_mono Λ.A a b x.ap (e.mem o) s]
theorem IP.emit {z i co h V x y l} (a : Hot S U G z w i h V) (sn : ∃ s ∈ z.snaps, s.kq = h.kq) (f : Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a)
    (kl : KL S U G w h.e (y :: l)) (k : KO S U A w h.e (y :: l)) (qp : QP w h.e h.st.2) (ip : IP S U G w) : IP S U G (emit G i co w y) := ip.to (HushGames.emit_fm ..).le <| by
  by_cases n : ∀ m j q, y ≠ .ask m j q; exact (HushGames.emit_once a.at' n).2.1 ▸ fun r m => .inl ⟨r, m, .refl r⟩
  simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n; unfold HushGames.emit; rw [a.at']; dsimp only
  obtain ⟨r, r1, r2, -⟩ := (HushGames.ask_once (E := G) (m := m) (id := j) (q := q) (c := (w.chain (L.prog.tip h.st)).getD []) (co := co) a.at').2.1
  obtain ⟨_, s1, -, s2⟩ := HushGames.ask_key (E := G) (w := w) (i := i) (h := h) (m := m) (id := j) (q := q) (c := (w.chain (L.prog.tip h.st)).getD []) (co := co); cases append_cancel_left (r1.symm.trans s1)
  rw [r1]; refine forall_mem_append.2 ⟨fun r m => .inl ⟨r, m, .refl r⟩, one (.inr fun _ κ t => ?_)⟩; obtain ⟨t1, t2, t3, -, t4, t5, t6⟩ := s2 κ t; rw [show r.id = _ from congrArg (·.2.1) r2, show r.q = _ from congrArg (·.2.2.1) r2, show r.know = _ from congrArg (·.2.2.2.2.1) r2, show r.seen = _ from congrArg (·.2.2.2.2.2) r2, t5, t6, head?_cons]; dsimp only
  cases f with
  | dull d => exact d.elim
  | key p _ s => exact absurd (kl.1 s) t4
  | shw p => exact .inl ⟨_, _, ac _ _ _ _ p⟩
  | @press k0 p _ d a' rd lt pm md cd =>
    have ab : L.prog.about (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd d)) = _ := (Λ.P.about ..).1; rw [ab] at t1
    obtain ⟨c, c1, c2, c3, -, -, bo⟩ := a.fresh Λ lt; rw [c2]; have ua := (a.fin.ins.le a.le).act; have hk := (a.j.m.key _ lt.1).1; have ks := (a.j.m.keys Λ a.wi a.j.own lt.1).1; have ch := a.wi.ch c c1
    obtain ⟨n, y, ln, lg, v, x, pf, o1, o2, o3, o5, o4⟩ := (qp _ lt.1 p pm).resolve_left fun o => t1 (o.2 t2); cases show L.unaid p.2.1 = n by rw [o2, Λ.C.aid (ua _ _ o1)]
    obtain ⟨-, -, n, _, _, _, _, _, _, _, _, _, _, n1, n2, -, -, -, n3, -⟩ := (k.pl _ lt.1 p pm).resolve_left fun o => t1 (o.2 t2); cases show L.unaid p.2.1 = n by rw [n2, Λ.C.aid (ua _ _ n1)]
    obtain ⟨s, u, e⟩ := sn; simp only [HushGames.Host.kq, HushGames.Host.key, Prod.mk.injEq] at e; have vw := (a.j.m.view Λ a.wi lt.1 c1 c3).1
    refine .inr ⟨_, k0.1, y, ln, lg, v, x, h.st.2.e, pf, o1, o3, hk, a.j.m.crd a.wi a.j.own lt.1, ⟨w, h.e, .refl w, a.wi, a.j.own, ks⟩, ch, rfl, congrArg (some ·.born) a.j.own.cfg.symm,
      ⟨z, a.fin.play, s, u, e.2.1.trans t2, e.2.2.trans t3, by rw [e.1.1]; exact ⟨rfl, lt.2.1, _, lt.1, lt.2.2.2.1, c3.symm⟩⟩, fun st => ?_⟩
    refine ((Λ.P.about ..).2 ▸ (o4 fun f u ne => ?_).map L.up : (L.ins _).Perm _).trans (.of_eq (by rw [vw]; rfl))
    have od (f) (u : f ∈ h.st.2.s.sig.pl) (ne : f ≠ p) := (k.pl _ lt.1 f u).resolve_right fun o => by
      obtain ⟨_, _, _, e⟩ := (o.2.1 _ mem_cons_self).resolve_left id; exact ne (a.j.m.inv.sig.fn _ u _ pm (by injection e with _ _ e; injection e with _ e; injection e with e; exact e.symm))
    have o := od f u ne; have mn := (st _ (o.2 t2)).resolve_right fun t => by
      obtain ⟨y, y1, y2, y3, y4⟩ := o5 f u ne; rw [(a.j.m.view Λ a.wi lt.1 c1 c3).2.2] at y4; exact t _ ((od y y1 y2).2 t2) (congrArg L.unaid y3) _ _ (((kl.2.pl _ lt.1).1 y y1).2.elim (·.1) (·.1)) rfl y4
    refine ⟨fun e => ?_, vw ▸ Ρ.spent hk (fun z t => ?_) ch bo (((kl.2.pl _ lt.1).1 f u).2.elim (·.1) (·.1)) (k.fa.2 _ lt.1 f u) mn⟩
    · have := n3 c c1 c3 _ mn; rw [← e] at this; exact nomatch this.symm.trans o.1
    · obtain ⟨y, t', rfl⟩ := mem_map.1 (ks ▸ t); exact a.wi.hon (OnceProperty.accs_sub a.j.own t')
include Sg
theorem picks0 (en : LawE U G) (p : Plug S U G) (kp : ∀ {w e V l}, p.K w e V l → KL S U G w e l ∧ KO S U A w e l ∧ QP w e e.st.2) (go : ∀ {w}, p.Gl w → GO S U G A w) (f : G.wf = true) (a : Play U G w) :
    ∀ s ∈ w.recs, ∀ r ∈ w.recs, s.use = true → s.key ≠ none → r.key = s.key → r.id = s.id → r.know = s.know → Stl U s.seen s.know → (L.prog.ins r.q).Perm (L.prog.ins s.q) := by
  have ip : IP S U G w := Beside.play Λ (p := p) (B := True) ⟨nil_, fun x _ n _ i => i.to x fun r m => by
      obtain ⟨j, m⟩ := mem_iff_getElem?.1 m; have l := n ▸ (List.getElem?_eq_some_iff.1 m).1; obtain ⟨t, b, c⟩ := x.recs j _ (getElem?_eq_getElem l); cases m.symm.trans b; exact .inl ⟨_, getElem_mem l, c⟩,
    fun x _ i => i.to x.le fun r m => by
      obtain ⟨l, e, t⟩ := x.recs; exact (mem_append.1 (show r.e ∈ _ from e ▸ mem_map_of_mem m)).imp (fun u => by obtain ⟨y, p, q⟩ := mem_map.1 u; exact ⟨y, p, by rw [← q]; rfl, fun _ => q.symm⟩) fun u n => (nomatch (t r.e u).1.symm.trans n),
    fun a s _ f c _ k i => i.emit Λ Ρ a s f c (kp k).1 (kp k).2.1 (kp k).2.2⟩ f (fun _ _ => trivial) a fun _ => trivial
  intro s ms r mr us n ek ei en' st; obtain ⟨κ, e⟩ := Option.ne_none_iff_exists'.1 n; have wi := a.winv f
  have nl {r} (m : r ∈ w.recs) (e : r.key = some κ) := ip r m (Bool.eq_false_iff.2 fun t => nomatch (HushGames.lie_key a r m t).symm.trans e) κ e
  have ps := nl ms e; have pr := nl mr (ek.trans e); rw [ei, en'] at pr
  obtain ⟨j, mj⟩ := mem_iff_getElem?.1 ms; obtain ⟨-, _, _, _, _, _, _, -, h1, ⟨-, -, -, h2, -⟩, -⟩ := (go (p.play Λ f a)).ur j s mj us; obtain ⟨-, _, _, _, _, h3⟩ := h2.act Λ a.acts; rw [← h1] at h3
  obtain ⟨g, k, _, _, _, _, x, e1, _, p1, p2, p3, p4, ⟨u, h, p5, p6, p7, p8⟩, p9, pa, pb, pc, pd⟩ := ps.resolve_left fun ⟨_, _, t⟩ => nomatch t.symm.trans h3
  obtain ⟨g', k', _, _, _, _, x', e2, _, q1, q2, q3, q4, ⟨u', h', q5, q6, q7, q8⟩, q9, qa, qb, qc, qd⟩ := pr.resolve_left fun ⟨_, _, t⟩ => nomatch t.symm.trans h3
  cases p1.symm.trans q1; have ec := Λ.uq _ _ q9 p9 (Option.some.inj (qa.symm.trans pa)); rw [ec] at qc qd
  obtain ⟨-, z, z1, z2⟩ := Ρ.act p2; obtain ⟨-, z', z3, z4⟩ := Ρ.act q2; obtain ⟨y, y1, rfl⟩ := mem_map.1 (p8 ▸ z1); obtain ⟨y', y2, rfl⟩ := mem_map.1 (q8 ▸ z3)
  have a1 := accs_eq Λ p5 p6 wi y1; have a2 := accs_eq Λ q5 q6 wi y2; obtain ⟨b1, b2⟩ := one_host Λ Ρ wi (p7.le p5) (q7.le q5) (a1 ▸ y1) (a2 ▸ y2) (z2.trans z4.symm)
  cases Λ.C.kid p3 q3 (Sg.ksi p3 q3 p4 q4 (by rw [p8, q8, a1, a2, b1])); cases p2.symm.trans q2
  refine (qd st).trans (.trans (.of_eq ?_) (pd st).symm); rw [pkI_cfg Λ, pkI_cfg Λ (g := g), b2, Option.some.inj (pb.symm.trans qb), en qc pc]
variable (en : LawE U G) (p : Plug S U G) (kp : ∀ {w e V l}, p.K w e V l → KL S U G w e l ∧ KO S U A w e l ∧ QP w e e.st.2) (go : ∀ {w}, p.Gl w → GO S U G A w) (f : G.wf = true) (a : Play U G w)
include en kp go f a
theorem picks : HushGames.PicksS w := fun s m r u b c d e g t => picks0 Λ Sg Ρ en p kp go f a s m r u b c d e g fun y v => .inl (t y v)
/-- QUIET: equal copies with no open plan pick equal inputs -/
theorem picksT (O : LawO L S U G Λ.A) : HushGames.PicksT w := fun s m r u b c d e g t => picks0 Λ Sg Ρ en p kp go f a s m r u b c d e g fun y v => (t y v).imp_right fun t z o i k q pl tx al => by
  obtain ⟨u, um, uu, ub, _, _, us, l⟩ := t z o i; have go := go (p.play Λ f a); obtain ⟨j, um'⟩ := mem_iff_getElem?.1 um
  obtain ⟨-, _, _, _, _, _, p1, (e1 : u.q = _), -, ⟨-, u1, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, w1, w2, w3, -⟩, -⟩, w4, w5, -⟩ := go.ur _ _ um' uu
  obtain ⟨pu, wu, _, dr⟩ := go.sb.scr u um _ us; rw [e1] at dr; obtain ⟨_, ⟨⟩, -, -, t1⟩ := Λ.P.fits (a.acts _ _ w1) w2 w3 u1 (w5 pu wu) w4 dr
  have := t1 _ ((O.same pl u1 (up_inj Λ (by rw [tx, ← ub, e1]; exact (Λ.P.about ..).1))).2 _ al); have := Λ.C.fin; omega
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.picksT
#print axioms LedgerRules.ConsentProgram.picks
