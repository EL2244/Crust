import WalletProgram.AlarmLockStep
import WalletProgram.SnapshotPlay
/-! LIVE at a request: a live plan's inputs are not taken; a long act gets its window. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre Sup Two Play emit LawN actOf scr sub Pay Hon credit)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (fit : Nat → Pay N.I → Bool → Prop)
structure LawLk : Prop where
  aid : ∀ {i a n}, U.act i a → L.aid n = L.aid i → n = i
  /-- the end on the pages of a host's request is the plan's end, on a row where it lives -/
  till : ∀ {g k p a rd d u r s n y l0 l i y' ln lg v x' g' a' ch' ins' pl' co'}, U.act i (.pay y' ln lg v) → Is L k i y' ln lg v.isSome x' → (L.fn g').build a' k ch' x' ins' pl' co' = some p → U.plan k p → CardOk L U G g k u d →
    (L.fn g).cdAcct d = E.acct p → Drew U G u (g.grp, .press r (E.req a k p rd d)) (.pay s n) y → Alive p l0 → N.row l0 = N.row l → l ≤ s.till → Alive p l
  /-- the inputs of a mined plan are credited to no honest key -/
  spent : ∀ {g k p c y}, U.host g k → (∀ y ∈ S.ks k, Hon U G y) → U.plan k p → FndA L S U k p → U.ch c → L.up (E.txid p) ∈ mined c → Hon U G y → ∀ i ∈ E.ins p, L.up i ∉ (credit y 0 c).map (·.1.id)
  long : ∀ {g k p a rd d u r s n y i y' ln v x' a' ch ins pl co}, U.act i (.pay y' ln true v) → Is L k i y' ln true v.isSome x' → (L.fn g).build a' k ch x' ins pl co = some p → U.plan k p → CardOk L U G g k u d →
    (L.fn g).cdAcct d = E.acct p → Drew U G u (g.grp, .press r (E.req a k p rd d)) (.pay s n) y → fit ch.length y' ln → min y'.till (ch.length + 4 * N.life) ≤ s.till + 8
/-- Request u took an input of request r, which the line knew and the game held locked (t: the host as it sent u, a snapshot of Z), by one of four events:
    a request that no act of a host made names r's txid; r was superseded on the line; it shares its txid with another act; a request for its file was refused. -/
def Took (A : Prop) (Z w : World L.prog) (u r : HushGames.Rec L.prog) : Prop := let x := L.prog.about r.q; r.use = true ∧ r.id ≠ u.id ∧ (r.id, x) ∈ u.know ∧ (∃ j ∈ L.prog.ins r.q, j ∈ L.prog.ins u.q) ∧
  ∃ t ∈ Z.snaps, ((∃ m, .ask m u.id u.q ∈ t.st.2.out) ∧ (u.id, L.prog.about u.q) ∉ u.know ∧ (A → Fun u.know) ∧ t.ln.mix = false ∧ r.id ∉ t.ln.stop ∧ (x ∉ t.ln.nay ∨ (x, t.own) ∈ t.ln.sig)) ∧ ((∃ y ∈ w.recs, y.use = false ∧ L.prog.about y.q = x ∧ ∃ a j z, y.q = (a, .press j z)) ∨
  ∃ f ∈ t.st.2.s.sig.pl, L.nm f = (r.id, x) ∧ Alive f.2.2 u.seen.length ∧ (Sup w u.know (r.id, x) (L.prog.ins r.q) ∨ Two w r.id ∨ Rf w f.1))
def Exc (A : Prop) (Z w : World L.prog) : Prop := ∃ u ∈ w.recs, u.use = true ∧ ((∃ y ln d, w.acts[u.id]? = some (.pay y ln true d) ∧ ¬fit u.seen.length y ln) ∨ ∃ r ∈ w.recs, Took A Z w u r)
def HvL (_ : World L.prog) (_ : Nat × N.I → Prop) (r : Nat × L.prog.Req × Option Nat × List (Nat × N.I) × Chain N) : Prop := ∀ k p, U.plan k p → L.prog.about r.2.1 = L.up (E.txid p) → Alive p r.2.2.2.2.length
def GV (A : Prop) (Z w : World L.prog) : Prop := (.live ∈ w.alarm → Exc fit A Z w) ∧ HushGames.UR (HvL U) w
variable {S U G fit} (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (Lv : LawLk S U G fit) {A : Prop} {w v z Z : World L.prog} {e e' : HE L.prog} {V : List E.I} {h : HushGames.Host L.prog} {i : Nat} {g : Cfg N}
theorem Rf.le (x : Le w v) {j} : Rf w j → Rf v j := fun ⟨t, a, b, c⟩ => let ⟨s, p, _, _, q, _, _, r⟩ := x.rk a; ⟨s, p, r b, q ▸ c⟩
theorem two_le (x : Le w v) {j} : Two w j → Two v j := fun ⟨k, y, a, b, c⟩ => ⟨k, y, a, x.asked b, x.asked c⟩
theorem Exc.le (x : Le w v) : Exc fit A Z w → Exc fit A Z v := fun ⟨u, a, b, c⟩ => by
  obtain ⟨s, s0, s1, s2, s3, s4, s5, -⟩ := x.rk a; refine ⟨s, s0, s1.trans b, c.imp (fun ⟨y, l, d, p, q⟩ => ⟨y, l, d, s2 ▸ x.act p, s5 ▸ q⟩) fun ⟨r, p, q⟩ => ?_⟩
  obtain ⟨t, t0, t1, t2, t3, -⟩ := x.rk p; refine ⟨t, t0, ?_⟩; unfold Took at q ⊢; rw [t1, t2, t3, s2, s3, s4, s5]; refine q.imp_right (.imp_right (.imp_right (.imp_right (.imp fun _ => .imp_right <| .imp_right <| .imp (fun ⟨o, o1, o2⟩ => ?_) fun ⟨f, f1, f2, f3, f4⟩ =>
    ⟨f, f1, f2, f3, f4.imp (.le x [] fun _ => id) (.imp (two_le x) (.le x))⟩))))
  obtain ⟨n, n0, n1, -, n3, -⟩ := x.rk o1; exact ⟨n, n0, n1 ▸ n3 ▸ o2⟩
theorem GV.to (a : GV U fit A Z w) (x : Le w v) (l : .live ∈ v.alarm → .live ∈ w.alarm) (n : v.recs.length = w.recs.length) : GV U fit A Z v := ⟨fun t => (a.1 (l t)).le x, a.2.same x (fun _ _ => id) n⟩
theorem Stp.to (x : Le w v) {l p} (k : e'.know = l ++ e.know) (s : (L.nm p).1 ∈ e.stop → Stp v e' p) (a : Stp w e p) : Stp v e' p := a.elim s fun a => .inr (a.imp (k ▸ .le x l fun _ => id) (two_le x))
theorem QV.to {s : State (L.env g)} {X B} (q : QV A w e X s) (x : Le w v) (k : e'.know = e.know) (t : e.stop ⊆ e'.stop) (n : ∀ p ∈ s.sig.pl, X p → B p) : QV A v e' B s :=
  have st {p} : Stp w e p → Stp v e' p := Stp.to x (l := []) k fun o => .inl (t o)
  ⟨q.fl.mono fun _ _ _ o => ⟨fun r => (o.1 r).imp st fun ⟨y, a, b, c⟩ => ⟨y, a, n y a b, c⟩, fun r => (o.2 r).le x⟩, q.ds, fun y a p b => (q.lk y a p b).imp (k ▸ ·) (.imp (k ▸ ·) fun o f f1 f2 f3 => (o f f1 f2 f3).imp_right (.imp st (.le x))), k ▸ q.fk⟩
theorem KV.le (x : Le w v) {l} (k : KV A w e l) : KV A v e l := ⟨fun m => (k.1 m).to x rfl (fun _ => id) fun _ _ => id, k.2⟩
theorem KO.kn (k : KO S U False w e []) (m : M S U G w e' e.st.2 V) (mx : e.mix = false) : ∀ p ∈ e.st.2.s.sig.pl, L.nm p ∈ e.know := fun p u => by
  cases y : e.st.2.s.sig.kv; simp [State.sig, (m.nil (kv_none.1 y)).2.1] at u; exact ((k.pl _ y p u).resolve_right fun n => by simpa using n.1).2 mx
include Λ O
theorem Vd.up (wi : WInv U G w) (ci : CI w) {k x c d} {q : E.Q} (a : Vd S U (g.grp, g.born) k x (d.drop N.fin)) (m : c ∈ w.chains) (u : d ∈ w.chains) (l : d.length ≤ c.length) {k'} (p : U.plan k' q.plan) (t : L.up (E.txid q.plan) = x) :
    (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).void q = true := by
  obtain ⟨g', y, -, q2, q3, q4, q5⟩ := a; obtain ⟨t', ht⟩ := ci.under u m l
  have vd := void_up (Λ.P.lives y.plan) q5 ((keptOf L S g' k c).take t'.length); rw [show d.drop N.fin = c.drop t'.length by rw [← ht]; simp, ← kept_drop t'.length, take_append_drop] at vd
  have ch (g) : ∀ c, chOf L S g c = chOf L S ⟨g.grp, g.born, 0, 0⟩ c := fun c => by induction c with | nil => rfl | cons b c i => simp only [chOf, i, Λ.X.blk g]
  replace vd : (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).void y = true := by unfold keptOf at vd ⊢; rw [ch] at vd ⊢; obtain ⟨_, _, _, _⟩ := g; obtain ⟨_, _, _, _⟩ := g'; cases q2; exact vd
  have tx := up_inj Λ (t.trans q4.symm); have sm := O.same p q3 tx; refine Bool.of_not_eq_false fun n => ?_; have al := sm.2 _ (alive' n); generalize viewOf .. = v at *
  simp only [View.void, Bool.or_eq_false_iff, tx, sm.1.contains_eq] at n; simp only [View.void, n.1.1, al.2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at vd; have := al.1; simp at vd; omega
include Lv
theorem KV.step {b : HushGames.Host L.prog} {x co} (on : HushGames.PlugPrims.Once A w x) (j : J S U G w h.e V) (kl : KL S U G w h.e []) (k : KO S U False w h.e []) (kv : KV A w h.e []) (pre : Pre G w h x) (bk : Book G w h x b) : let h0 := { h.st.2 with out := [] }
    Cx U G w b.e h0 x co → M S U G w b.e h0 V → let t := h0.step (1000 * w.now) co x; ∀ a c, KV A w { b.e with st := ⟨_, t⟩, got := a, gots := c } t.out := fun cx m => by
  have od {p} (o : Old w h.e p) : Old w b.e p := by unfold Old; rw [bk.e]; exact o
  have ek : b.e.know = h.e.know ∧ b.e.mix = h.e.mix := by rw [bk.e]; exact ⟨rfl, rfl⟩
  have q0 (mx : b.e.mix = false) {X} : QV A w b.e X h.st.2.s := (kv.1 (ek.2 ▸ mx)).to (.refl w) ek.1 (show _ ⊆ b.ln.stop from bk.stop ▸ subset_append_right ..) fun p u n => absurd (k.kn j.m (ek.2 ▸ mx) p u) n
  have k0 (px : Pay? x) : ∃ k, k ∈ h.st.2.s.sig.kv := by obtain ⟨_, _, _, _, _, _, _, rfl⟩ := px; obtain ⟨s, u⟩ := Option.isSome_iff_exists.1 pre.2.2.1; exact (j.m.shown s u).imp fun _ => (·.1)
  obtain ⟨V', m', -, q, ns, -, qv⟩ := pstep Λ (Q := fun t V => QO S U False w b.e _ x t V ∧ (∀ y ∈ t.out, Ns t y) ∧ ((∃ j, x = .drop j) → ∀ y ∈ t.out, Dull y) ∧
      (Pay? x → (t.s.sig.kv = h.st.2.s.sig.kv ∧ t.s.sig.top = h.st.2.s.sig.top) ∧ h.st.2.s.sig.pl ⊆ t.s.sig.pl ∧ (b.e.mix = false → QV A w b.e (Nn h.st.2) t.s))) cx m
    (fun t p q d => ⟨⟨by rw [p, q]; exact k.fa, by rw [p, q]; exact fun n f u y s => od (k.fs n f u y s), .inr ⟨by rw [p]; exact fun y u z s => od ((k.pl y u z s).resolve_right fun ⟨⟨_, r, _⟩, _⟩ => nomatch r), by
      rintro i _ _ _ _ _ _ rfl; exact ⟨p ▸ rfl, d, p ▸ fun _ => id, nofun, .inl (p ▸ k.sure)⟩⟩⟩, fun y u => .dull (d y u), fun _ => d, fun _ => by rw [p]; exact ⟨⟨rfl, rfl⟩, fun _ => id, fun mx => q0 mx⟩⟩)
    fun m1 f ⟨q, ns, dr, qv⟩ a _ μ m2 => ⟨q.mic Λ cx (by
      rintro _ _ _ _ _ _ _ rfl; refine ⟨⟨_, bk.armed⟩, fun n => (k0 ⟨_, _, _, _, _, _, _, rfl⟩).elim fun _ u => (nomatch n.symm.trans u), fun k0 u d d1 d2 => ?_⟩
      have := pre.2.2.2; rwa [tip_kv (s := h.st) u, ← d2, HushGames.chain_eq Λ.uq cx.wi.ch d1] at this) m.inv.sig.fn m1 m2 a μ, by
      obtain ⟨⟨_, _, _, _, _, _, _, rfl, ⟨o, o1, o2⟩, p, p1, p2⟩, -⟩ | ⟨old, D⟩ := q.pl
      · cases a with
        | lost d => exact absurd (d o o1) o2
        | word _ _ _ d => exact d.elim (fun d => absurd (d o o1) o2) fun d => absurd p2 (d p p1)
        | doubt d => obtain ⟨q, u, rfl⟩ := mem_map.1 p1; exact absurd p2 (d q u)
        | feed _ d => simp at d
        | plain d => exact absurd rfl (d.2.1 _ _ _ _ _ _ _)
      refine ⟨μ.ns Λ rfl m1 m2 a f (·.elim (fun ⟨_, _, _, _, _, _, _, t⟩ => (D _ _ _ _ _ _ _ t).2.1) dr) ns, ?_, fun px => ?_⟩
      · rintro ⟨_, rfl⟩ y u; obtain ⟨-, -, l, eo, gn, -⟩ := μ.em; refine (mem_append.1 (eo ▸ u)).elim (dr ⟨_, rfl⟩ y) fun u => ?_; obtain ⟨o, o1, o2⟩ := gn y u; refine o2.low ?_
        cases a; rotate_left; simp_all; (have t := ‹(∀ _, _ ≠ _) ∧ _›; exact absurd rfl (t.1 _))
        rcases step_out o1 with s | ⟨_, rfl⟩; rotate_left; trivial
        rcases dull (c := ‹Ctx _›) (.inr (.inl ⟨_, rfl⟩)) o s with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
      · obtain ⟨⟨s1, s0⟩, s2, s3⟩ := qv px; obtain ⟨y, u⟩ := k0 px; have ⟨_, _, _, _, _, _, _, t⟩ := px
        exact (QV.mic Λ cx (fun t j _ _ _ o z s r => by
          obtain ⟨n, n1, n2⟩ := any_eq_true.1 ((kl.2.pl y u).2 z (ek.1 ▸ s)).1; simp only [Bool.and_eq_true, beq_iff_eq] at n2; exact on t _ _ _ _ o n n1 n2.1.1 (n2.1.2.trans r)) m1 a μ px (s1 ▸ u) s1 s0 (D _ _ _ _ _ _ _ t).2.2.1 s2).imp_right (.imp_right fun r mx => r (fun p s => (old _ (s1 ▸ u) p s).2 mx) (s3 mx))⟩
  refine fun _ _ => ⟨fun (mx : b.e.mix = false) => QV.to (e := b.e) (X := (L.nm · ∉ b.e.know)) ?_ (.refl w) rfl (fun _ => id) fun _ _ => id, ns⟩; by_cases px : Pay? x
  · obtain ⟨⟨s1, -⟩, -, s3⟩ := qv px; obtain ⟨y, u⟩ := k0 px; refine (s3 mx).to (.refl w) rfl (fun _ => id) fun n n1 ⟨n2, n3⟩ kn => ?_; obtain ⟨sz, f, rfl, nv⟩ := n3 y u
    rcases ((kl.2.pl y u).2 _ (ek.1 ▸ kn)).2 with ⟨p, p1, -, p2⟩ | ⟨d, d1, d2, d3, -⟩; exact n2 p p1 (up_inj Λ p2)
    obtain ⟨c, c1, c2, -⟩ := (j.m.key y u).2.1; obtain ⟨v1, v2, -⟩ := j.m.view Λ cx.wi u c1 c2; have u' := s1 ▸ u; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, bd, -⟩ := m'.blt u' n1
    obtain ⟨y0, y1, rfl⟩ := Option.map_eq_some_iff.1 u'; obtain ⟨f', f1, f2⟩ := mem_map.1 n1
    rw [v1] at nv; exact nomatch nv.symm.trans (d3.up Λ O cx.wi cx.ci c1 d1 (v2 ▸ sz ▸ d2) ⟨_, _, cx.u1, ⟨y0, y1, rfl⟩, ⟨f', f1, congrArg (·.2.2) f2⟩, _, _, _, _, _, _, _, bd⟩ rfl)
  have r := All.host (h := { h.st.2 with out := [] }) (now := 1000 * w.now) (co := co) (x := x) (Fl.mo (L := L) (w := w) (e := b.e) (g := h.st.1) (Q := Mem (E := L.env h.st.1) h.st.2.s)) ((q0 mx (X := fun _ => False)).fl.and (All.mem _)) (fun _ _ _ _ _ _ _ t => px ⟨_, _, _, _, _, _, _, t⟩)
    (by rintro n rfl y y1 y2 p _ _ t o; refine ⟨⟨fun _ => .inl (.inl ?_), o.1.2⟩, o.2⟩
        obtain ⟨k1, u⟩ := Option.ne_none_iff_exists'.1 fun n : h.st.2.s.sig.kv = none => not_mem_nil ((j.m.nil (kv_none.1 n)).2.1 ▸ y1)
        cases j.m.inv.sig.fn _ (o.2.pl' fun n => nomatch (kv_none.2 n).symm.trans u) _ (mem_map_of_mem y1) t
        obtain ⟨s1, _, _, _, _, s2⟩ := (j.m.blt u (mem_map_of_mem y1)).act Λ cx.ua; show _ ∈ b.ln.stop; rw [bk.stop, Lv.aid (cx.ua _ _ s2) (y2.symm.trans s1.symm)]; exact mem_cons_self)
    (by rintro _ _ _ _ rfl n1 p _ _ rfl o; refine ⟨⟨o.1.1, fun _ => pre.elim (fun ⟨r, a, b, c, _⟩ => ⟨r, a, c, _, _, b⟩) fun t => ?_⟩, o.2⟩
        obtain ⟨y, y1, -⟩ := j.own.own.2 t.1; have f := cx.wi.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have f := f.2 y (h.e.mem y1)
        have : (L.env h.st.1).n = y.mem.length := by rw [show h.st.1 = _ from j.own.cfg, HE.cfg, Option.mem_def.1 y1]; rfl
        omega)
  refine ⟨r.mono fun _ _ _ o => ⟨fun s => .inl ((o.1.1 s).resolve_right fun ⟨_, _, n, _⟩ => n), o.1.2⟩, fun p p' s s' => let ⟨_, _, s⟩ := r.at s; let ⟨_, _, s'⟩ := r.at s'; (q0 mx (X := fun _ => False)).ds _ _ s.2 s'.2,
    fun y u p s => .inl (((q.pl.resolve_left fun ⟨⟨_, _, _, _, _, _, _, t, _⟩, _⟩ => px ⟨_, _, _, _, _, _, _, t⟩).1 y u p s).2 mx), (q0 mx (X := fun _ => False)).fk⟩
theorem KV.emit {co x y l} (zq : ∀ t ∈ ((y :: l).foldl (emit G i co) w).hosts[i]?, t ∈ Z.snaps) (yo : y ∈ h.st.2.out) (a : Hot S U G z w i h V) (le : Le (emit G i co w y) z) (f : Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a)
    (go : GO S U G False w) (kl : KL S U G w h.e (y :: l)) (ko : KO S U False w h.e (y :: l)) (gv : GV U fit A Z w) (k : KV A w h.e (y :: l)) : GV U fit A Z (emit G i co w y) ∧ ∀ t ∈ (emit G i co w y).hosts[i]?, KV A (emit G i co w y) t.e l := by
  have fm := HushGames.emit_fm (E := G) i co w y; have wv := fm.le; obtain ⟨t, ht, fx, -⟩ := ((HushGames.emit_ef (E := G) (co := co) a.at' y).1.get a.at').1
  have es : t.e.st = h.e.st := (congrArg HE.st fx :); have em : t.e.mix = h.e.mix := (congrArg HE.mix fx :); have ua := (a.fin.ins.le a.le).act
  have kt (q : h.e.mix = false → QV A (HushGames.emit G i co w y) t.e (L.nm · ∉ t.e.know) h.st.2.s) : ∀ t ∈ (HushGames.emit G i co w y).hosts[i]?, KV A (HushGames.emit G i co w y) t.e l := fun _ u => by
    cases ht.symm.trans u; unfold KV; rw [es, em]; exact ⟨q, fun o u => k.2 o (mem_cons_of_mem _ u)⟩
  have kt0 (b : t.ln.know = h.ln.know) (s : h.ln.stop ⊆ t.ln.stop) := kt fun mx => (k.1 mx).to wv b s fun _ _ n => by rwa [show t.e.know = _ from b]
  -- p0 is in work and known: its act may leave stop
  have kt1 {k0 p0 n} (u : k0 ∈ h.st.2.s.sig.kv) (pm : p0 ∈ h.st.2.s.sig.pl) (ps : (p0.1, false) ∈ h.st.2.s.sig.st) (b : t.ln.know = n ++ h.ln.know) (b' : n = [] ∨ n = [L.nm p0] ∧ L.nm p0 ∉ h.ln.know) (old : ∀ p ∈ h.st.2.s.sig.pl, p ≠ p0 → Old w h.e p) (k0' : h.e.mix = false → L.nm p0 ∈ t.ln.know)
      (s : ∀ j ∈ h.ln.stop, j ∈ t.ln.stop ∨ j = (L.nm p0).1 ∨ Two w j) (nw : h.e.mix = false → L.nm p0 ∉ h.ln.know → ∃ r ∈ (HushGames.emit G i co w y).recs, r.use = true ∧ (r.id, L.prog.about r.q) ∈ n ∧ L.prog.ins r.q = (E.ins p0.2.2).map L.up) := kt fun mx => by
    have q := k.1 mx; have kn (p) (o : p ∈ h.st.2.s.sig.pl) : L.nm p ∈ t.ln.know := by by_cases e : p = p0; exact e ▸ k0' mx; exact b ▸ mem_append_right _ ((old p o e).2 mx)
    refine ⟨⟨fun f o => ⟨fun st => .inl ?_, fun r => ((q.fl.1 f o).2 r).le wv⟩, fun n => nomatch (kv_none.2 n).symm.trans u⟩, q.ds, fun _ _ p o => .inl (kn p o), fun t => by
      rw [show HushGames.HE.know _ = _ from b]; rcases b' with rfl | ⟨rfl, o⟩; exact q.fk t; have z := ((q.lk _ u _ pm).resolve_left o).1 t
      rintro c (_ | ⟨_, c1⟩) d (_ | ⟨_, d1⟩) e; rfl; exact absurd e.symm (z d d1); exact absurd e (z c c1); exact q.fk t c c1 d d1 e⟩
    have fm : f.id ∈ h.st.2.s.sig.pl := mem_map_of_mem o
    have ne : f.id ≠ p0 := fun e => nomatch st.symm.trans (congrArg (·.2) (a.j.m.inv.sig.fs _ (mem_map_of_mem o) _ ps (congrArg (·.1) e)))
    have sib (e : (L.nm f.id).1 = (L.nm p0).1) : Stp (HushGames.emit G i co w y) t.e f.id := .inr (.inl (.inl ⟨(L.nm p0).2, fun r => ne (q.ds _ _ (.pl fm) (.pl pm) (up_inj Λ r).symm), e ▸ k0' mx⟩))
    rcases (q.fl.1 f o).1 st with r | ⟨p, r1, r2, -, r3⟩; exact r.to (e := h.e) wv b fun r => (s _ r).elim .inl (·.elim sib fun r => .inr (.inr (two_le wv r)))
    obtain rfl : p = p0 := Classical.byContradiction fun e => r2 ((old p r1 e).2 mx)
    refine r3.elim (fun e => sib (congrArg L.unaid e)) fun ⟨j, j1, j2⟩ => ?_; obtain ⟨r, s1, s2, s3, s4⟩ := nw mx r2; obtain ⟨c, d, e⟩ := append_of_mem ((old _ fm ne).2 mx)
    exact .inr (.inl (.inr ⟨n ++ c, d, b.trans (by rw [show h.ln.know = _ from e, append_assoc]), r, s1, s2, mem_append_left _ s3, _, s4 ▸ mem_map_of_mem j2, mem_map_of_mem j1⟩))
  by_cases n : ∀ m j q, y ≠ .ask m j q
  · obtain ⟨-, q, r⟩ := HushGames.emit_once (E := G) (co := co) a.at' n; obtain ⟨p, s⟩ := HushGames.emit_live (E := G) (co := co) a.at' n; refine ⟨gv.to wv p (by rw [q]), ?_⟩
    by_cases o : ∃ s f, y = .send s f; rotate_left; exact kt0 (r t ht) fun j u => (s t ht j u).resolve_right fun ⟨_, _, e, _⟩ => o ⟨_, _, e⟩
    obtain ⟨_, _, rfl⟩ := o; obtain ⟨p0, p1, p2, p3⟩ := k.2 _ mem_cons_self; obtain ⟨k0, u⟩ : ∃ k, k ∈ h.st.2.s.sig.kv := by cases f; exact False.elim ‹Dull (.send ..)›; exact ⟨_, (‹Lit ..›).1⟩
    have old (p) (o) := (ko.pl _ u p o).resolve_right fun o => (o.2.1 _ mem_cons_self).elim id nofun
    refine kt1 (n := []) u p1 p2 (r t ht) (.inl rfl) (fun p o _ => old p o) (fun mx => r t ht ▸ (old _ p1).2 mx) (fun j o => (s t ht j o).imp_right ?_) fun mx o => absurd ((old _ p1).2 mx) o
    rintro ⟨_, _, ⟨⟩, o⟩; exact Classical.or_iff_not_imp_left.2 fun e => ⟨_, _, Ne.symm e, o, p3 ▸ (old _ p1).1⟩
  simp only [Classical.not_forall, Classical.not_not] at n; obtain ⟨m, j, q, rfl⟩ := n; have dr := @Hot.drew _ _ _ _ _ _ _ _ _ _ _ a co m j q
  have ee : HushGames.emit G i co w (.ask m j q) = HushGames.onAsk G w i h ((w.chain (L.prog.tip h.st)).getD []) co m j q := by unfold HushGames.emit; rw [a.at']
  obtain ⟨-, ⟨r, r1, r2, -⟩, -⟩ := HushGames.ask_once (E := G) (m := m) (id := j) (q := q) (c := (w.chain (L.prog.tip h.st)).getD []) (co := co) a.at'
  obtain ⟨al, kn⟩ := HushGames.ask_live (E := G) (m := m) (id := j) (q := q) (c := (w.chain (L.prog.tip h.st)).getD []) (co := co) a.at'; rw [← ee] at al r1 kn; obtain ⟨k1, k2⟩ := kn t ht; clear kn
  have rm : r ∈ (HushGames.emit G i co w (.ask m j q)).recs := r1 ▸ mem_append_right _ mem_cons_self
  have gt (b : .live ∈ (HushGames.emit G i co w (.ask m j q)).alarm → .live ∈ w.alarm ∨ Exc fit A Z (HushGames.emit G i co w (.ask m j q))) (c : r.use = true → HvL U w (fun _ => True) r.k.2) : GV U fit A Z (HushGames.emit G i co w (.ask m j q)) :=
    ⟨fun t => (b t).elim (fun t => (gv.1 t).le wv) id, gv.2.le wv (fun _ _ => id) fun n s o u us => by
      rw [r1, getElem?_append_right o] at u; have : n = w.recs.length := by have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega
      subst this; simp at u; subst u; exact c us⟩
  by_cases hu : ∃ y0 ln lg dd, actOf G w h m j q = some (.pay y0 ln lg dd); rotate_left
  · refine ⟨gt (fun t => .inl ((al t).resolve_right fun ⟨_, _, _, _, e, _⟩ => hu ⟨_, _, _, _, e⟩)) fun t => ?_, kt0 ?_ fun n u => (k2 n u).resolve_right ?_⟩ <;> generalize actOf G w h m j q = b at r2 k1 k2 hu <;> rcases b with _ | _ | _ | _ <;>
      first | exact absurd ⟨_, _, _, _, rfl⟩ hu | exact k1 | (simp; done) | (have := (congrArg (·.1) r2).symm.trans t; cases this)
  obtain ⟨y0, ln, lg, dd, t0⟩ := hu; have ⟨t1, t2⟩ := HushGames.actOf_mem t0; rw [t0] at r2 k1 k2; dsimp only at r2 k1 k2
  cases f with
  | dull d => exact d.elim
  | key p _ s => exact absurd (kl.1 s) t2
  | shw p => exact nomatch t1.symm.trans (ac _ _ _ _ p)
  | @press k0 p _ d a' rd lt pm md cd =>
  have ab : L.prog.about (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd d)) = _ := (Λ.P.about ..).1; have ai : L.prog.ins (h.st.1.grp, .press p.1 (E.req a' k0.1 p.2.2 rd d)) = _ := (Λ.P.about ..).2; rw [ab] at al k1; rw [ai] at al
  obtain ⟨c, c1, c2, c3, -, -, bo⟩ := a.fresh Λ lt; rw [c2] at al r2; simp only [Option.getD_some] at r2 al
  have e1 : r.use = _ := congrArg (·.1) r2; have e2 : r.id = _ := congrArg (·.2.1) r2; have e3 : r.q = _ := congrArg (·.2.2.1) r2; have e5 : r.know = _ := congrArg (·.2.2.2.2.1) r2; have e6 : r.seen = _ := congrArg (·.2.2.2.2.2) r2; dsimp only at e1 e2 e3 e5 e6
  obtain ⟨_, s1, _, s2, s3, ps, av⟩ := k.2 _ mem_cons_self; cases lt.1.symm.trans s1; cases a.j.m.inv.sig.fn _ s2 _ pm s3; obtain ⟨vw, -, ln'⟩ := a.j.m.view Λ a.wi lt.1 c1 c3; rw [ln'] at av
  obtain ⟨l1, l2⟩ := kl.2.pl _ lt.1; have pl {f} (u : f ∈ h.st.2.s.sig.pl) : U.plan k0.1 f.2.2 := (l1 f u).2.elim (·.1) (·.1)
  refine ⟨gt (fun t => (al t).imp_right fun ⟨_, _, _, _, t, o⟩ => ⟨r, rm, e1, ?A⟩) fun _ k' p' o s => ?B, kt1 lt.1 pm ps k1 (by split; exact .inr ⟨rfl, (‹_ ∧ _›).2⟩; exact .inl rfl) (fun f u ne => (ko.pl _ lt.1 f u).resolve_right fun o => ne ?C) (fun _ => by rw [k1]; split <;> simp_all)
    (fun j u => (k2 j u).imp_right fun o => .inl o.2) fun _ o => ⟨r, rm, e1, by rw [e2, e3, ab, if_pos ⟨rfl, o⟩]; exact mem_cons_self, e3 ▸ ai⟩⟩
  case B => dsimp only at s ⊢; rw [e3, ab] at s; exact e6 ▸ (O.same (pl pm) o (up_inj Λ s)).2 _ av
  case C => obtain ⟨_, _, _, e⟩ := (o.2.1 _ mem_cons_self).resolve_left id; exact a.j.m.inv.sig.fn _ u _ pm (by injection e with _ _ e; injection e with _ e; injection e with e; exact e.symm)
  cases t0.symm.trans t; refine o.symm.imp (fun ⟨o1, o2, s, _, o3, o4⟩ => ⟨y0, ln, dd, by rw [e2, ← o2]; exact wv.act t1, fun ft => ?_⟩) fun ⟨o1, mx, r0, q0, q1, q2, q3, q4, q5, q6, q7, j, j1, j2⟩ => ⟨r0, r1 ▸ mem_append_left _ q0, q1, e2 ▸ q2, e5 ▸ q3, ⟨j, j1, e3 ▸ ai ▸ j2⟩, ?_⟩
  · obtain ⟨-, -, n, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, -⟩ := (ko.pl _ lt.1 p pm).resolve_left fun o => nomatch o.1.symm.trans (HushGames.first_none o1 _)
    cases show L.unaid p.2.1 = n by rw [b2, Λ.C.aid (ua _ _ b1)]
    cases b1.symm.trans t1; subst o2; obtain ⟨u, _, o, d1⟩ := dr le o3
    have := Lv.long (ua _ _ t1) b3 b4 (pl pm) ((a.j.m.tie a.wi lt.1 md o).2.2.imp_right fun ⟨l, x, _, y⟩ => ⟨⟨l, x, y⟩, (a.j.m.tie a.wi lt.1 md o).1⟩) cd d1 (ln' ▸ e6 ▸ ft); rw [ln'] at this; exact Nat.not_le.2 o4 this
  obtain ⟨n0, q0'⟩ := mem_iff_getElem?.1 q0; obtain ⟨-, g0, k', _, _, _, p', (e0 : r0.q = _), -, ⟨u1, u0, u2, -, w0, -, u3, e', u4, u5⟩, -⟩ := go.ur _ _ q0' q1
  have a0 : L.prog.about r0.q = L.up (E.txid p'.2.2) := e0 ▸ (Λ.P.about ..).1; have i0 : L.prog.ins r0.q = (E.ins p'.2.2).map L.up := e0 ▸ (Λ.P.about ..).2
  have a1 : Alive p'.2.2 r0.seen.length := gv.2 _ _ q0' q1 _ _ u0 a0
  obtain ⟨tz, z1, z2, z3, z4⟩ := HushGames.emits_less (E := G) (co := co) (_ :: l) a.at'; have z5 : tz.st = h.st := (congrArg HE.st z2 :)
  refine ⟨tz, zq _ z1, ⟨⟨m, by rw [z5, e2, e3]; exact yo⟩, by rwa [e2, e3, e5, ab], e5 ▸ (k.1 mx).fk, (congrArg HE.mix z2 :).trans mx, fun o => q7.1 (z3 o), q7.2.imp (fun o s => o (z4 s)) fun o => by
    rwa [show tz.own = h.own from (congrArg HE.own z2 :), show tz.ln.sig = h.ln.sig from (congrArg HE.sig z2 :)]⟩, ?_⟩
  rw [z5]; refine Classical.or_iff_not_imp_left.2 fun nl => ?_
  have a2 : Alive p'.2.2 c.length := by
    obtain ⟨u, um, ub, s, _, us, ut⟩ := HushGames.till_scr (w := w) (x := L.prog.about r0.q) fun t => by
      obtain ⟨-, d, d1, d2, _, d3, -⟩ := (a.j.m.key _ lt.1).2.2 lt.2.2.2.1; cases Λ.uq _ _ (a.wi.ch _ d1) (a.wi.ch _ c1) (d2.trans c3.symm); cases c; cases d3; simp [t] at q6
    obtain ⟨pu, wu, _, dr⟩ := go.sb.scr u um _ us
    have pr : ∃ a j z, u.q = (a, .press j z) := by generalize u.q = q at dr; obtain ⟨_, q⟩ := q; have := Λ.K.kind dr; cases q <;> first | exact this.elim | exact ⟨_, _, _, rfl⟩
    obtain ⟨_, um'⟩ := mem_iff_getElem?.1 um; obtain ⟨-, _, _, _, _, _, p1, (e1 : u.q = _), -, ⟨-, v1, -, ⟨_, _, _, _, _, _, _, _, _, _, _, _, w1, w2, w3, -⟩, -⟩, w4, w5, -⟩ :=
      go.ur _ _ um' (Bool.of_not_eq_false fun o => nl ⟨u, r1 ▸ mem_append_left _ um, o, ub, pr⟩)
    have a3 : E.txid p'.2.2 = E.txid p1.2.2 := up_inj Λ (by rw [← a0, ← ub, e1]; exact (Λ.P.about ..).1)
    rw [e1] at dr
    exact (O.same v1 u0 a3.symm).2 _ (Lv.till (ua _ _ w1) w2 w3 v1 (w5 pu wu) w4 dr ((O.same u0 v1 a3).2 _ a1) q4 (ut ▸ q6))
  have ky := (a.j.m.keys Λ a.wi a.j.own lt.1).1; rw [held_ids ky] at q5; have hk := (a.j.m.key _ lt.1).1; have ch := a.wi.ch _ c1
  rw [i0] at j1; obtain ⟨j, j3, rfl⟩ := mem_map.1 j1; obtain ⟨_, j4, j5⟩ := mem_map.1 j2; cases up_inj Λ j5
  have nv {k} {f : E.Q} (o : U.plan k f.plan) (t : E.txid p'.2.2 = E.txid f.plan) (vd : k0.2.1.void f = true) : False := by
    have sm := O.same u0 o t; have al := sm.2 _ a2; simp only [View.void, Bool.or_eq_true, Bool.and_eq_true, any_eq_true, decide_eq_true_eq, contains_iff_mem, Bool.not_eq_true', ln'] at vd
    rcases vd with (((⟨x, x1, x2, x3⟩ | ⟨x, x1, x2⟩) | ⟨x, x1, -⟩) | o) | o
    · exact absurd (HushGames.sub_mem q5 (i0 ▸ mem_map_of_mem (sm.1.symm.subset x3))) (O.dead hk ch bo x (vw ▸ x1) x2)
    · rw [vw, viewOf_eq] at x1; obtain ⟨_, o1, o2⟩ := mem_stamp.1 ⟨x.2, x1⟩; obtain ⟨o, o3, rfl⟩ := mem_map.1 o1
      obtain ⟨_, s1, s2⟩ := mem_map.1 (HushGames.sub_mem q5 (i0 ▸ j1)); obtain ⟨y, s3, s4⟩ := mem_flatMap.1 s1; obtain ⟨n, s5, rfl⟩ := mem_map.1 s4; have s3 := (mem_filter.1 s3).1; rw [ky] at s3; obtain ⟨y, s6, rfl⟩ := mem_map.1 s3
      exact absurd (mem_map.2 ⟨n, s5, s2⟩) (Lv.spent u1 (fun y u => by rw [u4] at u; obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact u3.hon (u5 u')) u0 u2 ch (((Option.some.inj x2).trans t.symm) ▸ O.seen hk ch o o3 o2) (a.wi.hon (OnceProperty.accs_sub a.j.own s6)) j j3)
    · rw [vw, viewOf_eq] at x1; obtain ⟨_, -, o⟩ := mem_stamp.1 ⟨x.2, x1⟩; cases o
    · have := al.1; omega
    · exact nomatch o.symm.trans al.2
  rcases (l2 _ q3).2 with ⟨_, f1, f2, f3⟩ | ⟨d, d1, d2, d3, -⟩
  · obtain ⟨f, -, rfl⟩ := mem_map.1 f1; have tx := up_inj Λ (a0.symm.trans f3.symm); have sm := O.same u0 (pl f1) tx; have nm : L.nm f.id = (r0.id, L.prog.about r0.q) := Prod.ext f2 f3
    refine ⟨_, f1, nm, e6 ▸ sm.2 _ a2, ?_⟩
    rcases (((k.1 mx).lk _ lt.1 p pm).resolve_left o1).2 f f1 (fun t => q2 (f2.symm.trans (congrArg L.unaid t))) ⟨j, sm.1.subset j3, j4⟩ with o | o | o
    · exact (nv (pl f1) tx o).elim
    · unfold Stp at o; rw [nm] at o; exact ((o.resolve_left q7.1).imp (e5 ▸ .le wv [] (i0 ▸ (sm.1.symm.map _).subset)) fun o => .inl (two_le wv o))
    · exact .inr (.inr (o.le wv))
  · let f : E.Q := { rid := p'.1, aid := p'.1, plan := p'.2.2, sent := 0, deleg := false }
    exact (nv (f := f) u0 rfl (vw ▸ d3.up Λ O a.wi a.ci c1 d1 (a.len Λ lt c1 c3 ▸ d2) u0 a0.symm)).elim
omit Λ O Lv in
theorem QV.boot {s : HE L.prog} (j : J S U G w e []) (n : e.st.2.s.core = none) (js : J S U G w s V) (f : e.st.2.fs = (L.prog.disk s.st).1) {X} (q : QV A w s (fun _ => False) s.st.2.s) : QV A w s X e.st.2.s := by
  have r {P} (a : All (E := L.env s.st.1) P s.st.2.s) : All (E := L.env e.st.1) P e.st.2.s := ⟨by simp [(j.m.nil n).2.1], fun _ k d u y t => by
    rw [(j.m.nil n).2.2, f] at u; have := js.m.nil; generalize s.st = o at a u this; obtain ⟨g, h⟩ := o; simp only [Link.prog, State.disk] at u a this; obtain ⟨x, x1, rfl⟩ := Option.map_eq_some_iff.1 u
    cases c : h.s.core <;> rw [c] at x1; exact a.2 c k _ (by rw [(this c).2.2]; exact Option.mem_map_of_mem _ x1) y (by exact t); cases mem_singleton.1 (mem_of_find?_eq_some x1); exact a.1 y t⟩
  exact ⟨(r q.fl).mono fun _ _ _ o => ⟨fun t => .inl ((o.1 t).resolve_right fun ⟨_, _, n, _⟩ => n), o.2⟩, fun _ _ a b => q.ds _ _ (mt r a) (mt r b), fun _ u => (nomatch (kv_none.2 n).symm.trans u), q.fk⟩
include Sg Nm
def plugV (A : Prop) (Z : World L.prog) : PlugPlay.Plug S U G := let p := plugO (A := False) Λ Sg O Nm (keysP Λ) nofun
  { Z, A, Gl w := p.Gl w ∧ GV U fit A Z w, F := p.F, R w e V := p.R w e V ∧ KV A w e [], K w e V l := p.K w e V l ∧ KV A w e l ∧ l ⊆ e.st.2.out
    nil := ⟨p.nil, nofun, fun _ _ m => nomatch m⟩, fle := p.fle, rle a b c := .imp (p.rle a b c) (.le a)
    eqv a := ⟨.imp (p.eqv a).1 (·.to a.le (fun m => (a.alarm _ m).resolve_right nofun) (by simpa using congrArg length a.same.2.2.2.2.1)), .imp (p.eqv a).2 (.imp_left (.le a.le))⟩
    soft lv a b c := .imp (p.soft a b c) fun g => ⟨fun t => (g.1 (lv t)).le a.le, g.2.soft a fun _ _ => id⟩
    answer c wi l f := .imp (p.answer c wi l f) (·.to HushGames.answer_le (fun m => (HushGames.answer_eq.2.2.1 _ m).resolve_right (by simp)) HushGames.answer_len)
    mine q s m u d wi ci l f := .imp (p.mine q s m u d wi ci l f) (·.to q.le (fun m => (HushGames.mine_al m).resolve_right (by simp)) (congrArg length HushGames.mine_eq.1))
    disk j r := p.disk j r.1
    boot wi j g n s c a sh f o h x y := ⟨p.boot wi j g.1 n s c a sh f o (h.imp_right fun ⟨s, V, a, b, c⟩ => ⟨s, V, a, b.1, c⟩) x y, ⟨fun mx => h.elim (fun h =>
        have r {P} : All P _ := ⟨by simp [(j.m.nil n).2.1], fun _ k d u => by simp [(j.m.nil n).2.2, h.2.2.2 mx, Link.load] at u⟩; ⟨r, fun _ _ t => absurd r t, fun _ u => (nomatch (kv_none.2 n).symm.trans u), fun _ => h.1 ▸ nofun⟩) fun ⟨s, V, a, b, c, d⟩ => by
        simp only [Prod.mk.injEq] at d; have ms := d.2.2.2.2.2.2.2 ▸ mx
        exact (QV.boot j n a c ((b.2.1 ms).to (.refl _) rfl (fun _ => id) fun p u t => t (b.1.2.2.kn a.m ms p u))).to (.refl _) d.2.2.2.1 (d.2.2.2.2.1 ▸ fun _ => id) fun _ _ => id,
      fun t m => by
        cases o t m with
        | dull d => exact .dull d | @key _ r p => cases r <;> first | trivial | exact p.elim
        | press l | send l => exact nomatch (kv_none.2 n).symm.trans l.1
        | _ => trivial⟩, fun _ => id⟩
    step on l f s g j r pre bk := fun cx m => let ⟨V, a, b, c⟩ := p.step l f s g.1 j r.1 pre bk cx m; ⟨V, a, b, fun x y => ⟨c x y, KV.step Λ O Lv on j r.1.2.1 r.1.2.2 r.2 pre bk cx m x y, fun _ => id⟩⟩
    emit zq a l f c g k := have x := p.emit a l f c g.1 k.1; have y := KV.emit Λ O Lv zq (k.2.2 mem_cons_self) a l f c g.1.2 k.1.2.1 k.1.2.2 g.2 k.2.1
      ⟨⟨x.1, y.1⟩, fun t m => ⟨x.2 t m, y.2 t m, by
        obtain ⟨_, u, fx, -⟩ := ((HushGames.emit_ef a.at' _).1.get a.at').1; cases u.symm.trans m; rw [show t.e.st = _ from (congrArg HE.st fx :)]; exact subset_of_cons_subset k.2.2⟩⟩
    done := .imp p.done (·.1) }
/-- while liveOk holds (liveOk_of: liveS, liveR, liveD), LIVE rings only at a request, by one of the named events -/
theorem live_ask (f : G.wf = true) (a : HushGames.PlugPrims.Play U G A w) : .live ∈ w.alarm → Exc fit A w w := ((plugV Λ Sg O Nm Lv A w).play Λ f a).2.1
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.live_ask
