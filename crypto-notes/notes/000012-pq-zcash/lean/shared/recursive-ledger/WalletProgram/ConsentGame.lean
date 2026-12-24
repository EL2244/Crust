import WalletProgram.ConsentStep
/-! The game CONSENT. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI LawL Book Pre Play emit scr keyS actOf askC)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) {w v z : World L.prog} {V : List E.I} {h : HushGames.Host L.prog} {i : Nat}
def KC (w : World L.prog) (e : HE L.prog) (V : List E.I) (l : List (GOut L)) : Prop := (e.shown = none → e.armed = []) ∧ ∃ τ, Core w e.armed e.last e.st.2 V l τ (· ∈ e.armed.map (·.1)) (fun _ => False) fun _ => True
/-- an active file has an arm, unless the next step is a sleep -/
theorem KC.arm {e l p} (k : KC w e V l) (lv : 1000 * e.last ≤ e.st.2.s.seen + E.gap) (a : Act e.st.2.s.sig V p) : ∃ r ∈ e.armed, r.1 = L.unaid p.2.1 := let ⟨_, c⟩ := k.2; mem_map.1 ((c.act lv p a).resolve_left id).1
theorem Core.next {g} {t : Host L g} {A A' : Arms N} {last y l τ} (c : Core w A last t V (y :: l) τ (· ∈ A.map (·.1)) (fun _ => False) fun _ => True) (x : Le w v) (ids : A'.map (·.1) = A.map (·.1))
    (ak : ∀ m j r q, y = .ask m j (g.grp, .press r q) → v.asked j (L.about q) = true) (a1 : ∀ r ∈ A', ∀ x ∈ r.2.1, x = (τ r.1).2) (pa : ∀ p ∈ t.s.sig.pl, ∃ y a d f, w.acts[idp L p]? = some (.pay y a d f))
    (ms : ∀ r ∈ A', ∀ m ∈ r.2.2.2, (∃ s ∈ A, s.1 = r.1 ∧ m ∈ s.2.2.2) ∨ ∃ q, y = .ask m r.1 q ∧ ¬q.2.key) : Core v A' last t V l τ (· ∈ A'.map (·.1)) (fun _ => False) fun _ => True := by
  have sl {β} (f : GOut L → Option β) : l.filterMap f <+ (y :: l).filterMap f := (sublist_cons_self y l).filterMap f; have iy := c.item y mem_cons_self
  refine ⟨fun f u q m => x.asked (c.fs f u q m), fun p u => (c.ask p u).elim (.inl <| x.asked ·) fun ⟨_, m, q, s, r⟩ => (mem_cons.1 s).imp (r ▸ ak _ _ _ _ ·.symm) (⟨trivial, m, q, ·, r⟩), a1,
    fun lv p u => (c.act lv p u).imp_right fun ⟨a, b, d⟩ => ⟨ids ▸ a, b, fun m s => d m (s.elim (fun ⟨r, r1, r2, r3⟩ => (ms r r1 m r3).imp (r2 ▸ id) fun ⟨⟨_, q⟩, e, n⟩ => ?_) (.inr <| (sl _).subset ·))⟩,
    fun o u => (c.item o (mem_cons_of_mem _ u)).mono x (fun _ a => ⟨ids ▸ a, rfl⟩) fun m j ⟨_, q⟩ e n a r r1 r2 r3 => (ms r r1 m r3).elim (fun ⟨s, s1, s2, s3⟩ => a s s1 (s2.trans r2) s3) fun ⟨⟨_, q'⟩, e', n'⟩ => ?_,
    c.nd.1.sublist (sl _), Nat.le_trans (sl _).length_le c.nd.2⟩
  · subst e; rw [r2] at iy ⊢; cases q <;> first | exact absurd trivial n | skip
    · obtain ⟨_, _, _, _, s⟩ := pa p u.1; obtain ⟨-, ⟨_, _, s'⟩, -⟩ := iy; cases s.symm.trans s'
    · rw [show p.1 = _ from congrArg (·.1) (b.symm.trans iy.2.1)]; exact mem_cons_self
  · have io := c.item o (mem_cons_of_mem _ u); have nd := c.nd; subst e e' r2; cases q <;> first | exact absurd trivial n | (cases q' <;> first | exact absurd trivial n' | skip)
    · have : shG l = [] := by simpa [shG] using nd.2
      exact nomatch filterMap_eq_nil_iff.1 this _ u
    · obtain ⟨-, ⟨_, _, s⟩, -⟩ := io; obtain ⟨-, -, ⟨_, _, _, _, s'⟩, -⟩ := iy; cases s.symm.trans s'
    · obtain ⟨-, ⟨_, _, s⟩, -⟩ := iy; obtain ⟨-, -, ⟨_, _, _, _, s'⟩, -⟩ := io; cases s.symm.trans s'
    · have := congrArg (·.1) (io.2.1.symm.trans iy.2.1); cases this; exact (nodup_cons.1 nd.1).1 (mem_prG.2 ⟨_, _, _, u⟩)
theorem arm_of {j} (u : j ∈ h.e.armed.map (·.1)) : ∃ r, h.armed.find? (·.id == j) = some r ∧ r.e ∈ h.e.armed ∧ r.id = j := by
  obtain ⟨_, a, rfl⟩ := mem_map.1 u; obtain ⟨r, b, rfl⟩ := mem_map.1 a; obtain ⟨s, c⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := (·.id == r.id))).2 ⟨r, b, beq_self_eq_true _⟩)
  exact ⟨s, c, mem_map_of_mem (mem_of_find?_eq_some c), beq_iff_eq.1 (find?_some c :)⟩
theorem _root_.LedgerRules.HushGames.hon_place {l : List (Option Nat)} {J : List Nat} (nd : J.Nodup) (lt : ∀ m ∈ J, m < l.length) (c : l.count none < J.length) : ∃ m ∈ J, ∃ p, l[m]? = some (some p) := Classical.byContradiction fun n => by
  have := HushGames.nodup_le (b := (l.zipIdx.filter (·.1 == none)).map (·.2)) nd fun x u => mem_map.2 ⟨(none, x), mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 (by
    cases z : l[x]'(lt x u); simp [lt x u, z]; exact absurd ⟨x, u, _, List.getElem?_eq_some_iff.2 ⟨lt x u, z⟩⟩ n), rfl⟩, rfl⟩
  have b : l.count none = countP (·.1 == none) l.zipIdx := by have := countP_map (p := (· == none)) (f := Prod.fst) (l := l.zipIdx); rw [zipIdx_map_fst] at this; exact this
  rw [length_map, ← countP_eq_length_filter] at this; omega
theorem EnOk.places {X : E.Pv} {en cs k r} (a : EnOk X en cs k) (p : r ∈ en.file) : ∃ J : List Nat, J.Nodup ∧ J.length = en.seen.length ∧ ∀ j ∈ J, toString j ∈ en.seen ∧ j < E.n ∧ ∃ d, E.fit r d = true ∧ X.card j d := by
  have s1 := a.nd; have s2 := a.seen; rw [a.ros r p] at s2; generalize en.seen = l at s1 s2
  induction l with
  | nil => exact ⟨[], .nil, rfl, nofun⟩
  | cons s l ih =>
    obtain ⟨J, a1, a2, a3⟩ := ih (nodup_cons.1 s1).2 fun t u => s2 t (mem_cons_of_mem _ u); obtain ⟨_, ⟨⟩, j, b1, d, rfl, b2⟩ := s2 _ mem_cons_self
    exact ⟨j :: J, nodup_cons.2 ⟨fun u => (nodup_cons.1 s1).1 (a3 j u).1, a1⟩, by simp [a2], fun t u => (mem_cons.1 u).elim (fun u => by rw [u]; exact ⟨mem_cons_self, b1, d, b2⟩) fun u => (a3 t u).imp_left (mem_cons_of_mem _)⟩
theorem M.crds {e : HE L.prog} {g} {t : Host L g} (wi : WInv U G w) (o : Own G w e g) (m : M S U G w e t V) {k} (u : k ∈ t.s.sig.kv) : Crds L U G k.1 := by
  have en := m.inv.sig.en; have mk := Option.mem_map_of_mem (·.1) u; have n := o.me.2; cases x : e.g G with
  | none => rw [x] at n; obtain ⟨l, p, -, q⟩ := en.one n _ mk; exact .inr ⟨g, l, e.own, p, fun d y => let ⟨q, s, z, t⟩ := q d y e.own (by simp [HE.who, x]); ⟨q, s, z, (wi.ap t).1⟩⟩
  | some y =>
    have f := wi.wf; simp only [HushGames.Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have f := f.2 y (e.mem x); rw [x] at n; have n : (L.env g).n = y.mem.length := n
    obtain ⟨r, p, q, c⟩ := en.keys (by omega) _ mk; have t' : (L.env g).t r = y.t := by have := o.cfg; simp only [HE.cfg, x] at this; subst this; rfl
    obtain ⟨J, nd, ln, s⟩ := en.places p; obtain ⟨j, a, b, d⟩ := HushGames.hon_place (l := y.mem) nd (fun j a => n ▸ (s j a).2.1) (by have : y.bad = y.mem.count none := rfl; omega)
    obtain ⟨-, -, d', d1, d2⟩ := s j a; obtain ⟨_, _, _, d3⟩ := d2 b (by simp [HE.who, x, d]); exact .inl ⟨g, r, d', b, _, _, _, d1, q, (wi.ap d3).1⟩
include Λ
theorem cons_emit (qu : LawQuo L S U G) {co x y l} (a : Hot S U G z w i h V) (le : Le (emit G i co w y) z) (f : Fact U G w h.e x h.st.2 y) (ac : ∀ j a ag hd, x = some (.act j a ag hd) → w.acts[j]? = some a) (gl : .consent ∉ w.alarm)
    (k : KC w h.e V (y :: l)) : .consent ∉ (emit G i co w y).alarm ∧ ∀ t ∈ (emit G i co w y).hosts[i]?, KC (emit G i co w y) t.e V l := by
  obtain ⟨cold, τ, c⟩ := k; have m := a.j.m; have ua := (a.fin.ins.le a.le).act; have iy := c.item y mem_cons_self; have n : ((h.g G).map (·.mem.length)).getD 1 = _ := a.j.own.me.2.symm
  suffices _ ∧ (∀ m j r q, y = .ask m j (h.st.1.grp, .press r q) → (emit G i co w y).asked j (L.about q) = true) ∧ ∀ t ∈ (emit G i co w y).hosts[i]?, ∀ r ∈ t.e.armed, (∀ x ∈ r.2.1, x = (τ r.1).2) ∧
      ∀ m ∈ r.2.2.2, (∃ s ∈ h.e.armed, s.1 = r.1 ∧ m ∈ s.2.2.2) ∨ ∃ q, y = .ask m r.1 q ∧ ¬q.2.key from ⟨this.1, fun t u => ⟨HushGames.emit_cold a.at' cold t u, τ, by
    obtain ⟨_, s, e, -⟩ := ((HushGames.emit_ef (E := G) (co := co) a.at' y).1.get a.at').1; cases u.symm.trans s; rw [show t.e.st = h.e.st from (congrArg HE.st e :), show t.e.last = h.e.last from (congrArg HE.last e :)]
    exact c.next (HushGames.emit_fm ..).le (HushGames.emit_ids a.at' t u) this.2.1 (fun r s => (this.2.2 t u r s).1) (fun p s => (m.idb Λ ua s).2) fun r s => (this.2.2 t u r s).2⟩⟩
  have same (r) (s : r ∈ h.e.armed) : (∀ x ∈ r.2.1, x = (τ r.1).2) ∧ ∀ m ∈ r.2.2.2, (∃ s ∈ h.e.armed, s.1 = r.1 ∧ m ∈ s.2.2.2) ∨ ∃ q, y = .ask m r.1 q ∧ ¬q.2.key := ⟨c.a1 r s, fun _ u => .inl ⟨r, s, rfl, u⟩⟩
  have rest (n) : ∀ t ∈ (emit G i co w y).hosts[i]?, ∀ r ∈ t.e.armed, _ := fun t u r s => same r ((HushGames.emit_rest a.at' n).2 t u ▸ s)
  have ask {m j q} (e : y = .ask m j q) (ok : askC G w h m j q = true) (p : h.e.armed = [] ∨ ¬q.2.key) (s : (actOf G w h m j q matches some (.pay ..)) = true → L.prog.about q = (τ j).2)
      (s' : ∀ g r x, q = (g, .press r x) → (actOf G w h m j q matches some (.pay ..)) = true) : .consent ∉ (emit G i co w y).alarm ∧ (∀ m j r q, y = .ask m j (h.st.1.grp, .press r q) → (emit G i co w y).asked j (L.about q) = true) ∧
      ∀ t ∈ (emit G i co w y).hosts[i]?, ∀ r ∈ t.e.armed, (∀ x ∈ r.2.1, x = (τ r.1).2) ∧ ∀ m ∈ r.2.2.2, (∃ s ∈ h.e.armed, s.1 = r.1 ∧ m ∈ s.2.2.2) ∨ ∃ q, y = .ask m r.1 q ∧ ¬q.2.key := by
    subst e; unfold emit; rw [a.at']; obtain ⟨b1, -, ⟨r, b2, -, rfl, rfl, b3⟩, f, b4, b5⟩ := HushGames.ask_eq (E := G) (w := w) (h := h) (m := m) (id := j) (q := q) (i := i) (co := co) (c := (w.chain (L.prog.tip h.st)).getD [])
    refine ⟨fun b => (b1 b).elim gl (by simp [ok]), fun _ _ _ _ e => ?_, fun t u r' v => ?_⟩
    · injection e with _ e1 e2; exact any_eq_true.2 ⟨r, b2 ▸ mem_append_right _ mem_cons_self, by rw [b3.trans (s' _ _ _ e2), e1, e2]; simp [Link.prog]⟩
    · dsimp only at u; rw [b4, getElem?_modify_eq, a.at'] at u; cases u; rw [b5] at v; obtain ⟨o, v', rfl⟩ := mem_map.1 v; split; rotate_left; exact same o v'
      have e : o.1 = r.id := by simpa using ‹(o.1 == _) = true›
      refine ⟨fun x u => ?_, fun x u => (mem_cons.1 u).symm.imp (⟨o, v', rfl, ·⟩) fun u => ⟨_, by rw [u, e], p.resolve_left fun z => by simp [z] at v'⟩⟩
      rw [← b3] at u; cases b : r.use <;> rw [b] at u; exact c.a1 o v' x u; cases u; exact (s (b3.symm.trans b)).trans (by rw [← e])
  have up {k p} (u : k ∈ h.st.2.s.sig.kv) (s : p ∈ h.st.2.s.sig.pl) : U.plan k.1 p.2.2 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, b, -⟩, -⟩ := a.blt Λ u s; obtain ⟨k0, b1, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨q, b2, rfl⟩ := mem_map.1 s
    exact ⟨_, h.st.2, a.j.u, ⟨k0, b1, rfl⟩, ⟨q, b2, rfl⟩, _, _, _, _, _, _, _, b⟩
  cases f with
  | dull d => refine ⟨?_, by rintro _ _ _ _ rfl; exact d.elim, rest (by cases y <;> first | exact d.elim | exact ⟨nofun, nofun⟩)⟩; unfold emit; rw [a.at']; cases y <;> first | exact gl | cases d
  | keep => exact ⟨by unfold emit; rw [a.at']; exact fun b => (HushGames.ring_al.1 b).elim gl nofun, nofun, rest ⟨nofun, nofun⟩⟩
  | «show» => exact ⟨by unfold emit; rw [a.at']; simpa [HushGames.onShow, HushGames.ring_al] using gl, nofun, rest ⟨nofun, nofun⟩⟩
  | job =>
    refine ⟨?_, nofun, rest ⟨nofun, nofun⟩⟩; unfold emit; rw [a.at']; obtain ⟨j, j1, j2, j3, _, _, _, j4⟩ := iy; obtain ⟨r, -, r1, rfl⟩ := arm_of j1; obtain ⟨s, r2, r3⟩ := mem_map.1 r1
    have e : s.id = r.id := congrArg (·.1) r3; have := c.a1 _ (r3 ▸ r1); simp only [HushGames.ring_al, reduceCtorEq, false_and, or_false, true_and, gl, false_or, Bool.not_eq_false]
    refine any_eq_true.2 ⟨s, r2, ?_⟩; rw [← e] at j2 j3 j4; rw [j4, show L.prog.jobTx _ = _ from j2.symm, j3]; simpa [Option.all_eq_true, HushGames.Arm.e] using this
  | @key _ t p q r =>
    have k := HushGames.askC_key (id := 0) (cold r) r (n ▸ q) fun s o => by obtain ⟨_, _, -, d⟩ := a.drew le o; have := Λ.K.kind d; cases t <;> first | exact p.elim | (cases s <;> first | exact this.elim | exact ⟨nofun, nofun⟩)
    exact ask rfl k.1 (.inl (cold r)) (by rw [k.2]; nofun) (by rintro _ _ _ ⟨⟩; exact p.elim)
  | shw e p q r s =>
    obtain ⟨t, t1, t2, t3⟩ := arm_of iy.1
    have k := HushGames.askC_use t1 (n ▸ (m.inv.sig.en.crd _ s).1) (iy.2.2 _ t2 t3) (ac _ _ _ _ e) (.inr ⟨_, _, rfl, fun _ o => let ⟨_, _, _, b, _⟩ := a.shw Λ le p.1 q r s o; ⟨_, _, _, b⟩⟩)
    exact ask rfl k.1 (.inr id) (by rw [k.2]; nofun) (by rintro _ _ _ ⟨⟩)
  | @press k0 p0 _ d0 a0 rd p q r s =>
    obtain ⟨t, t1, t2, t3⟩ := arm_of iy.1; have tx := c.a1 _ t2; rw [show t.e.1 = _ from t3, iy.2.1] at tx
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, wa, is, bd, ai, -⟩, -⟩ := a.blt Λ p.1 q; have wa' := wa; rw [← Λ.C.aid (ua _ _ wa), ← ai] at wa'
    have k := HushGames.askC_use (q := (h.st.1.grp, .press p0.1 (E.req a0 k0.1 p0.2.2 rd d0))) t1 (n ▸ (m.inv.sig.en.crd _ r).1) (iy.2.2.2 _ t2 t3) wa' (.inl ⟨_, _, _, _, rfl, by exact tx, fun _ o => by
      obtain ⟨_, _, b, d⟩ := a.drew le o; obtain ⟨t1, -, t2⟩ := m.tie a.wi p.1 r b
      obtain ⟨z, e, ft, -⟩ := Λ.P.fits (ua _ _ wa) is bd (up p.1 q) (t2.imp_right fun ⟨l, a, _, b⟩ => ⟨⟨l, a, b⟩, t1⟩) s d; exact ⟨z, e, ft⟩⟩)
    exact ask rfl k.1 (.inr id) (fun _ => by rw [iy.2.1]; rfl) fun _ _ _ _ => by rw [k.2]
  | send p q r s t =>
    obtain ⟨j, j1, j2, j3⟩ := iy; obtain ⟨u, -, r1, rfl⟩ := arm_of j1; obtain ⟨o, r2, r3⟩ := mem_map.1 r1; rw [← show o.id = u.id from congrArg (·.1) r3] at j2 j3; rename_i f _
    have cd : (w.asked o.id (N.txid (N.tx f)) && o.tx.all (· == N.txid (N.tx f))) = true := by rw [← j2, j3]; have := c.a1 _ (r3 ▸ r1); simpa [Option.all_eq_true, HushGames.Arm.e] using this
    have pr := qu a.wi (m.key _ p.1).1 (m.crds a.wi a.j.own p.1) (up p.1 q) (fun y b => by
      obtain ⟨d, b, e⟩ := mem_map.1 ((m.keys Λ a.wi a.j.own p.1).1 ▸ b); refine ⟨d, ?_, e⟩; unfold HE.accs at b; cases x : h.e.g G <;> rw [x] at b
      exact mem_append_left _ (mem_flatMap.2 ⟨_, mem_range.2 a.j.own.own.1, b⟩); exact mem_append_right _ (mem_flatMap.2 ⟨_, h.e.mem x, b⟩)) s.1 t fun y b => let ⟨_, _, _, _, _, _, _, _, b1, b2, b3, _⟩ := s.2 y b; ⟨_, _, _, _, _, _, b2, b3, b1⟩
    unfold emit; rw [a.at']; obtain ⟨b1, -, k, b4, b5⟩ := HushGames.send_eq (E := G) (w := w) (h := h) (i := i) (f := f) (c := (w.chain (L.prog.tip h.st)).getD [])
    refine ⟨fun b => (b1 _ b).elim gl (·.elim nofun fun b => by rw [find?_isSome.2 ⟨o, r2, cd⟩, r] at b; simp [pr] at b), nofun, fun t u r' v => ?_⟩
    dsimp only at u; rw [b4, getElem?_modify_eq, a.at'] at u; cases u; rw [b5] at v; obtain ⟨d, v', rfl⟩ := mem_map.1 v; split; exact same d v'
    refine ⟨fun x u => ?_, (same d v').2⟩; dsimp only at u; split at u; rotate_left; exact c.a1 d v' x u
    rename_i b2 b3; cases u; rw [beq_iff_eq, countP_eq_length_filter, length_eq_one_iff] at b3; obtain ⟨e, b3⟩ := b3; rw [← head?_filter, b3] at b2
    cases mem_singleton.1 (b3 ▸ mem_filter.2 ⟨r2, cd⟩); rw [← j2, show o.id = d.1 by simpa using b2]
theorem cons_step (sa : ∀ p x, E.aid (E.same p x) = E.aid x) {b x co} (j : J S U G w h.e V) (r : KC w h.e V []) (pre : Pre G w h x) (bk : Book G w h x b) (cx : Cx U G w b.e { h.st.2 with out := [] } x co) :
    (∀ t : Host L h.st.1, t.s = h.st.2.s → t.fs = h.st.2.fs → (∀ y ∈ t.out, Dull y) → QC w b.e.armed x t V) ∧
    (∀ {t V i hs sg c t' V'}, M S U G w b.e t V → (∀ y ∈ t.out, Fact U G w b.e (some x) t y) → QC w b.e.armed x t V → Al { h.st.2 with out := [] } (1000 * w.now) t x i hs sg → Mic S U G w b.e t V c i t' V' → M S U G w b.e t' V' → QC w b.e.armed x t' V') ∧
    let t := Host.step { h.st.2 with out := [] } (1000 * w.now) co x; ∀ V, M S U G w b.e t V → QC w b.e.armed x t V → ∀ a c, KC w { b.e with st := ⟨_, t⟩, got := a, gots := c } V t.out := by
  have ar := bk.armed; obtain ⟨cold, τ, c⟩ := r; generalize hA : (if h.last + N.gap < w.now then [] else h.e.armed) = A at ar; have sA : A ⊆ h.e.armed := by subst hA; split; exact nil_subset _; exact fun _ => id
  have a0 : (∀ r ∈ b.e.armed, r ∈ A ∨ r.2.1 = none ∧ r.2.2.2 = []) ∧ ∀ n ∈ A.map (·.1), x = .drop n ∨ n ∈ b.e.armed.map (·.1) := by
    have fl (n i) (u : n ∈ A.map (·.1)) : n = i ∨ n ∈ (A.filter (·.1 != i)).map (·.1) := by obtain ⟨r, u', rfl⟩ := mem_map.1 u; by_cases e : r.1 = i; exact .inl e; exact .inr (mem_map_of_mem (mem_filter.2 ⟨u', by simpa⟩))
    rw [ar]; dsimp only; split; exact ⟨fun _ => .inl, fun _ => .inr⟩; rotate_right; exact ⟨fun _ => .inl, fun _ => .inr⟩
    · exact ⟨fun r u => (mem_cons.1 u).symm.imp (mem_filter.1 ·|>.1) fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun n u => .inr (mem_cons.2 (fl n _ u))⟩
    · exact ⟨fun r u => .inl (mem_filter.1 u).1, fun n u => (fl n _ u).imp_left fun e => by rw [e]⟩
  refine ⟨fun t p q d _ => ⟨τ, q ▸ c.fs, fun y u => .inl ((c.ask y (p ▸ u)).resolve_right fun ⟨_, _, _, s, _⟩ => nomatch s), fun r u => (a0.1 r u).elim (c.a1 r <| sA ·) (·.1 ▸ nofun), fun lv y u => ?_, (dull_n d).2.2, by simp [dull_n d]⟩,
    fun m f q a μ m' => core_run Λ sa cx (fun n y ag hd e s => ?_) m f q a μ m', fun V m q _ _ => ⟨bk.cold pre cold, ?_⟩⟩
  · rw [p] at lv u ⊢; have := j.m.seen; have := j.own.last; have := Λ.C.gap; have e : A = h.e.armed := by subst hA; exact if_neg (by simp only [HushGames.Host.e] at *; omega)
    obtain ⟨y1, y2, y3⟩ := (c.act (by simp only [HushGames.Host.e] at *; omega) y u).resolve_left id
    exact (a0.2 _ (e ▸ y1)).imp_right fun s => ⟨s, y2, fun m v => y3 m (.inl (v.elim (fun ⟨r, r1, r2, r3⟩ => ⟨r, sA ((a0.1 r r1).resolve_right fun z => by simp [z.2] at r3), r2, r3⟩) (by simp [dull_n d])))⟩
  · subst e; rw [ar]; cases y; rotate_right; exact absurd rfl (s _)
    all_goals exact ⟨mem_cons_self, fun r u e => (mem_cons.1 u).elim (fun e => by rw [e]; exact ⟨rfl, rfl⟩) fun u => by simpa [e] using (mem_filter.1 u).2⟩
  obtain ⟨τ, k⟩ := q fun ⟨_, _⟩ y u s v e => by
    obtain ⟨y, u', rfl⟩ := mem_map.1 u; obtain ⟨s, v', rfl⟩ := mem_map.1 v; obtain ⟨k0, -⟩ := Option.ne_none_iff_exists.1 fun z => by rw [(m.nil z).2.1] at u'; cases u'
    exact m.inv.sig.fn _ u _ v ((Λ.P.rid (k := k0.k) cx.u1 cx.u1 y u' s v').1 e).1
  refine ⟨τ, k.fs, fun y u => (k.ask y u).imp_right fun s => ⟨trivial, s.2⟩, k.a1, fun lv y u => (k.act (cx.last ▸ lv) y u).imp_left fun e => ?_, fun y u => (k.item y u).mono (.refl w) (fun _ s => ⟨s.1, rfl⟩) fun _ _ _ _ _ => id, k.nd⟩
  obtain ⟨s, s1, s2⟩ := mem_map.1 u.2.1; have := m.inv.sig.fn _ (mem_map_of_mem s1) _ u.1 (congrArg (·.1) s2); have ai := (congrArg (·.2.1) this).trans (m.idb Λ cx.ua u.1).1
  generalize idp L y = n at e ai; subst e; exact nomatch (drop_done s s1 ai).symm.trans (congrArg (·.2) s2)
def consP (qu : LawQuo L S U G) (sa : ∀ p x, E.aid (E.same p x) = E.aid x) : Plug S U G where
  Gl w := .consent ∉ w.alarm
  F := FA
  R w e V := KC w e V []
  K := KC
  nil := nofun
  fle x a q u := x.asked (a q u)
  rle x _ _ k := ⟨k.1, k.2.imp fun _ c => c.le x⟩
  eqv q := ⟨fun a b => (q.alarm _ b).elim a nofun, fun k => ⟨k.1, k.2.imp fun _ c => c.le q.le⟩⟩
  soft q _ _ a b := (q.alarm _ b).elim a nofun
  answer c wi l fin a b := (answer_mute Λ.A Λ.K wi (fin.ins.le (HushGames.answer_le.trans l)).rq' c fin.ins.gen _ b).elim a nofun
  mine _ _ _ _ _ _ _ _ _ a b := (HushGames.mine_al b).elim a nofun
  disk := fun {w e V} _ ⟨_, _, c⟩ f u => by
    generalize e.st = s at c u; simp only [Link.prog, State.disk] at u; cases z : s.2.s.core <;> rw [z] at u; exact c.fs f u
    cases mem_singleton.1 u; exact fun q t => (c.ask _ (mem_map_of_mem t)).resolve_right fun ⟨_, _, _, s, _⟩ => nomatch s
  boot := fun {w e} _ j _ n _ _ a _ f o _ _ _ => ⟨fun _ => a, fun _ => (E.gen, N.gen), by
    have pl : e.st.2.s.sig.pl = [] := by simp [State.sig, (j.m.nil n).2.1]
    have z : ∀ y ∈ e.st.2.out, prG [y] = [] ∧ shG [y] = [] ∧ ∀ {τ I A}, Item w τ I A y := fun y u => by
      cases o y u with
      | dull d => exact (dull_n (one d)).imp_right (.imp_right fun t => t y mem_cons_self) | keep => exact ⟨rfl, rfl, trivial⟩
      | @key _ r p => cases r <;> first | exact ⟨rfl, rfl, trivial⟩ | exact p.elim
      | _ => exact nomatch (kv_none.2 n).symm.trans (‹Lit _ _ _›).1
    exact ⟨f, pl ▸ nof, a ▸ nof, fun _ _ u => (nomatch u.2.2), fun y u => (z y u).2.2, by
      rw [show prG _ = [] from filterMap_eq_nil_iff.2 fun y u => filterMap_eq_nil_iff.1 (z y u).1 y mem_cons_self, show shG _ = [] from filterMap_eq_nil_iff.2 fun y u => filterMap_eq_nil_iff.1 (z y u).2.1 y mem_cons_self]; simp⟩⟩
  step _ _ _ _ j r pre bk := fun cx m => have s := cons_step Λ sa j r pre bk cx; let ⟨V, a, b, q⟩ := pstep Λ cx m s.1 fun m f q a _ μ m' => s.2.1 m f q a μ m'; ⟨V, a, b, s.2.2 V a q⟩
  emit := cons_emit Λ qu
  done := id
/-- CONSENT -/
theorem consent_game (qu : LawQuo L S U G) (sa : ∀ p x, E.aid (E.same p x) = E.aid x) (f : G.wf = true) (a : Play U G w) : .consent ∉ w.alarm := (consP Λ qu sa).play Λ f a
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.consent_game
