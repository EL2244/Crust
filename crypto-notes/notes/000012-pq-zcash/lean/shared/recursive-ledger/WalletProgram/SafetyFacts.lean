import WalletProgram.StreamingOwe
import WalletProgram.LiveOpens
import WalletProgram.ConsentGame
/-! BF on Mid worlds, from the invariants of the safety games; single accounts. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v z : World P}
def Sn (w : World P) : Prop := ∀ h ∈ w.hosts, ∃ s ∈ w.snaps, s.e = h.e
theorem emits_ne {i co j} (n : j ≠ i) : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → (os.foldl (emit E i co) w).hosts[j]? = w.hosts[j]? ∧ (os.foldl (emit E i co) w).snaps = w.snaps
  | [], _, _, _ => ⟨rfl, rfl⟩ | o :: os, _, _, a => let ⟨⟨_, b, _⟩, c⟩ := (emit_ef a o).1.get a; ⟨(emits_ne n os b).1.trans (c j n), (emits_ne n os b).2.trans (emit_ef a o).1.same.1⟩
theorem close_sn {i co h old tok os} (a : i < w.hosts.length) (s : ∀ j, j ≠ i → ∀ h ∈ w.hosts[j]?, ∃ s ∈ w.snaps, s.e = h.e) : Sn (close E w i co h old tok os) := fun t m => by
  obtain ⟨g, al, e, -⟩ := close_eq (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os); rw [e] at m ⊢; obtain ⟨j, m⟩ := mem_iff_getElem?.1 m
  by_cases n : j = i; exact ⟨t, mem_append_right _ (Option.mem_toList.2 (n ▸ m)), rfl⟩
  obtain ⟨x, y⟩ := emits_ne (E := E) (co := co) n os (w := { w with hosts := w.hosts.set i g, alarm := al }) (getElem?_set_self a)
  obtain ⟨u, p, q⟩ := s j n t ((getElem?_set_ne (Ne.symm n)).symm.trans (x.symm.trans m)); exact ⟨u, mem_append_left _ (by rw [y]; exact p), q⟩
theorem Prim.sn (p : Prim U E w v) (s : Sn w) : Sn v := by
  have z (a : v.snaps = w.snaps) (b : ∀ h ∈ v.hosts, ∃ g ∈ w.hosts ++ w.snaps, g.e = h.e) : Sn v := fun h m => let ⟨g, x, y⟩ := b h m; a ▸ (mem_append.1 x).elim (y ▸ s g) (⟨g, ·, y⟩)
  cases p with
  | soft a => exact z a.same.2.2.1 a.hosts
  | feed a => obtain ⟨b, -, e⟩ := feed_eq (E := E) a; rw [e]; exact close_sn (List.getElem?_eq_some_iff.1 a).1 fun _ _ h m => s h (mem_of_getElem? m)
  | boot a =>
    obtain ⟨g, _, _, _, l, rfl⟩ := boot_inv a; refine close_sn (List.getElem?_eq_some_iff.1 (put_at (E := E) l).1).1 fun j n h m => s h ?_; simp only [put] at m; split at m
    · exact mem_of_getElem? ((getElem?_set_ne (Ne.symm n)).symm.trans m)
    · have := (List.getElem?_eq_some_iff.1 m).1; simp at this; rw [Option.mem_def, getElem?_append_left (by omega)] at m; exact mem_of_getElem? m
  | answer => exact z answer_eq.1.2.2.2.1 (hosts_e answer_eq.2.1)
  | mine => exact z mine_e.1.2.2.2.1 (hosts_e mine_e.2)
theorem Mid.sn (f : E.wf = true) (m : Mid U E z w) : Sn w := (m.ind f nofun fun _ _ _ s _ p _ _ => p.sn s).1
theorem first_some {j x} (a : w.asked j x = true) : (w.first x).isSome = true := by
  obtain ⟨r, u, a⟩ := any_eq_true.1 a; obtain ⟨k, u⟩ := mem_iff_getElem?.1 u; exact find?_isSome.2 ⟨(r, k), mem_zipIdx_iff_getElem?.2 u, by simp_all⟩
theorem LawL.sole (A : LawL U E) {p q : Nat} {sd se i j} (a : E.seeds[p]? = some sd) (b : E.seeds[q]? = some se) (x : i < N.accts) (y : j < N.accts) (e : N.avk (N.one sd i) = N.avk (N.one se j)) : p = q :=
  have h := Hon.one (U := U) (mem_of_getElem? a) x; (A.own h (A.one a x).2.2).2.1 (A.avk h (.one (mem_of_getElem? b) y) e ▸ (A.one b y).2.2)
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net WInv Le HE Drew Mid named keyOf devB Root)
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} (U : Univ L.prog) {G : HushGames.Env N}
structure LawGa : Prop where
  /-- a pool plan names its act -/
  two : ∀ {i a lg v k x g o ch ins pl co p j a' ln lg' v' k' x' g' o' ch' ins' pl' co' p'}, U.act i (.pay a false lg v) → Is L k i a false lg v.isSome x → (L.fn g).build o k ch x ins pl co = some p → U.plan k p →
    U.act j (.pay a' ln lg' v') → Is L k' j a' ln lg' v'.isSome x' → (L.fn g').build o' k' ch' x' ins' pl' co' = some p' → U.plan k' p' → E.txid p = E.txid p' → j = i
  act : ∀ {i a b}, U.act i a → U.act i b → a = b
  tag : ∀ {sd q co pg d y}, L.dev sd q co = some (pg, .card d, y) → L.tags q = []
  tags : ∀ g r a k p rd d, ∀ t ∈ L.tags (g, .press r (E.req a k p rd d)), t.2 ∈ L.gave (.card d)
variable {U} (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : HushGames.LawN U G) (Ga : LawGa U) (H : LawSy L S U) (X : LawEg L U) (st : E.stream = true) {w z : World L.prog} {h : HushGames.Host L.prog}
theorem dev_eq {p q co sd pg y s} (a : Root G w p q) (e : G.seeds[p]? = some sd) (e1 : L.dev sd q co = some (pg, y)) (e2 : N.read pg = some s) : devB G w p q co = some (s, y) := by
  rw [devB, e, Option.bind_some, if_pos, show L.prog.dev _ q co = some (pg, y) from e1]; (show (N.read pg).map _ = _; rw [e2]; rfl)
  refine all_eq_true.2 fun x m => ?_; by_cases t : x.2 = N.mac sd x.1; rotate_left; simp [t]
  obtain ⟨_, _, _, ⟨_, b⟩, n, g⟩ := a x m _ e t; obtain ⟨r, u, v⟩ := mem_map.1 b; simp only [HushGames.Rec.ess, Prod.mk.injEq] at v; obtain ⟨v1, rfl, -, -, v2⟩ := v
  refine Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨r, u, ?_⟩)); simp only [v1, v2, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, all_eq_true, bne_iff_ne, Option.join_some, Option.any_some, contains_iff_mem]
  exact ⟨fun t o i => n (i ▸ mem_map_of_mem o), g⟩
include Λ
theorem asked_file (go : GO S U G False w) {i x} (a : w.asked i x = true) : ∃ k p, U.plan k (Prod.snd (Prod.snd p)) ∧ Blt S U w k p ∧ i = L.unaid p.2.1 ∧ x = L.up (E.txid p.2.2) := by
  obtain ⟨t, -, u, u1, u2, rfl, rfl⟩ := (HushGames.pre_asked (y := (i, x))).2 a; obtain ⟨-, _, k, _, _, _, p, (e : u.q = _), e1, ⟨-, b, -, c, -⟩, -⟩ := go.ur t u u1 u2; exact ⟨k, p, b, c, e1, e ▸ (Λ.P.about ..).1⟩
theorem asked_act (go : GO S U G False w) (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) {i x} (a : w.asked i x = true) : ∃ y a b c, w.acts[i]? = some (.pay y a b c) := let ⟨_, _, _, b, c, _⟩ := asked_file Λ go a; c ▸ (b.act Λ ua).2
include Ga
theorem one_act (go : GO S U G False w) (ua : ∀ i, ∀ a ∈ w.acts[i]?, U.act i a) {i j x a lg v} (u : U.act i (.pay a false lg v)) (p : w.asked i x = true) (q : w.asked j x = true) : j = i := by
  obtain ⟨_, _, a1, ⟨_, _, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, b4, -⟩, a2, a3⟩ := asked_file Λ go p; obtain ⟨_, _, c1, ⟨_, _, _, _, _, _, _, _, _, _, _, _, d1, d2, d3, d4, -⟩, c2, c3⟩ := asked_file Λ go q
  rw [b4, Λ.C.aid (ua _ _ b1)] at a2; rw [d4, Λ.C.aid (ua _ _ d1)] at c2; subst a2 c2; cases Ga.act u (ua _ _ b1); exact Ga.two u b2 b3 a1 (ua _ _ d1) d2 d3 c1 (up_inj Λ (a3.symm.trans c3))
include Sg O Nm H X st
theorem bf_part (f : G.wf = true) (sg : G.grps = []) (m : Mid U G z w) (mh : h ∈ w.hosts) (ok : 1000 * h.st.2.s.ok ≤ h.st.2.s.seen) (jb : ∀ j ∈ h.st.2.s.held, Job L U j.1 j.2.q.rid) :
    (∀ c ∈ w.chains, LitZ L h.st.1 h.st.2.s.z c → Post S U h.st c) ∧ (h.grp = none → h.st.1.grp = none ∧ h.own < G.seeds.length ∧ ∀ k ∈ h.st.2.s.core, BK S U G w h k.k) ∧ (∀ y ∈ h.ln.know, (w.first y.2).isSome) ∧
    (∀ x, ∀ r ∈ w.first x, ∃ k p, U.plan k p ∧ FndA L S U k p ∧ x = L.up (E.txid p) ∧ L.prog.ins r.1.q = (E.ins p).map L.up) ∧ (∀ i j x a lg v, U.act i (.pay a false lg v) → w.asked i x → w.asked j x → j = i) ∧
    (∀ p a l l', named G w p a l → named G w h.own a (true, l') → p = h.own) ∧ ∀ sd j, G.seeds[h.own]? = some sd → j < N.accts → ∀ k ∈ keyOf G w (N.avk (N.one sd j)), h.own ∈ k.2.1 := by
  obtain ⟨r, wi⟩ := Op.rest_mid Λ (plugO (A := False) Λ Sg O Nm (keysP Λ) nofun) f m; obtain ⟨n, mn⟩ := mem_iff_getElem?.1 mh; obtain ⟨V, j, -, kl, ko⟩ := r.hosts h (.inr ⟨n, nofun, mn⟩)
  have go := r.gl.2; have ua := (m.fin.ins.le m.le).act; have ka := kl.asked; obtain ⟨s, s1, s2⟩ := m.sn f h mh
  refine ⟨fun c mc lt => ⟨ok, fun k u => ⟨(j.m.view Λ wi (kv_mem u) mc (((syncS H X st).lit lt).1.symm.trans (tip_kv (kv_mem u)))).1, fun q t => ko.fa.2 _ (kv_mem u) _ (mem_map_of_mem t)⟩⟩, fun gn => ?_, fun y u => HushGames.first_some (j := y.1) ?_,
    fun x t u => ?_, fun i i' x a lg v u p q => ?_, fun p a l l' x y => ?_, fun sd i e l k u => ?_⟩
  · have eg : h.e.g G = none := by unfold HE.g; rw [show h.e.grp = none from gn]; rfl
    have g0 : h.st.1.grp = none := by rw [show h.st.1 = _ from j.own.cfg, HE.cfg, eg]; rfl
    have n1 : (L.env h.st.1).n = 1 := by show (h.st.1.grp.map _).getD 1 = 1; rw [g0]; rfl
    refine ⟨g0, j.own.own.1, fun k u => ?_⟩; have u := kv_mem u; have ky := (j.m.keys Λ wi j.own u).1
    refine ⟨(j.m.key _ u).1, j.m.crds wi j.own u, ky,
      born_ok Λ wi r.ci m.le m.fin ⟨s, m.le.snaps s1, (congrArg HE.own s2 :), (congrArg HE.grp s2 :), (congrArg HE.born s2 :)⟩ j.own j.m u, fun q t => ?_, fun y t => ⟨jb y t, ?_⟩, fun d t => ?_⟩
    · have t' : q.id ∈ h.st.2.s.sig.pl := mem_map_of_mem t; have a := ((ka.pl _ u).1 _ t').2; obtain ⟨i, y, ln, lg, v, x, g, o, ch, ins, pl, co, b1, b2, b3, b4, -⟩ := j.m.blt u t'
      exact ⟨a.1, ko.fa.2 _ u _ t', ⟨i, y, ln, lg, v, b1, ua _ _ b1, b4, x, g, o, ch, ins, pl, co, b2, b3⟩, HushGames.first_some a.2, fun y o e => congrArg (·.2.1) (j.m.inv.sig.fn _ (mem_map_of_mem o) _ t' e)⟩
    · obtain ⟨_, a, b, ⟨-, -, -, k0, _, _, _, _, _, -, c, d⟩, e⟩ := j.m.inv.held y t; cases u.symm.trans a; obtain ⟨q, q1, q2⟩ := mem_map.1 b
      exact ⟨e, q, q1, congrArg (·.1) q2, _, _, _, _, _, by rw [show q.plan = _ from congrArg (·.2.2) q2, ← show k0.k = k.k from c]; exact (out_eq (made_eq d).1).2.1⟩
    · obtain ⟨lt, ap⟩ := j.m.inv.sig.en.crd _ t; have d0 : d.1 = 0 := Nat.lt_one_iff.1 (n1 ▸ lt); have wh : h.e.who G d.1 = some h.own := by rw [HE.who, eg, d0]; rfl
      have ti := j.m.tie wi u t wh; obtain ⟨q0, s0, y0, ap⟩ := ap _ wh; obtain ⟨-, _, -, _, _, -, d1, -⟩ := (wi.ap ap).1.1
      refine ⟨d0, ti.2.2.imp_right fun ⟨l, x, _, y⟩ => ⟨⟨l, x, y⟩, ti.1⟩, fun e o => HushGames.nodup_inj (j.m.cd.one n1).1 e o d t, fun sd r a p rd co pg y z e rq c e1 e2 => ?_⟩
      have := dev_eq (w := w) (fun t o _ _ _ => ⟨q0, s0, _, ap, by rw [show L.prog.tags q0 = [] from Ga.tag d1]; nofun, Ga.tags _ _ _ _ _ _ _ t o⟩) e e1 e2; exact ⟨this, (wi.drew rq c this).1⟩
  · cases x : h.st.2.s.sig.kv; exact (ka.old x).elim (fun e => nomatch (show h.ln.know = [] from e) ▸ u) fun ⟨_, _, _, e⟩ => (e y u).1; exact ((ka.pl _ x).2 y u).1
  · obtain ⟨r1, r2, -⟩ := HushGames.find_first (p := fun r => r.use && L.prog.about r.q == x) u; simp only [Bool.and_eq_true, beq_iff_eq] at r2
    obtain ⟨-, _, k, _, _, _, p, (e : t.1.q = _), -, ⟨-, b, c, -⟩, -⟩ := go.ur _ _ r1 r2.1; exact ⟨k, _, b, c, r2.2 ▸ e ▸ (Λ.P.about ..).1, e ▸ (Λ.P.about ..).2⟩
  · exact one_act Λ Ga go ua u p q
  · obtain ⟨_ | _, l⟩ := l; simp [named, sg] at x
    obtain ⟨_, _, a1, a2, a3, -⟩ := HushGames.named_inv x; obtain ⟨_, _, b1, b2, b3, -⟩ := HushGames.named_inv y; exact Λ.A.sole a1 b1 a2 b2 (a3.trans b3.symm)
  · obtain ⟨p, _, _, a, b, rfl⟩ := (HushGames.accs_inv (mem_of_find?_eq_some u)).resolve_right (by simp [sg]); exact mem_singleton.2 (Λ.A.sole a e b l (by simpa using find?_some u)).symm
end LedgerRules.ConsentProgram.PressSources
#print axioms LedgerRules.ConsentProgram.PressSources.bf_part
