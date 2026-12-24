import Proofs.LivePay
import Proofs.LiveJoin
import Proofs.ProductCommutes
import Proofs.KeylessServiceRows
import LedgerSpec.SyncStale
/-! Synced. -/
set_option maxHeartbeats 1000000
namespace PrimeDesign
variable {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist}
def core (w : Hi.Wt) (a b d : Tr Hi) : Tr Hi := .node .liveExtend (.node (.oldOpen w) (.node .bind a (.old 0)) d) (.node .bind b (.old 0))
def only (n : Nat) (z : Obj Hi) (i : Nat) : Option (Obj Hi) := if i = n then some z else none
def sync0 (c : Cfg) (K : HHost Hi) (v : View Hi) (R : W → Nat → W) (e0 : Nat) (cm : W) (xs : List W) : Pg (Dag Hi) := do
  let l := (xs.drop 1).take (K.now v.st - e0 - 1); let q := K.member v.arch v.st (R cm e0) cm e0
  let x ← get xs.head?; let y ← get l.reverse.head?
  let d1 ← serve c K v.arch v.st R e0 x []; let d2 ← serve c K v.arch v.st R (e0 + 1) y l.reverse.tail; let d3 ← q.b; let w ← q.w d3.2
  let o1 ← d1.1.ev c fun _ => none
  let o2 ← d2.1.ev c fun _ => none
  let o3 ← d3.1.ev c fun _ => none
  let b ← kid o3 >>= fun k => Hi.member k w cm
  let s1 ← seq e0 [x]; let s2 ← seq (e0 + 1) l
  let hi ← (match o1, o2 with
    | some (.seg lo a a' hi t), some (.seg lo' g g' hi' t') => do
      need (a = e0 ∧ a' = e0 + 1 ∧ t = s1 ∧ lo' = hi ∧ g = e0 + 1 ∧ g' = e0 + 1 + l.length ∧ t' = s2 ∧ b = ⟨e0, lo, hi⟩); pure hi'
    | _, _ => .fail : Pg W)
  let D := ((core w d1.1 d2.1 d3.1).flat 1).1; let z := Obj.liveHd cm (e0 + 1 + l.length) hi
  let d ← K.lift v.arch v.st (K.now v.st) hi (pure (.old D.length, some z))
  let o ← d.1.ev c (only D.length z)
  need (o.any (atTip c v cm))
  pure (D ++ (d.1.flat (D.length + 1)).1)
theorem ev_any {ob : Nat → Option (Obj Hi)} : ∀ {t : Tr Hi} {o}, (t.ev c fun _ => none).run E = some o →
    (t.ev c ob).run E = some o ∧ (t.ev c ob).log E = (t.ev c fun _ => none).log E
  | .nil, _, h => ⟨h, rfl⟩
  | .old _, _, h => by cases h
  | .node w l r, o, h => by
    obtain ⟨x, hx, h⟩ := run_some h
    obtain ⟨y, hy, h⟩ := run_some h
    simp only [Tr.ev]
    rw [run_ok (ev_any hx).1, run_ok (ev_any hy).1, log_ok (ev_any hx).1, log_ok (ev_any hy).1, log_ok hx, log_ok hy, (ev_any hx).2, (ev_any hy).2]
    exact ⟨h, rfl⟩
theorem seq_len {e} : ∀ {l : List W}, ((seq e l).log E).length = 1 + l.length := fun {l} => by
  have : ∀ (l : List W) s, ((chain s l).log E).length = l.length := fun l => by
    induction l with
    | nil => intro; rfl
    | cons a l ih => intro s; exact congrArg (· + 1) (ih _)
  exact (congrArg (· + 1) (this l _)).trans (Nat.add_comm _ _)
theorem nfs_ok {mk : W} {y : Nat} {nfs : List W} (h1 : All2 (fun e x => Ok E C (nf mk e) x) (List.range y) nfs) : ∀ (l : List W) (e : Nat),
    (∀ i, i < l.length → nfs[e + i]? = l[i]?) → Ok E C ((List.range' e l.length).mapM (nf mk)) l
  | [], _, _ => ok_mapM.mpr .nil
  | a :: l, e, h => by
    obtain ⟨f, hf, h2⟩ := h1.flip.get e a (h 0 (Nat.succ_pos _))
    obtain rfl : e = f := by obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hf; simpa using h
    exact ok_mapM.mpr (.cons h2 (ok_mapM.mp (nfs_ok h1 l (e + 1) fun i hi => by rw [Nat.add_right_comm]; exact h (i + 1) (Nat.succ_lt_succ hi))))
theorem look_open {x : Held} {y k} (h1 : Ok E C (x.look y) k) : x.o.v ≤ MAX ∧ Hs E C .pk [x.ak, x.nk] x.o.pk ∧ Ok E C x.o.cm k.cm ∧ ∃ mk,
    Ok E C (mkey x.o x.nk k.cm) mk ∧ All2 (fun e x => Ok E C (nf mk e) x) (List.range y) k.nfs := by
  simp only [Held.look, master, ok_bind, ok_need, ok_pure, ok_mapM, ok_h] at h1
  obtain ⟨_, a0, cm, a2, mk, ⟨_, a1, _, e, _, a3, a5⟩, nfs, a6, rfl⟩ := h1
  cases a3.fn a2; exact ⟨a0, e ▸ a1, a2, mk, a5, a6⟩
/-- Whatever the hash does: what sync0 returns evaluates. -/
theorem after {K : HHost Hi} {v : View Hi} {R x y k D} (h0 : x.e0 < c.emax) (h1 : Ok E (fun _ => True) (Held.look y x) k)
    (h2 : (sync0 c K v R x.e0 k.cm (k.nfs.drop x.e0)).run E = some D) : Tot E (fun _ => True) (do
      need ((← eval c ((.noteStart x.o.v x.o.psi x.o.rcm x.ak x.nk, none, none) :: D)).any (atTip c v k.cm))) (fun _ => True)
      (2 * ((sync0 c K v R x.e0 k.cm (k.nfs.drop x.e0)).log E).length + 8) := by
  obtain ⟨p1, p2, p3, mk, p5, p6⟩ := look_open h1
  generalize hN : ((sync0 c K v R x.e0 k.cm (k.nfs.drop x.e0)).log E).length = N
  unfold sync0 at h2 hN; dsimp only at h2 hN
  generalize hl : ((k.nfs.drop x.e0).drop 1).take (K.now v.st - x.e0 - 1) = l at h2 hN
  obtain ⟨u, hu, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨y0, _, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨d1, _, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨d2, _, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨d3, _, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨w, _, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨o1, a1, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨o2, a2, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨o3, a3, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨b, a4, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨s1, a5, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨s2, a6, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨hi, a8, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨d, _, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨o, a9, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  obtain ⟨_, a10, h3, e⟩ := run_len h2; rw [e] at hN; clear e h2; have h2 := h3; clear h3
  cases h2
  rw [seq_len, seq_len] at hN
  split at a8
  case h_2 => cases a8
  have a8 := ok_true.mpr a8
  simp only [ok_bind, ok_need, ok_pure] at a8
  obtain ⟨_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, e8⟩ := a8
  obtain rfl := e8.symm
  generalize hM : ((d.1.ev c (only ((core w d1.1 d2.1 d3.1).flat 1).1.length (.liveHd k.cm (x.e0 + 1 + l.length) hi))).log E).length = M at hN
  have n1 := nfs_ok p6 [u] x.e0 fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    simpa [List.head?_drop] using ok_get.mp (ok_true.mpr hu)
  have n2 := nfs_ok p6 l (x.e0 + 1) fun i hi => by subst hl; simp at hi; simp [List.getElem?_take, hi.1]
  have t : Tot E (fun _ => True) ((core w d1.1 d2.1 d3.1).ev c (only 0 (.secret k.cm x.o.pk x.o.v mk))) (· = some (.liveHd k.cm (x.e0 + 1 + l.length) hi))
      (2 * N - M) := by
    simp only [core, Tr.ev, only, ite_true, get, bind_assoc, pure_bind]
    rw [List.length_singleton] at hN
    refine (ok_true.mpr (ev_any a1).1).k_ (Nat.le_of_eq (congrArg _ (ev_any a1).2)) <| (bind_tot (l := [u]) (ok_true.mpr a5) n1).then (n := 3) fun _ _ e => e ▸
      (ok_true.mpr (ev_any a3).1).k_ (Nat.le_of_eq (congrArg _ (ev_any a3).2)) ?_
    simp only [step, bind_assoc]
    rw [← bind_assoc]
    exact (ok_true.mpr a4).k_ c_self <| Tot.need_ (by simp [h0]) <| (ok_true.mpr (ev_any a2).1).k_ (Nat.le_of_eq (congrArg _ (ev_any a2).2)) <|
      (bind_tot (c := c) (pk := x.o.pk) (v := x.o.v) (ok_true.mpr a6) n2).then fun _ _ e => by subst e; simp only [need, List.length_singleton, and_self, ite_true]; exact .pure rfl
  obtain ⟨_, t1, t2, rfl⟩ := t fun _ _ => trivial
  obtain ⟨e1, b1, b2, b3, b4, _⟩ := flat_ok _ [Obj.secret k.cm x.o.pk x.o.v mk] _ (fun i z h => by unfold only at h; split at h; (· subst_vars; exact h); cases h) t1.1
  obtain ⟨e2, c1, _, c3, _, c5⟩ := flat_ok d.1 ([Obj.secret k.cm x.o.pk x.o.v mk] ++ e1) _ (fun i z h => by
    unfold only at h; split at h
    · have := b4 []
      cases h; subst_vars
      rw [List.append_nil, show ((core w d1.1 d2.1 d3.1).flat _).2 = some ((core w d1.1 d2.1 d3.1).flat 1).1.length by simp [core, Tr.flat]; omega] at this
      simpa using ok_true.mpr (congrArg (Pg.run E) this : (child _ _).run E = some _) |> fun h => by simpa [child] using h
    · cases h) a9
  rw [List.length_append, b2, Nat.add_comm, List.length_singleton] at c1 c3
  rw [List.length_singleton] at b1 b3
  have hMN : M ≤ N := by omega
  clear hN
  show Tot _ _ (eval c ([_] ++ (_ ++ _)) >>= _) _ _
  simp only [eval_app, from_app, bind_assoc]
  refine Tot.then (n := 4) (Q := (· = [.secret k.cm x.o.pk x.o.v mk])) ?_ fun _ _ e => ?_
  rotate_left
  subst e
  refine (ok_true.mpr b1).k_ (n := 2 * N - M) (k := 2 * N + 8 - 4) (Nat.le_trans (Nat.le_of_eq (congrArg _ b3)) t2) ?_ (by omega)
  refine (ok_true.mpr c1).k_ (n := M) (Nat.le_of_eq ((congrArg _ c3).trans hM)) ?_ (by omega)
  refine fun _ => ⟨(), ok_need.mpr ?_, Nat.le_trans Cost.need (Nat.zero_le _), trivial⟩
  rotate_left
  · simp only [eval, List.foldlM_cons, List.foldlM_nil, child, step, bind_assoc, pure_bind]
    exact Tot.need_ p1 <| p2.k_ <| p3.k_ .h <| p5.k_ .h <| .pure rfl
  · obtain ⟨z, z1, z2⟩ := (Option.any_eq_true _ _).mp (ok_need.mp (ok_true.mpr a10))
    exact List.any_eq_true.mpr ⟨z, c5 z z1, z2⟩
theorem sync_tot {K : HHost Hi} {v : View Hi} {bd Pos} (G : Fine E C) (hl : v.arch.length = v.ch.len) (L : HLaws c K E C v.arch v.st bd Pos) {R x k}
    (few : ∀ b ∈ v.arch, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) (nm : 0 < c.ep v.ch.len → c.names v.ch.len (K.now v.st))
    (h1 : Ok E C (Held.look (c.ep v.ch.len) x) k) (h2 : (stale c v R x).run E = some ()) {T} (hT : (v.ch.len / 2 ^ c.lgE + 2) * (3 * unit c v.arch + 2) ≤ T) :
    Tot E C (sync0 c K v R x.e0 k.cm (k.nfs.drop x.e0)) (fun _ => True) (16 * T) := by
  have h2 := ok_true.mpr h2
  simp only [stale, ok_bind, ok_need] at h2
  obtain ⟨_, e, g1, g2, g3, g5, g7⟩ := h2
  cases e.fn h1
  have ke : k.e0 = x.e0 := by
    simp only [Held.look, ok_bind, ok_pure] at h1; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h1; rfl
  have th := @thin_of _ _ _ _ _ few g5
  rw [ke] at th
  obtain ⟨_, _, _, mk, _, p6⟩ := look_open h1
  obtain ⟨nw1, nw2, nw3, nw4⟩ := L.now
  rw [hl] at nw2 nw3
  have len : k.nfs.length = c.ep v.ch.len := by simpa using p6.len.symm
  have ey : c.ep v.ch.len = v.ch.len / 2 ^ c.lgE := rfl
  have ok : ∀ (l : List W) es, l <+: k.nfs.drop es ∧ x.e0 ≤ es → es + l.length ≤ c.ep v.ch.len → ∀ y ∈ l.zipIdx es,
      Room c Hi.room v.arch (R y.1 y.2) y.1 y.2 ∧ y.1 ≠ 0 ∧ y.1 ∉ epw c v.arch y.2 := fun l es a b y hy => by
    obtain ⟨i1, i2⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp hy
    have m0 : k.nfs[y.2]? = some y.1 := by
      obtain ⟨t, ht⟩ := a.1
      rw [← Nat.add_sub_cancel' i1, ← List.getElem?_drop, ← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp i2).1, i2]
    have m := List.mem_of_getElem? m0
    have r := g7 y.2 (List.mem_range.mpr (by have := List.snd_lt_add_of_mem_zipIdx hy; omega))
    obtain ⟨_, _, h, _⟩ := p6.right _ m
    exact ⟨th (List.mem_cons_of_mem _ (List.mk_mem_zipIdx_iff_getElem?.mpr m0)) (Nat.le_trans a.2 i1) (by have := List.snd_lt_add_of_mem_zipIdx hy; omega),
      G.ne0 (ok_h.mp h), r _ m⟩
  replace nm := nm (by omega)
  unfold sync0; dsimp only
  have sub : ((k.nfs.drop x.e0).drop 1).take (K.now v.st - x.e0 - 1) <+: k.nfs.drop (x.e0 + 1) ∧ x.e0 ≤ x.e0 + 1 :=
    ⟨by rw [List.drop_drop]; exact List.take_prefix _ _, Nat.le_succ _⟩
  have ll : x.e0 + 1 + (((k.nfs.drop x.e0).drop 1).take (K.now v.st - x.e0 - 1)).length = K.now v.st := by simp; omega
  generalize ((k.nfs.drop x.e0).drop 1).take (K.now v.st - x.e0 - 1) = l at sub ll
  obtain ⟨u, hu⟩ : ∃ u, (k.nfs.drop x.e0).head? = some u := ⟨k.nfs[x.e0], by simp [List.head?_drop]⟩
  obtain ⟨y, r, rfl⟩ : ∃ y r, l = (y :: r).reverse := by
    cases e : l.reverse with
    | nil => rw [List.reverse_eq_nil_iff.mp e] at ll; simp at ll; omega
    | cons y r => exact ⟨y, r, by rw [← e, List.reverse_reverse]⟩
  have lr : x.e0 + 1 + r.length + 1 = K.now v.st := by simpa [Nat.add_assoc] using ll
  have bd' : ∀ j, j ≤ v.ch.len / 2 ^ c.lgE + 2 → j * (3 * unit c v.arch + 2) ≤ T := fun j h => Nat.le_trans (Nat.mul_le_mul_right _ h) hT
  have u1 : unit c v.arch + 2 ≤ T := by have := bd' 1 (by omega); omega
  have u2 : 1 + (y :: r).reverse.length ≤ T := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (bd' _ (by omega))
  have m1 := (serve_mk (ob := fun _ => none) (R := R) L (by omega) (es := x.e0) [] u (by simp; omega) (ok [u] _
    ⟨let ⟨t, e⟩ := List.head?_eq_some_iff.mp hu; ⟨t, e.symm⟩, Nat.le_refl _⟩ (by simp; omega))).mono (fun _ h => h) (bd' _ (by simp))
  have m2 := (serve_mk (ob := fun _ => none) (R := R) L (by omega) (es := x.e0 + 1) r y (by omega) (ok _ _ sub (by omega))).mono (fun _ h => h) (bd' _ (by omega))
  obtain ⟨P, b1, b2⟩ := L.member (fun _ => none) _ k.cm x.e0 (by omega) (by omega) (th List.mem_cons_self (Nat.le_refl _) (by omega)) g1
  clear hT bd' ey
  rw [ll]; rw [lr] at m2
  simp only [List.reverse_reverse, List.head?_cons, List.tail_cons]
  refine Tot.get_ hu <| Tot.get_ rfl <| Tot.then m1 fun d1 _ ⟨⟨t1, e1, s1⟩, k1, c1⟩ => Tot.then m2 fun d2 _ ⟨⟨t2, e2, s2⟩, k2, c2⟩ => Tot.then b1 fun d3 _ ⟨e3, k3, c3⟩ =>
    (b2 _ e3).then fun w _ ⟨q, e4, e5⟩ => k1.k_ c1 <| k2.k_ c2 <| k3.k_ c3 ?_
  rw [e4, e1, e2, pure_bind]
  refine e5.then fun _ _ e => s1.k_ (n := 2) seq_cost <| s2.k_ seq_cost ?_
  simp only [bind_assoc, pure_bind]
  refine Tot.need_ (by simp [e]) <| Tot.then (L.lift (only _ _) _ _ _ _ 0 shift_lifts nw4 (Tot.pure ⟨rfl, by simp [Tr.ev, only], by simp only [Tr.ev, only, ite_true]; exact .pure⟩))
    fun d _ ⟨e6, k6, c6⟩ => k6.k_ c6 <| Tot.need_ (by simpa [e6, atTip, nm] using List.mem_of_find?_eq_some nw1) <| .pure trivial
theorem synced_of {hist : Cfg → Hist} (K : ∀ c, HHost (hist c)) (hK : ∀ c, c.Ok → LiveHist c (hist c) (K c)) : Synced hist := by
  refine ⟨fun c v R e cm xs => cap (sync0 c ((K c).held c v.arch.length) v R e cm xs) (budget c v / 2 * (v.ch.len / 2 ^ c.lgE + 2)), fun c E bs v R x hc hv h => ?_⟩
  have W := live_wire c (hist c) hc E
  have hl := (W.arch _ _ _ _ (ok_true.mpr hv)).1.len.1
  have u := unit_ge (c := c) v.arch
  obtain ⟨k, hk, h', e1⟩ := run_len h
  have h0 : x.e0 < c.emax := by have := ok_true.mpr h'; simp only [ok_need] at this; omega
  have e : 2 ^ (c.cb + c.cd + 20) * ((v.arch.flatMap (·.flatMap (·.2))).length + v.ch.len + 2 ^ 16) = 2 * budget c v := by
    rw [budget, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
  obtain ⟨T, t1, t2, t3, t4⟩ : ∃ T, budget c v / 2 * (v.ch.len / 2 ^ c.lgE + 2) = 16 * T ∧ 2 * budget c v * (v.ch.len / 2 ^ c.lgE + 2) = 64 * T ∧
      (v.ch.len / 2 ^ c.lgE + 2) * (3 * unit c v.arch + 2) ≤ T ∧ 1 ≤ T := by
    rw [budget_eq hl, show 128 * unit c v.arch / 2 = 16 * (4 * unit c v.arch) by omega, show 2 * (128 * unit c v.arch) = 64 * (4 * unit c v.arch) by omega]
    exact ⟨(v.ch.len / 2 ^ c.lgE + 2) * (4 * unit c v.arch), by ac_rfl, by ac_rfl, Nat.mul_le_mul_left _ (by omega), Nat.mul_pos (Nat.succ_pos _) (by omega)⟩
  rw [e, t2]; unfold synced; simp only [t1]
  obtain ⟨c1, c2, c3, c4⟩ := cap_spec (E := E) (sync0 c ((K c).held c v.arch.length) v R x.e0 k.cm (k.nfs.drop x.e0)) (16 * T)
  rw [run_ok hk, log_ok hk, List.length_append]
  refine ⟨Nat.le_trans (Nat.add_le_add_left (c2.bind (m := 32 * T + 8) fun D hD => ?_) _) (by unfold stale; dsimp only at e1 ⊢; omega), Classical.or_iff_not_imp_right.mpr fun np => ?_⟩
  · obtain ⟨_, _, a, _⟩ := after h0 (ok_true.mpr hk) (c3 D hD).1 fun _ _ => trivial
    have := (c3 D hD).2; unfold Cost at this ⊢; omega
  · have G := fine_of comm np
    obtain ⟨a, b, d, few⟩ := W.arch _ _ _ _ (ok_of hv ((W.quiet (hK c hc E).1.1).1 _ _) fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    obtain ⟨bd, Pos, L⟩ := (hK c hc E).2 _ G _ _ a.run b d
    obtain ⟨D, h3, h4, _⟩ := sync_tot G hl L.held.1 few (fun k => by have := L.held.2 (.inr (hl ▸ k)); rw [← hl]; exact this)
      (ok_of hk (by unfold Held.look master; quiet) fun _ h => List.mem_append_right _ (List.mem_append_left _ h)) h t3 fun y hy =>
      List.mem_append_right _ (List.mem_append_right _ (by show _ ∈ (Pg.bind _ _).log E; rw [log_bind]; exact List.mem_append_left _ (c1 y hy)))
    obtain ⟨_, a, _⟩ := after h0 (ok_true.mpr hk) h3.1 fun _ _ => trivial
    rw [run_ok (c4 h4 D h3.1)]; exact a.1
end PrimeDesign
