import Proofs.RoutingMergingStoring
/-! The host of the history with builders meets its laws. -/
set_option linter.deprecated false
namespace PrimeDesign.BuilderHist
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk} {ob : Nat → Option (Obj (histBuilder c))} {R x : W} {s : St}
attribute [local irreducible] route keep spell
def bd (E : Env) (s : St) (e : Nat) : W := E.H (.ep, [prev s e, num e])
theorem scan_tot {e a M} (h1 : Hs E C .ep [prev s e, num e] a) (h2 : M.map (·.2) = eps c B e) (h3 : Lk E C e a M (tip s e)) :
    Tot E C (scan c B s e) (· = (a, M)) (M.length + 1) := by
  have ⟨h4, h5⟩ := marks_ok h3
  refine Tot.h_ fun w hw => ?_
  cases hw.fn h1
  rw [← h2]
  exact (h4.tot h5).then fun _ _ k => .pure (by rw [k])
theorem era_nm (N : ∀ b ∈ B, ∀ x ∈ b, Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ []) {e} {M : List (W × Stp)} (h2 : M.map (·.2) = eps c B e) :
    Nm c E C M ∧ wds M = epw c B e := by
  refine ⟨fun m hm => ?_, by rw [epw_eps, ← h2, List.flatMap_map]; rfl⟩
  obtain ⟨t, b, h3, _, h4⟩ := mem_eps.mp (h2 ▸ List.mem_map_of_mem (f := fun m : W × Stp => m.2) hm)
  exact N b (List.mem_of_getElem? h3) _ h4
theorem up_ok {l Bn} (h1 : Ok E C ((Op.cells (cellsOf c R l)).name c) Bn) : Tot E C (ups' c R x l) (fun up => up.length = c.cb ∧
    ∃ r, Ok E C (chunks c c.cd (cellOf c R l (spell (c.cls R x) 32 c.cb))) r ∧ Ok E C (path .bn r (spell (c.cls R x) 32 c.cb) up) Bn) (2 * 2 ^ (c.cb + c.cd)) := by
  simp only [Op.name, ok_bind, ok_need] at h1
  obtain ⟨_, hl, h1⟩ := h1
  have j := spell_lt (c.cls R x) 32 c.cb
  obtain ⟨sb, y, k1, k2, k3, k4⟩ := sibs_ok (i := spell (c.cls R x) 32 c.cb) (by omega) h1
  rw [Nat.mod_eq_of_lt j, Nat.one_mul, List.drop_eq_getElem_cons (by omega)] at k3
  simp only [List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil, cellsOf, List.getElem_map, List.getElem_range] at k3
  exact (k1.tot (sibs_cost fun _ => chunks_cost)).mono (fun _ _ e => e ▸ ⟨k2, y, k3, k4⟩) (Nat.le_of_eq pow_cells)
theorem crowd_eq {e} : crowd c R x B e = keep c R x (epw c B e) 32 := by rw [crowd, epw_eps]
def Stored (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (s : St) (R x : W) (e : Nat) (k : Option Ob) : Prop := 0 ∉ epw c B e ∧ ∃ Bn,
  k = some (.bank ⟨e, bd E s e, bd E s (e + 1), R⟩ ⟨32, spell (c.cls R x) 0 32⟩ Bn) ∧ Ok E C ((Op.cells (cellsOf c R (crowd c R x B e))).name c) Bn
def Thin (c : Cfg) (B : List Blk) (R x : W) (e : Nat) : Prop := R ≠ 0 ∧ (∀ b ∈ B, b.length * 2 ^ c.lgE ≤ 2 ^ c.dj) ∧
  ((epw c B e).filter fun u => BuilderHist.spell (c.cls R u) 0 32 = BuilderHist.spell (c.cls R x) 0 32).length ≤ c.ch * 2 ^ c.cd
theorem thin_room {e} (h : Room c (room c) B R x e) : Thin c B R x e := let k := of_decide_eq_true h.2; ⟨k.1, h.1, k.2⟩
theorem bank_mk (G : Fine E C) (hc : c.Ok) (N : ∀ b ∈ B, ∀ x ∈ b, Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ []) {e P} (he : e < c.emax)
    (h1 : Era c E C B s e P) (h2 : Thin c B R x e) : Mk c E C ob (bank c R x B s e) (Is c (Stored c E C B s R x e)) (unit c B) := by
  obtain ⟨a, M, j1, j2, j3, _⟩ := h1
  obtain ⟨hR, t1, t2⟩ := h2
  obtain ⟨n1, n2⟩ := era_nm N j2
  have few : M.length ≤ 2 ^ c.dj := by have := congrArg List.length j2; rw [List.length_map] at this; exact this ▸ eps_few t1
  obtain ⟨k1, k2, k3⟩ := net_mk (ob := ob) (x := x) (a0 := a) G hc (Nat.le_of_lt he) hR (Nat.le_refl _) few n1 j3 fun _ => rfl
  have u := unit_ge (c := c) (B := B) (e := e)
  have := Nat.two_pow_pos (c.cb + c.cd); have w := n1.len; have z := n1.nz
  rw [n2] at k1 k2 k3 w z
  rw [← keep_eq, ← crowd_eq] at t2
  rw [← crowd_eq] at k2
  have z' : 0 ∉ crowd c R x B e := fun v => z ((keep_sub _ _).subset (crowd_eq ▸ v))
  have rm : c.ch * 2 ^ c.cd ≤ c.room := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hc.2.2.2.2.2.2.1)
  refine (Mk.pre (m := 2048 * max 1 (epw c B e).length - 1 + 0 + (16 * max 1 (epw c B e).length + 6 * 2 ^ (c.cb + c.cd) + 8))
    (scan_tot j1 j2 j3) ?_).mono fun _ k => k
  rintro _ _ rfl
  refine hn_mk k1 is_nil ?_
  rintro _ _ ⟨i, S, _, rfl, hS⟩ rfl
  simp only [bind_assoc, pure_bind]
  refine (cells_tot t2).then fun Bn hB _ => Tot.h_ fun a' ha => Tot.need_ ⟨he, j1.fn ha, ?_⟩
    ((same_tot G (k := 8 * max 1 (epw c B e).length + 2 * 2 ^ (c.cb + c.cd)) ?_ ?_ ?_).then (fun _ _ _ => Tot.h_ (fun hi hh => .pure ⟨z, Bn, ?_, hB⟩)
      (by simp only [List.length_append, List.length_singleton]; omega)) (by simp only [List.length_append, List.length_singleton]; omega))
  · rintro ⟨l, j⟩ hl y hy
    rw [List.mk_mem_zipIdx_iff_getElem?, cellsOf, List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨j', v, rfl⟩ := hl
    obtain ⟨_, v⟩ := List.getElem?_eq_some_iff.mp v
    rw [List.getElem_range] at v; subst v
    rw [cell_nz z'] at hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  · simp only [List.cons_append, List.nil_append, List.mem_cons, Part.set.injEq, List.not_mem_nil, or_false]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hS, k3.le⟩
    · exact ⟨hB, cells_cost.le⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.mem, k2]
    exact cells_perm z'
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.mem, k2]; omega
  · have p : prev s (e + 1) = tip s e := by rw [prev, if_neg (by omega)]; rfl
    rw [bd, bd, p, j1.2, ← hh.2]
theorem absent_ok {e k} (he : e < c.emax) (h0 : x ≠ 0) (hx : x ∉ epw c B e) (hc : c.Ok) (h1 : Stored c E C B s R x e k) :
    Tot E C (do pure (Wt.cell (cellOf c R (crowd c R x B e) (spell (c.cls R x) 32 c.cb)) (← ups' c R x (crowd c R x B e))))
      (fun w => Tot E C (absent c k w x) (· = ⟨e, bd E s e, bd E s (e + 1)⟩) (unit c B)) (unit c B) := by
  obtain ⟨z, Bn, rfl, hB⟩ := h1
  have u := unit_ge (c := c) (B := B) (e := e)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left c.cd c.cb); have := Nat.two_pow_pos c.cd; have := hc.2.2.2.1
  refine (up_ok hB).then fun up _ ⟨k1, r, k2, k3⟩ => .pure ((k2.tot chunks_cost).then fun _ _ v => ?_)
  subst v
  refine (k3.tot path_cost).then fun _ _ v => Tot.need_ ⟨he, h0, rfl, fun m => hx ?_, k1, v.symm⟩ (.pure rfl)
  have := mem_nz.mpr ⟨m, h0⟩
  rw [cell_nz fun v => z ((keep_sub _ _).subset (crowd_eq ▸ v))] at this
  exact (keep_sub _ _).subset (crowd_eq ▸ (List.mem_filter.mp this).1)
theorem member_ok {e k} (hx : x ∈ epw c B e) (hc : c.Ok) (h1 : Stored c E C B s R x e k) :
    Tot E C (do pure (Wt.mem (← pth c x c.cd (cellOf c R (crowd c R x B e) (spell (c.cls R x) 32 c.cb)) (spell (c.cls R x) 32 c.cb) (← ups' c R x (crowd c R x B e)))))
      (fun w => Tot E C (member c k w x) (· = ⟨e, bd E s e, bd E s (e + 1)⟩) (unit c B)) (unit c B) := by
  obtain ⟨z, Bn, rfl, hB⟩ := h1
  have u := unit_ge (c := c) (B := B) (e := e)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left c.cd c.cb); have := Nat.lt_two_pow_self (n := c.cd); have := hc.2.2.2.1
  have m : x ∈ cellOf c R (crowd c R x B e) (spell (c.cls R x) 32 c.cb) := List.mem_append_left _ (List.mem_filter.mpr
    ⟨by rw [crowd_eq, keep_eq]; exact List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩, decide_eq_true rfl⟩)
  refine (up_ok hB).then fun up _ ⟨k1, r, k2, k3⟩ => (pth_ok hc k2 m fun v => z (v ▸ hx)).then fun p _ ⟨j1, j2, j3, j4⟩ => .pure (j4.then fun _ _ v => ?_)
  subst v
  rw [j2, j3]
  exact (k3.tot path_cost).then fun _ _ v => Tot.need_ ⟨j1, k1, v.symm⟩ (.pure rfl)
theorem born_ok (hc : c.Ok) (N : ∀ b ∈ B, ∀ x ∈ b, Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ []) {e P} (he : e ≤ c.emax) (h1 : Era c E C B s e P) (hx : x ∈ epw c B e) :
    Tot E C (do
      let m ← get ((← scan c B s e).2.find? (x ∈ ·.2.2)); let l := fill c m.2.2
      pure (Wt.born m.1 (← pth c x (lg (l.length / c.ch)) l 0 [])))
      (fun w => Tot E C (born c w x e) (fun r => r.1 = e ∧ Era c E C B s e (· = r.2)) (unit c B)) (unit c B) := by
  obtain ⟨a, M, j1, j2, j3, _⟩ := h1
  obtain ⟨n1, n2⟩ := era_nm N j2
  have u := unit_ge (c := c) (B := B) (e := e)
  have := Nat.two_pow_pos (c.cb + c.cd); have w := n1.len; have := dl_le hc
  rw [← n2] at hx u
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.find?_isSome (p := fun m : W × Stp => decide (x ∈ m.2.2)).mpr
    (let ⟨m, a, b⟩ := List.mem_flatMap.mp hx; ⟨m, a, decide_eq_true b⟩))
  have m1 := List.mem_of_find?_eq_some hm
  have m2 : x ∈ m.2.2 := of_decide_eq_true (List.find?_some (p := fun m : W × Stp => decide (x ∈ m.2.2)) hm)
  have m3 : m.2.2.length ≤ (wds M).length := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun m : W × Stp => m.2.2) m1)).length_le
  obtain ⟨d, _, f2, f3, _⟩ := fill_len hc m.2.2
  obtain ⟨q, _, _, z, _⟩ := name_op (n1 m m1).1
  simp only [Op.name, ok_bind, ok_need, ok_h, f2] at q
  obtain ⟨_, q1, r, q2, q3⟩ := q
  obtain ⟨b, b1, b2⟩ := lk_mem j3 m1
  refine (scan_tot j1 j2 j3).then fun _ _ v => ?_
  subst v
  refine Tot.get_ hm ?_
  simp only [f2]
  refine (pth_ok hc q2 (List.mem_append_left _ m2) fun v => z (v ▸ m2)).then fun p _ ⟨k1, k2, k3, k4⟩ => .pure (Tot.need_ ⟨he, k3⟩ ?_)
  have nm : Tot E C (p.name c .tg x) (· = m.2.1) (d + 2) := Tot.need_ ⟨by omega, by simp [k3]⟩ (k4.then fun _ _ v => Tot.h_ fun y hy => by
    rw [k3]; rw [k1, v] at hy; exact .pure (hy.fn q3))
  refine nm.then fun _ _ v => Tot.h_ fun y hy => .pure ⟨rfl, a, M, j1, j2, j3, ?_⟩
  rintro _ rfl
  rw [v] at hy; exact hy.fn b1 ▸ b2
theorem Pos.one (G : Good E C) {a e e' P P'} (p : Pos c E C B a e P) (q : Pos c E C B a e' P') : e' = e := by
  cases p with
  | gen h1 => exact (q.inv_ep G h1 (by omega)).1
  | st p _ _ h1 => exact (q.inv_st G h1 p.lt).1
  | ep _ _ h0 h1 => exact (q.inv_ep G h1 h0).1
theorem run_has {s : (histBuilder c).St} (r : Run c (histBuilder c) E C B s) : ∀ e, e ≤ c.ep B.length → ∃ a, (e, a) ∈ s.2 := by
  induction r with
  | nil h1 =>
    obtain ⟨a, h0, h2⟩ := (ok_bind (β := St)).mp h1
    cases ok_pure.mp h2
    intro e h4
    obtain rfl : e = 0 := by simpa [Cfg.ep] using h4
    exact ⟨a, List.mem_cons_self⟩
  | @snoc B s b s' _ _ _ h1 ih =>
    obtain ⟨_, _, h1⟩ := (ok_bind (β := St)).mp h1
    obtain ⟨a, _, h1⟩ := (ok_bind (β := St)).mp h1
    cases ok_pure.mp h1
    intro e h4
    have e1 : c.ep (B.length + 1) ≤ c.ep B.length + 1 := ep_step (c := c) (B.length + 1)
    rw [List.length_append, List.length_singleton] at h4
    by_cases k : e = c.ep (B.length + 1)
    · exact ⟨a, k ▸ List.mem_cons_self⟩
    · exact (ih e (by omega)).imp fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
end BuilderHist
open BuilderHist in
theorem liveBuilder (c : Cfg) (hc : c.Ok) : LiveHist c (histBuilder c) (hostBuilder c) := by
  refine fun E => ⟨⟨⟨Quiet.h.bind fun _ => .pure, fun s t b => ?_⟩, fun s t _ => ?_⟩, fun C G B s r ht _ => ?_⟩
  · exact (Quiet.foldlM fun _ _ => .h).bind fun _ => (Quiet.ite .h .pure).bind fun _ => .pure
  · show Runs E (tick c s t [])
    exact Runs.bind rfl fun _ => Runs.bind (by split <;> rfl) fun _ => rfl
  have kp := (run_pos r (List.prefix_refl _)).2
  obtain ⟨⟨t, f1⟩, f2, f3⟩ := run_fwd r
  have N := run_stp r
  have has := run_has r
  obtain ⟨z, r0⟩ := s
  obtain rfl : r0 = (c.ep B.length, z) :: t := f1
  have em : ∀ {e x}, x ∈ epw c B e → e ≤ c.ep B.length ∧ e ≤ c.emax := fun hx => by
    rw [epw_eps] at hx
    obtain ⟨y, hy, _⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, b, h1, rfl, _⟩ := mem_eps.mp hy
    have := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨ep_mono (Nat.le_of_lt this), ht _ this⟩
  refine ⟨bd E (z, (c.ep B.length, z) :: t), fun a e => Era c E C B (z, (c.ep B.length, z) :: t) e (· = a), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun e a hm => find_uniq hm fun f hf => let ⟨_, p, _⟩ := (kp _ hm).1; let ⟨_, q, _⟩ := (kp _ hf).1; p.one G.toGood q, fun e _ h2 _ => ?_⟩
  · refine ⟨?_, Nat.le_succ _, Nat.le_refl _, ?_⟩
    · show List.find? (fun y => decide (y.2 = tip (z, _) (c.ep B.length))) ((c.ep B.length, z) :: t) = some (c.ep B.length, tip (z, _) (c.ep B.length))
      simp [tip_cons]
    · obtain ⟨a, M, j1, j2, j3, _⟩ := f3 _ (Nat.le_refl _)
      exact ⟨a, M, j1, j2, j3, fun _ v => (v.trans j1.2) ▸ lk_on j3⟩
  · intro e a hm
    obtain ⟨a0, M, j1, j2, j3, j4⟩ := f3 e (f2 _ hm)
    exact ⟨⟨a0, M, j1, j2, j3, fun _ v => v ▸ j4 a hm⟩, tip_mem hm⟩
  · rintro ob f b e a n hf ⟨a0, M, j1, j2, j3, j4⟩ hb
    obtain ⟨n1, n2⟩ := era_nm N j2
    have u := unit_ge (c := c) (B := B) (e := e)
    have := Nat.two_pow_pos (c.cb + c.cd); have w := n1.len
    have sb := List.dropWhile_sublist (l := M) fun m => decide (m.1 ≠ a)
    have := sb.length_le
    rw [← n2] at u
    refine (Mk.pre (m := n + 9 * (M.dropWhile (·.1 ≠ a)).length) (scan_tot j1 j2 j3) ?_).mono fun _ k => k
    rintro _ _ rfl
    refine ups_mk G hc hf (fun k => ?_) (fun m hm => n1 m (sb.subset hm)) (lk_drop j3 (j4 a rfl)) hb
    have : 0 < (M.dropWhile fun m => decide (m.1 ≠ a)).length := List.length_pos_iff.mpr k
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (show 0 < (wds M).length by omega)
    exact (em (n2 ▸ hy)).2
  · intro cm e0 l _ _ hx h1 _
    obtain rfl : e0 = c.ep B.length := Nat.le_antisymm (em hx).1 h1
    exact (born_ok hc N (em hx).2 (f3 _ (Nat.le_refl _)) hx).mono
      (fun w _ k => k.mono (fun r _ v => ⟨v.1, v.1 ▸ v.2⟩) (Nat.le_refl _)) (Nat.le_refl _)
  · intro ob R x e h2 h3 h4 h5 h6
    refine ⟨_, bank_mk G hc N h3 (f3 e (Nat.le_of_lt h2)) (thin_room h4), ?_⟩
    rintro _ ⟨k, rfl, hk⟩
    exact (absent_ok h3 h5 h6 hc hk).mono (fun w _ v => ⟨k, kid_is, v⟩) (Nat.le_refl _)
  · intro ob R x e h2 h3 h4 h6
    refine ⟨_, bank_mk G hc N h3 (f3 e (Nat.le_of_lt h2)) (thin_room h4), ?_⟩
    rintro _ ⟨k, rfl, hk⟩
    exact (member_ok h6 hc hk).mono (fun w _ v => ⟨k, kid_is, v⟩) (Nat.le_refl _)
  · intro x _ _ _
    have u := unit_ge (c := c) (B := B) (e := 0)
    have := Nat.two_pow_pos (c.cb + c.cd)
    have := SparseTrees.unit_ge (c := c) B
    show Tot E C (tick c _ _ x) _ _
    simp only [tick]
    refine (Tot.foldlM (g := fun _ => 0) (fun _ _ => Tot.h.mono (fun _ _ _ => Nat.zero_le _) (Nat.le_refl _)) _ _).then fun a _ _ => ?_
    split
    · exact Tot.h_ fun _ _ => .pure trivial
    · exact .pure trivial
  · obtain ⟨a, M, j1, j2, j3, _⟩ := f3 e (by omega)
    exact ⟨has e (by omega), ⟨a, M, j1, j2, j3, fun _ v => (v.trans j1.2) ▸ lk_on j3⟩, fun cm _ hx => (born_ok hc N (em hx).2 (f3 _ (em hx).1) hx).mono
      (fun w _ k => k.mono (fun r _ v => ⟨v.1, v.1 ▸ v.2⟩) (Nat.le_refl _)) (Nat.le_refl _)⟩
end PrimeDesign
#print axioms PrimeDesign.liveBuilder
