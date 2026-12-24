import Proofs.BuilderChainForward
import Proofs.LiveNames
/-! Routing, merging and storing run. -/
namespace PrimeDesign.BuilderHist
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk} {ob : Nat → Option (Obj (histBuilder c))} {R x : W}
/-- A builder's object with P. -/
def Is (c : Cfg) (P : Option Ob → Prop) (o : Option (Obj (histBuilder c))) : Prop := ∃ k, o = Option.map (Obj.hist (Hi := histBuilder c)) k ∧ P k
theorem kid_is {k : Option Ob} : kid (Option.map (Obj.hist (Hi := histBuilder c)) k) = pure k := by cases k <;> rfl
theorem is_nil : Mk c E C ob .nil (Is c (· = none)) 0 := Mk.nil.mono fun _ h1 => ⟨none, h1, rfl⟩
theorem hn_mk {w : Pg Wt} {l r : Bd c} {P Q} {S : Option Ob → Prop} {n m k : Nat} (h1 : Mk c E C ob l (Is c P) n) (h2 : Mk c E C ob r (Is c Q) m)
    (h3 : ∀ x y, P x → Q y → Tot E C (w >>= fun v => step c v x y) (fun z => S (some z)) k) : Mk c E C ob (hn c w l r) (Is c S) (n + m + k) := by
  refine (Mk.node (R := fun z => Is c S (some z)) (k := k) h1 h2 ?_).mono fun o ⟨z, e, h4⟩ => e ▸ h4
  rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have e : ((do pure (Wit.hist (Hi := histBuilder c) (← w)) : Pg (Wit (histBuilder c))) >>= fun v => PrimeDesign.step c v (x.map .hist) (y.map .hist)) =
      (w >>= fun v => step c v x y) >>= fun z => pure (.hist z) := by
    simp only [bind_assoc, pure_bind, PrimeDesign.step]; cases x <;> cases y <;> rfl
  rw [e]
  exact (h3 x y hx hy).bind (m := 0) fun z _ hz => .pure ⟨some z, rfl, hz⟩
theorem hp_mk {w : Wt} {l r : Bd c} {P Q} {S : Option Ob → Prop} {n m k : Nat} (h1 : Mk c E C ob l (Is c P) n) (h2 : Mk c E C ob r (Is c Q) m)
    (h3 : ∀ x y, P x → Q y → Tot E C (step c w x y) (fun z => S (some z)) k) : Mk c E C ob (hn c (pure w) l r) (Is c S) (n + m + k) := hn_mk h1 h2 h3
theorem fold_tot (G : Fine E C) (hc : c.Ok) {a e n b l} (he : e ≤ c.emax) (h1 : Ok E C (name c .tg l) n) (h2 : l ≠ []) (h3 : Hs E C .st [a, num e, n] b) :
    Tot E C (fold c a e n) (· = b) 3 :=
  (name_nil hc).then fun w hw _ => Tot.need_ ⟨he, fun e => h2 (name_inj G.toGood hc h1 (e ▸ hw))⟩ (Tot.h.mono (fun _ _ k => k.fn h3) (Nat.le_refl _))
theorem Nm.nz {M} (h1 : Nm c E C M) : 0 ∉ wds M := fun k => let ⟨m, hm, k⟩ := List.mem_flatMap.mp k; (name_op (h1 m hm).1).2.2.2.1 k
theorem ups_mk (G : Fine E C) (hc : c.Ok) {f e a'} (hf : Lifts c f) : ∀ {M b a n}, (M ≠ [] → e ≤ c.emax) → Nm c E C M → Lk E C e a M a' →
    Mk c E C ob b (· = some (f a)) n → Mk c E C ob (ups c e b M) (· = some (f a')) (n + 9 * M.length)
  | [], _, _, _, _, _, h2, h3 => by cases h2; exact h3
  | m :: M, b, a, n, he, h1, ⟨h2, d, h4, h5⟩, h3 => by
    subst h2
    have he := he (by simp)
    have sp : Mk c E C ob (hn c (pure (.stretchStart m.1 e m.2.1)) .nil .nil) (Is c fun k => ∃ N, k = some (.stretch m.1 d 0 N)) (0 + 0 + 9) :=
      hp_mk is_nil is_nil (by
        rintro _ _ rfl rfl
        exact (fold_tot G hc he (h1 m List.mem_cons_self).1 (h1 m List.mem_cons_self).2 h4).then fun _ _ e => by
          subst e; exact (name_one hc (G.toGood.ne0 h4)).then fun N _ _ => .pure ⟨N, rfl⟩)
    refine (ups_mk G hc hf (M := M) (n := n + 9 + 0) (fun _ => he) (fun m hm => h1 m (List.mem_cons_of_mem _ hm)) h5
      ((Mk.node (R := (· = f d)) (k := 0) h3 sp ?_).mono fun o ⟨z, e, k⟩ => k ▸ e)).mono (fun _ k => k) (by simp only [List.length_cons]; omega)
    rintro _ _ rfl ⟨_, rfl, N, rfl⟩
    refine (congrArg (Tot E C · _ 0) (hf _ _ _)).mpr ?_
    exact Tot.bind (p := lift c (some (.stretch m.1 d 0 N)) (.lift none) m.1) (n := 0) (m := 0) (Q := (· = d)) (Tot.need_ rfl (.pure rfl)) fun _ _ e => .pure (by rw [e])
theorem spell_one (y : W) (d : Nat) : spell y d 1 = (y.getLsbD d).toNat := by simp [spell]
theorem keep_eq (l : List W) : ∀ d, keep c R x l d = l.filter fun u => spell (c.cls R u) 0 d = spell (c.cls R x) 0 d
  | 0 => (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | d + 1 => by
    rw [keep, side, keep_eq l d, List.filter_filter]
    refine List.filter_congr fun u _ => ?_
    have := spell_lt (c.cls R u) 0 d; have := spell_lt (c.cls R x) 0 d
    rw [← Bool.decide_and, decide_eq_decide]
    simp only [spell, Nat.zero_add, Nat.add_zero]
    cases (c.cls R u).getLsbD d <;> cases (c.cls R x).getLsbD d <;> simp <;> omega
theorem keep_sub (l : List W) (d) : (keep c R x l d).Sublist l := keep_eq l d ▸ List.filter_sublist
theorem side_perm (d : Nat) (k : List W) : k.Perm (side c R d 0 k ++ side c R d 1 k) := by
  have : side c R d 1 k = k.filter fun u => !decide (spell (c.cls R u) d 1 = 0) :=
    List.filter_congr fun u _ => by rw [spell_one]; cases (c.cls R u).getLsbD d <;> rfl
  rw [this]; exact (List.filter_append_perm _ _).symm
/-- A routed set at depth d on x's side, of join depth at most j, opening on o. -/
def In (c : Cfg) (E : Env) (C : Ev → Prop) (x : W) (n : Net) (d j : Nat) (o : Op) (k : Option Ob) : Prop :=
  ∃ i S, i ≤ j ∧ k = some (.routed n ⟨d, spell (c.cls n.R x) 0 d⟩ i S) ∧ Ok E C (o.name c) S
theorem route_mk (G : Fine E C) (hc : c.Ok) {b l m} {n : Net} (hl : l.length ≤ c.room) (h0 : 0 ∉ l)
    (hb : Mk c E C ob b (Is c (In c E C x n 0 0 (.list .tg (fill c l)))) m) : ∀ d, d ≤ 32 →
    Mk c E C ob (route c n.R x b l d) (Is c (In c E C x n d 0 (.list .tg (fill c (keep c n.R x l d))))) (m + d * (20 * l.length + 13))
  | 0, _ => hb.mono fun _ k => k
  | d + 1, hd => by
    have ks := keep_sub (c := c) (R := n.R) (x := x) l d
    have k0 := ks.length_le
    have s0 : ∀ b, (side c n.R d b (keep c n.R x l d)).Sublist l := fun b => List.filter_sublist.trans ks
    have l0 := (s0 0).length_le; have l1 := (s0 1).length_le
    have z : ∀ {k : List W}, k.Sublist l → 0 ∉ k := fun s u => h0 (s.subset u)
    refine (hp_mk (k := 0) (hn_mk (k := 20 * l.length + 13) (S := fun k => ∃ S0 S1, k = some (.halves n ⟨d, spell (c.cls n.R x) 0 d⟩ S0 S1) ∧
      Ok E C (nm c .tg (side c n.R d 0 (keep c n.R x l d))) S0 ∧ Ok E C (nm c .tg (side c n.R d 1 (keep c n.R x l d))) S1)
      (route_mk G hc hl h0 hb d (by omega)) is_nil ?_) is_nil ?_).mono (fun _ k => k) (by rw [Nat.add_one_mul d]; omega)
    · rintro _ _ ⟨i, S, _, rfl, hS⟩ rfl
      simp only [bind_assoc, pure_bind]
      refine (nm_tot hc (by omega)).then (fun S0 a0 _ => (nm_tot hc (by omega)).then (fun S1 a1 _ => Tot.need_ ⟨show d < 32 by omega, ?_, ?_⟩
        ((same_tot G (k := 4 * l.length + 2) ?_ ?_ ?_).then (fun _ _ _ => .pure ⟨S0, S1, rfl, a0, a1⟩) (by simp; omega))))
      · rw [nz_fill (z (s0 0))]; exact fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
      · rw [nz_fill (z (s0 1))]; exact fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
      · simp only [lst, List.cons_append, List.nil_append, List.mem_cons, Part.set.injEq, List.not_mem_nil, or_false]
        rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hS, (nm_cost hc).le⟩
        · exact ⟨a0, (nm_cost hc).le⟩
        · exact ⟨a1, (nm_cost hc).le⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, lst, Part.mem, Op.mem, nz_fill (z ks), nz_fill (z (s0 _))]
        exact side_perm _ _
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.mem, Op.mem, nz_fill (z ks)]; omega
    · rintro _ _ ⟨S0, S1, rfl, a0, a1⟩ rfl
      refine .pure ⟨0, _, Nat.le_refl _, by simp only [spell, Nat.zero_add]; rfl, ?_⟩
      rw [keep]; cases (c.cls n.R x).getLsbD d
      · exact a0
      · exact a1
attribute [local irreducible] route keep spell
theorem wds_split (M : List (W × Stp)) (k : Nat) : wds M = wds (M.take k) ++ wds (M.drop k) := by
  rw [wds, wds, wds, ← List.flatMap_append, List.take_append_drop]
theorem net_mk (G : Fine E C) (hc : c.Ok) {e a0} (he : e ≤ c.emax) (hR : R ≠ 0) : ∀ {d M a a'}, d ≤ c.dj → M.length ≤ 2 ^ d → Nm c E C M → Lk E C e a M a' →
    (M = [] → a = a0) → Mk c E C ob (net c R x e a0 d M) (Is c (In c E C x ⟨e, a, a', R⟩ 32 d (opn c R x d M))) (2048 * max 1 (wds M).length - 1) ∧
      (opn c R x d M).mem = keep c R x (wds M) 32 ∧ Cost E ((opn c R x d M).name c) (8 * max 1 (wds M).length - 1) := by
  intro d
  induction d with
  | zero =>
    intro M a a' _ h1 h2 h3 h4
    have z : spell (c.cls R x) 0 0 = 0 := by rw [spell]
    have ks := keep_sub (c := c) (R := R) (x := x) (wds M) 32
    have := ks.length_le
    refine ⟨?_, nz_fill fun u => h2.nz (ks.subset u), (nm_cost hc).le⟩
    match M, h1 with
    | [], _ =>
      cases h3; cases h4 rfl
      refine (route_mk (n := ⟨e, _, _, R⟩) G hc (Nat.zero_le _) h2.nz (hp_mk (k := 2) is_nil is_nil ?_) 32 (Nat.le_refl _)).mono (fun _ k => k) (by simp [wds])
      rintro _ _ rfl rfl
      exact Tot.need_ ⟨hR, he⟩ ((name_nil hc).then fun S _ k => .pure ⟨0, S, Nat.le_refl _, by rw [z], k⟩)
    | [m], _ =>
      obtain ⟨rfl, b, h5, rfl⟩ := h3
      have ⟨h6, h7⟩ := h2 m List.mem_cons_self
      have w : wds [m] = m.2.2 := by simp [wds]
      refine (route_mk (n := ⟨e, m.1, b, R⟩) G hc (w ▸ (name_op h6).2.2.2.2) h2.nz (hp_mk (k := 3) is_nil is_nil ?_) 32 (Nat.le_refl _)).mono fun _ k => k
      rintro _ _ rfl rfl
      exact Tot.need_ hR ((fold_tot G hc he h6 h7 h5).then fun _ _ k => .pure ⟨0, _, Nat.le_refl _, by rw [k, z], w ▸ (name_op h6).1⟩)
  | succ d ih =>
    intro M a a' h0 h1 h2 h3 h4
    unfold net opn
    simp only [bal]
    split
    · have ⟨k1, k2⟩ := ih (by omega) ‹_› h2 h3 h4
      exact ⟨k1.mono fun _ ⟨_, u, i, S, v, w⟩ => ⟨_, u, i, S, by omega, w⟩, k2⟩
    · have := Nat.two_pow_pos d
      rw [← List.take_append_drop (2 ^ d) M, lk_append] at h3
      obtain ⟨b, h5, h6⟩ := h3
      have n1 : Nm c E C (M.take (2 ^ d)) := fun m hm => h2 m (List.take_subset _ _ hm)
      have n2 : Nm c E C (M.drop (2 ^ d)) := fun m hm => h2 m (List.drop_subset _ _ hm)
      have w1 := n1.len; have w2 := n2.len; have w := congrArg List.length (wds_split M (2 ^ d))
      have ⟨k1, k2, k3⟩ := ih (by omega) (List.length_take_le _ _) n1 h5
        fun u => by have := congrArg List.length u; rw [List.length_take, List.length_nil] at this; omega
      have ⟨k4, k5, k6⟩ := ih (by omega) (by rw [List.length_drop]; rw [Nat.pow_succ] at h1; omega) n2 h6
        fun u => by have := congrArg List.length u; rw [List.length_drop, List.length_nil] at this; omega
      rw [List.length_take] at w1; rw [List.length_drop] at w2; rw [List.length_append] at w
      refine ⟨(hp_mk (k := 1) k1 k4 ?_).mono fun _ k => k, ?_, (k3.bind fun _ _ => k6.bind fun _ _ => .h).le⟩
      · rintro _ _ ⟨i, S, u1, rfl, u2⟩ ⟨j, S', v1, rfl, v2⟩
        exact Tot.need_ ⟨rfl, rfl, rfl, rfl⟩ ((Tot.need_ (by omega) Tot.h).then fun J _ k =>
          .pure ⟨_, J, by omega, rfl, join_open.mpr ⟨_, u2, _, v2, k⟩⟩)
      · show Op.mem (opn c R x d _) ++ Op.mem (opn c R x d _) = _
        rw [k2, k5, wds_split M (2 ^ d), keep_eq, keep_eq, keep_eq, List.filter_append]
theorem bins (f : W → Nat) (l : List W) : ∀ n, (l.filter (f · < n)).Perm ((List.range n).flatMap fun j => l.filter (f · = j))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine .trans ?_ ((bins f l n).append_right _)
    refine (List.filter_append_perm (fun u => decide (f u < n)) _).symm.trans (.of_eq ?_)
    rw [List.filter_filter, List.filter_filter]
    congr 1 <;> refine List.filter_congr fun u _ => ?_ <;> rw [Bool.eq_iff_iff] <;> simp <;> omega
variable {l : List W}
theorem cell_nz (h0 : 0 ∉ l) (j) : nz (cellOf c R l j) = l.filter fun u => spell (c.cls R u) 32 c.cb = j := by
  rw [cellOf, nz, List.filter_append, ← nz, nz_self fun u => h0 (List.mem_filter.mp u).1]; simp
theorem cell_len (hl : l.length ≤ c.ch * 2 ^ c.cd) (j) : (cellOf c R l j).length = c.ch * 2 ^ c.cd := by
  have := List.length_filter_le (fun u => decide (spell (c.cls R u) 32 c.cb = j)) l
  simp only [cellOf, List.length_append, List.length_replicate]; omega
theorem cells_perm (h0 : 0 ∉ l) : l.Perm (nz (cellsOf c R l).flatten) := by
  have := bins (fun u => spell (c.cls R u) 32 c.cb) l (2 ^ c.cb)
  rw [List.filter_eq_self.mpr fun u _ => decide_eq_true (spell_lt _ _ _)] at this
  rw [cellsOf, nz, List.filter_flatten, List.map_map, ← List.flatMap_def]
  exact this.trans (.of_eq (congrArg (List.flatMap · _) (funext fun j => (cell_nz h0 j).symm)))
theorem pow_cells : 2 ^ c.cb * (2 ^ c.cd * 2 - 1 + 1) = 2 * 2 ^ (c.cb + c.cd) := by
  have := Nat.two_pow_pos c.cd
  rw [show 2 ^ c.cd * 2 - 1 + 1 = 2 ^ c.cd * 2 by omega, ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]
theorem cells_cost {cs} : Cost E ((Op.cells cs).name c) (2 * 2 ^ (c.cb + c.cd)) :=
  (Cost.need.bind fun _ _ => tree_cost fun _ => chunks_cost).le (by rw [pow_cells]; omega)
theorem cells_tot (hl : l.length ≤ c.ch * 2 ^ c.cd) : Tot E C ((Op.cells (cellsOf c R l)).name c) (fun _ => True) (2 * 2 ^ (c.cb + c.cd)) := by
  have e : (cellsOf c R l).length = 2 ^ c.cb := by simp [cellsOf]
  refine Tot.need_ e ((tree_tot (by omega) fun m h1 h2 => chunks_tot ?_).le (by rw [pow_cells]; omega))
  match m, h1 with
  | [y], _ =>
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (h2 List.mem_cons_self)
    simpa using cell_len hl j
end PrimeDesign.BuilderHist
