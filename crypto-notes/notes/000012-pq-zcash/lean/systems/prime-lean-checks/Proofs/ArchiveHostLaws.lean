import Proofs.ArchivePositionsForward
/-! The host of the history of files meets its laws. -/
set_option linter.deprecated false
namespace PrimeDesign.FileHist
open BuilderHist (Stp eps epw_eps ep_mono mem_eps)
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk} {r : List (Nat × W)}
abbrev Named (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) : Prop := ∀ b ∈ B, ∀ x ∈ b, Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ []
theorem eps_nm (N : Named c E C B) {e x} (hx : x ∈ eps c B e) : Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ [] :=
  let ⟨_, b, h3, _, h4⟩ := mem_eps.mp hx; N b (List.mem_of_getElem? h3) _ h4
theorem At.few (N : Named c E C B) {e S M P} (h1 : At c E C B r e S M P) : M.length ≤ (epw c B e).length := by
  have := BuilderHist.Nm.len (c := c) (E := E) (C := C) (M := M.map fun m => (m.1, m.2.1)) fun m hm => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm; exact eps_nm N (h1.map ▸ List.mem_map_of_mem (f := fun m : Mark => m.2.1) hn)
  rw [epw_eps, ← h1.map, List.flatMap_map]
  rwa [List.length_map, BuilderHist.wds, List.flatMap_map] at this
theorem lift_tot (G : Good E C) (hc : c.Ok) (N : Named c E C B) {e a M P} (h1 : At c E C B r e (· = a) M P) (h2 : a ≠ tip r e) :
    Tot E C (liftW c B r e a) (fun w => ∃ p, w = .lift p ∧ Tot E C (lift c none w a) (· = tip r e) 66) (300 * (epw c B e).length + 200) := by
  have hd := hc.2.2.2.2.1.2
  have f := h1.few N; have := h1.len.1
  have m := (h1.seen a rfl).resolve_right h2
  obtain ⟨t, l, ht, hx⟩ := h1.tag a (List.mem_of_mem_take m)
  rcases h1.last with rfl | ⟨Q, z, rfl, u, v⟩
  · exact absurd (List.mem_singleton.mp (List.mem_of_mem_take m)) h2
  have mq : a ∈ Q.take (2 ^ c.dj) := by
    rw [List.take_append] at m
    exact (List.mem_append.mp m).resolve_right fun k => h2 (List.mem_singleton.mp (List.mem_of_mem_take k))
  have i1 : Q.idxOf a < 2 ^ c.dj := by
    have := List.idxOf_lt_length_of_mem mq; have := List.length_take_le (2 ^ c.dj) Q
    rw [← List.take_append_drop (2 ^ c.dj) Q, List.idxOf_append, if_pos mq]; omega
  obtain ⟨sb, k1, k2, k3⟩ := SparseTrees.ssib_ok (i := Q.idxOf a) _ u (by rw [Nat.mod_eq_of_lt i1]; exact (SparseTrees.idx_get (List.mem_of_mem_take mq)).1)
  rw [List.length_append] at this
  have := Nat.mul_le_mul (show 2 * c.dj ≤ 128 by omega) (show Q.length ≤ 2 * (epw c B e).length by simp only [List.length_singleton] at this; omega)
  refine (h1.run.1.tot h1.run.2).then fun _ _ k => ?_
  subst k
  simp only [List.dropLast_concat]
  refine (k1.tot (SparseTrees.ssib_cost _ _)).then fun _ _ k => .pure ⟨_, rfl, ?_⟩
  subst k
  simp only [lift, SparseTrees.Pos.root, bind_assoc]
  exact Tot.h_ fun em he => Tot.need_ ⟨k2, i1, fun k => ht (G.hs hx (k ▸ he)).1⟩ ((k3.tot path_cost).then fun _ _ k =>
    Tot.h.mono (fun _ _ q => (k ▸ q).fn v) (by omega))
theorem born_tot (hc : c.Ok) (N : Named c E C B) {e x S M P} (he : e ≤ c.emax) (h1 : At c E C B r e S M P) (hx : x ∈ epw c B e) :
    Tot E C (bornW c B r x e) (fun w => Tot E C (born c w x e) (fun y => y.1 = e ∧ y.2 ∈ P) (unit c B)) (unit c B) := by
  have u := BuilderHist.unit_ge (c := c) (B := B) (e := e)
  have := Nat.two_pow_pos (c.cb + c.cd); have w := h1.few N; have := dl_le hc
  rw [epw_eps, ← h1.map, List.flatMap_map] at hx u w
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.find?_isSome (p := fun m : Mark => decide (x ∈ m.2.1.2)).mpr
    (let ⟨m, a, b⟩ := List.mem_flatMap.mp hx; ⟨m, a, decide_eq_true b⟩))
  have m1 := List.mem_of_find?_eq_some hm
  have m2 : x ∈ m.2.1.2 := of_decide_eq_true (List.find?_some (p := fun m : Mark => decide (x ∈ m.2.1.2)) hm)
  have m3 : m.2.1.2.length ≤ (M.flatMap fun m => m.2.1.2).length := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun m : Mark => m.2.1.2) m1)).length_le
  obtain ⟨d, _, f2, f3, _⟩ := fill_len hc m.2.1.2
  obtain ⟨q, _, _, z, _⟩ := name_op (eps_nm N (h1.map ▸ List.mem_map_of_mem (f := fun m : Mark => m.2.1) m1)).1
  simp only [Op.name, ok_bind, ok_need, ok_h, f2] at q
  obtain ⟨_, q1, t, q2, q3⟩ := q
  refine (h1.run.1.tot h1.run.2).then fun _ _ v => ?_
  subst v
  refine Tot.get_ hm ?_
  simp only [f2]
  refine (BuilderHist.pth_ok hc q2 (List.mem_append_left _ m2) fun v => z (v ▸ m2)).then fun p _ ⟨k1, k2, k3, k4⟩ => .pure (Tot.need_ ⟨he, k3⟩ ?_)
  have nm : Tot E C (p.name c .tg x) (· = m.2.1.1) (d + 2) := Tot.need_ ⟨by omega, by simp [k3]⟩ (k4.then fun _ _ v => Tot.h_ fun y hy => by
    rw [k3]; rw [k1, v] at hy; exact .pure (hy.fn q3))
  refine nm.then fun _ _ v => Tot.h_ fun y hy => .pure ⟨rfl, ?_⟩
  rw [v] at hy; exact hy.fn (h1.st m m1).1 ▸ (h1.st m m1).2
theorem gap_tot {l : List W} {P : W × W → Bool} {ab : Bool} {e : Nat} {x f z hi : W} (hw : l.length ≤ 2 ^ 60) (he : e < c.emax)
    (h0 : Ok E C (SparseTrees.file l) f) (h1 : Ok E C (shut c (tip r e) e f (ent r e)) z) (h6 : Hs E C .ep [z, num (e + 1)] hi) (h2 : ∃ g ∈ SparseTrees.gaps l, P g)
    (h3 : ∀ g, P g → if ab then g.1 < swap x ∧ swap x < g.2 else swap x = g.1 ∧ x ≠ 0) :
    Tot E C (gapW r l P e) (fun w => Tot E C (look c ab none w x) (· = ⟨e, ent r e, hi⟩) 67) (130 * (l.length + 1) + 64) := by
  simp only [SparseTrees.file, ok_bind] at h0
  obtain ⟨ls, k2, k3⟩ := h0
  obtain ⟨g, h4, h5⟩ := h2
  obtain ⟨i, h4⟩ := List.getElem?_of_mem h4
  obtain ⟨g, j1, j2, j3⟩ := SparseTrees.find_idx (P := (P ·.1)) h4 h5
  obtain ⟨y, j4, j5⟩ := SparseTrees.all2_get (ok_mapM.mp k2) j2
  have b1 := (List.getElem?_eq_some_iff.mp j2).1
  have b2 := SparseTrees.le_lg l.length
  have b3 := SparseTrees.lg_le hw
  have b4 : (SparseTrees.gaps l).length = ls.length := (ok_mapM.mp k2).len
  have b5 := SparseTrees.gaps_len l
  rw [SparseTrees.sorted_len, List.length_map] at k3
  obtain ⟨sb, j6, j7, j8⟩ := SparseTrees.ssib_ok (i := g.2) _ k3 (by rwa [Nat.mod_eq_of_lt (by omega)])
  have := Nat.mul_le_mul_right ls.length (show 2 * lg (l.length + 1) ≤ 128 by omega)
  simp only [gapW, SparseTrees.sorted_len]
  refine Tot.get_ j1 ((Ok.tot (p := (SparseTrees.gaps l).mapM _) k2 (Cost.mapM fun _ _ => .h)).then fun _ _ v => ?_)
  subst v
  refine (j6.tot (SparseTrees.ssib_cost _ _)).then fun _ _ v => .pure (Ok.tot ?_ ?_) <;> subst v
  · simp only [look, ok_bind, ok_need, ok_h, ok_pure]
    exact ⟨(), ⟨he, by omega, h3 _ j3⟩, y, ok_h.mp j5, f, j8, z, h1, hi, h6, rfl⟩
  · exact (Cost.need.bind fun _ _ => Cost.h.bind fun _ _ => path_cost.bind fun _ _ => (Cost.need.bind fun _ _ => .h).bind fun _ _ => Cost.h.bind fun _ _ => .pure).le
      (by dsimp only; omega)
/-- An anchor seen names its epoch: an entry, or a tree whose first leaf is the entry. -/
def Idx (c : Cfg) (E : Env) (C : Ev → Prop) (a : W) (e : Nat) : Prop := ∃ x z, Hs E C .ep [z, num e] x ∧
  (a = x ∨ ∃ Q r, Ok E C (SparseTrees.sparse .ys c.dj (x :: Q)) r ∧ Hs E C .zb [r] a)
theorem Idx.one (G : Good E C) {a e f} (p : Idx c E C a e) (q : Idx c E C a f) : num e = num f := by
  obtain ⟨x, z, h1, h2⟩ := p
  obtain ⟨y, w, h3, h4⟩ := q
  obtain rfl : y = x := by
    rcases h2 with rfl | ⟨Q, r, k1, k2⟩ <;> rcases h4 with rfl | ⟨Q', r', k3, k4⟩
    · rfl
    · cases (G.hs h1 k4).1
    · cases (G.hs h3 k2).1
    · cases (G.hs k2 k4).2
      obtain ⟨sb, _, j2, j3⟩ := SparseTrees.ssib_ok (i := 0) (x := x) _ k1 (by rw [Nat.zero_mod]; rfl)
      rcases SparseTrees.sparse_path G (by decide) sb (j2 ▸ k3) j3 with u | u
      · cases (G.hs h1 u).1
      · rw [Nat.zero_mod] at u; exact Option.some.inj u
  exact (List.cons.inj (List.cons.inj (G.hs h1 h3).2).2).1
theorem run_idx {s : (histFile c).St} (r : Run c (histFile c) E C B s) : (∃ x z Q, s.pos = x :: Q ∧ Hs E C .ep [z, num (c.ep B.length)] x) ∧
    ∀ y ∈ (c.ep B.length, s.a) :: s.seen, Idx c E C y.2 y.1 := by
  induction r with
  | nil h1 =>
    obtain ⟨a, h0, h2⟩ := (ok_bind (β := St)).mp h1
    cases ok_pure.mp h2
    rw [show c.ep ([] : List Blk).length = 0 by simp [Cfg.ep]]
    have i : Idx c E C a 0 := ⟨a, _, ok_h.mp h0, .inl rfl⟩
    exact ⟨⟨a, _, [], rfl, ok_h.mp h0⟩, List.forall_mem_cons.mpr ⟨i, List.forall_mem_cons.mpr ⟨i, nofun⟩⟩⟩
  | @snoc B s b s' _ hn _ h1 I =>
    obtain ⟨z1, z2, z3, z4, z5⟩ := s'
    replace h1 : Ok E C (tick c s B.length b) (⟨z1, z2, z3, z4, z5⟩ : St) := h1
    simp only [tick, ok_bind, ok_pure, ok_ite, ok_h] at h1
    obtain ⟨u, h1, a, h0, h2⟩ := h1
    obtain ⟨⟨x, z, Q, i1, i2⟩, i3⟩ := I
    obtain ⟨i3, i4⟩ := List.forall_mem_cons.mp i3
    have e1 : c.ep (B.length + 1) ≤ c.ep B.length + 1 := BuilderHist.ep_step (c := c) (B.length + 1)
    have e4 : c.ep B.length ≤ c.ep (B.length + 1) := ep_mono (Nat.le_succ _)
    have ⟨⟨Q', j1⟩, j2⟩ : (∃ Q', a.2 = x :: Q') ∧ Idx c E C a.1 (c.ep B.length) := by
      rcases h0 with ⟨rfl, rfl⟩ | ⟨hb, r, k1, d, k2, rfl⟩
      · cases ok_foldlM_nil.mp h1; exact ⟨⟨Q, i1⟩, i3⟩
      · obtain ⟨N, _, _, k3, _⟩ := sts_ok h1
        rw [k3, i1] at k1 ⊢
        exact ⟨⟨_, rfl⟩, x, z, i2, .inr ⟨_, r, k1, k2⟩⟩
    rw [List.length_append, List.length_singleton]
    rcases h2 with ⟨v, f, h2, w, h4, a', h3, e⟩ | ⟨v, e⟩ <;> cases e
    · rw [show c.ep (B.length + 1) = c.ep B.length + 1 by omega]
      have i : Idx c E C z1 (c.ep B.length + 1) := ⟨_, _, h3, .inl rfl⟩
      exact ⟨⟨_, _, [], rfl, h3⟩, List.forall_mem_cons.mpr ⟨i, List.forall_mem_cons.mpr ⟨i, List.forall_mem_cons.mpr ⟨j2, i4⟩⟩⟩⟩
    · rw [show c.ep (B.length + 1) = c.ep B.length by omega]
      exact ⟨⟨x, z, Q', j1, i2⟩, List.forall_mem_cons.mpr ⟨j2, List.forall_mem_cons.mpr ⟨j2, i4⟩⟩⟩
end FileHist
open FileHist BuilderHist in
theorem liveFile (c : Cfg) (hc : c.Ok) : LiveHist c (histFile c) (hostFile c) := by
  refine fun E => ⟨⟨⟨Quiet.h.bind fun _ => .pure, fun s t b => ?_⟩, fun s t ht => ?_⟩, fun C F B (s : FileHist.St) R ht hb => ?_⟩
  · exact (Quiet.foldlM fun _ _ => Quiet.h.bind fun _ => .pure).bind fun _ => (Quiet.ite .pure ((SparseTrees.sparse_q _ _).bind fun _ => Quiet.h.bind fun _ => .pure)).bind fun _ =>
      .ite (((Quiet.mapM fun _ => .h).bind fun _ => SparseTrees.sparse_q _ _).bind fun _ => (Quiet.need.bind fun _ => .h).bind fun _ => Quiet.h.bind fun _ => .pure) .pure
  · show Runs E (FileHist.tick c s t [])
    refine Runs.bind rfl fun _ => Runs.bind rfl fun _ => ?_
    split
    · exact SparseTrees.file_runs.bind fun _ => (Tot.need_ ht SparseTrees.tot_h).runs.bind fun _ => rfl
    · rfl
  have G := F.toGood
  have I : FileHist.Fwd c E C B s := FileHist.run_fwd R
  have N := run_stp R
  obtain ⟨t, f1⟩ := I.hd
  have nw : (hostFile c).now s = c.ep B.length := by show (s.seen.headD _).1 = _; rw [f1]; rfl
  have p2 := Nat.two_pow_pos (c.cb + c.cd)
  have hw : ∀ e, (epw c B e).length ≤ 2 ^ 57 := fun e => by
    have := epw_len (c := c) (B := B) (e := e); have := SparseTrees.words_le hb; have := Nat.mul_le_mul_right (2 ^ 25) I.now.2.2; omega
  have em : ∀ {e x}, x ∈ epw c B e → e ≤ c.ep B.length ∧ e ≤ c.emax ∧ x ≠ 0 ∧ ∃ b, b ∈ B := fun hx => by
    rw [epw_eps] at hx
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, b, h1, rfl, _⟩ := mem_eps.mp hy
    have := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨ep_mono (Nat.le_of_lt this), ht _ this, fun v => (name_op (eps_nm N hy).1).2.2.2.1 (v ▸ hz), b, List.mem_of_getElem? h1⟩
  have sn : ∀ e a, (e, a) ∈ s.seen → ∃ M P, FileHist.At c E C B s.seen e (· = a) M P := fun e a hm =>
    let ⟨_, M, P, j, _⟩ := I.era e (I.rg _ hm); ⟨M, P, j.imp (fun _ v => .inl (v ▸ hm)) (Nat.le_refl _)⟩
  have sv : ∀ ob (ab : Bool) P x e, e < (hostFile c).now s → e < c.emax → (∃ g ∈ SparseTrees.gaps (epw c B e), P g = true) →
      (∀ g, P g → if ab then g.1 < swap x ∧ swap x < g.2 else swap x = g.1 ∧ x ≠ 0) → Serves (Hi := histFile c) c E C ob ⟨.nil, fun _ => gapW s.seen ((eps c B e).flatMap (·.2)) P e⟩
      (FileHist.look c ab · · x) ⟨e, ent s.seen e, ent s.seen (e + 1)⟩ (unit c B) := fun ob ab P x e h2 h3 h4 h5 => by
    obtain ⟨f, z, k1, k2, k3⟩ := I.old e (nw ▸ h2)
    have u := BuilderHist.unit_ge (c := c) (B := B) (e := e); have := hw e
    rw [← epw_eps]
    refine ⟨_, Mk.nil.mono (fun _ h => h), fun o ho => (gap_tot (by omega) h3 k1 k2 k3 h4 h5).mono (fun _ _ v => ?_) (by omega)⟩
    subst ho; exact ⟨none, rfl, v.le⟩
  have bn : ∀ e cm, (∀ b ∈ B, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj) → cm ∈ epw c B e → Tot E C (bornW c B s.seen cm e) (fun w => Tot E C (FileHist.born c w cm e)
      (fun r => r.1 = e ∧ ∃ M P, FileHist.At c E C B s.seen r.1 (· = r.2) M P) (unit c B)) (unit c B) := fun e cm few hx => by
    obtain ⟨_, M, P, j, _⟩ := I.era _ (em hx).1
    obtain ⟨b, hb⟩ := (em hx).2.2.2
    have := few b hb; have := Nat.two_pow_pos c.lgE
    have := Nat.le_trans j.len.2 <| Nat.succ_le_succ <| eps_few (c := c) (B := B.map ((0, []) :: ·)) (e := e) (N := 2 ^ c.dj - 2 ^ c.lgE) fun b hb => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
      have := few d hd; rw [Nat.succ_mul] at this; rw [List.length_cons]; omega
    refine (born_tot hc N (em hx).2.1 j hx).mono (fun w _ k => k.mono (fun y _ v => ⟨v.1, M, P, ?_⟩) (Nat.le_refl _)) (Nat.le_refl _)
    rw [v.1]
    exact { j with seen := fun x k => .inl (by rw [List.take_of_length_le (by have := Nat.two_pow_pos c.dj; omega), k]; exact v.2) }
  refine ⟨ent s.seen, fun a e => ∃ M P, FileHist.At c E C B s.seen e (· = a) M P, ?_, fun e a hm => ⟨sn e a hm, FileHist.tip_mem hm⟩, ?_, ?_, ?_, ?_, ?_,
    fun e a hm => find_uniq hm fun f hf => by
      have := ep_le (c := c) B.length; have := I.now.2.2; have := I.rg _ hf; have := I.rg _ hm
      exact num_inj (by omega) (by omega) (((run_idx R).2 _ (List.mem_cons_of_mem _ hf)).one G ((run_idx R).2 _ (List.mem_cons_of_mem _ hm))),
    fun e _ h2 _ => let ⟨⟨a, m⟩, _⟩ := I.era e (by omega); ⟨⟨a, m⟩, sn _ _ (ent_mem m), bn e⟩⟩
  · rw [nw]
    refine ⟨?_, Nat.le_succ _, Nat.le_refl _, sn _ _ (ent_mem (f1 ▸ List.mem_cons_self))⟩
    show List.find? (fun y => decide (y.2 = FileHist.tip s.seen (c.ep B.length))) s.seen = some (c.ep B.length, FileHist.tip s.seen (c.ep B.length))
    rw [f1]; simp [FileHist.tip_cons]
  · rintro ob f b e a n hf ⟨M, P, j⟩ h1
    show Mk c E C ob (if a = FileHist.tip s.seen e then b else _) (· = some (f (FileHist.tip s.seen e))) _
    split
    · rename_i e1; exact h1.mono fun _ h => e1 ▸ h
    · rename_i e1
      have u := BuilderHist.unit_ge (c := c) (B := B) (e := e)
      refine (Mk.node (R := (· = f (FileHist.tip s.seen e))) (k := unit c B) h1 Mk.nil fun x y hx hy => ?_).mono fun _ ⟨_, h1, h2⟩ => h2 ▸ h1
      subst hx hy
      refine Tot.then (Tot.bind (m := 0) (R := fun w => ∃ v, w = Wit.lift (Hi := histFile c) v ∧ Tot E C (FileHist.lift c none v a) (· = FileHist.tip s.seen e) 66)
        (lift_tot G hc N j e1) fun w _ ⟨_, _, k⟩ => .pure ⟨w, rfl, k⟩) fun _ _ ⟨w, k0, k⟩ => ?_
      subst k0
      refine (congrArg (Tot E C · _ _) (hf w a none)).mpr ?_
      exact (Tot.bind (p := FileHist.lift c none w a) (m := 0) k fun _ _ v => .pure (by rw [v])).le
  · intro cm e0 l few _ hx h1 _
    rw [nw] at h1 ⊢
    obtain rfl : e0 = c.ep B.length := Nat.le_antisymm (em hx).1 h1
    exact bn _ cm few hx
  · intro ob R x e h2 h3 h5 h4 h6
    refine sv ob true _ x e h2 h3 ?_ fun g hg => of_decide_eq_true hg
    exact SparseTrees.gaps_out h4 (of_decide_eq_true h5.2) h6
  · intro ob R x e h2 h3 _ h6
    refine sv ob false _ x e h2 h3 ?_ fun g hg => ⟨of_decide_eq_true hg, (em h6).2.2.1⟩
    exact SparseTrees.gaps_in h6
  · intro x h0 h1 h2
    obtain ⟨_, M, P, j, k⟩ := I.era _ (Nat.le_refl _)
    cases k rfl
    have u := SparseTrees.unit_ge (c := c) B; have := epw_len (c := c) (B := B) (e := c.ep B.length)
    have := j.few N; have := j.len.1; have := hw (c.ep B.length)
    have wl : (s.words ++ x.flatMap (·.2)).length = (epw c B (c.ep B.length)).length + (x.flatMap (·.2)).length := by rw [List.length_append, I.now.1]
    show Tot E C (FileHist.tick c s _ x) _ _
    simp only [FileHist.tick, shut, bind_assoc]
    refine (Tot.foldlM (g := fun t : W × List W => t.2.length) (fun _ _ => Tot.h_ fun _ _ => .pure (by simp)) _ _).then fun t _ (ht : _ ≤ s.pos.length + _) =>
      Tot.then (Q := fun _ => True) (n := 128 * (s.pos.length + x.length) + 2) ?_ fun _ _ _ => ?_
    · have := Nat.mul_le_mul (show 2 * c.dj ≤ 128 by have := hc.2.2.2.2.1.2; omega) ht
      split
      · exact .pure trivial
      · exact (SparseTrees.sparse_tot _ _).then fun _ _ _ => Tot.h_ fun _ _ => .pure trivial
    split
    · exact (SparseTrees.file_tot (by omega)).then fun _ _ _ => Tot.need_ h2 (Tot.h_ fun _ _ => Tot.h_ fun _ _ => .pure trivial)
    · exact .pure trivial
end PrimeDesign
#print axioms PrimeDesign.liveFile
