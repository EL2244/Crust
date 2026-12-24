import Vrf.Hash.ChainTree.Proof.Bytes
import Vrf.Hash.Lottery.Proof.Verify
/-! # The claims under a fixed hash -/
namespace Vrf.Hash.Lottery
open Common
theorem Clash.mono {g : Fn} {l l'} (h : Clash g l) (s : l ⊆ l') : Clash g l' := let ⟨a, x, b, y, c⟩ := h; ⟨a, s x, b, s y, c⟩
namespace Terms
variable (T : Terms) (g : Fn) {out : T.shape.Pos × Draw → Node} {a pk : Node} {β : Beacons}
/-- The points of a climb. -/
abbrev climbed (c : ℕ) (path : List Node) (x : Node) := (climb (ChainTree.par (noted g)) 0 c x path).2
theorem climb_fst (c path x) : (climb (ChainTree.par (noted g)) 0 c x path).1 = top g c path x :=
  (Sim.value _).climb (fun _ _ _ _ => rfl) ..
theorem down_fst (j x) : (ChainTree.down (noted g) j x).1 = (hop g)^[j] x :=
  (ChainTree.sim_down (Sim.value _) (fun _ => rfl) j x).trans (ChainTree.down_eq ..)
theorem mem_down {j x z} : z ∈ (ChainTree.down (noted g) j x).2 ↔ ∃ i < j, z = .step ((hop g)^[i] x) := by
  induction j generalizing x with
  | zero => simp [ChainTree.down, walk]
  | succ j ih =>
    show z ∈ [Point.step x] ++ (ChainTree.down (noted g) j (hop g x)).2 ↔ _
    rw [List.mem_append, ih, List.mem_singleton]
    refine ⟨fun h => h.elim (fun e => ⟨0, by omega, e⟩) fun ⟨i, a, b⟩ => ⟨i + 1, by omega, b⟩, fun ⟨i, a, b⟩ => ?_⟩
    rcases i with _ | i
    exacts [.inl b, .inr ⟨i, by omega, b⟩]
theorem seek_log {c path k n x i} (h : seek (M := Id) g pk c path k n x = some (n + i)) :
    (∀ j < i, .step ((hop g)^[j] x) ∈ (seek (noted g) pk c path k n x).2) ∧
      climbed g c path ((hop g)^[i] x) ⊆ (seek (noted g) pk c path k n x).2 := by
  induction k generalizing n x i with
  | zero => cases h
  | succ k ih =>
    replace h : (if top g c path x = pk then some n else seek (M := Id) g pk c path k (n + 1) (hop g x)) = some (n + i) := h
    rw [seek, Log.bind_snd, climb_fst]
    split_ifs at h ⊢ with e
    · cases (by simpa using h : i = 0); simp
    · obtain ⟨i', -, e', -⟩ := (seek_eq g).1 h
      cases (by omega : i = i' + 1)
      have := ih (n := n + 1) (i := i') (by rw [h, Nat.add_right_comm]; rfl)
      refine ⟨fun j hj => List.mem_append_right _ ?_, fun z hz => List.mem_append_right _ (List.mem_append_right _ (this.2 hz))⟩
      rcases j with _ | j
      · exact List.mem_append_left _ (by simp)
      · exact List.mem_append_right _ (this.1 j (by omega))
/-- The points that find a ticket's position. -/
abbrev found (pk : Node) (w : ℕ) (π : Ticket) := (ChainTree.down (noted g) ((T.position w 0).2 + 1) π.1 >>=
  seek (noted g) pk (T.position w 0).1 π.2 T.m 0).2
/-- The opening of an earlier position that a ticket gives. -/
abbrev back (k : ℕ) (π : Ticket) : Ticket := ((hop g)^[k] π.1, π.2)
variable {w n n' : ℕ} {π π' : Ticket}
theorem root_back (h : n < T.m) (k : n' ≤ n) : ChainTree.root (M := Id) g T.shape (T.position w n') (back g (n - n') π) =
    top g (T.position w 0).1 π.2 ((hop g)^[(T.position w 0).2 + 1 + n] π.1) := by
  show top g _ _ (ChainTree.down (M := Id) g _ _) = _
  rw [ChainTree.down_eq, ← Function.iterate_add_apply, T.snd_add w (k.trans_lt h)]; congr 2; omega
theorem root_found (h : T.Opens g pk w n π) (k : n' ≤ n) :
    (ChainTree.root (noted g) T.shape (T.position w n') (back g (n - n') π)).2 ⊆ T.found g pk w π := by
  have s := seek_log g (pk := pk) (c := (T.position w 0).1) (path := π.2) (k := T.m) (n := 0) (i := n)
    (x := (hop g)^[(T.position w 0).2 + 1] π.1) ((seek_eq g).2 ⟨n, h.1, rfl, by
      simpa only [← Function.iterate_add_apply, fun i => Nat.add_comm i ((T.position w 0).2.val + 1)] using h.2⟩)
  simp only [← Function.iterate_add_apply] at s
  have e := T.snd_add w (k.trans_lt h.1)
  intro z hz
  rw [found, Log.bind_snd, down_fst, List.mem_append, mem_down]
  rw [ChainTree.root, Log.bind_snd, down_fst, List.mem_append, mem_down] at hz
  simp only [← Function.iterate_add_apply] at hz
  rcases hz with ⟨i, hi, rfl⟩ | hz
  · by_cases c : i + (n - n') < (T.position w 0).2 + 1
    · exact .inl ⟨_, c, rfl⟩
    · have := s.1 (i + (n - n') - ((T.position w 0).2 + 1)) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this; exact .inr this
  · refine .inr (s.2 ?_)
    rwa [show n + ((T.position w 0).2.val + 1) = (T.position w n').2.val + 1 + (n - n') by omega]
theorem found_checked {t : Fin T.slots} {r} (c : T.allows r ∧ π.2.length = T.h) :
    T.found g pk (t / T.window) π ⊆ T.checked g pk a β t r π := by
  unfold checked verify; dsimp only; rw [if_pos c]; exact List.subset_append_left ..
theorem back_or_clash (h : T.Opens g pk w n π) (h' : T.Opens g pk w n' π') (l : π.2.length = π'.2.length) (k : n' ≤ n) :
    π' = back g (n - n') π ∨ Clash g (T.found g pk w π ++ T.found g pk w π') := by
  by_cases e : back g (n - n') π = π'
  · exact .inl e.symm
  have b : back g (n' - n') π' = π' := by rw [Nat.sub_self]; rfl
  obtain ⟨u, -, c, x, y⟩ := (ChainTree.meet_root g T.shape (T.position w n') (π := back g (n - n') π) l).collides (by
    rw [ChainTree.root_noted, ChainTree.root_noted, T.root_back g h.1 k, ← b, T.root_back g h'.1 le_rfl, h.2.1, h'.2.1]) e
  exact .inr ⟨_, List.mem_append_left _ (T.root_found g h k x), _, List.mem_append_right _ (T.root_found g h' le_rfl (b.symm ▸ y)), c⟩
theorem shown_back (h : n < T.m) (k : n' ≤ n) {s : State} (hw : s.slot / T.window = w) (hs : s.spent ≤ n') (v) :
    T.shown g pk (T.position w n') (back g (n - n') π) (T.input a β v s) = T.shown g pk (T.position w n) π (T.input a β v s) := by
  rw [T.shown_input g h hw (hs.trans k), T.shown_input g (k.trans_lt h) hw hs, ← Function.iterate_add_apply]
  congr 2; omega
/-- In one window a later candidate has a later position. -/
theorem spent_lt {t t' : ℕ} {c c'} (h : T.candidate (M := Id) out a β t = some c) (h' : T.candidate (M := Id) out a β t' = some c')
    (hw : t' / T.window = t / T.window) (l : t' < t) : c'.spent < c.spent := by
  obtain ⟨-, -, s, r, n, e⟩ := T.candidate_iff.1 h
  obtain ⟨-, -, s', r', n', e'⟩ := T.candidate_iff.1 h'
  have x := T.lands_eq.1 e; have x' := T.lands_eq.1 e'; have := T.ends_le s; have := T.ends_le s'
  have y := T.window_eq (s := s) (t := t) (by omega) (by omega); have y' := T.window_eq (s := s') (t := t') (by omega) (by omega)
  rw [hw] at r'
  rcases r'.total T r with k | k <;> rcases k.cases_head with rfl | k
  · omega
  · have k := k.later
    rcases T.next_cases s' (T.skipOf out a β s') with h | h | h <;> rw [h.1] at k
    · have := T.start_window (s'.slot / T.window + 1); rcases k with rfl | k <;> simp [Later] at * <;> omega
    · have := T.window_eq (s := s') (t := s'.slot + T.skipOf out a β s' + 1) (by omega) h.2.2.1
      rcases k with rfl | k <;> simp [Later] at * <;> omega
    · omega
  · omega
  · have := k.le; have := T.lands_lt_next e; omega
theorem spent_le {t t' : ℕ} {c c'} (h : T.candidate (M := Id) out a β t = some c) (h' : T.candidate (M := Id) out a β t' = some c')
    (hw : t' / T.window = t / T.window) (l : t' ≤ t) : c'.spent ≤ c.spent := by
  rcases l.eq_or_lt with rfl | l
  · cases h.symm.trans h'; rfl
  · exact (T.spent_lt h h' hw l).le
/-- At most m slots of a window are candidates. -/
theorem few (l : List ℕ) (nd : l.Nodup) (h : ∀ t ∈ l, t / T.window = w ∧ ∃ c, T.candidate (M := Id) out a β t = some c) :
    l.length ≤ T.m := by
  classical
  choose c hc using fun t ht => (h t ht).2
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_range T.m]
  refine Finset.card_le_card_of_injOn (fun t => if k : t ∈ l then (c t k).spent else 0) (fun t k => ?_) fun t k t' k' e => ?_
  · have k : t ∈ l := by simpa using k
    simpa [k] using T.candidate_lt (hc t k)
  · have k : t ∈ l := by simpa using k
    have k' : t' ∈ l := by simpa using k'
    simp only [k, k', dif_pos] at e
    rcases lt_trichotomy t t' with x | x | x
    · have := T.spent_lt (hc t' k') (hc t k) (by rw [(h t k).1, (h t' k').1]) x; omega
    · exact x
    · have := T.spent_lt (hc t k) (hc t' k') (by rw [(h t k).1, (h t' k').1]) x; omega
theorem two {t t' : Fin T.slots} {r r' y y'} (h : T.verify (M := Id) g pk a β t r π = some y)
    (h' : T.verify (M := Id) g pk a β t' r' π' = some y') (hw : t'.val / T.window = t / T.window) (l : t' ≤ t)
    (o : T.Opens g pk (t / T.window) n π) (c : T.candidate (M := Id) (T.shown g pk (T.position (t / T.window) n) π) a β t = some ⟨t, n, y⟩) :
    (∃ n' ≤ n, π' = back g (n - n') π ∧ T.candidate (M := Id) (T.shown g pk (T.position (t / T.window) n) π) a β t' = some ⟨t', n', y'⟩) ∨
      Clash g (T.checked g pk a β t r π ++ T.checked g pk a β t' r' π') := by
  obtain ⟨a1, l1, -⟩ := (T.verify_iff g).1 h
  obtain ⟨a2, l2, -, n', o', c'⟩ := (T.verify_iff g).1 h'
  have f1 := T.found_checked g (pk := pk) (a := a) (β := β) (t := t) ⟨a1, l1⟩
  have f2 := T.found_checked g (pk := pk) (a := a) (β := β) (t := t') ⟨a2, l2⟩
  rw [hw] at o' c' f2
  rcases le_or_gt n' n with k | k
  · refine (T.back_or_clash g o o' (l1.trans l2.symm) k).imp (fun e => ⟨n', k, e, T.candidate_congr c' fun s v x y _ => ?_⟩)
      fun x => x.mono (List.append_subset.2 ⟨List.Subset.trans f1 (List.subset_append_left ..), List.Subset.trans f2 (List.subset_append_right ..)⟩)
    rw [e]; exact T.shown_back g o.1 k (x.trans hw) y v
  · refine .inr ((T.back_or_clash g o' o (l2.trans l1.symm) k.le).elim (fun e => ?_)
      fun x => x.mono (List.append_subset.2 ⟨List.Subset.trans f2 (List.subset_append_right ..), List.Subset.trans f1 (List.subset_append_left ..)⟩))
    have := T.candidate_congr (β' := β) (out' := T.shown g pk (T.position (t / T.window) n') π') c fun s v x y _ => by
      rw [e]; exact T.shown_back g o'.1 k.le x y v
    exact absurd (T.spent_le this c' hw l) (by simpa using k)
theorem opens_of (h : T.Opens g pk w n π) (l : π.2.length = T.h) (k : n' ≤ n) :
    ChainTree.opens (M := Id) g T.shape pk (T.position w n') (back g (n - n') π) = true :=
  (ChainTree.opens_iff ..).2 ⟨l, (T.root_back g h.1 k).trans h.2.1⟩
end Terms
theorem oneSchedule : OneSchedule := fun T g pk a β t r π y h => by
  obtain ⟨a1, l1, a2, n, o, c⟩ := (T.verify_iff g).1 h
  have := T.opens_of g o l1 le_rfl
  rw [Nat.sub_self] at this
  exact ⟨n, o.1, this, a1, a2, c, fun t' r' π' y' l hw h' => (T.two g h h' hw l o c).imp_left fun ⟨n', k, _, e⟩ => ⟨n', k, e⟩⟩
theorem unique : Unique := fun T g pk a β t r r' π π' y y' h h' => by
  obtain ⟨-, -, -, n, o, c⟩ := (T.verify_iff g).1 h
  refine (T.two g h h' rfl le_rfl o c).imp_left fun ⟨n', _, e, c'⟩ => ?_
  cases c.symm.trans c'
  rw [Nat.sub_self] at e; exact ⟨e.symm, rfl⟩
theorem capped : Capped := fun T g pk a β w l nd h => by
  rcases eq_or_ne l [] with rfl | ne
  · exact .inl (Nat.zero_le _)
  obtain ⟨z, hz, top⟩ : ∃ z ∈ l, ∀ u ∈ l, u.1 ≤ z.1 := by
    obtain ⟨z, hz, k⟩ := Set.exists_max_image {u | u ∈ l} (·.1) (List.finite_toSet l) (List.exists_mem_of_ne_nil l ne)
    exact ⟨z, hz, k⟩
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h z hz).2
  obtain ⟨-, -, -, n, o, c⟩ := (T.verify_iff g).1 hy
  by_contra! no
  have := T.few (w := w) (out := T.shown g pk (T.position (z.1 / T.window) n) z.2.2) (a := a) (β := β) (l.map (·.1.val))
    (by simpa [List.map_map, Function.comp_def] using nd.map Fin.val_injective) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (h u hu).2
      refine ⟨(h u hu).1, (T.two g hy hy' (by rw [(h u hu).1, (h z hz).1]) (top u hu) o c).elim (fun ⟨_, _, _, e⟩ => ⟨_, e⟩) fun x => ?_⟩
      exact (no.2 (x.mono (List.append_subset.2 ⟨fun p k => List.mem_flatMap.2 ⟨z, hz, k⟩, fun p k => List.mem_flatMap.2 ⟨u, hu, k⟩⟩))).elim
  rw [List.length_map] at this; omega
theorem Terms.input_congr (T : Terms) {β β' : Beacons} {t : ℕ} (h : ∀ k, t / T.window * T.window / T.epoch ≤ k → k ≤ t / T.epoch → β k = β' k)
    (a v) {s : State} (x : s.slot / T.window = t / T.window) (y : s.slot ≤ t) : T.input a β v s = T.input a β' v s := by
  unfold Terms.input
  rw [h _ (Nat.div_le_div_right (x ▸ Nat.div_mul_le_self ..)) (Nat.div_le_div_right y)]
theorem steady : Steady := fun T g seed pk a β t => by
  refine ⟨fun r y π => ?_, T.runI_sorted _, fun β' h => ?_⟩
  · simp only [T.claim_iff g, T.candidate_whole t.2, and_true]; rfl
  · have c out : T.candidate (M := Id) out a β t = T.candidate (M := Id) out a β' t := Option.ext fun c =>
      ⟨fun k => T.candidate_congr k fun s v x _ y => congrArg out (T.input_congr h a v x y),
       fun k => T.candidate_congr k fun s v x _ y => congrArg out (T.input_congr h a v x y).symm⟩
    exact ⟨c, fun r => Option.ext fun ⟨y, π⟩ => by simp only [T.claim_iff g, c], fun r π => Option.ext fun y => by simp only [T.verify_iff g, c]⟩
theorem Draw.bytes_inj {d d' : Draw} (h : d.bytes = d'.bytes) : d = d' := by
  obtain ⟨a, v, e, b⟩ := d; obtain ⟨a', v', e', b'⟩ := d'
  simp only [Draw.bytes, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨-, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h4⟩ := List.append_inj h (by simp)
  cases List.ofFn_inj.1 h1; cases List.ofFn_inj.1 h4; cases be_ix h3
  have := be_inj (by cases v <;> decide) (by cases v' <;> decide) h2
  cases v <;> cases v' <;> simp_all
theorem encoded : Encoded := fun x y h => by
  cases x <;> cases y <;> simp only [bytes] at h <;> have := (separated 32 32 _ _).1 h
  case output.output => injection this with a b c d e; rw [a, b, c, d, Draw.bytes_inj e]
  all_goals cases this <;> rfl

/-! ## Correctness -/
namespace Terms
variable (T : Terms) (g : Fn)
theorem cycle (p : Point Node Node Draw) (hp : ∀ x, p ≠ .step x) {d : ℕ} (hd : 0 < d) (k : ℕ) (h : (hop g)^[k] (g p) = (hop g)^[k + d] (g p)) :
    Clash g ([p] ++ (ChainTree.down (noted g) (k + d) (g p)).2) := by
  have mem {i j} (h : i < j) : Point.step ((hop g)^[i] (g p)) ∈ [p] ++ (ChainTree.down (noted g) j (g p)).2 :=
    List.mem_append_right _ ((mem_down g).2 ⟨i, h, rfl⟩)
  induction k with
  | zero =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
    rw [Nat.zero_add, Function.iterate_succ_apply'] at h
    exact ⟨p, by simp, _, mem (by omega : d < _), hp _, h⟩
  | succ k ih =>
    by_cases e : (hop g)^[k] (g p) = (hop g)^[k + d] (g p)
    · refine (ih e).mono fun z hz => ?_
      simp only [List.mem_append, mem_down] at hz ⊢
      exact hz.imp_right fun ⟨i, a, b⟩ => ⟨i, by omega, b⟩
    · rw [Nat.add_right_comm, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ⟨_, mem (by omega : k < _), _, mem (by omega : k + d < _), fun x => e (by injection x), h⟩
theorem mem_mapM {P α β : Type} {f : α → Log P β} {l : List α} {a : α} (h : a ∈ l) : (f a).2 ⊆ (l.mapM f).2 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.mapM_cons, Log.bind_snd, Log.bind_snd]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left ..
    · exact List.Subset.trans (List.Subset.trans (ih h) (List.subset_append_left ..)) (List.subset_append_right ..)
theorem m_le : T.m ≤ T.shape.L := Nat.le_mul_of_pos_left _ T.per_pos
theorem no_early (seed : Node) (no : ¬ Clash g (T.audit (noted g) seed).2) (c : Fin (2 ^ T.h)) {d : ℕ} (h0 : 0 < d) (hd : d < T.m) :
    top g c (siblingsI (ChainTree.par (M := Id) g) (ChainTree.secret (M := Id) g T.shape seed · 0) T.h c)
      (ChainTree.secret (M := Id) g T.shape seed c d) ≠ ChainTree.key (M := Id) g T.shape seed := fun e => no <| by
  have sf (d) : (ChainTree.secret (noted g) T.shape seed c d).1 = ChainTree.secret (M := Id) g T.shape seed c d :=
    ChainTree.sim_secret (Sim.value _) (fun _ => rfl) ..
  have pf : (siblings (ChainTree.par (noted g)) (ChainTree.secret (noted g) T.shape seed · 0) T.h c).1 =
      siblingsI (ChainTree.par (M := Id) g) (ChainTree.secret (M := Id) g T.shape seed · 0) T.h c :=
    (Sim.value _).siblings (fun _ _ _ _ => rfl) (fun _ => ChainTree.sim_secret (Sim.value _) (fun _ => rfl) ..) ..
  have e0 := climbI_siblings (ChainTree.par (M := Id) g) (ChainTree.secret (M := Id) g T.shape seed · 0) c.2
  generalize siblingsI (ChainTree.par (M := Id) g) (ChainTree.secret (M := Id) g T.shape seed · 0) T.h c = path at *
  have sub {d} (hd : d < T.m) : (ChainTree.secret (noted g) T.shape seed c d).2 ++
      climbed g c path (ChainTree.secret (M := Id) g T.shape seed c d) ⊆ (T.audit (noted g) seed).2 := by
    unfold audit
    rw [Log.bind_snd, Log.bind_snd]
    refine List.Subset.trans ?_ (List.Subset.trans (List.subset_append_left ..) (List.subset_append_right ..))
    refine List.Subset.trans ?_ (mem_mapM (List.mem_range.2 c.2))
    rw [Log.bind_snd, pf]
    refine List.Subset.trans ?_ (List.subset_append_right ..)
    refine List.Subset.trans ?_ (mem_mapM (List.mem_range.2 hd))
    rw [Log.bind_snd, sf]
  by_cases x : ChainTree.secret (M := Id) g T.shape seed c d = ChainTree.secret (M := Id) g T.shape seed c 0
  · have := T.m_le
    rw [ChainTree.secret_eq, ChainTree.secret_eq, show T.shape.L - 0 = T.shape.L - d + d by omega] at x
    refine (cycle g _ (fun _ k => by cases k) h0 _ x).mono (List.Subset.trans ?_ (List.Subset.trans (List.subset_append_left ..) (sub T.places.1)))
    rw [show T.shape.L - d + d = T.shape.L - 0 by omega]; exact fun _ k => k
  · obtain ⟨u, -, k, a, b⟩ := (Meet.climb (g := g) (pt := fun _ _ l r => Point.parent l r)
      (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) 0 c _ _ (p := path) rfl).collides
      (((climb_fst g ..).trans (e.trans e0.symm)).trans (climb_fst g ..).symm) fun k => x k.1
    exact ⟨_, sub hd (List.mem_append_right _ a), _, sub T.places.1 (List.mem_append_right _ b), k⟩
theorem hop_secret (seed : Node) (w : ℕ) {n i : ℕ} (h : n < T.m) (k : i ≤ (T.position w 0).2 + 1 + n) :
    (hop g)^[i] (ChainTree.prove (M := Id) g T.shape seed (T.position w n)).1 =
      ChainTree.secret (M := Id) g T.shape seed (T.position w 0).1 ((T.position w 0).2 + 1 + n - i) := by
  have e := T.snd_add w h; have := (T.position w n).2.2
  rw [← ChainTree.down_secret g T.shape seed _ (k := i) (by omega), ChainTree.down_eq]
  show _^[i] (ChainTree.secret (M := Id) g T.shape seed _ _) = _
  congr 2; omega
end Terms
theorem correct : Correct := fun T g seed => (em _).imp_right fun no a β t r y π h => by
  obtain ⟨a1, a2, n, c, rfl⟩ := (T.claim_iff g).1 h
  have hn : n < T.m := T.candidate_lt c
  refine (T.verify_iff g).2 ⟨a1, siblingsI_length .., a2, n, ⟨hn, ?_, fun i hi => ?_⟩, T.candidate_congr c fun s v x y _ => ?_⟩
  · rw [T.hop_secret g seed _ hn le_rfl, Nat.sub_self]
    exact climbI_siblings _ (ChainTree.secret (M := Id) g T.shape seed · 0) (T.position _ 0).1.2
  · rw [T.hop_secret g seed _ hn (by omega)]
    exact T.no_early g seed no _ (by omega) (by omega)
  · rw [T.shown_input g hn x y, T.hop_secret g seed _ hn (by omega)]
    show ChainTree.output (M := Id) g _ _ _ (ChainTree.secret (M := Id) g _ _ (T.position _ _).1 ((T.position _ _).2 + 1)) _ = _
    rw [x, T.snd_add _ (y.trans_lt hn)]; congr 2
    have : s.spent ≤ n := y; omega
end Vrf.Hash.Lottery
