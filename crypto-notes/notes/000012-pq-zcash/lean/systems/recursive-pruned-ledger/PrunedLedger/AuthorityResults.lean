import PrunedLedger.AuthorityFiles
import Ledger.RingOnlyProofs
import Ledger.Tree
/-! Results for injective H, and locality -/
namespace PrunedLedger.M
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat} {G : Tokens} {f : File} {lam : Nat} {x : Eff Nat} {e : Ev}
theorem Adds.append {root m} : ∀ {l l' n t n' t' n2 t2}, Adds H S root m l n t n' t' → Adds H S root m l' n' t' n2 t2 →
    Adds H S root m (l ++ l') n t n2 t2
  | [], _, _, _, _, _, _, _, ⟨a, b⟩, h => a ▸ b ▸ h
  | _ :: _, _, _, _, _, _, _, _, ⟨a, b, c, d⟩, h => ⟨a, b, c, d.append h⟩
theorem Adds.spec {root m} : ∀ {l n t n' t'}, Adds H S root m l n t n' t' → l.length + n' = n ∧
    (∀ s ∈ l, s.Signed H S root m ∧ s.place ∉ t) ∧ (l.map (·.place)).Nodup ∧ t' = (l.map (·.place)).reverse ++ t
  | [], _, _, _, _, ⟨a, b⟩ => by simp [a, b]
  | s :: l, _, _, _, _, ⟨a, b, c, d⟩ => by
    obtain ⟨h1, h2, h3, h4⟩ := d.spec
    refine ⟨by simp; omega, List.forall_mem_cons.2 ⟨⟨a, b⟩, fun y m => ⟨(h2 y m).1, fun q => (h2 y m).2 (.tail _ q)⟩⟩,
      List.nodup_cons.2 ⟨fun q => ?_, h3⟩, by simp [h4]⟩
    obtain ⟨y, m, q⟩ := List.mem_map.1 q
    exact (h2 y m).2 (by simp [q])
theorem Adds.cy {a : Au} {A j tx t} (s : a.SRange P H A j) (h1 : 1 ≤ a.pol.thr)
    (h : Adds H S a.pol.root (a.msg H tx) a.slots a.pol.thr [] 0 t) : a.Cy P H S A j tx :=
  ⟨s, h1, h.spec.1, fun y m => (h.spec.2.1 y m).1, h.spec.2.2.1⟩
theorem Pol.inj (hH : Inj H) {p q : Pol} (h : p.avk H = q.avk H) : p = q := by
  cases p; cases q; simpa [Pol.avk, hH.eq] using h
theorem seat (hH : Inj H) {R : Roster} {s : Slot} (h : s.Seated H (R.pol H).root) :
    R.pairs[s.place]? = some (s.vk, s.tk) := by
  have := tree_climb (fun _ _ e => (hH.eq.1 e).2) (fun _ => hH.ne) hH.ne s.π (R.leaves H) (by rw [h.1]; exact h.2)
  simp only [Roster.leaves, List.getElem?_map, Option.map_eq_some_iff, hH.eq] at this
  obtain ⟨⟨a, b⟩, p, q⟩ := this
  simp at q; rw [← q.1, ← q.2]; exact p
theorem prev_open (hH : Inj H) {a b : Au} {A γ} (p : a.Prev H A γ) (s : b.S1 P H A) : b.pol = a.pol ∧ b.γ = γ := by
  have := p.symm.trans s.2
  simp only [Au.rk', rkArgs, hH.eq, List.cons.injEq, true_and] at this
  obtain ⟨⟨g, k⟩, -⟩ := this
  refine ⟨?_, g.symm⟩
  cases h : b.β <;> simp [h, hH.eq] at k
  exact (Pol.inj hH k.1.1).symm
/-- same policy and range -/
def Kin (e : Ev) (m j : Nat) : Prop := (e.a m).pol = (e.a j).pol ∧ (e.a m).lo = (e.a j).lo ∧ (e.a m).hi = (e.a j).hi
/-- n distinct places are held by seated slots of cells kin to j -/
def Seats (H : Hash Nat) (x : Eff Nat) (e : Ev) (j n : Nat) : Prop := ∃ l : List Nat, l.Nodup ∧ n ≤ l.length ∧
  ∀ π ∈ l, ∃ m < x.c, Kin e m j ∧ ∃ s ∈ (e.a m).slots, s.Seated H (e.a m).pol.root ∧ s.place = π
theorem Seats.one {j m n} {l : List Slot} (hm : m < x.c) (k : Kin e m j) (sub : l ⊆ (e.a m).slots)
    (nd : (l.map (·.place)).Nodup) (len : n ≤ l.length) (st : ∀ s ∈ l, s.Seated H (e.a m).pol.root) : Seats H x e j n :=
  ⟨_, nd, by simpa, List.forall_mem_map.2 fun s h => ⟨m, hm, k, s, sub h, st s h, rfl⟩⟩
theorem Rise.nodup {l} (h : Rise l) : (l.map (·.place)).Nodup := List.pairwise_map.2 (h.imp Nat.ne_of_lt)
theorem Seats.take {j m} (hl : 1 ≤ lam) (hm : m < x.c) (k : Kin e m j) (len : (e.a m).slots.length = lam)
    (le : (e.a m).pol.thr ≤ lam) (r : Rise ((e.a m).slots.take (max 1 (e.a m).pol.thr)))
    (st : ∀ s ∈ (e.a m).slots.take (max 1 (e.a m).pol.thr), s.Seated H (e.a m).pol.root) :
    Seats H x e j (max 1 (e.a j).pol.thr) :=
  .one hm k (List.take_subset _ _) r.nodup (by rw [← k.1, List.length_take]; omega) st
theorem rise_max {l : List Slot} {t} (h : Rise (l.take t)) : Rise (l.take (max 1 t)) := by
  rcases t with _ | t
  · cases l <;> simp
  · rwa [Nat.max_eq_right (by omega)]
theorem wide' (hH : Inj H) (hl : 1 ≤ lam) (h : ∀ m < x.c, (e.a m).SRange P H (x.a m) m ∧ (e.a m).slots.length = lam ∧
      (lam < (e.a m).pol.thr → (e.a m).W H lam (x.prev m) m ∧ ∀ s ∈ (e.a m).live lam m, s.Seated H (e.a m).pol.root))
    {j} (hj : j < x.c) (w : lam < (e.a j).pol.thr) :
    (∀ m < x.c, Kin e m j) ∧ ((e.a j).lo = 0 ∧ (e.a j).hi = x.c ∧ (e.a j).pol.thr ≤ lam * x.c) ∧
      Seats H x e j (e.a j).pol.thr := by
  have step : ∀ m < x.c, Kin e m j → ∀ p, p = (m + x.c - 1) % x.c →
      Kin e p j ∧ p = (e.a m).pred m ∧ (e.a p).bd = (e.a m).bd' := by
    rintro m hm k p rfl
    have hp := h _ (Nat.mod_lt (m + x.c - 1) (by omega))
    obtain ⟨a, b⟩ := prev_open hH ((h m hm).2.2 (k.1 ▸ w)).1.1.2 hp.1.1
    have := (hp.2.2 (by rw [a, k.1]; exact w)).1.1.1.symm.trans b
    simp only [Au.Γ, hH.eq, List.cons.injEq, true_and, and_true] at this
    exact ⟨⟨a.trans k.1, this.2.1.trans k.2.1, this.2.2.trans k.2.2⟩, this.1.2.1, this.1.2.2⟩
  have sm : ∀ m, m + 1 < x.c → m = (m + 1 + x.c - 1) % x.c := fun m hm => by
    rw [show m + 1 + x.c - 1 = m + x.c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have down : ∀ d m, m + d < x.c → Kin e (m + d) j → Kin e m j := by
    intro d; induction d with
    | zero => exact fun _ _ k => k
    | succ d ih => exact fun m hm k => ih m (by omega) (step _ hm k _ (sm _ hm)).1
  have k0 := down j 0 (by omega) (by rw [Nat.zero_add]; exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨kl, pl, -⟩ := step 0 (by omega) k0 (x.c - 1) (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
  have all : ∀ m < x.c, Kin e m j := fun m hm =>
    down (x.c - 1 - m) m (by omega) (by rwa [show m + (x.c - 1 - m) = x.c - 1 by omega])
  have h0 := (h 0 (by omega)).1.2
  have hi : (e.a j).hi = x.c := by have := k0.2.2; simp only [Au.pred, if_true] at pl; omega
  have w2 : (e.a j).pol.thr ≤ lam * x.c := hi ▸ ((h j hj).2.2 w).1.2.1
  refine ⟨all, ⟨by have := k0.2.1; omega, hi, w2⟩, ?_⟩
  generalize ht : (e.a j).pol.thr = t at *
  have W := fun m hm => (h m hm).2.2 (by rw [(all m hm).1, ht]; exact w)
  have len : ∀ m < x.c, ((e.a m).live lam m).length = min (t - lam * m) lam := fun m hm => by
    rw [Au.live, List.length_take, (h m hm).2.1, (all m hm).1, ht]
  -- the live slots of the first k cells rise
  have key : ∀ k ≤ x.c, let l := (List.range k).flatMap fun m => (e.a m).live lam m
      Rise l ∧ l.length = min t (lam * k) ∧ (lam * k < t → 0 < k → ∀ s ∈ l, s.place ≤ (e.a (k - 1)).bd) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      obtain ⟨r, ln, b⟩ := ih (by omega)
      obtain ⟨⟨-, -, r', fst, lst⟩, -⟩ := W k hk
      have lk := len k hk
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have R : Rise ((List.range k).flatMap (fun m => (e.a m).live lam m) ++ (e.a k).live lam k) := by
        refine List.pairwise_append.2 ⟨r, r', fun s hs s' hs' => ?_⟩
        have k0 : 0 < k := by rcases k with _ | k; simp at hs; omega
        have := List.length_pos_of_mem hs'
        have b := b (by omega) k0 s hs
        rw [(step k hk (all k hk) (k - 1) (by have := sm (k - 1) (by omega); rwa [show k - 1 + 1 = k by omega] at this)).2.2] at b
        cases q : (e.a k).live lam k with
        | nil => simp [q] at hs'
        | cons y l =>
          rw [q] at r' fst hs'
          have := fst k0 y rfl
          rcases List.mem_cons.1 hs' with rfl | m
          · omega
          · have := (List.pairwise_cons.1 r').1 _ m; omega
      refine ⟨R, by rw [List.length_append, ln, lk, Nat.mul_succ]; omega, fun lt _ s hs => ?_⟩
      rw [Nat.mul_succ] at lt
      obtain ⟨l, y, q⟩ := (List.eq_nil_or_concat ((e.a k).live lam k)).resolve_left fun q => by simp [q] at lk; omega
      have := lst (by rw [(all k hk).1, ht]; exact lt) y (by simp [q])
      rw [q, List.concat_eq_append, ← List.append_assoc] at R hs
      rcases List.mem_append.1 hs with m | m
      · have := (List.pairwise_append.1 R).2.2 s m y (.head _); simp; omega
      · cases List.mem_singleton.1 m; exact this
  obtain ⟨r, ln, -⟩ := key x.c le_rfl
  refine ⟨_, r.nodup, by rw [List.length_map, ln]; omega, List.forall_mem_map.2 fun s hs => ?_⟩
  obtain ⟨m, hm, hs⟩ := List.mem_flatMap.1 hs
  rw [List.mem_range] at hm
  exact ⟨m, hm, all m hm, s, List.mem_of_mem_take hs, (W m hm).2 s hs, rfl⟩
theorem wide (hH : Inj H) (hl : 1 ≤ lam) (h : ∀ m < x.c, (e.a m).SRange P H (x.a m) m ∧ (e.a m).slots.length = lam ∧
      (lam < (e.a m).pol.thr → (e.a m).W H lam (x.prev m) m ∧ ∀ s ∈ (e.a m).live lam m, s.Seated H (e.a m).pol.root))
    {j} (hj : j < x.c) (w : lam < (e.a j).pol.thr) :
    ((e.a j).lo = 0 ∧ (e.a j).hi = x.c ∧ (e.a j).pol.thr ≤ lam * x.c) ∧ Seats H x e j (e.a j).pol.thr := (wide' hH hl h hj w).2
theorem Pass.sRange (h : Pass P H S G f lam x e) {j} (hj : j < x.c) : (e.a j).SRange P H (x.a j) j := by
  have := h j hj
  cases f; exacts [this.1, this.1, this.1, ⟨this.2.1.1, by have := this.2.1.2.2.2.2.2.1; omega, this.2.1.2.2.1⟩]
theorem Pass.kin (hH : Inj H) (hl : 1 ≤ lam) (h : Pass P H S G .Sp lam x e) {j} (hj : j < x.c) (w : lam < (e.a j).pol.thr) :
    ∀ m < x.c, Kin e m j := (wide' hH hl (fun m hm => ⟨(h m hm).1, (h m hm).2.1, fun w =>
      ⟨((h m hm).2.2.2.resolve_left fun n => by have := n.1; omega).2,
        fun s q => ((h m hm).2.2.1 s (List.mem_of_mem_take q)).1⟩⟩) hj w).1
theorem Pass.seats (hH : Inj H) (hl : 1 ≤ lam) (h : Pass P H S G f lam x e) {j} (hj : j < x.c) :
    Seats H x e j (max 1 (e.a j).pol.thr) ∧ (f = .Sp ∨ f = .Eo → lam < (e.a j).pol.thr →
      (e.a j).lo = 0 ∧ (e.a j).hi = x.c ∧ (e.a j).pol.thr ≤ lam * x.c) := by
  have k : Kin e j j := ⟨rfl, rfl, rfl⟩
  have c := h j hj
  cases f
  · exact ⟨.take hl hj k c.2.1 c.2.2.2.1 (rise_max c.2.2.2.2) fun s m => (c.2.2.1 s (List.mem_of_mem_take m)).1, nofun⟩
  · have w := wide hH hl (fun m hm => ⟨(h m hm).1, (h m hm).2.1, fun w =>
      ⟨((h m hm).2.2.2.resolve_left fun n => by have := n.1; omega).2,
        fun s q => ((h m hm).2.2.1 s (List.mem_of_mem_take q)).1⟩⟩) hj
    refine ⟨?_, fun _ q => (w q).1⟩
    rcases c.2.2.2 with n | n
    · exact .take hl hj k c.2.1 n.1 (rise_max n.2) fun s m => (c.2.2.1 s (List.mem_of_mem_take m)).1
    · rw [Nat.max_eq_right (by have := n.1; omega)]; exact (w n.1).2
  · exact ⟨.one hj k (fun _ a => a) c.2.2.2.2 (by have := c.2.1; have := c.2.2.1; omega)
      fun s m => (c.2.2.2.1 s m).1, nofun⟩
  · have w := wide hH hl (fun m hm => ⟨h.sRange hm, (h m hm).2.1.2.2.2.1, (h m hm).2.1.2.2.2.2.2.2⟩) hj
    refine ⟨?_, fun _ q => (w q).1⟩
    by_cases n : lam < (e.a j).pol.thr
    · rw [Nat.max_eq_right (by omega)]; exact (w n).2
    suffices ∀ m < x.c, Kin e m j → Seats H x e j (max 1 (e.a j).pol.thr) from this j hj k
    intro m; induction m with
    | zero =>
      intro hm k; obtain ⟨-, -, -, l, -, q, -⟩ := (h 0 hm).2.1
      obtain ⟨-, a, b⟩ := q.resolve_right (by omega)
      exact .take hl hm k l (by rw [k.1]; omega) b a
    | succ m ih =>
      intro hm k; obtain ⟨-, -, -, l, -, ⟨-, a, b⟩ | ⟨-, q⟩, -⟩ := (h _ hm).2.1
      · exact .take hl hm k l (by rw [k.1]; omega) b a
      · have p := (h m (by omega)).2.1
        rw [Eff.prev, show m + 1 + x.c - 1 = m + x.c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at q
        obtain ⟨a, b⟩ := prev_open hH q p.1
        have := p.2.1.symm.trans b
        simp only [hH.eq, List.cons.injEq, true_and, and_true] at this
        exact ih (by omega) ⟨a.trans k.1, this.2.1.trans k.2.1, this.2.2.trans k.2.2⟩
theorem quorum_backs (hH : Inj H) (hl : 1 ≤ lam) (h : Pass P H S G f lam x e) {j} (hj : j < x.c) {R : Roster}
    (a : (e.a j).avk H = R.avk H) : R.Has (max 1 R.thr) fun _ k => ∃ m i, BacksAt H S G f x e k j m i := by
  have a := Pol.inj hH a
  obtain ⟨l, nd, ln, q⟩ := (h.seats hH hl hj).1
  refine ⟨l, nd, by rwa [a] at ln, fun π hπ => ?_⟩
  obtain ⟨m, hm, k, s, hs, st, rfl⟩ := q π hπ
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
  refine ⟨_, seat hH (by rwa [k.1, a] at st), m, i, hm, s, hi, rfl, k.1, k.2.1, k.2.2, ?_⟩
  have c := h m hm
  cases f
  exacts [(c.2.2.1 s hs).2, (c.2.2.1 s hs).2, (c.2.2.2.1 s hs).2, by
    have := congrArg (·[i]?) (hH.eq.1 (c.2.2.1.symm.trans c.2.1.2.2.2.2.1)).2
    simp only [List.getElem?_map, hi, Option.map_some, Option.map_eq_some_iff] at this
    obtain ⟨t, ht, o⟩ := this
    exact ⟨t, ht, o ▸ c.2.2.2 (t, i) (List.mem_zipIdx_iff_getElem?.2 ht)⟩]

/-! Locality -/
theorem Roster.loc {R : Roster} (h : Agree H H' (R.calls H)) : R.avk H' = R.avk H := by
  simp only [Roster.calls, Pol.calls, List.cons_append, List.nil_append, ag_cons, ag_append, ag_map] at h
  have : R.leaves H' = R.leaves H := List.map_congr_left h.2.2.1
  rw [Roster.avk, Roster.pol, this, tree_loc h.2.2.2, h.2.1]; exact h.1
theorem Slot.loc {s : Slot} (h : Agree H H' (s.calls H)) (r) : s.Seated H' r ↔ s.Seated H r := by
  rw [Slot.Seated, (ag_cons.1 h).1, climb_loc (ag_cons.1 h).2]
theorem Au.locAuth {a : Au} (h : Agree H H' (a.calls1 H)) : a.avk H' = a.avk H ∧ ∀ A, a.S1 P H' A ↔ a.S1 P H A := by
  simp only [Au.calls1, Pol.calls, ag_append, ag_cons] at h
  have k : a.avk H' = a.avk H := h.1.1.1
  exact ⟨k, fun A => by rw [Au.S1, k, (rk_loc h.1.2).2, h.2.1]⟩
theorem Au.locP {a : Au} {ζ A} (k : a.avk H' = a.avk H) (h : Agree H H' (a.callsP H ζ)) :
    a.Prev H' A (H' .rng [ζ, a.lo, a.hi]) ↔ a.Prev H A (H .rng [ζ, a.lo, a.hi]) := by
  simp only [Au.callsP, ag_cons, Au.rk'] at h
  rw [Au.Prev, Au.rk', k, h.1, h.2.1, h.2.2.1, h.2.2.2.1, Au.Prev, Au.rk']
theorem Au.locW {a : Au} {j A} (k : a.avk H' = a.avk H) (h : Agree H H' (a.callsW H lam j)) (w : lam < a.pol.thr) :
    a.W H' lam A j ↔ a.W H lam A j := by
  simp only [Au.callsW, w, if_true, ag_append, ag_cons] at h
  rw [Au.W, Au.Γ, Au.Γ, h.1.1, h.1.2.1, h.1.2.2.1, Au.locP k h.2]; rfl
theorem Au.locL {a : Au} {j A Ap cc} (h1 : Agree H H' (a.calls1 H)) (hs : ∀ s ∈ a.slots, Agree H H' (s.calls H))
    (hw : Agree H H' (a.callsW H lam j)) (h : Agree H H' (a.callsL H j)) :
    (∀ s ∈ a.slots, s.ot H' = s.ot H) ∧ (a.Link P H lam A Ap j cc → a.Link P H' lam A Ap j cc) := by
  simp only [Au.callsL, List.cons_append, ag_append, ag_cons, ag_map] at h
  obtain ⟨k, s1⟩ := Au.locAuth (P := P) h1
  have o : ∀ s ∈ a.slots, s.ot H' = s.ot H := h.2.2.1
  refine ⟨o, fun ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨(s1 _).2 a1, h.1 ▸ a2, a3, a4,
    by rw [List.map_congr_left o, h.2.1]; exact a5, a6.imp (fun q => ⟨q.1, fun s m =>
      (Slot.loc (hs s (List.mem_of_mem_take m)) _).2 (q.2.1 s m), q.2.2⟩) fun q => ⟨q.1, ?_⟩, fun w =>
      ⟨(Au.locW k hw w).2 (a7 w).1, fun s m => (Slot.loc (hs s (List.mem_of_mem_take m)) _).2 ((a7 w).2 s m)⟩⟩⟩
  exact (Au.locP k (by simpa only [q.1, if_true] using h.2.2.2)).2 q.2
theorem Tok.loc {t : Tok} {s cc} (h : Agree H H' (t.calls s cc)) :
    (∀ i < t.l.length, label H' s cc t.rw i = label H s cc t.rw i) ∧ (t.Ok H G s cc → t.Ok H' G s cc) := by
  simp only [Tok.calls, ag_cons, ag_map, List.mem_range] at h
  exact ⟨h.2, fun q => ⟨h.1 ▸ q.1, fun y m => by
    rw [show label H' .. = _ from h.2 _ (by simpa using List.snd_lt_of_mem_zipIdx m)]; exact q.2 y m⟩⟩
structure EvL (P : Params) (H H' : Hash Nat) (S : Scheme Nat) (G : Tokens) (f : File) (lam) (x : Eff Nat) (e : Ev) : Prop where
  tx : x.tx H' = x.tx H
  avk : ∀ j < x.c, (e.a j).avk H' = (e.a j).avk H
  s : f = .Eo → ∀ j < x.c, x.s H' j = x.s H j
  msg : f ≠ .Eo → ∀ j < x.c, (e.a j).msg H' (x.tx H') = (e.a j).msg H (x.tx H)
  pass : Pass P H S G f lam x e → Pass P H' S G f lam x e
  backs : ∀ k j m i, BacksAt H' S G f x e k j m i → BacksAt H S G f x e k j m i
theorem Ev.loc (h : Agree H H' (e.calls H f lam x)) : EvL P H H' S G f lam x e := by
  simp only [Ev.calls, ag_cons, ag_append, ag_flat, List.mem_range] at h
  obtain ⟨tx, h⟩ := h
  have tx : x.tx H' = x.tx H := tx
  have l1 := fun j hj => Au.locAuth (P := P) (h j hj).1.1.1
  have s : f = .Eo → ∀ j < x.c, x.s H' j = x.s H j := fun q j hj => by
    have := (h j hj).2; simp only [q, if_true, List.cons_append, ag_cons] at this
    rw [Eff.s, tx]; exact this.1
  have ms : f ≠ .Eo → ∀ j < x.c, (e.a j).msg H' (x.tx H') = (e.a j).msg H (x.tx H) := fun q j hj => by
    have := (h j hj).2; simp only [q, if_false, ag_cons] at this
    rw [tx]; exact this.1
  have al : f ≠ .Eo → ∀ j < x.c, (e.a j).AllSign H S (x.tx H) → (e.a j).AllSign H' S (x.tx H') := fun q j hj a s m =>
    ⟨(Slot.loc ((h j hj).1.1.2 s m) _).2 (a s m).1, ms q j hj ▸ (a s m).2⟩
  have eo : f = .Eo → ∀ j < x.c, _ ∧ _ := fun q j hj => by
    have := h j hj; simp only [q, if_true, or_true, List.cons_append, ag_cons, ag_append] at this
    exact ⟨Au.locL (P := P) (A := x.a j) (Ap := x.prev j) (cc := x.cc j) this.1.1.1 this.1.1.2 this.1.2 this.2.2.1,
      Tok.loc (G := G) this.2.2.2⟩
  refine ⟨tx, fun j hj => (l1 j hj).1, s, ms, fun p j hj => ?_, fun k j m i ⟨hm, y, hy, a, b, c, d, g⟩ =>
    ⟨hm, y, hy, a, b, c, d, ?_⟩⟩
  · have c := p j hj
    have sRange := (p.sRange hj).imp_left ((l1 j hj).2 _).2
    cases f
    · exact ⟨sRange, c.2.1, al nofun j hj c.2.2.1, c.2.2.2⟩
    · exact ⟨sRange, c.2.1, al nofun j hj c.2.2.1, c.2.2.2.imp_right fun w =>
        ⟨w.1, (Au.locW (l1 j hj).1 (by simpa using (h j hj).1.2) w.1).2 w.2⟩⟩
    · exact ⟨sRange, c.2.1, c.2.2.1, al nofun j hj c.2.2.2.1, c.2.2.2.2⟩
    · exact ⟨c.1, (eo rfl j hj).1.2 c.2.1, s rfl j hj ▸ (eo rfl j hj).2.2 c.2.2⟩
  · split <;> rename_i q <;> simp only [q, if_true, if_false] at g
    · obtain ⟨t, ht, g⟩ := g
      exact ⟨t, ht, by rwa [s q m hm, (eo q m hm).1.1 y (List.mem_of_getElem? hy),
        (eo q m hm).2.1 i (List.getElem?_eq_some_iff.1 ht).1] at g⟩
    · rwa [ms q m hm] at g
end PrunedLedger.M
