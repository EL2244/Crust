import Proofs.SafetyTheorem
import LedgerSpec.CoinSet
/-! Coins. -/
namespace PrimeDesign.CoinSets
variable {α β : Type} {E : Env} {C : Ev → Prop}
def Gives (f : Rd α) (P : α → Prop) : Prop := ∀ s a t, f s = some (a, t) → P a
theorem Gives.bind {f : Rd α} {k : α → Rd β} {P Q} (h1 : Gives f P) (h2 : ∀ a, P a → Gives (k a) Q) : Gives (f >>= k) Q := fun s b t h => by
  obtain ⟨⟨a, u⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp (show (f s).bind _ = _ from h)
  exact h2 a (h1 _ _ _ h3) _ _ _ h4
theorem skip {f : Rd α} {k : α → Rd β} {Q} (h2 : ∀ a, Gives (k a) Q) : Gives (f >>= k) Q := Gives.bind (P := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => h2 a
theorem g_pure {a : α} {P : α → Prop} (h1 : P a) : Gives (pure a) P := fun _ _ _ h => by cases h; exact h1
theorem g_ite {p : Prop} [Decidable p] {x y : Rd α} {P} (h1 : Gives x P) (h2 : Gives y P) : Gives (if p then x else y) P := by split <;> assumption
theorem g_nat {n : Nat} (h1 : n ≤ 4) : Gives (nat n) (· < 2 ^ 32) := Gives.bind (k := fun a => pure (val a)) (P := (·.length = n))
  (fun s a t h => by simp only [bytes] at h; split at h <;> cases h; assumption) fun a e =>
    g_pure (Nat.lt_of_lt_of_le (val_lt a) (Nat.pow_le_pow_right (n := 256) (by decide) (e ▸ h1)))
theorem g_many {f : Rd α} {P} (h1 : Gives f P) : ∀ n, Gives (many f n) fun l => l.length = n ∧ ∀ a ∈ l, P a
  | 0 => g_pure ⟨rfl, nofun⟩
  | n + 1 => h1.bind fun _ p => (g_many h1 n).bind fun _ q => g_pure ⟨congrArg (· + 1) q.1, List.forall_mem_cons.mpr ⟨p, q.2⟩⟩
theorem g_list {f : Rd α} : Gives (size >>= many f) (·.length < 2 ^ 32) :=
  Gives.bind ((g_nat (by decide)).bind fun _ p => (g_nat (by split; omega; split <;> omega)).bind fun _ q => g_ite (g_pure p) (g_ite (g_pure q) nofun))
    fun n p s a t h => (g_many (P := fun _ => True) (fun _ _ _ _ => trivial) n s a t h).1 ▸ p
theorem g_tx : Gives readTx (·.body.eff.outs.length < 2 ^ 32) := skip fun _ => g_list.bind fun _ p => skip fun _ => skip fun _ => skip fun _ =>
  g_ite (g_pure p) (skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ =>
    g_ite (g_pure p) (g_ite (skip fun _ => skip fun _ => skip fun _ => skip fun _ => g_pure p) nofun))
theorem mined_outs {bs} : ∀ t ∈ mined bs, t.2.body.eff.outs.length < 2 ^ 32 := fun t ht => by
  obtain ⟨b, _, h1⟩ := List.mem_flatMap.mp ht
  obtain ⟨u, h2, rfl⟩ := List.mem_map.mp h1
  unfold parse at h2; split at h2
  · exact skip (fun n s a t h => (g_many g_tx n s a t h).2) _ _ _ ‹_› u h2
  · cases h2
def sv (l : List Coin) : Int := ((l.map (·.2.2)).sum : Nat)
theorem sv_app (l m : List Coin) : sv (l ++ m) = sv l + sv m := by simp [sv]
theorem filt_le {f : α → Int} {p} : ∀ {l : List α}, (∀ a ∈ l, 0 ≤ f a) → ((l.filter p).map f).sum ≤ (l.map f).sum
  | [], _ => Int.le_refl _
  | a :: l, h => by
    have := filt_le (p := p) fun a m => h a (List.mem_cons_of_mem _ m); have := h a List.mem_cons_self
    rw [List.filter_cons]; split <;> simp only [List.map_cons, List.sum_cons] <;> omega
def net (u : Body) : Int := u.eff.vb + u.fee
theorem blk_sum : ∀ {l : List Body} {ns : List (List (W × W × Nat))}, All2 (fun u n => n.map (·.2.2) = u.eff.outs.map (·.2)) l ns →
    (l.map (·.surplus)).sum + sv ns.flatten = amts (l.flatMap (·.eff.ins)) + (l.map net).sum
  | _, _, .nil => rfl
  | _, _, .cons a b => by
    have := blk_sum b
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.flatMap_cons, sv, amts, List.map_append, List.sum_append_nat, a] at *
    rw [Body.surplus, net, amts]; omega
structure Inv (E : Env) (C : Ev → Prop) (iss : Nat → Nat) (pre : List (List Body × Nat)) (s : List Coin × List Coin) : Prop where
  nd : (s.2.map (·.1)).Nodup
  sub : s.1.Sublist s.2
  tag : ∀ k ∈ s.2, ∃ u ∈ pre.flatMap (·.1), ∃ t j, Hs E C .id [1, t, j] k.1 ∧ u.eff.txid.run E = some t ∧ u.eff.outs ≠ []
  ins : ∀ b ∈ pre, ∀ i ∈ b.1.flatMap (·.eff.ins), i.id ∉ s.1.map (·.1) ∧ (i.id ∈ s.2.map (·.1) ∨ Hs E C .id [2, num b.2] i.id)
  val : (∀ u ∈ pre.flatMap (·.1), 0 ≤ u.surplus) → sv s.1 ≤ ((pre.flatMap (·.1)).map net).sum + ((pre.map (iss ·.2)).sum : Nat)
  left : ∀ k ∈ s.2, k ∈ s.1 ∨ ∃ i ∈ (pre.flatMap (·.1)).flatMap (·.eff.ins), (i.id, i.amt) = (k.1, k.2.2) ∧ Ok E C (owner (i.alg, i.key)) k.2.1
def Fresh (E : Env) (l : List Body) : Prop := l.Pairwise (fun x y => x.eff.txid.run E = y.eff.txid.run E → x.eff.outs = []) ∧ ∀ u ∈ l, u.eff.outs.length < 2 ^ 32
variable {iss : Nat → Nat} {s' : List Coin × List Coin}
theorem take_inv (G : Good E C) {pre s} {b : List Body × Nat} (I : Inv E C iss pre s) (h1 : Ok E C (take iss s b) s') :
    (∀ x ∈ pre, ∀ i ∈ x.1.flatMap (·.eff.ins), ∀ j ∈ b.1.flatMap (·.eff.ins), i.id = j.id → num x.2 = num b.2) ∧
    (Fresh E (pre.flatMap (·.1) ++ b.1) → Inv E C iss (pre ++ [b]) s') := by
  simp only [take, ok_bind, ok_need, ok_pure, ok_h, ok_mapM] at h1
  obtain ⟨z, hz, ins, hi, ns, hn, _, ⟨a1, n1, _, a3⟩, rfl⟩ := h1
  have e0 : (pre ++ [b]).flatMap (·.1) = pre.flatMap (·.1) ++ b.1 := by rw [List.flatMap_append, List.flatMap_singleton]
  have e3 := blk_sum (hn.imp fun u n ⟨_, _, k⟩ => by
    rw [← List.zipIdx_map_fst 0 u.eff.outs, List.map_map]; exact All2.map_eq.mp (k.flip.imp fun _ _ ⟨_, _, e⟩ => e ▸ rfl))
  have lf : ∀ i ∈ b.1.flatMap (·.eff.ins), i ∈ ((pre ++ [b]).flatMap (·.1)).flatMap (·.eff.ins) := fun i m => by
    rw [e0, List.flatMap_append]; exact List.mem_append_right _ m
  generalize e4 : b.1.flatMap (·.eff.ins) = is at *
  have e1 : ins.map (·.1) = (is.filter (·.id ≠ z)).map (·.id) := All2.map_eq.mp (hi.flip.imp fun _ _ ⟨_, _, e⟩ => e ▸ rfl)
  have e2 : ins.map (·.2.2) = (is.filter (·.id ≠ z)).map (·.amt) := All2.map_eq.mp (hi.flip.imp fun _ _ ⟨_, _, e⟩ => e ▸ rfl)
  have zz : z ∉ s.2.map (·.1) := fun w => by
    obtain ⟨k, hk, e⟩ := List.mem_map.mp w
    obtain ⟨_, _, _, _, q, _⟩ := I.tag k hk
    cases (G.hs hz (e ▸ q)).2
  have nz : ∀ i ∈ is, i.id ≠ z → i.id ∈ ins.map (·.1) := fun i m c => e1 ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨m, decide_eq_true c⟩)
  refine ⟨fun x hx i m j m' e => ?_, fun ⟨f, n2⟩ => ?_⟩
  · obtain ⟨p, q⟩ := I.ins x hx i m
    have c : i.id = z := Classical.byContradiction fun c => p (List.map_subset _ a1 (e ▸ nz j m' (e ▸ c)))
    exact (List.cons.inj (List.cons.inj (G.hs (q.resolve_left (c ▸ zz)) (c ▸ hz)).2).2).1
  obtain ⟨_, f2, f⟩ := List.pairwise_append.mp f
  have hw := hn.imp (S := fun u n => ∀ k ∈ n, ∃ t j, Hs E C .id [1, t, j] k.1 ∧ u.eff.txid.run E = some t ∧ u.eff.outs ≠ []) fun u n ⟨t, ht, q⟩ k hk => by
    obtain ⟨o, ho, ⟨w, p, rfl⟩, _⟩ := q.right k hk
    exact ⟨t, _, p, ht.1, List.ne_nil_of_mem (List.fst_mem_of_mem_zipIdx ho)⟩
  have nw : ∀ k ∈ ns.flatten, ∃ u ∈ b.1, ∃ t j, Hs E C .id [1, t, j] k.1 ∧ u.eff.txid.run E = some t ∧ u.eff.outs ≠ [] := fun k hk =>
    let ⟨n, a, m⟩ := List.mem_flatten.mp hk; let ⟨u, hu, q, _⟩ := hw.right n a; ⟨u, hu, q k m⟩
  have nn : (ns.flatten.map (·.1)).Nodup := by
    refine List.pairwise_map.mpr (List.pairwise_flatten.mpr ⟨fun n a => ?_, hw.pairwise (fun _ _ _ _ p q g k a k' a' e => ?_) f2⟩)
    · obtain ⟨u, hu, ⟨t, _, q⟩, _⟩ := hn.right n a
      have := n2 u (List.mem_append_right _ hu)
      refine (q.impm (S := fun o k => o.2 < 2 ^ 32 ∧ Hs E C .id [1, t, num o.2] k.1) fun o ho k _ ⟨w, p, e⟩ =>
        ⟨by have := List.snd_lt_add_of_mem_zipIdx ho; omega, e ▸ p⟩).pairwise (P := (·.2 ≠ ·.2)) (Q := (·.1 ≠ ·.1)) (fun o o' k k' p q n e => n ?_)
        (List.pairwise_map.mp (List.zipIdx_map_snd 0 u.eff.outs ▸ List.nodup_range' ..))
      exact num_inj (by omega) (by omega) (List.cons.inj (List.cons.inj (List.cons.inj (G.hs p.2 (e ▸ q.2)).2).2).2).1
    · obtain ⟨_, _, p1, p2, p3⟩ := p k a
      obtain ⟨_, _, q1, q2, _⟩ := q k' a'
      cases (G.hs p1 (e ▸ q1)).2; exact p3 (g (p2.trans q2.symm))
  generalize ns.flatten = new at *
  have old : ∀ {w n}, w ∈ s.2.map (·.1) ∨ Hs E C .id [2, n] w → w ∉ new.map (·.1) := fun h m => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp m
    obtain ⟨u, hu, _, _, p, ht, _⟩ := nw k hk
    refine h.elim (fun m => ?_) fun q => by cases (G.hs p q).2
    obtain ⟨k', m', e⟩ := List.mem_map.mp m
    obtain ⟨x, hx, _, _, q, r1, r2⟩ := I.tag k' m'
    cases (G.hs p (e ▸ q)).2
    exact r2 (f x hx u hu (r1.trans ht.symm))
  refine ⟨List.map_append ▸ List.nodup_append.mpr ⟨I.nd, nn, fun a ha _ hb e => old (n := 0) (.inl ha) (e ▸ hb)⟩, (List.filter_sublist.trans I.sub).append_right _,
    fun k hk => ?_, fun x hx i m => ?_, fun sp => ?_, fun k hk => ?_⟩
  · rw [e0]
    exact (List.mem_append.mp hk).elim (fun hk => let ⟨x, hx, q⟩ := I.tag k hk; ⟨x, List.mem_append_left _ hx, q⟩)
      fun hk => let ⟨x, hx, q⟩ := nw k hk; ⟨x, List.mem_append_right _ hx, q⟩
  · simp only [List.map_append, List.mem_append, not_or]
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, q⟩ := I.ins x hx i m
      exact ⟨⟨fun w => p ((List.filter_sublist.map _).subset w), old q⟩, q.imp_left .inl⟩
    cases List.mem_singleton.mp hx
    by_cases c : i.id = z
    · exact ⟨⟨fun w => zz (c ▸ ((List.filter_sublist.trans I.sub).map _).subset w), old (.inr (c ▸ hz))⟩, .inr (c ▸ hz)⟩
    · obtain ⟨k, hk, e⟩ := List.mem_map.mp (nz i (e4 ▸ m) c)
      have q : i.id ∈ s.2.map (·.1) := List.mem_map.mpr ⟨k, I.sub.subset (a1 hk), e⟩
      refine ⟨⟨fun w => ?_, old (n := 0) (.inl q)⟩, .inl (.inl q)⟩
      obtain ⟨k', hk', e'⟩ := List.mem_map.mp w
      obtain ⟨u1, u2⟩ := List.mem_filter.mp hk'
      exact of_decide_eq_true u2 (AuthorityProofs.inj_of_nodup I.nd (I.sub.subset (a1 hk)) (I.sub.subset u1) (e.trans e'.symm) ▸ hk)
  · have p := AuthorityProofs.sum_le (l := s.1.filter (· ∉ ins) ++ ins) (·.2.2) (List.nodup_append.mpr ⟨(AuthorityProofs.nodup_of_map _ I.nd).sublist (List.filter_sublist.trans I.sub),
      AuthorityProofs.nodup_of_map (·.1) (e1 ▸ n1.sublist (List.filter_sublist.map _)), fun a ha _ hb e => of_decide_eq_true (List.mem_filter.mp ha).2 (e ▸ hb)⟩)
      (List.append_subset.mpr ⟨List.filter_sublist.subset, a1⟩)
    have q := ((List.filter_append_perm (·.id ≠ z) is).map (·.amt)).sum_nat
    rw [e0] at sp ⊢
    have := I.val fun u m => sp u (List.mem_append_left _ m)
    have := filt_le (f := (·.surplus)) (p := (·.eff.pick [z] = [])) fun u m => sp u (List.mem_append_right _ m)
    replace p : sv (s.1.filter (· ∉ ins) ++ ins) ≤ sv s.1 := Int.ofNat_le.mpr p
    have s1 : sv ins = (((is.filter (·.id ≠ z)).map (·.amt)).sum : Nat) := congrArg (fun l : List Nat => (l.sum : Int)) e2
    rw [List.map_append, List.sum_append_nat, List.filter_congr (p := fun x : TIn => !decide (x.id ≠ z)) (q := (·.id = z)) fun x _ => by simp] at q
    rw [sv_app] at p ⊢
    rw [List.map_append, List.sum_append_int, List.map_append, List.sum_append_nat, List.map_singleton, List.sum_singleton]
    rw [amts] at a3 e3; omega
  · rcases List.mem_append.mp hk with hk | hk
    · rcases I.left k hk with h | ⟨x, hx, h⟩
      · by_cases c : k ∈ ins
        · obtain ⟨i, m, ⟨w, p, rfl⟩, _⟩ := hi.right k c
          exact .inr ⟨i, lf i (List.mem_filter.mp m).1, rfl, p⟩
        · exact .inl (List.mem_append_left _ (List.mem_filter.mpr ⟨h, decide_eq_true c⟩))
      · exact .inr ⟨x, by rw [e0, List.flatMap_append]; exact List.mem_append_left _ hx, h⟩
    · exact .inl (List.mem_append_right _ hk)
theorem fold_inv (G : Good E C) : ∀ {post pre s}, Inv E C iss pre s → Ok E C (post.foldlM (take iss) s) s' → Fresh E ((pre ++ post).flatMap (·.1)) → Inv E C iss (pre ++ post) s'
  | [], _, _, I, h1, _ => by rw [List.append_nil]; exact ok_foldlM_nil.mp h1 ▸ I
  | b :: post, pre, s, I, h1, h2 => by
    obtain ⟨u, a1, a2⟩ := ok_foldlM_cons.mp h1
    have sb : (pre.flatMap (·.1) ++ b.1).Sublist ((pre ++ b :: post).flatMap (·.1)) := by simp
    rw [List.append_cons] at h2 sb ⊢
    exact fold_inv G ((take_inv G I a1).2 ⟨h2.1.sublist sb, fun u m => h2.2 u (sb.subset m)⟩) a2 h2
theorem start : Inv E C iss [] ([], []) := ⟨.nil, .refl _, nofun, nofun, fun _ => Int.le_refl _, nofun⟩
theorem owner_inj (G : Good E C) {k k' w} (h1 : Ok E C (owner k) w) (h2 : Ok E C (owner k') w) : k = k' := by
  simp only [owner, ok_bind, ok_need, ok_h] at h1 h2
  obtain ⟨_, a, _, a1, a2⟩ := h1
  obtain ⟨_, b, _, b1, b2⟩ := h2
  have := (G.hs a2 b2).2
  simp only [List.cons.injEq, and_true] at this
  exact Prod.ext (num_inj (by omega) (by omega) this.1) (pack_inj (G.hs a1 (this.2 ▸ b1)).2)
theorem map_run {f : α → Pg β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, Ok E C (f a) (g a)) → All2 (fun a b => Ok E C (f a) b) l (l.map g)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (map_run fun a m => h a (List.mem_cons_of_mem _ m))
theorem spends : Spends := fun E iss s b => by
  intro is z hb hn ha hi
  have hh : ∀ {u l}, Ok E (fun _ => True) (h u l) (E.H (u, l)) := ok_h.mpr ⟨trivial, rfl⟩
  have ht : ∀ u ∈ b.1, Ok E (fun _ => True) u.eff.txid ((u.eff.txid.run E).getD 0) := fun u m =>
    let ⟨_, e⟩ := Option.isSome_iff_exists.mp (hb u m).1; ⟨by rw [e]; rfl, fun _ _ => trivial⟩
  refine ⟨_, (ok_bind.mpr ⟨_, hh, ok_bind.mpr ⟨_, ok_mapM.mpr (map_run (g := fun i => (i.id, E.H (.ow, [num i.alg, E.H (.kd, pack i.key)]), i.amt))
    fun i m => let ⟨u, hu, m⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
      ok_bind.mpr ⟨_, ok_bind.mpr ⟨(), ok_need.mpr ((txid_wf (ht u hu)).2.2.1 i m).2, ok_bind.mpr ⟨_, hh, hh⟩⟩, ok_pure.mpr rfl⟩),
    ok_bind.mpr ⟨_, ok_mapM.mpr (map_run fun u m => ok_bind.mpr ⟨_, ht u m, ok_mapM.mpr
      (map_run (g := fun o : (W × Nat) × Nat => (E.H (.id, [1, (u.eff.txid.run E).getD 0, num o.2]), o.1)) fun _ _ => ok_bind.mpr ⟨_, hh, ok_pure.mpr rfl⟩)⟩),
    ok_bind.mpr ⟨(), ok_need.mpr ⟨fun k m => ?_, hn, fun k m => ?_, ha⟩, ok_pure.mpr rfl⟩⟩⟩⟩ :
      Ok E (fun _ => True) (take iss s b) _).1, ?_⟩
  · obtain ⟨i, u, rfl⟩ := List.mem_map.mp m
    exact (hi i (List.mem_filter.mp u).1).resolve_left (of_decide_eq_true (List.mem_filter.mp u).2)
  · obtain ⟨u, hu, m⟩ := List.mem_flatMap.mp m
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp m
    exact (hb u hu).2 _ (List.fst_mem_of_mem_zipIdx ho)
  · rw [List.map_append, List.map_flatten, List.map_map, List.flatMap_def]
    exact ⟨_, congrArg (_ ++ List.flatten ·) (List.map_congr_left fun u _ => by rw [Function.comp, List.map_map]; exact (List.zipIdx_map_fst 0 _).symm)⟩
end PrimeDesign.CoinSets
