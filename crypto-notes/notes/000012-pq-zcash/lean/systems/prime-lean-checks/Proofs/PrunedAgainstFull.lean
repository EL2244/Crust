import Proofs.PruneFrontier
/-! The pruned node against the full one. -/
set_option linter.deprecated false
namespace PrimeDesign.PrunedValidator
variable {c : Cfg} {E : Env} {acc : W → W → Str → Bool} {d : Nat} {Z : Prop}
abbrev Ent := Nat × List W × List (Nat × W)
def Old (c : Cfg) (F : List Ent) (n : Nat) : Prop := ∀ j, ∀ e ∈ F.drop j, ∃ t, t + j ≤ n ∧ e.1 ≤ t ∧ ∀ x ∈ e.2.2, x.1 ≤ c.ep t
def wd (c : Cfg) (F : List Ent) (y : Nat) : List W := (F.reverse.filter (c.ep ·.1 = y)).flatMap (·.2.1)
theorem Old.step {F n w s} (h1 : Old c F n) (h2 : ∀ x ∈ s, x.1 ≤ c.ep (n + 1)) : Old c ((n, w, s) :: F) (n + 1)
  | 0, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, Nat.le_refl _, Nat.le_succ _, h2⟩
    · obtain ⟨t, k1, k2⟩ := h1 0 x hx; exact ⟨t, by omega, k2⟩
  | j + 1, x, hx => by obtain ⟨t, k1, k2⟩ := h1 j x hx; exact ⟨t, by omega, k2⟩
theorem wd_cons {F n w s y} : wd c ((n, w, s) :: F) y = if c.ep n = y then wd c F y ++ w else wd c F y := by split <;> simp [wd, *]
theorem Old.late {F n y} (h1 : Old c F n) (h2 : c.ep n < y) : wd c F y = [] := by
  rw [wd, List.filter_eq_nil_iff.mpr fun x hx => ?_]; rfl
  obtain ⟨t, k1, k2, _⟩ := h1 0 x (List.mem_reverse.mp hx); have := BuilderHist.ep_mono (c := c) (Nat.le_trans k2 k1); simp only [decide_eq_true_eq]; omega
theorem Old.ws {F n w s} (h1 : Old c F n) : (if c.ep n < c.ep (n + 1) then [] else wd c F (c.ep n) ++ w) = wd c ((n, w, s) :: F) (c.ep (n + 1)) := by
  have mono : c.ep n ≤ c.ep (n + 1) := BuilderHist.ep_mono (Nat.le_succ _)
  rw [wd_cons]; split
  · rw [if_neg (by omega), h1.late ‹_›]
  · rw [show c.ep (n + 1) = c.ep n by omega, if_pos rfl]
theorem old_one {t g} : Old c [(t, [], [(c.ep t, g)])] t
  | 0, _, hx => by cases List.mem_singleton.mp hx; exact ⟨t, Nat.le_refl _, Nat.le_refl _, by simp⟩
  | j + 1, _, hx => by simp at hx
/-- The unpruned log F and the record k describe v. -/
structure Inv (c : Cfg) (E : Env) (Z : Prop) (v : View (histFile c)) (F : List Ent) (k : Core) : Prop where
  core : k.len = v.ch.len ∧ k.a = v.st.a ∧ k.lo = v.st.lo ∧ k.pool = v.ch.pool
  fr : Rep E A c.dj v.st.pos k.fr
  seen : ∀ x : Nat × W, c.ep v.ch.len ≤ x.1 + 1 → (x ∈ v.st.seen ↔ x ∈ F.flatMap (·.2.2)) ∧
    ∀ a, v.st.seen.find? (·.2 = a) = some x ↔ (F.flatMap (·.2.2)).find? (·.2 = a) = some x
  old : Old c F v.ch.len
  ws : v.st.words = wd c F (c.ep v.ch.len)
  filed : ∀ y x, c.ep v.ch.len ≤ y + 1 → ((∃ t, c.ep t = y ∧ Filed v.arch t x) ↔ ∃ e ∈ F, c.ep e.1 = y ∧ x ∈ e.2.1)
  size : Z → ∀ e ∈ F, e.2.1.length ≤ c.cap ∧ e.2.2.length ≤ 2
inductive Tr (c : Cfg) (E : Env) (Z : Prop) (acc : W → W → Str → Bool) : List Str → View (histFile c) → List Ent → List Core → Prop
  | nil {bs v F k} : Ok E A (forget c _ acc bs) v → Inv c E Z v F k → (Z → bs.length = v.ch.len) → Tr c E Z acc bs v F [k]
  | snoc {bs v F ks s v' e k} : Tr c E Z acc bs v F ks → Ok E A (onto c _ acc v s) v' → Inv c E Z v' (e :: F) k →
      Tr c E Z acc (bs ++ [s]) v' (e :: F) (k :: ks)
variable {bs : List Str} {v : View (histFile c)} {F : List Ent} {ks : List Core} {n : Nd}
theorem Rep.len {l m} : ∀ {f}, Rep E A m l f → ∀ p ∈ f.getLeft?, p.length ≤ m | .inl _, k, _, rfl => k.lt.2 | .inr _, _, _, h => nomatch h
theorem Tr.all (h1 : Tr c E Z acc bs v F ks) : Ok E A (forget c _ acc bs) v ∧ (∀ u ∈ ks, ∀ p ∈ u.fr.getLeft?, p.length ≤ c.dj) ∧ ∃ k r, ks = k :: r ∧ Inv c E Z v F k := by
  induction h1 with
  | nil a b => exact ⟨a, fun _ h => List.mem_singleton.mp h ▸ b.fr.len, _, _, rfl, b⟩
  | snoc _ a b ih =>
    obtain ⟨s, h2, h3⟩ := ok_bind.mp ih.1
    exact ⟨ok_bind.mpr ⟨s, h2, ok_foldlM_append.mpr ⟨_, h3, ok_foldlM_cons.mpr ⟨_, a, ok_foldlM_nil.mpr rfl⟩⟩⟩, List.forall_mem_cons.mpr ⟨b.fr.len, ih.2.1⟩, _, _, rfl, b⟩
theorem Tr.len (h1 : Tr c E Z acc bs v F ks) (z : Z) : bs.length = v.ch.len := by
  induction h1 with
  | nil _ _ a => exact a z
  | snoc _ a _ ih =>
    simp only [onto, block, ok_bind, ok_pure] at a
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := a
    rw [List.length_append, ih]; rfl
theorem far {t l : Nat} (h1 : t + 2 * 2 ^ c.lgE ≤ l) : c.ep t + 2 ≤ c.ep l := by
  have := BuilderHist.ep_mono (c := c) h1
  simp only [Cfg.ep, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)] at this ⊢; omega
theorem pool_app (x y z : Nat) (a t : List (Nat × Body)) : Chain.pool ⟨x, a ++ t⟩ = Chain.pool ⟨y, a⟩ + Chain.pool ⟨z, t⟩ := by
  simp only [Chain.pool, Chain.bodies, List.filter_append, List.map_append, List.sum_append_int]; omega
theorem sum0 : ∀ {l : List Int}, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl | _ :: _, h => by rw [List.sum_cons, h _ List.mem_cons_self, sum0 fun x m => h x (List.mem_cons_of_mem _ m)]; rfl
theorem view_mem {b} : b ∈ (n.view c).ch.bodies ↔ ∃ e ∈ n.log, ∃ w ∈ e.2.1, (e.1, stub w) = b := by
  simp only [Nd.view, Chain.bodies, List.mem_filter, List.mem_cons, List.mem_flatMap, List.mem_map]
  exact ⟨(·.1), fun ⟨e, a, w, k, q⟩ => ⟨⟨e, a, w, k, q⟩, q ▸ rfl⟩⟩
theorem Inv.bare {k} (I : Inv c E Z v F k) : Inv c E Z (bare v) F k :=
  ⟨⟨I.core.1, I.core.2.1, I.core.2.2.1, I.core.2.2.2.trans (by rw [Chain.pool, Chain.pool, bare_bod, List.map_map]; rfl)⟩, I.fr, I.seen, I.old, I.ws, I.filed, I.size⟩
theorem view_ok {i} (Ac : Lite c E A v v.arch) (I : Inv c E Z v F n.now) (h1 : n.log = F.take i) (h2 : 2 * 2 ^ c.lgE ≤ i) (h3 : FrontierChain.ids v.ch = []) :
    (n.view c).st = ⟨v.st.a, v.st.lo, n.now.fr, v.st.words, n.log.flatMap (·.2.2)⟩ ∧ Le c v (n.view c) ∧ Le c (n.view c) v ∧ (n.view c).ch.pool = 0 ∧
    ∀ x, c.ep v.ch.len ≤ x.1 + 1 → (x ∈ (n.view c).st.seen ↔ x ∈ v.st.seen) := by
  obtain ⟨a1, a2, a3, _⟩ := I.core
  have old : ∀ e ∈ F.drop i, c.ep e.1 + 2 ≤ c.ep v.ch.len ∧ ∀ x ∈ e.2.2, x.1 + 2 ≤ c.ep v.ch.len := fun e he => by
    obtain ⟨t, k1, k2, k3⟩ := I.old i e he
    have := far (c := c) (t := t) (l := v.ch.len) (by omega); have := BuilderHist.ep_mono (c := c) k2
    exact ⟨by omega, fun x hx => by have := k3 x hx; omega⟩
  have sp : F = n.log ++ F.drop i := by rw [h1, List.take_append_drop]
  generalize F.drop i = O at old sp; subst sp
  have id : FrontierChain.ids (n.view c).ch = FrontierChain.ids v.ch := by rw [h3]; simp [FrontierChain.ids, Nd.view, stub, List.flatMap_assoc, List.flatMap_map]
  have sn := I.seen; rw [List.flatMap_append] at sn
  refine ⟨?_, ⟨a1, fun b hb k x hx => ?_, id, fun a e k1 k2 => ?_⟩, ⟨a1.symm, fun b hb k x hx => ?_, id.symm, fun a e k1 k2 => ?_⟩, ?_,
    fun x k => ⟨fun m => (sn x k).1.mpr (List.mem_append_left _ m), fun m => (List.mem_append.mp ((sn x k).1.mp m)).resolve_right fun m =>
      let ⟨u, hu, m⟩ := List.mem_flatMap.mp m; by have := (old u hu).2 x m; omega⟩⟩
  · rw [I.ws, wd, List.reverse_append, List.filter_append, List.filter_eq_nil_iff.mpr fun e he => by
      have := (old e (List.mem_reverse.mp he)).1; simp only [decide_eq_true_eq]; omega, ← a1, ← a2, ← a3]; rfl
  · obtain ⟨e, he, w, hw, rfl⟩ := view_mem.mp hb
    cases List.mem_singleton.mp hx
    obtain ⟨t, q, m⟩ := (I.filed _ _ k).mpr ⟨e, List.mem_append_left _ he, rfl, hw⟩
    obtain ⟨u, hu, rfl, m'⟩ := (Ac.2.2 _ _).mp m; exact ⟨u, hu, q, m'⟩
  · replace k1 := ((sn e k2).2 a).mp k1
    rw [List.find?_append] at k1
    show List.find? (·.2 = a) (n.log.flatMap (·.2.2)) = _
    cases hf : List.find? (·.2 = a) (n.log.flatMap (·.2.2)) <;> rw [hf] at k1
    · obtain ⟨u, hu, m⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some k1)
      have := (old u hu).2 e m; omega
    · exact k1
  · obtain ⟨e, he, q, hw⟩ := (I.filed _ _ (a1 ▸ k)).mp ⟨_, rfl, (Ac.2.2 _ _).mpr ⟨b, hb, rfl, hx⟩⟩
    refine ⟨_, view_mem.mpr ⟨e, (List.mem_append.mp he).resolve_right fun m => ?_, x, hw, rfl⟩, q, List.mem_cons_self⟩
    have := (old e m).1; have : c.ep v.ch.len ≤ c.ep b.1 + 1 := a1 ▸ k; omega
  · refine ((sn e (a1 ▸ k2)).2 a).mpr ?_
    rw [List.find?_append, show List.find? _ (n.log.flatMap _) = _ from k1]; rfl
  · rw [Chain.pool, sum0 fun x hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, _, _, rfl⟩ := view_mem.mp hb; rfl]; rfl
def Rel (c : Cfg) (E : Env) (Z : Prop) (acc : W → W → Str → Bool) (d : Nat) (bs : List Str) (k : Nat) (n : Nd) (v : View (histFile c)) : Prop := ∃ F ks i, Tr c E Z acc bs v F (n.now :: ks) ∧
  n.undo = ks.take k ∧ k ≤ ks.length ∧ k ≤ d ∧ n.log = F.take i ∧ 2 * 2 ^ c.lgE + k ≤ i ∧ i ≤ 2 * 2 ^ c.lgE + d
variable {k : Nat} {s : Str}
theorem Rel.back (R : Rel c E Z acc d bs k n v) {y} (h1 : Ok E A (n.on c acc d s) y) : ∃ v', Ok E A (onto c _ acc v s) v' := by
  obtain ⟨F, ks, i, t, _, _, _, a1, a2, _⟩ := R
  obtain ⟨a4, _, _, _, e, I⟩ := t.all; cases e
  obtain ⟨_, _, L, _⟩ := view_ok (bare_lite (forget_ok a4).1) I.bare a1 (by omega) bare_ids
  obtain ⟨w, h2, _⟩ := ok_bind.mp h1
  obtain ⟨he, t, r, _, _, _, h3⟩ := xfer L h2
  obtain ⟨z, _, h4, _⟩ := (tick_ok (sn := []) (r.map (·.2)) I.fr).1 (L.len ▸ he)
  exact ⟨_, h3 z h4⟩
theorem Rel.fwd (R : Rel c E Z acc d bs k n v) {v'} (h1 : Ok E A (onto c _ acc v s) v') :
    ∃ y, Ok E A (n.on c acc d s) y ∧ v'.owed = v.owed ++ y.2 ∧ Rel c E Z acc d (bs ++ [s]) (min (k + 1) d) y.1 v' := by
  obtain ⟨F, ks, i, t, b1, b2, b3, a1, a2, b4⟩ := R
  obtain ⟨a4, _, _, _, e, I⟩ := t.all; cases e
  have Ac := bare_lite (forget_ok a4).1
  have sn := fun e k => t.snoc (e := e) (k := k) h1
  have a3 := bare_ids (v := v)
  replace I := I.bare
  replace h1 : Ok E A (block c _ acc (bare v) s) v' := h1
  show ∃ y, _ ∧ _ = (bare v).owed ++ _ ∧ _
  generalize bare v = v at Ac a3 I h1
  obtain ⟨e, L, _, p0, _⟩ := view_ok Ac I a1 (by omega) a3
  obtain ⟨_, b, e', sz, _⟩ := block_size h1
  obtain ⟨he, u, r, z, rfl, h2, h3⟩ := xfer L h1
  cases List.append_cancel_left e'
  obtain ⟨_, p, h4, h5, q1, q2, q3, q4, q5, q6, q7, q8⟩ := (tick_ok (sn := n.log.flatMap (·.2.2)) (r.map (·.2)) I.fr).1 he
  cases h4.fn h2
  obtain ⟨c1, _, _, c4⟩ := I.core
  have mono : c.ep v.ch.len ≤ c.ep (v.ch.len + 1) := BuilderHist.ep_mono (Nat.le_succ _)
  refine ⟨_, ok_bind.mpr ⟨_, h3 p (by rw [e, L.len]; exact h5), ok_pure.mpr rfl⟩, rfl, (n.now.len, p.words, p.seen) :: F, n.now :: ks, min (i + 1) (2 * 2 ^ c.lgE + d),
    sn _ _ ⟨⟨congrArg (· + 1) c1, q1, q2, ?_⟩, q3, fun x hx => ?_, c1 ▸ I.old.step q6, q8.trans (by rw [c1, I.ws]; exact I.old.ws), fun y x hy => ?_,
      fun z => List.forall_mem_cons.mpr ⟨⟨q4 ▸ sz, q7⟩, I.size z⟩⟩, by rw [Nat.min_comm, ← List.take_take, List.take_succ_cons, ← b1], by simp only [List.length_cons]; omega,
    Nat.min_le_right _ _, by rw [Nat.min_comm, ← List.take_take, List.take_succ_cons, ← a1]; rfl, by omega, Nat.min_le_right _ _⟩
  · exact (congr (congrArg _ c4) ((pool_app _ _ 0 _ u).trans ((congrArg (· + _) p0).trans (Int.zero_add _)))).trans (pool_app _ _ 0 _ u).symm
  · obtain ⟨k1, k2⟩ := I.seen x (Nat.le_trans mono hx)
    show (x ∈ z.seen ↔ _) ∧ ∀ a, z.seen.find? _ = _ ↔ _
    rw [q5, List.flatMap_cons]
    refine ⟨by rw [List.mem_append, List.mem_append, k1], fun a => ?_⟩
    rw [List.find?_append, List.find?_append]
    cases List.find? (·.2 = a) p.seen; exact k2 a; exact .rfl
  · have := I.filed y x (Nat.le_trans mono hy)
    show (∃ t, _ ∧ Filed (v.arch ++ _) t x) ↔ _
    simp only [filed_snoc, List.mem_cons, exists_eq_or_imp, ← this, Ac.2.1, c1, q4]
    exact ⟨fun ⟨t, a, b⟩ => b.elim (fun b => .inr ⟨t, a, b⟩) fun b => .inl ⟨b.1 ▸ a, b.2⟩, fun h => h.elim (fun b => ⟨_, b.1, .inr ⟨rfl, b.2⟩⟩) fun ⟨t, a, b⟩ => ⟨t, a, .inl b⟩⟩
theorem start_ok : ∃ n v, Ok E A (start c) n ∧ Rel c E Z acc d [] 0 n v := by
  obtain ⟨g, a3, a4⟩ := add_ok (c := c) (E := E) (l := []) (f := .inl []) (by rw [Rep, Rp])
  have := Nat.two_pow_pos c.lgE
  refine ⟨_, _, ok_bind.mpr ⟨_, okh, ok_bind.mpr ⟨_, a3, ok_pure.mpr rfl⟩⟩, _, [], 2 * 2 ^ c.lgE, .nil (ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, okh, ok_pure.mpr rfl⟩, ok_pure.mpr rfl⟩)
    ⟨⟨rfl, rfl, rfl, rfl⟩, a4, fun _ _ => ⟨.rfl, fun _ => .rfl⟩, by simpa [Cfg.ep] using old_one (c := c) (t := 0), by simp [wd], by simp [Filed], by simp⟩ fun _ => rfl, rfl, Nat.le_refl _, Nat.zero_le _,
    (List.take_of_length_le (by simp only [List.length_singleton]; omega)).symm, Nat.le_refl _, by omega⟩
theorem reach_ok (h1 : Reach c acc d E bs k n) : ∃ v, Rel c E Z acc d bs k n v := by
  induction h1 with
  | start h => obtain ⟨_, v, a, b⟩ := start_ok (c := c) (E := E) (acc := acc) (d := d) (Z := Z); cases a.1.symm.trans h; exact ⟨v, b⟩
  | on _ h ih =>
    obtain ⟨v, R⟩ := ih
    obtain ⟨v', h2⟩ := R.back (ok_true.mpr h)
    obtain ⟨_, a, _, b⟩ := R.fwd h2
    cases a.1.symm.trans h; exact ⟨v', b⟩
  | @off _ k n _ ih =>
    obtain ⟨v, F, ks, i, t, b1, b2, b3, a1, a2, b4⟩ := ih
    cases t with
    | nil => cases b2
    | snoc t =>
      obtain ⟨_, _, u, r, rfl, I⟩ := t.all
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.dropLast_concat]
      exact ⟨_, _, r, i, by simp only [Nd.off, b1]; exact t, by simp only [Nd.off, b1]; rfl, Nat.le_of_succ_le_succ b2, by omega, by simp only [Nd.off, a1]; rfl,
        by omega, by omega⟩
theorem pruned : Pruned := fun c acc d E => ⟨let ⟨_, _, a, _⟩ := start_ok (acc := acc) (d := d) (Z := True); Option.isSome_iff_exists.mpr ⟨_, a.1⟩, fun bs k n h => by
  obtain ⟨v, R⟩ := reach_ok (Z := True) h
  obtain ⟨F, ks, i, t, b1, b2, b3, a1, a2, b4⟩ := id R
  obtain ⟨a4, a5, _, _, e, I⟩ := t.all; cases e
  refine ⟨v, a4.1, I.core.2.2.2, t.len trivial ▸ (view_ok (bare_lite (forget_ok a4).1) I.bare a1 (by omega) bare_ids).2.2.2.2, fun s => ?_, by rw [b1, List.length_take]; omega, b3, by rw [a1, List.length_take]; omega,
    fun e he => I.size trivial e (List.mem_of_mem_take (a1 ▸ he)), fun u hu => a5 u (List.cons_subset_cons _ (b1 ▸ List.take_subset _ _) hu), fun l => ?_⟩
  · cases h1 : (onto c _ acc v s).run E with
    | some v' => obtain ⟨_, a, b, _⟩ := R.fwd (ok_true.mpr h1); rw [a.1]; exact congrArg some b.symm
    | none =>
      cases h2 : (n.on c acc d s).run E with
      | none => rfl
      | some y => obtain ⟨_, a⟩ := R.back (ok_true.mpr h2); cases a.1.symm.trans h1
  · rw [(view_ok (bare_lite (forget_ok a4).1) I.bare a1 (by omega) bare_ids).1]; exact (tick_ok l I.fr).2⟩
end PrimeDesign.PrunedValidator
#print axioms PrimeDesign.PrunedValidator.pruned
