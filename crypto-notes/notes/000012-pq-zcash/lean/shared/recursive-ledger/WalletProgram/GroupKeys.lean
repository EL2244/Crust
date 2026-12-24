import WalletProgram.LossGame
import WalletProgram.GameLaws
/-! Keys of groups: stable, and what cards prove; the device's side of KEYS. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v : World P} (L : LawL U E)
include L
theorem WInv.ap_key (i : WInv U E w) {p q l a t n y} (x : Ap w p q (.enrol l a t n) y) : ∃ R, P.ros q = some R ∧ N.avk (N.many R) = a ∧ Hon U E (N.many R) :=
  let ⟨R, r, e, _⟩ := L.many (i.ap x).1; ⟨R, r, e, .many (i.ap x).1 (i.ap x).2 r⟩
theorem LawL.M : Many U E := fun d => let ⟨R, a, b, _⟩ := L.many d; ⟨R, a, b⟩
theorem WInv.join_key (i : WInv U E w) {p l x} (a : x ∈ w.joined p l) : ∃ k, x.2 = some k ∧ N.avk k = x.1 ∧ Hon U E k := by
  obtain ⟨_, _, _, _, a, e⟩ := joined_iff.1 a; obtain ⟨R, r, c, h⟩ := i.ap_key L a; exact ⟨_, by rw [e, r]; rfl, c, h⟩
theorem WInv.key_hon (i : WInv U E w) {g : Grp N} {k} (h : g.key w = some k) : Hon U E k := by obtain ⟨_, -, _, c, -⟩ := key_inv h; obtain ⟨_, ⟨⟩, -, h⟩ := i.join_key L c; exact h
theorem WInv.key_of (i : WInv U E w) {g : Grp N} (mg : g ∈ E.grps) (n : g.hon ≠ []) {k} (h : Hon U E k) (f : Full w g (N.avk k)) : g.key w = some k :=
  let ⟨_, e, a⟩ := i.full_key L.M mg n f; L.avk (i.key_hon L e) h a ▸ e
omit L in
theorem ap_up (h : ∀ r ∈ w.recs, r.ans ≠ none → ∃ s ∈ v.recs, s.ess = r.ess) {p q s y} (x : Ap w p q s y) : Ap v p q s y := x.imp fun _ m => by
  obtain ⟨r, m', e⟩ := mem_map.1 m; obtain ⟨t, a, b⟩ := h r m' (by rw [show r.ans = _ from congrArg (·.2.2.2.2) e]; nofun); exact mem_map.2 ⟨t, a, b.trans e⟩
theorem key_mono (i : WInv U E w) (j : WInv U E v) (up : ∀ {p q s y}, Ap w p q s y → Ap v p q s y) {g : Grp N} (mg : g ∈ E.grps) {k} (h : g.key w = some k) : g.key v = some k :=
  j.key_of L mg (i.key_full L.M h).1 (i.key_hon L h) ((i.key_full L.M h).2.up up)
/-- cards at distinct places, each honest one from an approved enrolment under k: all n, or t if k has the name of the group's key -/
theorem key_of_cards (i : WInv U E w) {g : Grp N} (mg : g ∈ E.grps) {k} {J : List Nat} (nd : J.Nodup) (lt : ∀ m ∈ J, m < g.mem.length)
    (c : g.mem.length ≤ J.length ∨ g.t ≤ J.length ∧ ∃ k' ∈ g.key w, N.avk k' = N.avk k) (h : ∀ m ∈ J, ∀ p, g.mem[m]? = some (some p) → (N.avk k, some k) ∈ w.joined p g.label) : g.key w = some k := by
  have f := i.wf; simp only [Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have wg := f.2 g mg
  have ⟨m, u, p, z⟩ : ∃ m ∈ J, ∃ p, g.mem[m]? = some (some p) := Classical.byContradiction fun n => by
    have := nodup_le (b := (g.mem.zipIdx.filter (·.1 == none)).map (·.2)) nd fun x u => mem_map.2 ⟨(none, x), mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 (by
      cases z : g.mem[x]'(lt x u); simp [lt x u, z]; exact absurd ⟨x, u, _, List.getElem?_eq_some_iff.2 ⟨lt x u, z⟩⟩ n), rfl⟩, rfl⟩
    have b : g.bad = countP (·.1 == none) g.mem.zipIdx := by have := countP_map (p := (· == none)) (f := Prod.fst) (l := g.mem.zipIdx); rw [zipIdx_map_fst] at this; exact this
    rw [length_map, ← countP_eq_length_filter] at this; have := c.imp_right (·.1); omega
  obtain ⟨_, ⟨⟩, -, hk⟩ := i.join_key L (h m u p z)
  rcases c with c | ⟨-, k', e, a⟩; rotate_left; exact L.avk (i.key_hon L e) hk a ▸ e
  refine i.key_of L mg (ne_nil_of_mem (mem_filterMap.2 ⟨_, mem_of_getElem? z, rfl⟩)) hk (full_iff.2 fun p m => ⟨(N.avk k, some k), ?_, rfl⟩)
  obtain ⟨_, m, ⟨⟩⟩ := mem_filterMap.1 m; obtain ⟨j, e⟩ := mem_iff_getElem?.1 m; refine h j (Decidable.byContradiction fun n => ?_) p e
  have := nodup_le (b := range g.mem.length) (nodup_cons.2 ⟨n, nd⟩) (cons_subset.2 ⟨mem_range.2 (List.getElem?_eq_some_iff.1 e).1, fun x u => mem_range.2 (lt x u)⟩); simp at this; omega
theorem keyOf_some (i : WInv U E w) {k} (m : k ∈ accs E w) : ∃ x, keyOf E w (N.avk k.1) = some x ∧ x.1 = k.1 := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := fun x : Acc N => N.avk x.1 == N.avk k.1)).2 ⟨k, m, beq_self_eq_true _⟩)
  exact ⟨x, e, L.avk (i.hon (mem_of_find?_eq_some e)) (i.hon m) (by simpa using find?_some e)⟩
omit L in
theorem named_acc {p a l} (h : named E w p a l = true) : ∃ k ∈ accs E w, N.avk k.1 = a := by
  unfold named at h; split at h <;> simp only [any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at h
  · obtain ⟨k, m, a, -⟩ := h; have m := fst_mem_of_mem_zipIdx m; refine ⟨k.1, mem_append_left _ (mem_flatMap.2 ⟨p, mem_range.2 ?_, m⟩), a⟩
    obtain ⟨_, u, -⟩ := mem_flatMap.1 m; exact (List.getElem?_eq_some_iff.1 (Option.mem_toList.1 u)).1
  · obtain ⟨-, g, m, k, e, a⟩ := h; exact ⟨(k, _), mem_append_right _ (mem_flatMap.2 ⟨g, m, mem_map.2 ⟨k, Option.mem_toList.2 e, rfl⟩⟩), a⟩
end LedgerRules.HushGames
namespace LedgerRules.ConsentProgram
open List LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {w : World L.prog} (A : LawL U G) (B : LawK L S U G)
include B in
/-- an approved card that fits r comes from an approved enrolment under r's key -/
theorem card_joined (i : WInv U G w) {g l t n r d p q s y} (e : g.grp = some (l, t, n)) (f : (L.fn g).fit r d = true) (x : Ap w p q s (.card d, y)) (u : U.host g ((L.fn g).keysR r)) :
    (N.avk (N.many (L.ro g.grp r)), some (N.many (L.ro g.grp r))) ∈ w.joined p l := by
  rcases B.fit e f (i.ap x).1 u with ⟨rfl, j⟩ | ⟨z, m, o, j⟩; exact joined_iff.2 ⟨_, _, _, _, x, j.symm⟩
  obtain ⟨-, sd, a, -⟩ := (i.ap x).1.1; obtain ⟨_, x⟩ := x; obtain ⟨_, _, ⟨⟩, -, -, -, R, -⟩ := i.rc _ x _ rfl; obtain ⟨q, s, y, x, c⟩ := R z m sd a (o sd a)
  obtain ⟨rfl, j⟩ := j _ _ _ (i.ap x).1.1 c.1 c.2; exact joined_iff.2 ⟨_, _, _, _, x, j.symm⟩
include A B in
/-- a device's answer rings nothing but hush -/
theorem answer_mute (i : WInv U G w) (rq : RQ U w) {k co no} (c : U.word co) (c0 : U.word N.gen) : ∀ g ∈ (answer G w k co no).alarm, g ∈ w.alarm ∨ g = .hush := by
  unfold answer; split; exact fun _ => .inl; split; exact fun _ => .inl
  rename_i r a _ p b; extract_lets d y sd out use w0 w2 w1 hs
  have m0 := rq _ (mem_map_of_mem (mem_of_getElem? a)) p (Option.filter_eq_some_iff.1 b).1
  have fq {x x'} (c : U.word x) {z} (h : devB G w p r.q x = some z) : (devB G w p r.q x').map (·.1) = some z.1 := by
    have D := (i.drew m0 c h).1.1; obtain ⟨-, s, e, -⟩ := id D; have := B.free (co := x') D e
    simp only [devB, Option.mem_def.1 e, Option.bind_some, Option.ite_none_right_eq_some] at h ⊢; rw [if_pos h.1]; obtain ⟨u, f, g⟩ := Option.bind_eq_some_iff.1 this
    rw [show L.prog.dev s r.q x' = some u from f]; show Option.map _ (Option.map _ (N.read u.1)) = _; rw [g]; rfl
  have e0 : w0 = w := if_pos (beq_iff_eq.2 (by
    cases h : devB G w p r.q co with
    | some z => exact (fq c h).trans (fq c h).symm
    | none => cases h' : devB G w p r.q N.gen with | none => simp only [d, h] | some z => have := fq (x' := co) c0 h'; simp [h] at this))
  suffices w1 = w2 from fun g m => by rw [show _ = w2.alarm from congrArg World.alarm this] at m; unfold w2 World.ring at m; rw [e0] at m; split at m; exact .inl m; exact (mem_cons.1 m).symm
  have i : WInv U G w2 := ((Fr.st (U := U) (E := G) (fr0 (w := w)).ring.ring) (by simpa only [RQ, ring_eq] using rq)).2.1 i
  have ew : w2 = { w with alarm := w2.alarm } := by unfold w2; rw [e0]; unfold World.ring; split <;> rfl
  refine if_pos ?_; cases hy : y with | none => rfl | some z => ?_
  obtain ⟨g, ap⟩ := Option.filter_eq_some_iff.1 hy; have ap : approves G w2 p r.id z.1 = true := by rw [ew]; exact (Bool.and_eq_true_iff.1 ap).2
  obtain ⟨D, -⟩ := i.drew (y := z) m0 c (by rw [ew]; exact g); obtain ⟨-, s, e, -⟩ := id D.1
  have es : sd = s := by simp [sd, Option.mem_def.1 e]
  obtain ⟨sc, z⟩ := z; simp only [es, Option.all_some]
  cases sc with
  | one j a => have := B.kind (g := r.q.1) (x := r.q.2) D; revert this; cases r.q.2 <;> simp only [false_imp_iff]; rintro ⟨rfl, h⟩; exact beq_iff_eq.2 (h s e)
  | addr a f t l =>
    simp only [approves, Bool.and_eq_true] at ap; have ap := ap.2; split at ap; rotate_left; cases ap
    rename_i ac; obtain ⟨k, mk, rfl⟩ := named_acc ap; obtain ⟨x, kx, ex⟩ := keyOf_some A i mk; have := B.addr D (i.hon mk) (A.src D rfl (named_inv ap)).symm
    simp [ac, Act.src, kx, ex, this]
  | enrol l a t n =>
    obtain ⟨Q, q, v, -⟩ := A.many D; have ys : Yes G p (.enrol l a t n) := by revert ap; simp [approves, Yes, and_assoc]; grind
    simp only [q, Option.any_some, Bool.and_eq_true, beq_iff_eq, all_eq_true, Bool.or_eq_true, bne_iff_ne]
    exact ⟨v, fun u _ x m => Decidable.or_iff_not_imp_left.2 fun n => let ⟨k, a, b, h⟩ := i.join_key A m; a.trans (congrArg _ (A.avk h (.many D ys q) (b.trans ((Decidable.not_not.1 n).trans v.symm))))⟩
  | _ => rfl
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.answer_mute
