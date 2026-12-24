import WalletProgram.WorldInvariants
/-! LOSS, for any program, from the laws of node and device. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w : World P} (L : LawL U E)
theorem nodup_le {α} [DecidableEq α] : ∀ {a b : List α}, a.Nodup → a ⊆ b → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: a, b, n, s => by
    have m := s mem_cons_self; have := length_pos_of_mem m; have n := nodup_cons.1 n
    have := nodup_le (b := b.erase x) n.2 fun y u => (mem_erase_of_ne fun e : y = x => n.1 (e ▸ u)).2 (s (mem_cons_of_mem _ u)); rw [length_erase_of_mem m] at this; simp; omega
include L in
/-- the name that the user read is the account that the pages show -/
theorem LawL.src {p q s y a b} : ∀ {l}, Drew U E p q s y → s.acct = some (a, l) → Named E p b l → a = b
  | (true, _), d, e, ⟨_, _, x, j, z, rfl⟩ => (L.lab1 d e j x).trans z | (false, _), d, e, z => (L.labN d e).trans z.symm
include L in
theorem WInv.pay (i : WInv U E w) {r y} (m : r ∈ w.recs) (e : r.ans = some (some y)) : ∃ p s, r.who = some p ∧ r.scr = some s ∧ Drew U E p r.q s y ∧ ∀ z n, s = .pay z n → n = 0 ∧ ∃ x ∈ w.pay r.id, z.fits x = true :=
  let ⟨p, s, a, b, d, _, _, f⟩ := i.rc _ (mem_map_of_mem m) y e
  ⟨p, s, a, b, d, fun z n u => (f z n u).imp_right fun ⟨x, k, j, l, t, n⟩ => ⟨x, k, by rwa [← L.src (a := z.src) d (by simp [u, Scr.acct, Option.mem_def.1 t]) n] at j⟩⟩
theorem hon_bad : ∀ l : List (Option Nat), l.length = (l.filterMap id).length + l.count none | [] => rfl | a :: l => by have := hon_bad l; cases a <;> simp [count_cons] <;> omega
/-- the holders of an account own places; the other places are too few -/
theorem WInv.acc (i : WInv U E w) (f : E.wf = true) {k} (m : k ∈ accs E w) : k.2.1.Nodup ∧ (∀ p ∈ k.2.1, ∃ j, L.Own p k.1 j) ∧ 0 < k.2.2 ∧ k.2.2 + L.n k.1 = L.t k.1 + k.2.1.length := by
  have hk := i.hon m
  rcases accs_inv m with ⟨p, sd, j, a, b, rfl⟩ | ⟨g, mg, b, e⟩
  · obtain ⟨x, y, z⟩ := L.one a b; exact ⟨by simp, fun _ u => by rw [mem_singleton.1 u]; exact ⟨0, z⟩, Nat.one_pos, by simp [x, y]⟩
  simp only [Env.wf, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at f; have wg := f.2 g mg
  obtain ⟨p, mp, a, c, al⟩ := key_inv b
  have one {p x} (u : x ∈ w.joined p g.label) (e : N.avk k.1 = x.1) : L.t k.1 = g.t ∧ L.n k.1 = g.mem.length ∧ ∃ j, L.Own p k.1 j := by
    obtain ⟨q, t, n, y, d, ys, -⟩ := i.joined u; obtain ⟨R, r, v, x1, x2, o⟩ := L.many d; rw [L.avk hk (.many d ys r) (e.trans v.symm)]
    obtain ⟨g', mg', l, -, rfl, rfl⟩ := ys; cases nodup_inj (by grind) _ mg' _ mg l; exact ⟨x1, x2, o⟩
  have av : N.avk k.1 = a := by
    obtain ⟨q, t, n, y, d, -, z⟩ := i.joined c; obtain ⟨R, r, v, -⟩ := L.many d; rw [r] at z; exact (congrArg _ (Option.some.inj z)).trans v
  have := one c av; have := hon_bad g.mem; rw [e]
  exact ⟨by grind, fun p u => let ⟨_, x, y⟩ := al p u; (one x (av.trans y.symm)).2.2, by grind, by simp only [Grp.hon, Grp.bad] at *; omega⟩
/-- QUO: t signed places under the box take the account's honest presses -/
theorem WInv.quo (i : WInv U E w) (f : E.wf = true) {k x} (m : k ∈ accs E w) {J : List Nat} (n : J.Nodup) (t : L.t k.1 ≤ J.length)
    (h : ∀ j ∈ J, j < L.n k.1 ∧ ∃ vk g, sigOk E w [(vk, g)] = true ∧ L.At k.1 j vk ∧ L.Msg k.1 g x) :
    k.2.2 ≤ k.2.1.countP fun p => (w.pressed x).any fun z => z.1.who == some p && z.2.src == N.avk k.1 := by
  obtain ⟨nd, ow, -, e⟩ := i.acc L f m; have hk := i.hon m
  obtain ⟨pl, ow⟩ : ∃ pl : Nat → Nat, ∀ p ∈ k.2.1, L.Own p k.1 (pl p) := Classical.axiomOfChoice (r := fun p j => p ∈ k.2.1 → L.Own p k.1 j) fun p => if u : p ∈ k.2.1 then (ow p u).imp fun _ a _ => a else ⟨0, (absurd · u)⟩
  have c : ((k.2.1.filter (pl · ∉ J)).map pl ++ J).length ≤ (range (L.n k.1)).length := by
    refine nodup_le (nodup_append.2 ⟨?_, n, ?_⟩) fun j u => mem_range.2 ((mem_append.1 u).elim (fun u => ?_) (h j · |>.1))
    · exact pairwise_map.2 ((nd.filter _).imp_of_mem fun a b ne z => ne ((L.own hk (ow _ (mem_filter.1 a).1)).2.1 (z ▸ ow _ (mem_filter.1 b).1)))
    · intro a u b v z; obtain ⟨p, y, rfl⟩ := mem_map.1 u; exact of_decide_eq_true (mem_filter.1 y).2 (z ▸ v)
    · obtain ⟨p, y, rfl⟩ := mem_map.1 u; exact (L.own (p' := p) hk (ow _ (mem_filter.1 y).1)).1
  have := length_eq_countP_add_countP (fun p => pl p ∈ J) (l := k.2.1); simp only [length_append, length_map, length_range, ← countP_eq_length_filter, decide_eq_true_eq] at c this
  refine Nat.le_trans (by omega : _ ≤ countP (pl · ∈ J) k.2.1) (countP_mono_left fun p u v => ?_)
  obtain ⟨-, vk, g, s, a, b⟩ := h _ (of_decide_eq_true v); obtain ⟨sd, ms, z⟩ := (L.own (p' := p) hk (ow p u)).2.2 vk a
  simp only [sigOk, all_cons, all_nil, Bool.and_true, Bool.or_eq_true, all_eq_true, contains_iff_mem, World.issued, mem_flatMap] at s
  obtain ⟨r, mr, y⟩ := s.resolve_right fun s => by simpa [z] using s sd ms
  rcases an : r.ans with _ | _ | an' <;> simp only [an, Option.join, Option.bind, id, Option.map, Option.getD, not_mem_nil] at y
  obtain ⟨p', sc, o, o', d, q⟩ := i.pay L mr an; obtain ⟨o2, ab, z', n', rfl, sr⟩ := L.sig d y hk (ow p u) a b
  cases (L.own hk o2).2.1 (ow p u); obtain ⟨-, x', px, ft⟩ := q _ _ rfl
  refine any_eq_true.2 ⟨(r, x'), mem_filterMap.2 ⟨r, mr, by simp [Rec.yes, Rec.pay, an, o', ab, Option.mem_def.1 px]⟩, ?_⟩
  simp only [Pay.fits, Bool.and_eq_true, beq_iff_eq] at ft ⊢; exact ⟨o, ft.1.1.1.1.1 ▸ sr⟩
theorem sum_perm {a b : List Int} (p : a.Perm b) : a.sum = b.sum := by induction p <;> simp_all <;> omega
include L
theorem loss_ok (p : Play U E w) (f : E.wf = true) {c b t s k y} (mc : c ∈ w.chains) (u : U.blk c b t) (o : N.ok c b t = some s) (g : sigOk E w s = true)
    (m : k ∈ accs E w) (my : y ∈ walk k.1 0 c b) : lossOk w c b k y = true := by
  have i := p.winv f; have hk := i.hon m; simp only [lossOk, Bool.and_eq_true, Bool.or_eq_true, all_eq_true, decide_eq_true_eq]
  refine ⟨Decidable.or_iff_not_imp_right.2 fun ne => ?_, fun z mz => ?_⟩
  · obtain ⟨e, me⟩ := exists_mem_of_ne_nil _ (mt isEmpty_iff.2 ne); obtain ⟨me, h⟩ := mem_filter.1 me; obtain ⟨e, me', rfl⟩ := mem_map.1 me
    obtain ⟨c1, J, n, l, a⟩ := L.node (i.ch c mc) u o hk my me' h; rw [if_pos (by simp [c1])]
    exact i.quo L f m n l fun j v => (a j v).imp_right fun ⟨vk, x, q, r⟩ => ⟨vk, x, by simpa [sigOk] using all_eq_true.1 g _ q, r⟩
  · split at mz; rotate_left; cases mz
    rename_i c1; obtain ⟨r, mr, e⟩ := mem_filterMap.1 mz; rw [Option.ite_none_right_eq_some] at e; obtain ⟨e, e'⟩ := e; obtain ⟨x, px, rfl⟩ := Option.map_eq_some_iff.1 e'
    simp only [Rec.yes, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, Option.isSome_iff_exists] at e c1; obtain ⟨⟨⟨_, an, a, rfl⟩, v, pv⟩, ab⟩ := e
    obtain ⟨p', sc, -, o', d, q⟩ := i.pay L mr an; have tl : r.till = v.till := by simp [Rec.till, pv]
    rw [Rec.pay, o'] at pv; split at pv <;> cases pv; rename_i e; cases e; obtain ⟨rfl, x', px', ft⟩ := q _ _ rfl; cases px.symm.trans px'
    unfold World.pay at px; split at px <;> cases px; rename_i ac; obtain ⟨k0, h0, e0⟩ := (i.ac _ (mem_of_getElem? ac)).1 _ rfl
    have ft' := ft; simp only [Pay.fits, Bool.and_eq_true, beq_iff_eq, isPerm_iff, decide_eq_true_eq] at ft'; obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, -⟩, f5⟩ := ft'
    obtain ⟨a1, a2, a3, a4⟩ := L.page (p.acts _ _ ac) ft ((i.ac _ (mem_of_getElem? ac)).2 _ _ _ _ rfl) ⟨⟨t, s, u, o⟩, i.ch c mc⟩ hk h0 my d (f1.trans e0.symm) ab c1
    have pd := f2.filter fun t => t.2.1 != 0 && x.strs.any fun s => N.fpOf s == t.1 && N.owns k.1 s
    refine ⟨⟨⟨all_eq_true.2 fun j mj => pd.count_eq j ▸ all_eq_true.1 a1 j (pd.symm.subset mj), Decidable.or_iff_not_imp_left.2 fun ne => ?_⟩, tl ▸ a3⟩, by simp [a4, f3]⟩
    have a5 := a2 (f1.trans (by simpa using ne)); have s1 := sum_perm (pd.map fun t => (t.2.1 : Int)); have s2 := sum_perm (f2.map fun t => (t.2.1 : Int))
    have := pd.length_eq; refine ⟨by simp only [Pay.cost] at *; omega, ?_⟩
    cases e : x.total <;> simp [e] at f5 ⊢; exact a5.2.2 _ f5
theorem loss (f : E.wf = true) (p : Play U E w) : .loss ∉ w.alarm := by
  induction p with
  | nil => nofun
  | @cons w _ _ p s h i =>
    have q := (Play.cons p s h).rq; obtain ⟨u, _, m, rfl⟩ := step_inv s; have z := (Fr.st (E := E) (fr0).ring) q; refine mt z.2.2 ?_
    rcases st_move h.co m with a | ⟨_, b, t, c, sg, rfl, a, o, g, rfl⟩; exact mt (a z.1).2.2 i
    exact fun x => (mine_eq.2.2.2 x).elim i (· fun _ m _ => loss_ok L p f (mem_of_find?_eq_some a) (h.blk _ _ _ rfl c a) o g m)
omit L
theorem meets_loss {calls} (b : ∀ E ms w, E.wf → ms.length < 2 ^ 32 → run E ms = some w → w.now < 2 ^ 32 → ¬N.clash (calls E ms) → Nonempty (LawL (P := P) (.of E ms) E)) : Meets P calls .loss :=
  meets_of (Law := fun E U => Nonempty (LawL U E)) (fun _ _ _ f ⟨L⟩ => loss L f) b
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.meets_loss
