import FeeChannel.LightReader
/-! The light reader against servers on ANY blocks: only rows below the true height tr are rows of the chain. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.LightReaderBox.Sys
open List
variable {I R : Type} [DecidableEq I] (Y : Sys I R I) (ask : Nat → I → Option (Option R)) (up st lo : I → Nat) (cov : I → R → Prop) (tr h tip : Nat)
  (base : List I) (bs : List R)
/-- the reader tests that a hit lies above the birth; on the chain a fact of the record is hit once -/
structure Neat : Prop where
  key : ∀ x, Y.key x = x
  born : ∀ x b, ∀ y ∈ Y.next x b, Y.t y = Y.ht b
  ord : ∀ x b, Y.files x b = true → Y.t x < Y.ht b
  once : ∀ x, Y.Rec base bs x → ∀ b ∈ bs, ∀ b' ∈ bs, Y.hit x b = true → Y.hit x b' = true → b = b'
/-- a row served passes the tests and, below tr, reads as a row of the chain; a covered hit is not denied -/
structure BoxT : Prop where
  row : ∀ f x b, ask f x = some (some b) → Y.ht b / Y.E = f ∧ Y.files x b = true ∧ lo x ≤ Y.ht b ∧
    (Y.ht b < tr → ∃ c ∈ bs, Y.ht c = Y.ht b ∧ Y.files x c = true ∧ Y.next x c = Y.next x b)
  all : ∀ x r, Y.Rec base bs x → ∀ b ∈ bs, ask (Y.ht b / Y.E) x = some r → lo x ≤ Y.ht b → cov x b → Y.hit x b = true → ∃ b' ∈ r, Y.ht b' < tr
  low : ∀ x b, ∀ y ∈ Y.next x b, lo y ≤ lo x
  cov : ∀ x b, cov x b → Y.ht b < tr ∧ (lo x ≤ Y.ht b → Y.ht b / Y.E < up x)
structure GoodT (S : List I) (d : List (Nat × I)) : Prop where
  rc : ∀ x ∈ S, Y.t x < tr → Y.Rec base bs x
  tru : ∀ m ∈ d, m.1 < tr → ∃ b ∈ bs, Y.ht b = m.1 ∧ Y.hit m.2 b = true ∧ Y.next m.2 b ⊆ S
  all : ∀ x ∈ S, ∀ b ∈ bs, cov x b → Y.hit x b = true → (Y.ht b, x) ∈ d
variable {Y ask up st lo cov tr h tip base bs} {S : List I} {d : List (Nat × I)}
theorem GoodT.mono {cov'} (g : Y.GoodT cov tr base bs S d) (l : ∀ x, ∀ b ∈ bs, cov' x b → cov x b) : Y.GoodT cov' tr base bs S d :=
  ⟨g.rc, g.tru, fun x m b u v => g.all x m b u (l x b u v)⟩
variable (T : Y.Neat base bs)
include T
theorem Neat.hit {x b} (u : Y.hit x b = true) : Y.files x b = true := T.key x ▸ hit_files u
theorem GoodT.cut {a : Adv I} {tr'} (g : Y.GoodT cov tr base bs a.S a.dead) (l : min tr' h ≤ tr) :
    Y.GoodT (fun x b => cov x b ∧ Y.ht b < h) tr' base bs (Y.cut h a).S (Y.cut h a).dead := by
  refine ⟨fun x u v => ?_, fun m u v => ?_, fun x u b mb l k => ?_⟩ <;> simp only [Sys.cut, mem_filter, decide_eq_true_eq] at *
  · exact g.rc x u.1 (by omega)
  · obtain ⟨b, mb, k, f, n⟩ := g.tru m u.1 (by omega)
    exact ⟨b, mb, k, f, fun y v => mem_filter.2 ⟨n v, decide_eq_true (T.born _ _ _ v ▸ k ▸ u.2)⟩⟩
  · exact ⟨g.all x u.1 b mb l.1 k, l.2⟩
theorem GoodT.step (g : Y.GoodT cov tr base bs S d) {x b} (m : x ∈ S) (mb : b ∈ bs) (l : cov x b) (lt : Y.ht b < tr) (u : Y.hit x b = true) : Y.next x b ⊆ S := by
  obtain ⟨b', mb', _, u', n⟩ := g.tru _ (g.all x m b mb l u) lt
  cases T.once x (g.rc x m (Nat.lt_trans (T.ord _ _ (T.hit u)) lt)) b mb b' mb' u u'; exact n
theorem round_mem {todo hs} (e0 : Y.round ask up todo = some hs) : (∀ y ∈ hs, ∃ l f, (y.1, l) ∈ todo ∧ Y.lim y.1 f = true ∧ ask f y.1 = some (some y.2)) ∧
    ∀ x ∈ todo, ∀ f ∈ Y.asks up x, ∃ r, ask f x.1 = some r ∧ ∀ b ∈ r, Y.files x.1 b = true → (x.1, b) ∈ hs := by
  obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  simp only [T.key] at e
  simp only [mem_filter, decide_eq_true_eq, mem_filterMap, id, exists_eq_right, (mapM_mem e).2, mem_flatMap, mem_map, Option.map_eq_some_iff]
  refine ⟨?_, fun x m f mf => ?_⟩
  · rintro _ ⟨⟨_, ⟨x, m, f, mf, rfl⟩, _, a, b, rfl, rfl⟩, _⟩
    exact ⟨_, f, m, (Bool.and_eq_true_iff.1 (mem_filter.1 mf).2).2, a⟩
  · have := mapM_all.1 (Option.isSome_of_eq_some e) (x.1, _) (mem_flatMap.2 ⟨x, m, mem_map_of_mem mf⟩)
    obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this)
    exact ⟨a, ea, fun b u v => ⟨⟨_, ⟨x, m, _, mf, rfl⟩, _, ea, b, u, rfl⟩, T.ord _ _ v⟩⟩
/-- a session with no void answer ends, on any rows below the tip -/
theorem loop_ends (k : ∀ f x, ∃ r, ask f x = some r ∧ ∀ b ∈ r, Y.files x b = true ∧ Y.ht b < tip) {n todo} (w : ∀ x ∈ todo, tip ≤ Y.t x.1 + n) :
    (Y.loop ask up h (n + 1) S todo d).isSome = true := by
  induction n generalizing S todo d <;> cases todo
  any_goals rfl
  all_goals
    rename_i x0 l
    rw [loop]; rotate_left; nofun
    generalize x0 :: l = todo at *
    obtain ⟨hs, e⟩ := Option.isSome_iff_exists.1 (show (Y.round ask up todo).isSome = true by
      rw [round, Option.isSome_map]; exact mapM_all.2 fun y _ => Option.isSome_map.trans (let ⟨_, e, _⟩ := k _ _; Option.isSome_of_eq_some e))
    rw [e, Option.bind_some]
    have nw : ∀ y ∈ ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups, ∃ x ∈ todo, Y.t x.1 < Y.t y ∧ Y.t y < tip := fun y m => by
      obtain ⟨u, a, b⟩ := mem_flatMap.1 (mem_filter.1 (mem_eraseDups.1 m)).1
      obtain ⟨_, f, c, _, v⟩ := (round_mem T e).1 u a
      obtain ⟨_, v', t⟩ := k f u.1
      cases v.symm.trans v'
      exact ⟨_, c, T.born _ _ _ b ▸ (t _ rfl).imp_left (T.ord _ _)⟩
    generalize ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups = new at nw
  · cases (eq_nil_iff_forall_not_mem.2 fun y m => by obtain ⟨x, a, b⟩ := nw y m; have := w x a; omega : new = []); rfl
  · rename_i ih; exact ih (forall_mem_map.2 fun y m => by obtain ⟨x, a, b⟩ := nw y m; have := w x a; dsimp only; omega)
variable (B : Y.BoxT ask up lo cov tr base bs)
include B
theorem loop_any {n todo a} (s : ∀ x ∈ todo, x.1 ∈ S) (g : Y.GoodT (fun x b => cov x b ∧ ¬ ∃ l ≤ Y.ht b, lo x ≤ l ∧ (x, l) ∈ todo) tr base bs S d)
    (e : Y.loop ask up h n S todo d = some a) :
    a.h = h ∧ (S ⊆ a.S ∧ d ⊆ a.dead ∧ ∀ x ∈ a.S, x ∈ S ∨ lo x ≤ Y.t x) ∧ Y.GoodT cov tr base bs a.S a.dead := by
  induction n generalizing S todo d <;> cases todo
  case zero.cons => cases e
  case succ.cons n ih x0 l =>
    rw [loop] at e; rotate_left; nofun
    generalize x0 :: l = todo at *
    obtain ⟨hs, e0, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨p1, p2⟩ := round_mem T e0
    have p1 : ∀ y ∈ hs, y.1 ∈ S ∧ Y.files y.1 y.2 = true ∧ lo y.1 ≤ Y.ht y.2 ∧ (Y.ht y.2 < tr → ∃ c ∈ bs, Y.ht c = Y.ht y.2 ∧ Y.hit y.1 c = true ∧ Y.next y.1 c = Y.next y.1 y.2) :=
      fun y m => let ⟨_, _, a, b, c⟩ := p1 y m; let ⟨u, v, w, z⟩ := B.row _ _ _ c
        ⟨s _ a, v, w, fun l => let ⟨c, z1, z2, z3, z4⟩ := z l; ⟨c, z1, z2, Bool.and_eq_true_iff.2 ⟨z2 ▸ u ▸ b, (T.key y.1).symm ▸ z3⟩, z4⟩⟩
    have nw {y} : y ∈ ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups ↔ (∃ u ∈ hs, y ∈ Y.next u.1 u.2) ∧ y ∉ S := by simp [mem_eraseDups, -Prod.exists]
    dsimp only at e
    generalize ((hs.flatMap fun y => Y.next y.1 y.2).filter (!S.contains ·)).eraseDups = new at nw e
    refine (ih (forall_mem_map.2 fun _ => mem_append_right _) ⟨forall_mem_append.2 ⟨g.rc, fun y m l => ?_⟩, forall_mem_append.2
      ⟨fun m u l => let ⟨b, v1, v2, v3, v4⟩ := g.tru m u l; ⟨b, v1, v2, v3, fun _ k => mem_append_left _ (v4 k)⟩, forall_mem_map.2 fun y m l => let ⟨c, z1, z2, z3, z4⟩ := (p1 y m).2.2.2 l
        ⟨c, z1, z2, z3, fun z v => mem_append.2 ((Decidable.em _).imp_right fun n => nw.2 ⟨⟨_, m, z4 ▸ v⟩, n⟩)⟩⟩,
      forall_mem_append.2 ⟨fun x m b mb l u => mem_append.2 (Classical.or_iff_not_imp_left.2 fun n => ?_), fun y m b mb l u => (l.2 ?_).elim⟩⟩ e).imp_right
      (·.imp_left fun ⟨k1, k2, k3⟩ => ⟨(append_subset.1 k1).1, (append_subset.1 k2).1, fun x m => (k3 x m).elim (fun m => (mem_append.1 m).imp_right fun m =>
        let ⟨⟨v, a, e⟩, _⟩ := nw.1 m; T.born _ _ _ e ▸ Nat.le_trans (B.low _ _ _ e) (p1 v a).2.2.1) .inr⟩)
    · obtain ⟨⟨u, a, b⟩, _⟩ := nw.1 m; obtain ⟨c1, c2, _, c4⟩ := p1 u a
      rw [T.born _ _ _ b] at l
      obtain ⟨c, z1, _, z3, z4⟩ := c4 l
      exact .next (g.rc _ c1 (Nat.lt_trans (T.ord _ _ c2) l)) z1 z3 (z4 ▸ b)
    · obtain ⟨k, k1, k2, k3⟩ := Classical.not_not.1 fun v => n (g.all x m b mb ⟨l.1, v⟩ u)
      obtain ⟨c1, c2⟩ := B.cov x b l.1
      have rx := g.rc x m (Nat.lt_trans (T.ord _ _ (T.hit u)) c1)
      obtain ⟨r, er, t⟩ := p2 _ k3 _ (mem_filter.2 ⟨mem_range.2 (c2 (Nat.le_trans k2 k1)), Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.div_le_div_right k1), (Bool.and_eq_true_iff.1 u).1⟩⟩)
      obtain ⟨b', v, lt⟩ := B.all x r rx b mb er (Nat.le_trans k2 k1) l.1 u
      have t := t b' v (B.row _ _ _ (er.trans (congrArg some v))).2.1
      obtain ⟨c, z1, z2, z3, _⟩ := (p1 _ t).2.2.2 lt
      cases T.once x rx b mb c z1 u z3; exact mem_map.2 ⟨_, t, by rw [z2]⟩
    · obtain ⟨⟨v, a, e⟩, _⟩ := nw.1 m
      exact ⟨_, Nat.le_of_lt (T.ord _ _ (T.hit u)), T.born _ _ _ e ▸ Nat.le_trans (B.low _ _ _ e) (p1 v a).2.2.1, mem_map_of_mem m⟩
  all_goals rw [loop] at e; cases e; exact ⟨rfl, ⟨Subset.refl _, Subset.refl _, fun _ => .inl⟩, g.mono fun _ _ _ u => ⟨u, nofun⟩⟩
/-- a session keeps advice good below tr, holds what the lists gave and marks every covered hit -/
theorem sync_any {a a' : Adv I} {new} (g : Y.GoodT (fun x b => cov x b ∧ Y.ht b < st x) tr base bs a.S a.dead) (e : ∀ x ∈ new, (Y.t x < tr → x ∈ base) ∧ lo x ≤ Y.t x)
    (l0 : ∀ x, lo x ≤ st x) (k : Y.sync ask up st h tip a new false = some a') :
    a'.h = h ∧ (a.S ++ new ⊆ a'.S ∧ a.dead ⊆ a'.dead ∧ ∀ x ∈ a'.S, x ∈ a.S ∨ lo x ≤ Y.t x) ∧ Y.GoodT cov tr base bs a'.S a'.dead := by
  refine (loop_any T B (forall_mem_append.2 ⟨forall_mem_map.2 fun _ m => mem_append_left _ (mem_filter.1 m).1, forall_mem_map.2 fun _ => mem_append_right _⟩)
    ⟨forall_mem_append.2 ⟨g.rc, fun x m l => .base ((e x (mem_filter.1 m).1).1 l)⟩,
      fun m u l => let ⟨b, v1, v2, v3, v4⟩ := g.tru m u l; ⟨b, v1, v2, v3, fun _ k => mem_append_left _ (v4 k)⟩,
      forall_mem_append.2 ⟨fun x m b mb l u => g.all x m b mb ⟨l.1, Nat.lt_of_not_le fun n => l.2 ⟨_, Nat.max_le.2 ⟨Nat.le_of_lt (T.ord _ _ (T.hit u)), n⟩,
        Nat.le_trans (l0 x) (Nat.le_max_right ..), mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨m, ?_⟩))⟩⟩ u,
      fun x m b mb l u => (l.2 ⟨_, Nat.le_of_lt (T.ord _ _ (T.hit u)), (e x (mem_filter.1 m).1).2, mem_append_right _ (mem_map_of_mem m)⟩).elim⟩⟩ k).imp_right
    (·.imp_left fun ⟨k1, k2, k3⟩ => ⟨fun x m => k1 (mem_append.2 ((Decidable.em _).imp_right fun n => mem_filter.2 ⟨(mem_append.1 m).resolve_left n, by simpa using n⟩)), k2,
      fun x m => (k3 x m).elim (fun m => (mem_append.1 m).imp_right fun m => (e x (mem_filter.1 m).1).2) .inr⟩)
  simp only [Bool.not_eq_true', any_eq_false, beq_iff_eq, Bool.and_eq_true, Bool.false_or, decide_eq_true_eq]
  rintro d md ⟨rfl, lt⟩
  have c1 := (B.cov _ b l.1).1
  obtain ⟨b', mb', e1, f, _⟩ := g.tru d md (by omega)
  cases T.once _ (g.rc _ m (Nat.lt_trans (T.ord _ _ (T.hit u)) c1)) b mb b' mb' u f; omega
end LedgerRules.LightReaderBox.Sys
#print axioms LedgerRules.LightReaderBox.Sys.sync_any
#print axioms LedgerRules.LightReaderBox.Sys.loop_ends
