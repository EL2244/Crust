import WalletGames.GameRings
import HostLayer.ShellParts
/-! The games' credit, read on a flat list of txs. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {X : Type}
theorem _root_.Eq.sub' {α} {a b : List α} (e : a = b) : a ⊆ b := e ▸ Subset.refl _
abbrev Ev (N : Net) := Chain N × N.Blk × N.Tx
/-- newest first -/
def evs : Chain N → List (Ev N) | [] => [] | b :: c => ((N.txs b).map (c, b, ·)).reverse ++ evs c
def box (k : N.Key) : List (Ev N) → Box N | [] => [] | a :: l => grow k a.1 a.2.1 (box k l) a.2.2
/-- the birthday is below all that the key ever got -/
def Born (k : N.Key) (born : Nat) (c : Chain N) : Prop := ∀ a ∈ evs c, a.1.length < born → N.made k a.1 a.2.1 a.2.2 = []
theorem box_app {k c b l} : ∀ t : List N.Tx, box k ((t.map (c, b, ·)).reverse ++ l) = t.foldl (grow k c b) (box k l)
  | [] => rfl | x :: t => by rw [map_cons, reverse_cons, append_assoc, box_app t]; rfl
theorem box_born {k e} : ∀ {l : List (Ev N)}, e ∈ box k l → ∃ a ∈ l, e.2 = a.1.length + 1 ∧ e.1 ∈ N.made k a.1 a.2.1 a.2.2
  | [], h => nomatch h
  | a :: l, h => (mem_append.1 h).elim (fun h => let ⟨x, u, v⟩ := box_born (mem_filter.1 h).1; ⟨x, .tail _ u, v⟩) fun h => by
    obtain ⟨_, u, rfl⟩ := mem_map.1 h; exact ⟨a, .head _, rfl, (mem_filter.1 u).1⟩
theorem credit0 {k} : ∀ c : Chain N, credit k 0 c = box k (evs c)
  | [] => rfl | b :: c => by rw [credit, credit0 c, evs, ← box_app, filter_eq_self.2 fun e m => by obtain ⟨_, -, z, -⟩ := box_born m; simp [z]]
theorem Born.tail {k born b} {c : Chain N} (h : Born k born (b :: c)) : Born k born c := fun a m => h a (mem_append_right _ m)
theorem Born.eq {k born} : ∀ {c : Chain N}, Born k born c → credit k born c = credit k 0 c ∧ spentBy k born c = spentBy k 0 c
  | [], _ => ⟨rfl, rfl⟩
  | b :: c, h => by
    obtain ⟨x, y⟩ := h.tail.eq; refine ⟨?_, by simp only [spentBy, spentIn, walk, x, y]⟩
    rw [credit0, credit, x, credit0, ← box_app]; refine filter_eq_self.2 fun e m => ?_
    obtain ⟨a, u, z, v⟩ := box_born m
    have : ¬a.1.length < born := fun w => by simp [h a u w] at v
    simp; omega
theorem walk_mem {k c b l y} : ∀ {t : List N.Tx}, y ∈ t.zip (t.scanl (grow k c b) (box k l)) ↔ ∃ u v, t = u ++ y.1 :: v ∧ y.2 = box k ((u.map (c, b, ·)).reverse ++ l)
  | [] => by simp
  | x :: t => by
    rw [scanl_cons, zip_cons_cons, mem_cons, show grow k c b (box k l) x = box k ((c, b, x) :: l) from rfl, walk_mem]
    refine ⟨?_, fun ⟨u, v, e, f⟩ => ?_⟩
    · rintro (rfl | ⟨u, v, rfl, f⟩); exact ⟨[], t, rfl, rfl⟩; exact ⟨x :: u, v, rfl, by simpa using f⟩
    · cases u <;> cases e; exact .inl (Prod.ext rfl f); exact .inr ⟨_, v, rfl, by simpa using f⟩
theorem spent_mem {k x} : ∀ {c : Chain N}, x ∈ spentBy k 0 c ↔ ∃ a l, a :: l <:+ evs c ∧ N.txid a.2.2 = x ∧ ∃ e ∈ box k l, N.hit k a.1 a.2.1 a.2.2 e.1 = true
  | [] => by simp [spentBy, evs]
  | b :: c => by
    simp only [spentBy, spentIn, walk, mem_append, mem_map, mem_filter, credit0, walk_mem, spent_mem (c := c), any_eq_true, evs]
    refine ⟨?_, fun ⟨a, l, ⟨p, s⟩, e, f⟩ => ?_⟩
    · rintro (⟨y, ⟨⟨u, v, e, f⟩, g⟩, rfl⟩ | ⟨a, l, s, f⟩)
      · exact ⟨(c, b, y.1), _, ⟨(v.map (c, b, ·)).reverse, by simp [e]⟩, rfl, f ▸ g⟩
      · exact ⟨a, l, s.trans (suffix_append ..), f⟩
    · rcases append_eq_append_iff.1 s with ⟨_ | ⟨z, w⟩, s1, s2⟩ | ⟨w, -, s2⟩
      · exact .inr ⟨a, l, ⟨[], s2⟩, e, f⟩
      · cases s2; obtain ⟨u, v, t, u1, v1⟩ := map_eq_append_iff.1 ((reverse_eq_iff.1 s1).trans (show _ = w.reverse ++ a :: p.reverse by simp))
        obtain ⟨y, v, rfl, rfl, -⟩ := map_eq_cons_iff.1 v1
        exact .inl ⟨(y, _), ⟨⟨u, v, t, rfl⟩, by rw [u1, reverse_reverse]; exact f⟩, e⟩
      · exact .inr ⟨a, l, ⟨w, s2.symm⟩, e, f⟩
variable (f : Ev N → List (Item N.I × X)) (hx : Ev N → X → Bool)
def fnd : List (Ev N) → List (Item N.I × X) | [] => [] | a :: l => fnd l ++ f a
/-- names apart; nothing is hit at or before its birth, or twice -/
structure Tidy (L : List (Ev N)) : Prop where
  nd : ((fnd f L).map (·.1.id)).Nodup
  late : ∀ {a l}, a :: l <:+ L → ∀ x ∈ f a, ∀ u ∈ a :: l, hx u x.2 = false
  once : ∀ {a l}, a :: l <:+ L → ∀ x ∈ fnd f l, hx a x.2 = true → ∀ u ∈ l, hx u x.2 = false
structure Tie (k : N.Key) (L : List (Ev N)) : Prop where
  md : ∀ a ∈ L, N.made k a.1 a.2.1 a.2.2 = (f a).map (·.1)
  hit : ∀ {a l}, a :: l <:+ L → ∀ x ∈ fnd f l, N.hit k a.1 a.2.1 a.2.2 x.1 = hx a x.2
variable {f hx}
theorem mem_fnd {x} : ∀ {l}, x ∈ fnd f l ↔ ∃ a ∈ l, x ∈ f a
  | [] => by simp [fnd] | a :: l => by simp only [fnd, mem_append, mem_fnd (l := l), mem_cons, exists_eq_or_imp]; grind
theorem Tidy.tail {a l} (h : Tidy f hx (a :: l)) : Tidy f hx l :=
  ⟨((sublist_append_left ..).map _).nodup h.nd, fun s => h.late (s.trans (suffix_cons ..)), fun s => h.once (s.trans (suffix_cons ..))⟩
theorem Tidy.suf : ∀ {L l}, Tidy f hx L → l <:+ L → Tidy f hx l
  | [], _, h, s => suffix_nil.1 s ▸ h | _ :: _, _, h, s => (suffix_cons_iff.1 s).elim (· ▸ h) h.tail.suf
theorem Tie.suf {k L l} (h : Tie f hx k L) (s : l <:+ L) : Tie f hx k l := ⟨fun a m => h.md a (s.subset m), fun t => h.hit (t.trans s)⟩
theorem box_eq {k} : ∀ {L}, Tidy f hx L → Tie f hx k L → (box k L).map (·.1) = ((fnd f L).filter fun x => L.all (!hx · x.2)).map (·.1)
  | [], _, _ => rfl
  | a :: l, c, t => by
    have i := box_eq c.tail (t.suf (suffix_cons ..)); have n := nodup_append.1 (map_append ▸ c.nd)
    simp only [box, grow, fnd, map_append, filter_append, map_map, Function.comp_def, map_id']; congr 1
    · have := congrArg (filter (!N.hit k a.1 a.2.1 a.2.2 ·)) i; rw [filter_map, filter_map, filter_filter] at this
      exact this.trans (congrArg _ (filter_congr fun x m => by simp [t.hit (suffix_refl _) x m]))
    · rw [t.md a (.head _), filter_eq_self.2, filter_eq_self.2 fun x m => by simpa using c.late (suffix_refl _) x m]
      intro x m; obtain ⟨x, m', rfl⟩ := mem_map.1 m; refine all_eq_true.2 fun e u => bne_iff_ne.2 ?_
      obtain ⟨y, v, w⟩ := mem_map.1 (i.sub' (mem_map_of_mem u)); exact w ▸ n.2.2 _ (mem_map_of_mem (mem_filter.1 v).1) _ (mem_map_of_mem m')
theorem split_mem {α} {a : α} {L} (m : a ∈ L) : ∃ l, a :: l <:+ L := let ⟨s, t, e⟩ := append_of_mem m; ⟨t, s, e.symm⟩
/-- a hit comes after the birth -/
theorem Tidy.after {L a l x} (c : Tidy f hx L) (s : a :: l <:+ L) (m : x ∈ fnd f L) (h : hx a x.2 = true) : x ∈ fnd f l := by
  obtain ⟨u, v, w⟩ := mem_fnd.1 m; refine mem_fnd.2 ?_; obtain ⟨r, t⟩ := split_mem v
  rcases suffix_or_suffix_of_suffix s t with z | z
  · simp [c.late t x w a (z.subset (.head _))] at h
  · rcases suffix_cons_iff.1 z with z | z; cases z; simp [c.late t x w a (.head _)] at h; exact ⟨u, z.subset (.head _), w⟩
theorem spent_iff {k x} {c : Chain N} (C : Tidy f hx (evs c)) (t : Tie f hx k (evs c)) : x ∈ spentBy k 0 c ↔ ∃ a ∈ evs c, N.txid a.2.2 = x ∧ ∃ y ∈ fnd f (evs c), hx a y.2 = true := by
  rw [spent_mem]; refine ⟨fun ⟨a, l, s, e, y, u, v⟩ => ⟨a, s.subset (.head _), e, ?_⟩, fun ⟨a, m, e, y, u, v⟩ => ?_⟩
  · have s' := (suffix_cons ..).trans s; obtain ⟨z, w, q⟩ := mem_map.1 ((box_eq (C.suf s') (t.suf s')).sub' (mem_map_of_mem u)); have w := (mem_filter.1 w).1
    exact ⟨z, mem_fnd.2 ((mem_fnd.1 w).imp fun _ ⟨p1, p2⟩ => ⟨s'.subset p1, p2⟩), by rw [← t.hit s z w, q, v]⟩
  · obtain ⟨l, s⟩ := split_mem m; have s' := (suffix_cons ..).trans s; have w := C.after s u v
    obtain ⟨z, p, q⟩ := mem_map.1 ((box_eq (C.suf s') (t.suf s')).symm.sub' (mem_map_of_mem (mem_filter.2 ⟨w, by simpa using C.once s y w v⟩)))
    exact ⟨a, l, s, e, z, p, by rw [q, t.hit s y w, v]⟩
theorem sub_perm {α} [BEq α] [LawfulBEq α] {a b : List α} (p : a ~ b) : sub a b = true := all_eq_true.2 fun x _ => decide_eq_true (Nat.le_of_eq (p.count_eq x))
end LedgerRules.HushGames
namespace LedgerRules.HostCore
open List
variable {S : Sys}
theorem box_nd {k : S.K} : ∀ ch, ((boxOf k ch).map (S.nid ·.x)).Nodup
  | [] => .nil
  | b :: ch => by
    have i : (((boxOf k ch).map (·.mark k b (ch.length + 1))).map (S.nid ·.x)).Nodup := by simpa [Function.comp_def, mark_x.1] using box_nd ch
    rw [boxOf, grow]; generalize (boxOf k ch).map _ = y at i; induction S.scan k b generalizing y with
    | nil => exact i
    | cons x l ih => refine ih _ ?_; unfold learn; split; exact i; rw [map_append]; exact nodup_append.2 ⟨i, by simp, by rename_i n; simpa [-Bool.not_eq_true] using fun e m z => n (any_eq_true.2 ⟨e, m, decide_eq_true z⟩)⟩
end LedgerRules.HostCore
