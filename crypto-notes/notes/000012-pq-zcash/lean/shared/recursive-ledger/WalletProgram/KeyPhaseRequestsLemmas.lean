import WalletProgram.CardKeySources
/-! Requests of the key phase and their answers, on the small machine. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {U : Univ L.prog} {G : HushGames.Env N} {w : World L.prog} {g : Cfg N} (s : KS (L.env g)) (m : Nat)
def Rq (q : Gp N × Req E) : Prop := q.1 = g.grp ∧ m < (L.env g).n ∧ match q.2 with
  | .one j => (L.env g).n = 1 ∧ j < E.accts | .enrol r => (L.env g).n ≠ 1 ∧ s.en.ros = some r | .leaf => (L.env g).n ≠ 1 ∧ s.found = true ∧ s.en.ros = none
  | .share r => (L.env g).n ≠ 1 ∧ s.found = true ∧ s.en.ros = none ∧ (s.got false).bind (L.fn g).ros1 = some r | _ => False
def Gt : Req E → Prop
  | .one j => ∃ d, (m, d) ∈ s.cards ∧ (L.fn g).cdAcct d = j | .enrol _ => ∃ d, (m, d) ∈ s.cards | .leaf => (s.parts.lookup (m, false)).isSome | .share _ => (s.parts.lookup (m, true)).isSome | _ => True
def Kept : Prop := ((L.env g).n = 1 → s.key.isSome → ∀ j < E.accts, Gt s m (.one j)) ∧ (toString m ∈ s.en.seen → ∃ d, (m, d) ∈ s.cards)
def stage : Nat := if (L.env g).n = 1 ∨ s.en.ros.isSome then 2 else if (s.got false).isSome then 1 else 0
def Whole : Prop := s.en.ros = none → ((s.got false).bind (L.fn g).ros1).isSome → s.got true = none
variable (L g) in
def Fit : Req E → Rep E → Prop | .one j, .card d => (L.fn g).cdAcct d = j | .enrol r, .card d => (L.fn g).fit r d = true | .leaf, .part b _ => b = false | .share _, .part b _ => b = true | _, _ => False
def Hnd (x : QIn L) : Prop := ∀ i a ag hd, x = .act i a ag hd → hd = [] ∨ m ∈ hd
variable {s m} {x : QIn L} {r : KS (L.env g) × List (Out (L.env g))}
theorem mapM_some {α β} {f : α → Option β} : ∀ {l : List α}, (l.mapM f).isSome ↔ ∀ a ∈ l, (f a).isSome
  | [] => by simp | a :: l => by have := mapM_some (f := f) (l := l); cases e : f a <;> cases e' : l.mapM f <;> simp_all
theorem got_some {s : KS E} {b} : (s.got b).isSome ↔ ∀ m < E.n, (s.parts.lookup (m, b)).isSome := by simp [KS.got, mapM_some]
theorem card_eq (s : KS E) (m d) : let r := (s.card m d).1; r.parts = s.parts ∧ r.found = s.found ∧ r.en.ros = s.en.ros ∧ (r = s ∨ r.cards = (m, d) :: s.cards ∧ (E.n = 1 → s.key = none) ∧
    (r.en = s.en ∨ r.en.seen = toString m :: s.en.seen ∧ (s.en.file = none → r.en.file.isSome → r.en.seen.length = E.n) ∧ (s.en.file.isSome → r.en.file = s.en.file ∨ r.en.file = s.en.ros))) ∧
    (m < E.n → (E.n = 1 → s.key = none → E.cdAcct d < E.accts → ∃ y ∈ r.cards, E.cdAcct y.2 = E.cdAcct d) ∧ (E.n ≠ 1 → ∀ y ∈ s.en.ros, E.fit y d = true → toString m ∉ s.en.seen → (m, d) ∈ r.cards)) := by
  unfold KS.card; split; simp; omega; split; (split <;> simp_all; grind); split
  · rename_i e; simp [En.card] at e; simp_all
  · rename_i e; obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ := En.card_file e; refine ⟨rfl, rfl, r4, .inr ⟨rfl, (absurd · ‹_›), .inr ⟨r5, ?_⟩⟩, by simp_all⟩; rcases r6 with r6 | r6 <;> simp_all
theorem part_do (s : KS E) (m b x) : let r := s.part m b x; r.1.found = s.found ∧ (r.1 = s ∧ (s.found = true → m < E.n → s.en.ros = none → (s.parts.lookup (m, b)).isSome) ∨
    r.1.parts = ((m, b), x) :: s.parts ∧ s.en.ros = none ∧ m < E.n ∧ s.parts.lookup (m, b) = none ∧ ((∃ y l, (r.1.got false).bind E.ros1 = some y ∧ r.1.got true = some l ∧ r.1.en.ros = some (E.ros2 y l) ∧ r.2 = toAll (.enrol · (E.ros2 y l))) ∨
      r.1.en = s.en ∧ ∀ y ∈ (r.1.got false).bind E.ros1, r.1.got true = none ∧ (b = false → r.2 = toAll (.share · y)))) := by
  unfold KS.part; split; (refine ⟨rfl, .inl ⟨rfl, ?_⟩⟩; grind); rename_i c; simp only [not_or, Option.not_isSome_iff_eq_none, Nat.not_le] at c; dsimp only; split
  · exact ⟨rfl, .inr ⟨rfl, c.2.2.1, c.2.1, c.2.2.2, .inl ⟨_, _, ‹_›, ‹_›, by simp [offer_eq, c], rfl⟩⟩⟩
  · rename_i a e; exact ⟨rfl, .inr ⟨rfl, c.2.2.1, c.2.1, c.2.2.2, .inr ⟨rfl, fun y u => by cases a.symm.trans u; exact ⟨e, by simp +contextual⟩⟩⟩⟩
  · rename_i a e; exact ⟨rfl, .inr ⟨rfl, c.2.2.1, c.2.1, c.2.2.2, .inr ⟨rfl, fun y u => by cases z : KS.got _ true; exact (e y u z).elim; exact (a y _ u z).elim⟩⟩⟩
theorem lk_mono {α β} [BEq α] {a k : α} {b : β} {l} (h : (lookup k l).isSome) : (lookup k ((a, b) :: l)).isSome := by rw [lookup_cons]; split <;> simp [h]
theorem Trq.rq (t : Trq s x r) (h : Hnd m x) : stage s ≤ stage r.1 ∧ (Whole s → Whole r.1) ∧ r.1.found = s.found ∧ ∀ q, (Gt s m q.2 → Gt r.1 m q.2) ∧ (Rq r.1 m q → Rq s m q ∨ stage s < stage r.1 ∧ ∃ t ∈ r.2, .ask m 0 q ∈ kout L g t) := by
  cases t with
  | same => exact ⟨Nat.le_refl _, id, rfl, fun _ => ⟨id, .inl⟩⟩
  | lost _ _ k => exact ⟨Nat.le_refl _, id, rfl, fun q => ⟨by cases q.2 <;> first | exact id | exact .imp fun _ u => k _ u (h _ _ _ _ rfl) | exact .imp fun _ => .imp_left fun u => k _ u (h _ _ _ _ rfl), .inl⟩⟩
  | @card j _ d =>
    obtain ⟨a, b, c, e, -⟩ := card_eq s j d; have e : s.cards ⊆ (s.card j d).1.cards := by rcases e with e | e; rw [e]; exact fun _ => id; rw [e.1]; exact subset_cons_self ..
    refine ⟨by simp only [stage, KS.got, a, c]; exact Nat.le_refl _, by simp only [Whole, KS.got, a, c]; exact id, b, fun q => ⟨?_, by simp only [Rq, KS.got, a, b, c]; exact .inl⟩⟩
    cases q.2 <;> simp only [Gt, a] <;> first | exact id | exact .imp fun _ u => e u | exact .imp fun _ => .imp_left fun u => e u
  | @part j _ b d =>
    obtain ⟨f, ⟨e, -⟩ | ⟨p, n, lt, lk, c⟩⟩ := part_do s j b d; (rw [e]; exact ⟨Nat.le_refl _, id, rfl, fun _ => ⟨id, .inl⟩⟩)
    have cd := (part_eq s j b d).2.1; generalize s.part j b d = r at *
    have gm : (s.got false).isSome → (r.1.got false).isSome := by simp only [got_some, p]; exact fun u i l => lk_mono (u i l)
    have gt (q : Req E) : Gt s m q → Gt r.1 m q := by cases q <;> simp only [Gt, cd, p] <;> first | exact id | exact lk_mono
    rcases c with ⟨y, l, c1, c2, c3, c4⟩ | ⟨c1, c2⟩
    · refine ⟨by simp only [stage, c3]; grind, by simp [Whole, c3], f, fun ⟨_, q⟩ => ⟨gt q, fun ⟨a1, a2, a3⟩ => ?_⟩⟩; cases a1
      cases q <;> simp only [c3] at a3 <;> first | exact .inl ⟨rfl, a2, a3⟩ | (simp at a3; done) | skip
      cases a3.2; exact .inr ⟨by simp only [stage, c3, n]; grind, .enrol m _, by rw [c4]; exact mem_map_of_mem (mem_range.2 a2), mem_cons_self⟩
    · refine ⟨by simp only [stage, c1]; grind, fun _ _ u => let ⟨y, u⟩ := Option.isSome_iff_exists.1 u; (c2 y u).1, f, fun ⟨_, q⟩ => ⟨gt q, fun ⟨a1, a2, a3⟩ => ?_⟩⟩; cases a1
      cases q <;> simp only [c1, f] at a3 <;> first | exact .inl ⟨rfl, a2, a3⟩ | skip
      cases b
      · have : ¬(s.got false).isSome := fun u => by simpa [lk] using got_some.1 u j lt
        obtain ⟨_, u, -⟩ := Option.bind_eq_some_iff.1 a3.2.2.2
        exact .inr ⟨by simp [stage, c1, n, a3.1, this, u], .share m _, by rw [(c2 _ a3.2.2.2).2 rfl]; exact mem_map_of_mem (mem_range.2 a2), mem_cons_self⟩
      · refine .inl ⟨rfl, a2, ?_⟩; simpa [KS.got, p, lookup_cons, BEq.beq] using a3
theorem Trq.kept {o} (t : Trq s x r) (h : Hnd m x) (lt : m < (L.env g).n) (k : (L.env g).n = 1 → K1 U G w o g r.1) (a : Kept s m) : Kept r.1 m := by
  have gt := (t.rq h).2.2.2; cases t with
  | same => exact a
  | lost _ _ y => exact ⟨fun n u j l => (gt (none, .one j)).1 (a.1 n u j l), fun u => (a.2 u).imp fun _ u => y _ u (h _ _ _ _ rfl)⟩
  | @part j _ b d => obtain ⟨e1, e2, -, e4, -⟩ := part_eq s j b d; simpa only [Kept, Gt, e1, e2, e4] using a
  | @card j _ d =>
    obtain ⟨-, -, -, e | ⟨e1, e2, e3⟩, -⟩ := card_eq s j d; (rw [e]; exact a); refine ⟨fun n u i l => Classical.byContradiction fun z => ?_, fun u => ?_⟩
    · have k := k n; have ln : (s.card j d).1.cards.length = E.accts := by
        revert u; unfold KS.card; rw [if_pos n]; have := e2 n; repeat' split
        simp [this]; simp [this]; exact fun u => let ⟨_, u⟩ := Option.isSome_iff_exists.1 u; of_decide_eq_true (Option.filter_eq_some_iff.1 u).2
      have := nodup_le (b := (range E.accts).erase i) k.nd fun y u => by
        obtain ⟨⟨a, c⟩, u1, rfl⟩ := mem_map.1 u; have := k.crd _ u1; exact (mem_erase_of_ne fun e => z ⟨c, by rwa [show m = a by dsimp only at this; omega], e⟩).2 (mem_range.2 this.2.2)
      simp [length_erase_of_mem (mem_range.2 l), ln] at this; omega
    · rw [e1]; rcases e3 with e | e; exact (a.2 (e ▸ u)).imp fun _ => mem_cons_of_mem _
      rcases mem_cons.1 (e.1 ▸ u) with u | u; exact ⟨d, Nat.repr_injective u ▸ mem_cons_self⟩; exact (a.2 u).imp fun _ => mem_cons_of_mem _
theorem Trq.dl {o q q' y sg} (t : Trq s (.rep m q' (some (y, sg))) r) (k : (L.env g).n = 1 → K1 U G w o g r.1) (a : Kept s m) (b : Rq s m q) (f : Fit L g q.2 y) : Gt r.1 m q.2 := by
  have gt := ((t.rq (m := m) nofun).2.2.2 q).1; obtain ⟨_, q⟩ := q; obtain ⟨-, lt, b⟩ := b; cases q <;> cases y <;> try cases f
  all_goals cases t with | same u v => (first | exact absurd rfl (u _ _ _ _) | exact absurd rfl (v _ _ _ _ _)) | _ => ?_
  · cases e : s.key; rotate_left; exact gt (a.1 b.1 (by simp [e]) _ b.2)
    obtain ⟨⟨i, y⟩, u, v⟩ := ((card_eq s m _).2.2.2.2 lt).1 b.1 e b.2; have := ((k b.1).crd _ u).1; obtain rfl : i = m := by have := b.1; dsimp only at *; omega
    exact ⟨y, u, v⟩
  · rcases (part_do s m false ‹_›).2 with e | e; exact gt (e.2 b.2.1 lt b.2.2); simp [Gt, e.1]
  · rcases (part_do s m true ‹_›).2 with e | e; exact gt (e.2 b.2.1 lt b.2.2.1); simp [Gt, e.1]
  · by_cases e : toString m ∈ s.en.seen; exact gt (a.2 e); exact ⟨_, ((card_eq s m _).2.2.2.2 lt).2 b.1 _ b.2 f e⟩
theorem Trq.file (t : Trq s x r) (a : ∀ y ∈ s.en.file, s.en.ros = some y) : (s.en.file.isSome → r.1.en.file = s.en.file) ∧ ((s.en.file.isSome → (L.env g).n ≤ s.en.seen.length) → r.1.en.file.isSome → (L.env g).n ≤ r.1.en.seen.length) := by
  cases t with
  | @part j _ b d => obtain ⟨-, -, e3, e4, -⟩ := part_eq s j b d; rw [e3, e4]; exact ⟨fun _ => rfl, id⟩
  | @card j _ d => obtain ⟨-, -, -, e | ⟨-, -, e | e⟩, -⟩ := card_eq s j d; (rw [e]; exact ⟨fun _ => rfl, id⟩); (rw [e]; exact ⟨fun _ => rfl, id⟩); cases z : s.en.file; exact ⟨nofun, fun _ u => Nat.le_of_eq (e.2.1 z u).symm⟩; simp_all; omega
  | _ => exact ⟨fun _ => rfl, id⟩
end LedgerRules.ConsentProgram
