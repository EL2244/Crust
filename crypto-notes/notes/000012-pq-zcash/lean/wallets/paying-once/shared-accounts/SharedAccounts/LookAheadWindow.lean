import LedgerRules.IntactSenderRule
/-! ONE WINDOW. The reader missed with a second look-ahead: g numbers from the least unseen. A block: rows that open to a leaf (id, number), and junk tags. Seen = asked and opened, as a first row or a listed repeat. -/
namespace LedgerRules.ChainCircuits.PaymentProtocol
open List
def least (S : List Nat) : Nat := ((range' 1 (S.length + 1)).find? (!S.contains ·)).getD 0
def ask (g n : Nat) (S : List Nat) : List Nat := win g n ++ range' (least S) g
def missedAhead (g : Nat) : Nat → List Nat → List Nat → List (Bl × List Nat) → Bl
  | _, _, _, [] => []
  | n, S, old, b :: c => b.1.filter (fun p => !(ask g n S).contains p.2 && !old.contains p.2) ++
      missedAhead g (((b.1.map (·.2)).filter (win g n).contains).foldl max n) (S ++ (b.1.map (·.2)).filter (ask g n S).contains) (old ++ b.1.map (·.2) ++ b.2) c
/-- what a post keeps beside n: the least unseen and g - 1 bits -/
def cut (g : Nat) (S : List Nat) : List Nat := range' 1 (least S - 1) ++ (range' (least S + 1) (g - 1)).filter S.contains
/-- the senders' rule on own rows; O: own numbers in lower blocks -/
def Ruled (g : Nat) (own : Nat → Bool) : List Nat → List (Bl × List Nat) → Prop
  | _, [] => True
  | O, b :: c => (∀ p ∈ b.1, own p.1 → 0 < p.2 ∧ ∀ j, 0 < j → j + g ≤ p.2 → j ∈ O) ∧ Ruled g own (O ++ (b.1.filter (own ·.1)).map (·.2)) c
theorem least_spec (S : List Nat) : 0 < least S ∧ least S ∉ S ∧ ∀ j, 0 < j → j < least S → j ∈ S := by
  unfold least
  cases e : (range' 1 (S.length + 1)).find? (!S.contains ·) with
  | none =>
    have := (subperm_of_subset (nodup_range' (s := 1) (n := S.length + 1)) fun x m => by simpa using find?_eq_none.1 e x m).length_le
    simp at this; omega
  | some u =>
    obtain ⟨a, b, c⟩ := find?_range'_eq_some.1 e
    exact ⟨(mem_range'_1.1 b).1, by simpa using a, fun j x y => by simpa using c j x y⟩
theorem filt {α} {p q : α → Bool} (h : ∀ a, p a → q a) : ∀ l : List α, l.filter p <+ l.filter q
  | [] => .slnil
  | a :: l => by
    cases e : p a
    · rw [filter_cons_of_neg (by simp [e])]; exact (filt h l).trans ((sublist_cons_self a l).filter q)
    · rw [filter_cons_of_pos e, filter_cons_of_pos (h a e)]; exact (filt h l).cons_cons a
/-- NEVER WORSE. On any rows (holes, plants, far numbers), from any seen set: what missedAhead leaves out, missed leaves out too. -/
theorem dominates (g) : ∀ c n S old old', old' ⊆ old → missedAhead g n S old c <+ missed g n old' (c.map (·.1))
  | [], _, _, _, _, _ => .slnil
  | b :: c, n, S, old, old', h => Sublist.append (filt (fun p => by
      simp only [ask, Bool.and_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not, mem_append, not_or]; exact fun q => ⟨q.1.1, fun m => q.2 (h m)⟩) _)
    (dominates g c _ _ _ _ fun x m => by simp only [mem_append] at m ⊢; exact m.elim (fun q => .inl (.inl (h q))) fun q => .inl (.inr q))
/-- PLANTS. If own rows are ruled and the state holds the own numbers so far, no own row is missed, whatever else is mined. -/
theorem plants (g own) : ∀ c n S old O, O ⊆ S → S ⊆ old → Ruled g own O c → ∀ p ∈ missedAhead g n S old c, own p.1 = false
  | [], _, _, _, _, _, _, _, _, m => nomatch m
  | b :: c, n, S, old, O, a, s, r, p, m => by
    have k : ∀ q ∈ b.1, own q.1 → q.2 ∈ S ∨ q.2 ∈ ask g n S := fun q mq o => by
      obtain ⟨u, v, w⟩ := least_spec S; obtain ⟨x, y⟩ := r.1 q mq o
      by_cases l : q.2 < least S; exact .inl (w _ x l)
      exact .inr (mem_append_right _ (mem_range'_1.2 ⟨by omega, Nat.lt_of_not_le fun z => v (a (y _ u z))⟩))
    rcases mem_append.1 m with m | m
    · obtain ⟨mp, f⟩ := mem_filter.1 m
      simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at f
      exact Bool.eq_false_iff.2 fun o => (k p mp o).elim (fun q => f.2 (s q)) f.1
    · refine plants g own c _ _ _ _ (fun x q => ?_) (fun x q => ?_) r.2 p m
      · rcases mem_append.1 q with q | q; exact mem_append_left _ (a q)
        obtain ⟨y, my, rfl⟩ := mem_map.1 q; obtain ⟨my, o⟩ := mem_filter.1 my
        exact mem_append.2 ((k y my o).imp_right fun z => mem_filter.2 ⟨mem_map_of_mem my, by simpa using z⟩)
      · simp only [mem_append] at q ⊢; exact q.elim (fun z => .inl (.inl (s z))) fun z => .inl (.inr (mem_filter.1 z).1)
/-- POST. The cut keeps both premises of plants. -/
theorem post_keeps {g} {S O old : List Nat} (a : O ⊆ S) (s : S ⊆ old) (cl : ∀ i ∈ O, 0 < i ∧ ∀ j, 0 < j → j + g ≤ i → j ∈ O) : O ⊆ cut g S ∧ cut g S ⊆ old := by
  obtain ⟨u, v, w⟩ := least_spec S
  refine ⟨fun i m => ?_, fun i m => s ((mem_append.1 m).elim (fun q => by have := mem_range'_1.1 q; exact w i (by omega) (by omega)) fun q => by simpa using (mem_filter.1 q).2)⟩
  obtain ⟨x, y⟩ := cl i m
  have : i ≠ least S := fun e => v (e ▸ a m)
  have : i < least S + g := Nat.lt_of_not_le fun z => v (a (y _ u z))
  by_cases l : i < least S
  · exact mem_append_left _ (mem_range'_1.2 (by omega))
  · exact mem_append_right _ (mem_filter.2 ⟨mem_range'_1.2 (by omega), by simpa using a m⟩)
def bl (l : Bl) : List (Bl × List Nat) := l.map fun p => ([p], [])
/-- missed loses a row to ONE plant right after the opening, or to two later (one does not do); missedAhead loses none -/
theorem fault : missed 2 0 [] [[(9, 3)], [(0, 1)]] = [(0, 1)] ∧ missed 2 2 [1, 2] [[(9, 4)], [(9, 6)], [(0, 3)]] = [(0, 3)] ∧ (∀ n ∈ range' 1 6, ∀ x < 12, missed 2 n (range' 1 n) [[(9, x)], [(0, n + 1)]] ⊆ [(9, x)]) ∧
    missedAhead 2 0 [] [] (bl [(9, 3), (0, 1)]) = [] ∧ missedAhead 2 2 [1, 2] [1, 2] (bl [(9, 4), (9, 6), (0, 3)]) = [] := by decide
theorem inst_plants : ∀ p ∈ missedAhead 2 2 (cut 2 [2]) [2] (bl [(9, 4), (9, 6), (9, 8), (0, 1), (0, 3), (0, 4), (0, 5)]), (p.1 == 0) = false :=
  plants 2 (· == 0) _ _ _ _ [2] (post_keeps (g := 2) (Subset.refl _) (Subset.refl _) (by simp; omega)).1 (post_keeps (g := 2) (O := [2]) (Subset.refl _) (Subset.refl _) (by simp; omega)).2 (by simp [bl, Ruled]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega)
/-- a hole (1 withheld; 5 passed early) costs that row only. DELETIONS: the post's bit (5 lost); 'own rows only' (plants 4, 5 counted, 6 passed and lost). A hole AND plants lose as with missed. -/
theorem runs : missedAhead 2 0 [] [] (bl [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)]) = [] ∧ missedAhead 2 0 [] [] (bl [(0, 1), (0, 2), (0, 5), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8)]) = [(0, 5)] ∧
    missedAhead 2 2 [] [2] (bl [(9, 4), (9, 6), (9, 8), (0, 1), (0, 3), (0, 4), (0, 5)]) = [(0, 5)] ∧
    missedAhead 2 0 [] [] (bl [(9, 4), (9, 5), (0, 1), (0, 2), (0, 3), (0, 6)]) = [(9, 4), (9, 5), (0, 6)] ∧
    missedAhead 2 0 [] [] (bl [(0, 2), (9, 4), (9, 6), (0, 3)]) = [(0, 3)] := by decide
/-- junk under a tag marks nothing: the true row is read as a repeat and then counts -/
theorem junk : missedAhead 2 0 [] [] [([], [1]), ([(0, 1)], []), ([(9, 3)], []), ([(9, 5)], []), ([(0, 2)], []), ([(0, 3)], []), ([(0, 4)], [])] = [] := by decide
end LedgerRules.ChainCircuits.PaymentProtocol
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.dominates
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.plants
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.post_keeps
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.fault
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.inst_plants
#print axioms LedgerRules.ChainCircuits.PaymentProtocol.runs
