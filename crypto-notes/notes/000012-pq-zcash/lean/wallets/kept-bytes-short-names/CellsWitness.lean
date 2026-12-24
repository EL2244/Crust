import RankedRecords
/- A ledger that meets (H1) to (H6), and one ledger for each hypothesis that shows why it is needed. -/
namespace Cells
/-- Identity 0 enters at (0,0), and then follows its names for ever; identity 1 has one record. Even ranks 2k belong to 0.
Identity 1 decodes from every record of 0 the name that 0 will use next. -/
def chain : L where
  loc p := if p = 0 then .wide 0 0 else if p = 1 then .wide 1 0 else if p % 2 = 0 then .cell (p - 2) else .absent
  wid p := p % 2
  filled p := decide (p % 2 = 0 ∨ p = 1)
  row p := p
  dec _ p := p
theorem chain_own : ∀ k t, 2 * k < t → Own chain t (2 * k) 0
  | 0, t, h => Own.entry 0 0 h (by intro n; simp [chain]) rfl rfl
  | k+1, t, h => Own.hop (2 * (k+1)) (2 * k) 0 h (chain_own k t (by omega))
      (by simp only [chain]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1)
      (by simp only [chain, decide_eq_true_eq]; omega)
theorem chain_cell {p n} (h : chain.loc p = .cell n) : p = n + 2 ∧ p % 2 = 0 := by
  simp only [chain] at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h; omega
  · cases h
theorem chain_wide {p a i} (h : chain.loc p = .wide a i) : p = a ∧ i = 0 ∧ p ≤ 1 := by
  simp only [chain] at h
  split at h; · cases h; omega
  split at h; · cases h; omega
  split at h <;> cases h
theorem chain_walk : ∀ k, ∃ ps, Walk chain 0 (k+1) (some (2 * k)) ps
  | 0 => ⟨_, Walk.hit 0 none [] 0 .init rfl⟩
  | k+1 => by
    obtain ⟨ps, w⟩ := chain_walk k
    have := Walk.hit _ _ _ (2 * (k+1)) w
      (by simp only [chain, at']; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1)
    have e : nxt chain 0 (2 * (k+1)) = some (2 * (k+1)) := by simp [nxt, chain]
    exact ⟨_, e ▸ this⟩
theorem chain_member : Valid chain ∧ Once chain ∧ (∀ p a i, chain.loc p = .wide a i → chain.wid p = a) ∧ Placed chain ∧
    (∀ k, ∃ ps, Walk chain 0 (k+1) (some (2 * k)) ps) ∧ Spend chain 1 0 1 := by
  refine ⟨⟨fun _ _ h => h, fun _ _ => rfl, fun p n h => ?_⟩, fun p q a i fr h1 h2 => ?_, fun p a i h => ?_,
    ⟨fun p h => ?_, fun p a i h => ?_⟩, chain_walk, ⟨none, [], .init, rfl⟩⟩
  · obtain ⟨e, m⟩ := chain_cell h
    have := chain_own (n / 2) p (by omega)
    rw [show 2 * (n / 2) = n by omega] at this
    show Own chain p n (p % 2); rw [m]; exact this
  · cases fr with
    | none => have := chain_wide h1; have := chain_wide h2; omega
    | some n => have := chain_cell h1; have := chain_cell h2; omega
  · have := chain_wide h; show p % 2 = a; omega
  · simp only [chain, decide_eq_true_eq] at h ⊢
    by_cases a : p = 0; · exact .inr ⟨0, 0, by rw [if_pos a]⟩
    by_cases b : p = 1; · exact .inr ⟨1, 0, by rw [if_neg a, if_pos b]⟩
    exact .inl ⟨p - 2, by rw [if_neg a, if_neg b, if_pos (by omega)]⟩
  · obtain ⟨rfl, rfl, _⟩ := chain_wide h; exact ⟨none, [], .init, h⟩
/-- Two records, at l0 and l1, written by w0 and w1, dealt the names r p. -/
def pair (l0 l1 : Loc) (w0 w1 : Nat) (r : Nat → Nat) : L :=
  ⟨fun p => if p = 0 then l0 else if p = 1 then l1 else .absent, fun p => if p = 0 then w0 else w1,
    fun p => decide (p ≤ 1), r, fun _ p => r p⟩
theorem pair_loc {l0 l1 w0 w1 r p x} (h : (pair l0 l1 w0 w1 r).loc p = x) : (p = 0 ∧ l0 = x) ∨ (p = 1 ∧ l1 = x) ∨ x = .absent := by
  simp only [pair] at h
  split at h; · exact .inl ⟨‹_›, h⟩
  split at h; · exact .inr (.inl ⟨‹_›, h⟩)
  exact .inr (.inr h.symm)
/-- A name that is never written expires, and the account goes on at its next wide location. -/
theorem expire_member : let l := pair (.wide 0 0) (.wide 0 1) 0 0 id
    Valid l ∧ Placed l ∧ Spend l 0 1 1 := by
  intro l
  have s : Spend l 0 1 1 := ⟨none, [0], .expire 1 0 [0] (Walk.hit 0 none [] 0 .init rfl)
    (fun p h => by rcases pair_loc h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h), rfl⟩
  refine ⟨⟨fun _ _ h => h, fun _ _ => rfl, fun p n h => by rcases pair_loc h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩,
    ⟨fun p h => ?_, fun p a i h => ?_⟩, s⟩
  · have : p ≤ 1 := of_decide_eq_true h
    rcases p with _ | _ | p
    · exact .inr ⟨0, 0, rfl⟩
    · exact .inr ⟨0, 1, rfl⟩
    · omega
  · rcases pair_loc h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;> cases h
    · exact ⟨none, [], .init, rfl⟩
    · exact s
/-- Without (H1): one name dealt twice has two owners, under (H2) and (H3). -/
theorem needs_H1 : let l := pair (.wide 0 0) (.wide 1 0) 0 1 fun _ => 7
    (∀ p, l.filled p = true → l.dec (l.wid p) p = l.row p) ∧ (∀ p n, l.loc p = .cell n → Own l p n (l.wid p)) ∧ Own l 2 7 0 ∧ Own l 2 7 1 :=
  ⟨fun _ _ => rfl, fun p n h => (by rcases pair_loc h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h),
    Own.entry 0 0 (by decide) (by intro n h; cases h) rfl rfl, Own.entry 1 1 (by decide) (by intro n h; cases h) rfl rfl⟩
/-- Without (H2): two writers decode one name, under (H1) and (H3). -/
theorem needs_H2 : let l : L := { pair (.wide 0 0) (.wide 1 0) 0 1 id with dec := fun _ _ => 7 }
    (∀ p q, l.row p = l.row q → p = q) ∧ (∀ p n, l.loc p = .cell n → Own l p n (l.wid p)) ∧ Own l 2 7 0 ∧ Own l 2 7 1 :=
  ⟨fun _ _ h => h, fun p n h => (by
      rcases pair_loc (l0 := .wide 0 0) (l1 := .wide 1 0) (w0 := 0) (w1 := 1) (r := id) h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h),
    Own.entry 0 0 (by decide) (by intro n h; cases h) rfl rfl, Own.entry 1 1 (by decide) (by intro n h; cases h) rfl rfl⟩
/-- Without (H3): identity 1 writes at the cell that identity 0 owns, under (H1) and (H2). -/
theorem needs_H3 : let l := pair (.wide 0 0) (.cell 0) 0 1 id
    (∀ p q, l.row p = l.row q → p = q) ∧ (∀ p, l.filled p = true → l.dec (l.wid p) p = l.row p) ∧ Own l 1 0 0 ∧ l.loc 1 = .cell 0 ∧ l.wid 1 = 1 :=
  ⟨fun _ _ h => h, fun _ _ => rfl, Own.entry 0 0 (by decide) (by intro n h; cases h) rfl rfl, rfl, rfl⟩
/-- Without (H4): two spends at one ordinal. -/
theorem needs_H4 : let l := pair (.wide 0 0) (.wide 0 0) 0 0 id
    Valid l ∧ Spend l 0 0 0 ∧ Spend l 0 0 1 :=
  ⟨⟨fun _ _ h => h, fun _ _ => rfl, fun p n h => by rcases pair_loc h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩,
    ⟨none, [], .init, rfl⟩, ⟨none, [], .init, rfl⟩⟩
/-- Without (H5): the walk of 0 lists a record of 1. -/
theorem needs_H5 : let l := pair (.wide 0 0) .absent 1 1 id
    Valid l ∧ Walk l 0 1 (some 0) [0] ∧ l.wid 0 = 1 :=
  ⟨⟨fun _ _ h => h, fun _ _ => rfl, fun p n h => by rcases pair_loc h with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩,
    Walk.hit 0 none [] 0 .init rfl, rfl⟩
/-- Without (H6): a second list that starts at (0,5), which no walk reaches, under (H1) to (H5). -/
theorem needs_H6 : let l := pair (.wide 0 5) (.cell 0) 0 0 id
    Valid l ∧ Once l ∧ (∀ p a i, l.loc p = .wide a i → l.wid p = a) ∧ (∀ i, ¬ Spend l 0 i 0) ∧ ∀ i, ¬ Spend l 0 i 1 := by
  intro l
  have w : ∀ i fr ps, Walk l 0 i fr ps → i = 0 ∧ fr = none := by
    intro i fr ps h
    induction h with
    | init => exact ⟨rfl, rfl⟩
    | hit i fr ps p _ hl ih =>
      obtain ⟨rfl, rfl⟩ := ih
      rcases pair_loc hl with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h
    | expire i n ps _ _ ih => cases ih.2
  refine ⟨⟨fun _ _ h => h, fun _ _ => rfl, fun p n h => ?_⟩, fun p q a i fr h1 h2 => ?_, fun p a i h => ?_,
    fun i ⟨fr, ps, h, e⟩ => ?_, fun i ⟨fr, ps, h, e⟩ => ?_⟩
  · rcases pair_loc h with ⟨_, h⟩ | ⟨rfl, h⟩ | h <;> cases h
    exact Own.entry 0 0 (by decide) (by intro n h; cases h) rfl rfl
  · cases fr <;> rcases pair_loc h1 with ⟨rfl, a⟩ | ⟨rfl, a⟩ | a <;> rcases pair_loc h2 with ⟨rfl, b⟩ | ⟨rfl, b⟩ | b <;>
      first | rfl | cases a | cases b
    all_goals cases b
  · rcases pair_loc h with ⟨rfl, h⟩ | ⟨_, h⟩ | h <;> cases h; rfl
  · obtain ⟨rfl, rfl⟩ := w _ _ _ h; cases e
  · obtain ⟨rfl, rfl⟩ := w _ _ _ h; cases e
end Cells
#print axioms Cells.chain_member
#print axioms Cells.expire_member
#print axioms Cells.needs_H1
#print axioms Cells.needs_H2
#print axioms Cells.needs_H3
#print axioms Cells.needs_H4
#print axioms Cells.needs_H5
#print axioms Cells.needs_H6
