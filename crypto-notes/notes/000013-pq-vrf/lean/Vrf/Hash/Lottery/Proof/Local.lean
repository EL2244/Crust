import Vrf.Hash.Lottery.Proof.Paint
/-! # An opened cell is painted from the slots up to the ticket -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Classical Common Function
variable (T : Terms) {s s' : State} {c : Candidate}
/-- The state has left the position of the candidate c behind. -/
def Past (c : Candidate) (s : State) : Prop :=
  c.slot / T.window < s.slot / T.window ∨ c.slot / T.window = s.slot / T.window ∧ c.spent < s.spent
/-- The position p is opened by the ticket of c. -/
def Under (c : Candidate) (p : T.shape.Pos) : Prop :=
  p.1 = (T.position (c.slot / T.window) c.spent).1 ∧ p.2 ≤ (T.position (c.slot / T.window) c.spent).2
theorem Past.later (h : T.Past c s) (l : T.Later s s') : T.Past c s' := by unfold Past Later at *; omega
theorem Past.not_under (h : T.Past c s) (hc : c.slot < T.slots ∧ c.spent < T.m) (hs : s.slot < T.slots ∧ s.spent < T.m) :
    ¬ T.Under c (T.position (s.slot / T.window) s.spent) := fun u => by
  have := T.position_le (T.window_lt hs.1) (T.window_lt hc.1) hs.2 hc.2 u.1 u.2
  unfold Past at h; omega
theorem past_next {g : ℕ} (l : T.lands s g = some c.slot) (e : c.spent = s.spent) : T.Past c (T.next s g) := by
  have a := T.lands_eq.1 l; have b := T.ends_le s
  have w := T.window_eq (s := s) (t := c.slot) (by omega) (by omega)
  rcases T.next_cases s g with h | h | h <;> rw [h.1] <;> unfold Past
  · rw [start_window]; omega
  · exact .inr ⟨w.trans (T.window_eq (by omega) h.2.2.1).symm, by simp [e]⟩
  · omega
variable {skip : State → ℕ} {value : State → Node}
theorem mem_small (hs : s.spent < T.m) (h : c ∈ T.runI skip value T.slots s) : c.slot < T.slots ∧ c.spent < T.m := by
  obtain ⟨s', r, l, a, b, -⟩ := T.mem_runI.1 h
  have := T.lands_eq.1 a; have := T.ends_le s'; have := r.good T hs
  have : T.wends s' ≤ T.slots := (Nat.mul_le_mul_right _ (T.window_lt l)).trans_eq (Nat.div_mul_cancel T.cuts.1)
  omega
/-- A state of the run beyond a candidate's slot has left its position. -/
theorem past_of_reach (h : c ∈ T.runI skip value T.slots s) (r : T.Reach skip s s') (l : c.slot < s'.slot) : T.Past c s' := by
  obtain ⟨s'', r', -, a, b, -⟩ := T.mem_runI.1 h
  have := T.lands_eq.1 a
  rcases r'.total T r with k | k
  · rcases k.cases_head with rfl | k
    · omega
    · exact k.later.elim (fun e => e ▸ T.past_next a b) fun k => (T.past_next a b).later T k
  · have := k.le; omega
theorem paint_past (hc : c.slot < T.slots ∧ c.spent < T.m) {z : T.Cell} (u : T.Under c z.1) (l) (hs : s.spent < T.m) (h : T.Past c s) :
    T.paint l z s = .inr (0, 0) := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [paint_eq]
  by_cases k : s.slot < T.slots
  · have ne (v) : z ≠ T.cell v s := fun e => h.not_under T hc ⟨k, hs⟩ (by rwa [e] at u)
    have := T.lt_next s (T.shows l s)
    rw [if_pos k, if_neg (ne _), ih _ (by omega) (T.next_good hs _) (h.later T (T.later_next ..)) rfl]
    split
    · exact if_neg fun h => ne _ h.2
    · rfl
  · rw [if_neg k]
theorem paint_below (hs : s.spent < T.m) (h : c ∈ T.runI skip value T.slots s) {keep : Candidate → Bool}
    (hu : ∀ c' : Candidate, s.slot ≤ c'.slot → c'.slot ≤ c.slot → keep c') {z : T.Cell} (hz : T.Under c z.1) :
    T.paint ((T.runI skip value T.slots s).filter keep) z s = T.paint (T.runI skip value T.slots s) z s := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  have hc := T.mem_small hs h
  have k : s.slot < T.slots := (T.le_of_mem h).trans_lt hc.1
  have lt := T.lt_next s (skip s); have a := T.lt_ends s
  have low (c) (h : c ∈ T.runI skip value T.slots (T.next s (skip s))) := T.le_of_mem h
  rw [runI_eq, if_pos k] at h ⊢
  generalize e : T.runI skip value T.slots (T.next s (skip s)) = l at *
  cases e' : T.lands s (skip s) with
  | none =>
    have e1 := T.lands_none.1 e'
    simp only [e', Option.map_none, Option.toList_none, List.nil_append] at h ⊢
    have nx : T.ends s ≤ (T.next s (skip s)).slot := by
      have := T.ends_le s
      rcases T.next_cases s (skip s) with h | h | h <;> rw [h.1] <;> simp [wends] at * <;> omega
    have sh (l' : List Candidate) (hl : ∀ c ∈ l', c ∈ l) : T.paint l' z s =
        if z = T.cell false s then .inr (T.ends s - s.slot, min (skip s) (T.ends s - s.slot)) else T.paint l' z (T.next s (skip s)) := by
      rw [paint_eq, if_pos k, T.shows_eq (g := min (skip s) (T.ends s - s.slot)) (by omega)
        (fun c hc _ => by have := low c (hl c hc); omega) (by omega), next_min]
      refine if_congr Iff.rfl rfl ?_
      split
      · rw [if_neg (by omega)]
      · rfl
    rw [sh _ fun c hc => (List.mem_filter.1 hc).1, sh _ fun _ h => h, ← e, ih _ (by omega) (T.next_good hs _) (e ▸ h) (fun c' a => hu c' (by omega)) rfl]
  | some t =>
    obtain ⟨e1, rfl⟩ := T.lands_eq.1 e'
    have nx := T.lands_lt_next e'
    simp only [e', Option.map_some, Option.toList_some, List.singleton_append] at h ⊢
    have sh (l' : List Candidate) (hl : ∀ c ∈ l', c ∈ l) : T.paint (⟨s.slot + skip s, s.spent, value s⟩ :: l') z s =
        if z = T.cell false s then .inr (T.ends s - s.slot, skip s) else if z = T.cell true s then .inl (value s) else
          T.paint l' z (T.next s (skip s)) := by
      rw [paint_eq, if_pos k, T.shows_eq (g := skip s) (by omega)
        (by simpa using fun c hc _ => by have := low c (hl c hc); omega) (by simp), List.find?_cons_of_pos (by simp), T.paint_cons _ _ nx]
      simp [show skip s < T.ends s - s.slot by omega]
    have : s.slot + skip s ≤ c.slot := by
      rcases List.mem_cons.1 h with rfl | h
      · rfl
      · have := low c h; omega
    rw [List.filter_cons_of_pos (hu _ (Nat.le_add_right ..) this), sh _ fun c hc => (List.mem_filter.1 hc).1, sh _ fun _ h => h]
    rcases List.mem_cons.1 h with rfl | h
    · rw [T.paint_past hc hz _ (T.next_good hs _) (T.past_next e' rfl), T.paint_past hc hz _ (T.next_good hs _) (T.past_next e' rfl)]
    · rw [← e, ih _ (by omega) (T.next_good hs _) (e ▸ h) (fun c' a => hu c' (by omega)) rfl]
theorem paint_append {pre : List Candidate} (h : ∀ c ∈ pre, c.slot < s.slot) (l z) : T.paint (pre ++ l) z s = T.paint l z s := by
  induction pre with
  | nil => rfl
  | cons a pre ih => rw [List.cons_append, T.paint_cons _ _ (h a (by simp)), ih fun c hc => h c (by simp [hc])]
theorem run_split (r : T.Reach skip s s') : ∃ pre, T.runI skip value T.slots s = pre ++ T.runI skip value T.slots s' ∧ ∀ c ∈ pre, c.slot < s'.slot := by
  induction r with
  | refl => exact ⟨[], rfl, by simp⟩
  | @step u _ ih =>
    obtain ⟨pre, a, b⟩ := ih
    have lt := T.lt_next u (skip u)
    rw [T.runI_eq u] at a
    split_ifs at a with k
    · refine ⟨_, a.trans (List.append_assoc ..).symm, fun c hc => (List.mem_append.1 hc).elim (fun h => (b c h).trans lt) fun h => ?_⟩
      obtain ⟨t, ht, rfl⟩ := by simpa using h
      exact T.lands_lt_next ht
    · exact ⟨pre, by rw [a, T.runI_eq, if_neg (by omega)], fun c h => (b c h).trans lt⟩
theorem paint_reach {l z} (r : T.Reach (T.shows l) s s') (h : ∀ u, T.Reach (T.shows l) s u → u.slot < s'.slot → u.slot < T.slots ∧ ∀ v, z ≠ T.cell v u) :
    T.paint l z s = T.paint l z s' := by
  induction r with
  | refl => rfl
  | @step u r ih =>
    have lt := T.lt_next u (T.shows l u)
    obtain ⟨k, ne⟩ := h u r lt
    rw [ih fun u' r' l' => h u' r' (l'.trans lt), T.paint_eq l z u, if_pos k, if_neg (ne _)]
    split
    · exact if_neg fun h => ne _ h.2
    · rfl
/-- An opened cell is painted from the candidates of its chain up to the ticket. -/
theorem paint_chain (h : c ∈ T.runI skip value T.slots (T.start 0)) {keep : Candidate → Bool}
    (hu : ∀ c' : Candidate, T.chain c'.slot = T.chain c.slot → c'.slot ≤ c.slot → keep c') {z : T.Cell} (hz : T.Under c z.1) :
    T.paint ((T.runI skip value T.slots (T.start 0)).filter keep) z (T.start 0) = T.paint (T.runI skip value T.slots (T.start 0)) z (T.start 0) := by
  have hc := T.mem_small T.places.1 h
  let w := T.chain c.slot * T.per
  have w1 : w * T.window ≤ c.slot := (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)).trans (Nat.div_mul_le_self ..)
  have r {skip} : T.Reach skip (T.start 0) (T.start w) := T.reach_start _ (by simp) fun _ => rfl
  have jump (l) : T.paint l z (T.start 0) = T.paint l z (T.start w) := T.paint_reach r fun u _ lt => by
    have k : u.slot < T.slots := by simp at lt; omega
    refine ⟨k, fun v e => ?_⟩
    have a := congrArg Fin.val hz.1
    rw [e, T.position_fst (T.window_lt hc.1)] at a
    have : u.slot / T.window / T.per < T.chain c.slot :=
      (Nat.div_lt_iff_lt_mul T.per_pos).2 ((Nat.div_lt_iff_lt_mul T.window_pos).2 lt)
    exact this.ne ((T.position_fst (T.window_lt k) _).symm.trans a)
  obtain ⟨pre, a, b⟩ := T.run_split (value := value) (r (skip := skip))
  rw [a] at h
  rw [jump, jump, a, List.filter_append, T.paint_append b, T.paint_append fun c hc => b c (List.mem_filter.1 hc).1]
  refine T.paint_below T.places.1 ((List.mem_append.1 h).resolve_left fun h => (b c h).not_ge w1) (fun c' x y => hu c' ?_ y) hz
  exact le_antisymm (Nat.div_le_div_right (Nat.div_le_div_right y))
    ((Nat.le_div_iff_mul_le T.per_pos).2 ((Nat.le_div_iff_mul_le T.window_pos).2 x))
/-- A run whose draws are known along its way. -/
theorem run_pure {M : Type → Type _} [Monad M] [LawfulMonad M] {skip' : State → M ℕ} {value' : State → M Node} {stop : ℕ}
    (h : ∀ s', T.Reach skip s s' → s'.slot < stop → skip' s' = pure (skip s') ∧ value' s' = pure (value s')) :
    T.run skip' value' stop s = pure (T.runI skip value stop s) := by
  induction hn : stop - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [run, runI_eq]
  split_ifs with k
  · have := T.lt_next s (skip s)
    rw [(h s .refl k).1, pure_bind, (h s .refl k).2, ih _ (by omega) (fun s' r => h s' r.head) rfl]
    cases T.lands s (skip s) <;> simp
  · rfl
end Vrf.Hash.Lottery.Terms
