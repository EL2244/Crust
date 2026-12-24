import BraidConjugacy.Counting.Spirals

/-!
# A small loop sets few records

Consider the positions at which a simple loop takes one and the same turn. Their threads lie side by side, and a
position is a record if its thread lies further to the left, or to the right, than all the earlier ones. For a straight
line on a torus, the records are the steps of Euclid's algorithm. In general there are polynomially many, although the
loop is exponentially long. This bound does the work of the count of runs in the paper's Lemma A.1.

The thread of a record runs beside the thread of the previous record for a while. We show that the record is determined
by the sides at which that overlap begins and ends, its approximate length, and the approximate place of the record in
it. Otherwise the overlap would have a short period, and the loop would contain a long spiral.
-/

noncomputable section

namespace BraidConjugacy

open Finset

/-- The loop arrives and leaves by the same sides at the positions `s` and `t`. -/
def SameTurn (x : F) (s t : ℕ) : Prop := dir (behind x s) = dir (behind x t) ∧ dir (ahead x s) = dir (ahead x t)

/-- The threads at the positions `i < j` come together there, and part `k` letters later. -/
structure Overlap (x : F) (i j k : ℕ) : Prop where
  lt : i < j
  le : j + k ≤ x.norm
  same : subword x i k = subword x j k
  meet : dir (behind x i) ≠ dir (behind x j)
  part : dir (ahead x (i + k)) ≠ dir (ahead x (j + k))

variable {x : F} {H d i i' j j' k k' n s t : ℕ}

theorem sameTurn_of_subword (h : subword x i k = subword x j k) (hi : i + k ≤ x.norm) (hj : j + k ≤ x.norm)
    (pos : 0 < d) (lt : d < k) : SameTurn x (i + d) (j + d) := by
  constructor
  · rw [dir_behind_eq pos (by omega), dir_behind_eq pos (by omega)]
    exact congrArg _ (congrArg _ (subword_eq_of_le h 0 (by omega)))
  · rw [dir_ahead_eq x _ Nat.one_pos, dir_ahead_eq x _ Nat.one_pos, subword_eq_of_le h d lt]

/-- Going backwards, two threads `τ` letters apart reach a vertex where they came together. -/
theorem exists_meeting {τ : ℕ} (pos : 0 < τ) (le : τ + s ≤ x.norm) :
    ∃ i ≤ s, dir (behind x i) ≠ dir (behind x (τ + i)) ∧ ∀ e, i ≤ e → e < s → x.toWord[e]? = x.toWord[τ + e]? := by
  induction s with
  | zero =>
    refine ⟨0, le_rfl, fun e => behind_ne (x := x) pos le ?_, by omega⟩
    exact (dir_eq_zero.1 e.symm).symm
  | succ s ih =>
    by_cases e : dir (behind x (s + 1)) = dir (behind x (τ + s + 1))
    · obtain ⟨i, hi, meet, same⟩ := ih (by omega)
      obtain ⟨l, hl, -, -, -, side⟩ := exists_letter (x := x) (t := s) (by omega)
      obtain ⟨l', hl', -, -, -, side'⟩ := exists_letter (x := x) (t := τ + s) (by omega)
      obtain rfl : l = l' := by simpa using congrArg opposite (side_inj.1 (side.symm.trans (e.trans side')))
      exact ⟨i, by omega, meet, fun e he lt =>
        (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (same e he) (· ▸ hl.trans hl'.symm)⟩
    · exact ⟨s + 1, le_rfl, e, by omega⟩

/-- Going forwards, they reach a vertex where they part. -/
theorem exists_parting {τ r : ℕ} (pos : 0 < τ) (rest : τ + s + r = x.norm) : ∃ m, s ≤ m ∧ τ + m ≤ x.norm ∧
    dir (ahead x m) ≠ dir (ahead x (τ + m)) ∧ ∀ e, s ≤ e → e < m → x.toWord[e]? = x.toWord[τ + e]? := by
  induction r generalizing s with
  | zero =>
    obtain ⟨l, -, -, -, side, -⟩ := exists_letter (x := x) (t := s) (by omega)
    refine ⟨s, le_rfl, by omega, ?_, by omega⟩
    rw [side, FreeGroup.norm_eq_zero.1 ((norm_ahead x (τ + s)).trans (by omega))]
    exact side_ne_zero l
  | succ r ih =>
    by_cases e : dir (ahead x s) = dir (ahead x (τ + s))
    · obtain ⟨m, hm, fits, part, same⟩ := ih (s := s + 1) (by omega)
      obtain ⟨l, hl, -, -, side, -⟩ := exists_letter (x := x) (t := s) (by omega)
      obtain ⟨l', hl', -, -, side', -⟩ := exists_letter (x := x) (t := τ + s) (by omega)
      obtain rfl := side_inj.1 (side.symm.trans (e.trans side'))
      exact ⟨m, by omega, fits, part, fun e he lt => he.eq_or_lt.elim (· ▸ hl.trans hl'.symm) (same e · lt)⟩
    · exact ⟨s, le_rfl, by omega, e, by omega⟩

/-- Two positions with the same turn lie at the same place `d` in an overlap. -/
theorem SameTurn.exists_overlap (h : SameTurn x s t) (lt : s < t) (le : t ≤ x.norm) :
    ∃ i j d k, s = i + d ∧ t = j + d ∧ 0 < d ∧ d < k ∧ Overlap x i j k := by
  obtain ⟨τ, pos, rfl⟩ : ∃ τ, 0 < τ ∧ t = τ + s := ⟨t - s, by omega⟩
  obtain ⟨i, hi, meet, before⟩ := exists_meeting pos le
  obtain ⟨m, hm, fits, part, after⟩ := exists_parting pos (Nat.add_sub_of_le le)
  have : i ≠ s := fun e => meet (e ▸ h.1)
  have : m ≠ s := fun e => part (e ▸ h.2)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hi.trans hm)
  refine ⟨i, τ + i, s - i, k, by omega, by omega, by omega, by omega, by omega, by omega,
    subword_eq_iff.2 fun e he => ?_, meet, by rwa [add_assoc]⟩
  rw [add_assoc]
  exact (lt_or_ge (i + e) s).elim (before _ (by omega)) (after _ · (by omega))

/-- The sides at the two ends of an overlap. -/
def overlapSides (x : F) (i j k : ℕ) : List ℕ :=
  [behind x i, behind x j, ahead x i, ahead x (i + k), ahead x (j + k), behind x (i + k)].map dir

/-- Of two overlaps with the same sides, the shorter is both a prefix and a suffix of the longer. If their lengths are
close, they are therefore equal. -/
theorem Overlap.eq_of_close (h : Overlap x i j k) (h' : Overlap x i' j' k') (hx : IsLoop n x) (small : Small H x)
    (sides : overlapSides x i j k = overlapSides x i' j' k') (pos : 0 < k) (le : k ≤ k')
    (close : (2 * H + 4) * (k' - k) ≤ k') : k = k' ∧ subword x i k = subword x i' k := by
  obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le' le
  simp only [overlapSides, List.map_cons, List.cons.injEq, ← add_assoc] at sides
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, -⟩ := sides
  have := h.lt; have := h.le; have := h'.lt; have := h'.le
  have start := subword_eq_of_start (j := i') (j' := j') hx pos (by omega) (by omega) h.same
    (subword_eq_of_le h'.same 0 (by omega)) h.meet e₁ e₂ e₃
  have finish := subword_eq_of_end hx pos (by omega) (by omega) h.same (subword_eq_of_le h'.same τ le_rfl)
    h.part e₄ e₅ e₆
  refine ⟨not_not.1 fun ne => ?_, start⟩
  have := lt_of_subword_eq_shift hx small (by omega) (by omega) (start.symm.trans finish)
  rw [Nat.add_sub_cancel] at close
  omega

/-- Another thread that comes from the same side as the second thread of an overlap, and spells the same word, lies on
the same side of the first thread. -/
theorem Overlap.same_order (h : Overlap x i j k) (copy : subword x j' k = subword x i k) (le : j' + k ≤ x.norm)
    (side : dir (behind x j') = dir (behind x j)) (pos : 0 < d) (lt : d < k) :
    behind x (i + d) < behind x (j + d) ∧ behind x (i + d) < behind x (j' + d) ∨
      behind x (j + d) < behind x (i + d) ∧ behind x (j' + d) < behind x (i + d) := by
  have := h.lt; have := h.le
  have order {a : ℕ} (same : subword x a k = subword x i k) (le : a + k ≤ x.norm)
      (side : dir (behind x a) = dir (behind x j)) :
      if SideBefore (dir (ahead x i)) (dir (behind x i)) (dir (behind x j))
      then behind x (i + d) < behind x (a + d) else behind x (a + d) < behind x (i + d) := by
    have short : subword x a d = subword x i d := subword_eq_of_le same 0 (by omega)
    split
    next before => exact behind_lt_of_sideBefore short.symm pos (by omega) (side ▸ before)
    next after =>
      refine behind_lt_of_sideBefore short pos (by omega) ?_
      rw [side, dir_ahead_eq x a pos, short, ← dir_ahead_eq x _ pos]
      have ne := h.meet
      clear * - after ne; unfold SideBefore at *; omega
  have h₁ := order h.same.symm h.le rfl
  have h₂ := order copy le side
  split_ifs at h₁ h₂
  exacts [.inl ⟨h₁, h₂⟩, .inr ⟨h₁, h₂⟩]

theorem mul_sub_lt_of_div_eq {E a b m : ℕ} (pos : 0 < m) (h : E * a / m = E * b / m) : E * (b - a) < m := by
  have h₁ := Nat.div_add_mod (E * a) m
  have h₂ := Nat.div_add_mod (E * b) m
  have := Nat.mod_lt (E * b) pos
  rw [h] at h₁
  rw [Nat.mul_sub]
  omega

/-- The word of an overlap is determined by its sides and the leading digits of its length. -/
theorem Overlap.eq_of_leading_digits (h : Overlap x i j k) (h' : Overlap x i' j' k') (hx : IsLoop n x)
    (small : Small H x) (sides : overlapSides x i j k = overlapSides x i' j' k') (pos : 0 < k) (pos' : 0 < k')
    (scale : k.log2 = k'.log2) (digits : (2 * H + 4) * k / 2 ^ k.log2 = (2 * H + 4) * k' / 2 ^ k'.log2) :
    k = k' ∧ subword x i k = subword x i' k := by
  rw [scale] at digits
  rcases le_total k k' with le | le
  · exact h.eq_of_close h' hx small sides pos le
      ((mul_sub_lt_of_div_eq (Nat.two_pow_pos _) digits).le.trans (Nat.log2_self_le pos'.ne'))
  · obtain ⟨rfl, word⟩ := h'.eq_of_close h hx small sides.symm pos' le
      ((mul_sub_lt_of_div_eq (Nat.two_pow_pos _) digits.symm).le.trans (scale ▸ Nat.log2_self_le pos.ne'))
    exact ⟨rfl, word.symm⟩

/-- A set is small if its members have distinct keys, each a list of `k` numbers below `M`. -/
theorem card_le_pow_of_key {T : Finset ℕ} {M : ℕ} (key : ℕ → List ℕ) (length : ∀ t, (key t).length = k)
    (lt : ∀ t ∈ T, ∀ a ∈ key t, a < M) (inj : ∀ s ∈ T, ∀ t ∈ T, s < t → key s ≠ key t) : #T ≤ M ^ k := by
  have := Fintype.card_le_of_injective (fun (t : T) (i : Fin k) =>
    (⟨(key t)[i.1]'(by rw [length]; exact i.2), lt t t.2 _ (List.getElem_mem _)⟩ : Fin M)) fun s t e => by
      have same : key s = key t := List.ext_getElem (by rw [length, length]) fun i hi _ =>
        congrArg Fin.val (congrFun e ⟨i, length s ▸ hi⟩)
      exact Subtype.ext (le_antisymm (not_lt.1 fun h => inj t t.2 s s.2 h same.symm)
        (not_lt.1 fun h => inj s s.2 t t.2 h same))
  simpa using this

/-- The records for a ranking `rank` of the threads from left to right or from right to left. Positions before `t₀` are
ignored. -/
theorem card_records_of_rank {α : Type} [LinearOrder α] {t₀ : ℕ} {T : Finset ℕ} (rank : ℕ → α) (hx : IsLoop n x)
    (small : Small H x) (early : t₀ ≤ n + 1)
    (ranks : (∀ s t, rank s < rank t ↔ behind x s < behind x t) ∨ ∀ s t, rank s < rank t ↔ behind x t < behind x s)
    (record : ∀ t ∈ T, t₀ ≤ t ∧ t ≤ x.norm ∧ ∀ s, t₀ ≤ s → s < t → SameTurn x s t → rank t < rank s) :
    #T ≤ (4 * (n + H + 2)) ^ 12 + (4 * (n + H + 2)) ^ 2 := by
  classical
  have mem (t : ℕ) : behind x t ∈ Fr 0 n := inv_mem (upTo_mem_Fr hx.mem t)
  have behind_lt (t : ℕ) : dir (behind x t) < 4 * (n + H + 2) := by have := dir_of_mem_Fr (mem t); omega
  have ahead_lt (t : ℕ) : dir (ahead x t) < 4 * (n + H + 2) := by
    have := dir_of_mem_Fr (x := ahead x t) (mul_mem (mem t) hx.mem); omega
  let earlier (t : ℕ) := {s ∈ Ico t₀ t | SameTurn x s t}
  have mem_earlier {s t : ℕ} : s ∈ earlier t ↔ t₀ ≤ s ∧ s < t ∧ SameTurn x s t := by simp [earlier, and_assoc]
  -- The first position with a given turn is determined by that turn.
  rw [← card_filter_add_card_filter_not (s := T) fun t => (earlier t).Nonempty]
  refine Nat.add_le_add ?_ (card_le_pow_of_key (fun t => [dir (behind x t), dir (ahead x t)]) (fun _ => rfl)
    (by simp [behind_lt, ahead_lt]) fun s hs t ht lt e =>
      (mem_filter.1 ht).2 ⟨s, mem_earlier.2 ⟨(record s (mem_filter.1 hs).1).1, lt, by simpa [SameTurn] using e⟩⟩)
  -- The record `t = j + d` overlaps the previous record `i + d` for `k` letters.
  have previous (t : ℕ) (ht : t ∈ {t ∈ T | (earlier t).Nonempty}) : ∃ i j d k, t = j + d ∧ 0 < d ∧ d < k ∧
      Overlap x i j k ∧ i + d ∈ earlier t ∧ ∀ s ∈ earlier t, rank (i + d) ≤ rank s := by
    obtain ⟨s, hs, best⟩ := (earlier t).exists_min_image rank (mem_filter.1 ht).2
    obtain ⟨i, j, d, k, rfl, e, pos, lt, h⟩ :=
      (mem_earlier.1 hs).2.2.exists_overlap (mem_earlier.1 hs).2.1 (record t (mem_filter.1 ht).1).2.1
    exact ⟨i, j, d, k, e, pos, lt, h, hs, best⟩
  choose! i j d k position pos inside overlap is_earlier best using previous
  -- Its key consists of its turn, the leading digits of `k` and of `d / k`, and the sides of the overlap.
  refine card_le_pow_of_key (fun t => dir (behind x t) :: dir (ahead x t) :: min (d t) t₀ :: (k t).log2 ::
    (2 * H + 4) * k t / 2 ^ (k t).log2 :: (2 * H + 4) * d t / k t :: overlapSides x (i t) (j t) (k t))
    (fun _ => rfl) (fun t ht => ?_) fun s hs t ht lt key => ?_
  · have dk := inside t ht
    have h₁ : (k t).log2 < H + 1 := (Nat.log2_lt (by omega)).2 (by have := small.1; have := (overlap t ht).le; omega)
    have h₂ : (2 * H + 4) * k t / 2 ^ (k t).log2 < (2 * H + 4) * 2 :=
      Nat.div_lt_of_lt_mul (by have := Nat.lt_log2_self (n := k t); rw [pow_succ] at this; nlinarith)
    have h₃ : (2 * H + 4) * d t / k t < 2 * H + 4 := Nat.div_lt_of_lt_mul (by nlinarith)
    simp only [overlapSides, List.map_cons, List.map_nil, List.forall_mem_cons, behind_lt, ahead_lt, true_and]
    exact ⟨by omega, by omega, h₂.trans_le (by omega), h₃.trans_le (by omega), by simp⟩
  -- Suppose that two records `s < t` have the same key.
  simp only [List.cons.injEq] at key
  obtain ⟨turn, turn', near, scale, length, place, sides⟩ := key
  obtain ⟨ps, pt, ds, dt, ks, kt⟩ := And.intro (position s hs) <| And.intro (position t ht) <| And.intro (pos s hs) <|
    And.intro (pos t ht) <| And.intro (inside s hs) (inside t ht)
  have os := overlap s hs
  have ot := overlap t ht
  -- The two overlaps spell the same word.
  obtain ⟨equal, word⟩ := os.eq_of_leading_digits ot hx small sides (ds.trans ks) (dt.trans kt) scale length
  rw [equal] at os word place ks
  have close := mul_sub_lt_of_div_eq (dt.trans kt) place
  clear length place scale
  have := os.lt; have := os.le; have := ot.lt; have := ot.le
  obtain ⟨s₀, -, records⟩ := record s (mem_filter.1 hs).1
  obtain ⟨p₀, plt, pturn⟩ := mem_earlier.1 (is_earlier t ht)
  have beats := (record t (mem_filter.1 ht).1).2.2 _ p₀ plt pturn
  -- Between them lies the record before `t`.
  have after : s ≤ i t + d t := not_lt.1 fun h => (best t ht s (mem_earlier.2 ⟨s₀, lt, turn, turn'⟩)).not_gt
    (records _ p₀ h ⟨pturn.1.trans turn.symm, pturn.2.trans turn'.symm⟩)
  -- The thread of `s` beats that record when it reaches the place of `t` in the overlap, so it gets there no earlier
  -- than `t`.
  have copy : subword x (j s) (k t) = subword x (i t) (k t) := os.same.symm.trans word
  have beats' : rank (j s + d t) < rank (i t + d t) := by
    simp only [overlapSides, List.map_cons, List.cons.injEq] at sides
    have order := ot.same_order copy os.le sides.2.1 dt kt
    rw [← pt] at order
    rcases order with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ranks with h | h <;> rw [h] at beats ⊢
    exacts [(beats.not_gt h₁).elim, h₂, h₂, (beats.not_gt h₁).elim]
  have later : t ≤ j s + d t := not_lt.1 fun h => beats'.not_ge <| best t ht _ <| mem_earlier.2 ⟨by omega, h, by
    have := sameTurn_of_subword (copy.trans ot.same) os.le ot.le dt kt
    rwa [← pt] at this⟩
  -- So the two threads of the overlap are close in time, and the overlap is a long spiral.
  obtain ⟨τ, shift⟩ := Nat.exists_eq_add_of_le ot.lt.le
  have spiral := lt_of_subword_eq_shift (o := i t) (τ := τ) (k := k t) hx small (by omega) (by omega) (shift ▸ ot.same)
  have := Nat.mul_le_mul_left (2 * H + 4) (show τ ≤ d t - d s by omega)
  omega

/-- The thread at the position `t` lies to one side of all the earlier threads with the same turn, from the position
`t₀` on. -/
def IsRecord (x : F) (t₀ t : ℕ) : Prop :=
  t ≤ x.norm ∧ ((∀ s, t₀ ≤ s → s < t → SameTurn x s t → behind x t < behind x s) ∨
    ∀ s, t₀ ≤ s → s < t → SameTurn x s t → behind x s < behind x t)

/-- **A small simple loop sets polynomially many records.** -/
theorem card_records_le {t₀ : ℕ} {T : Finset ℕ} (hx : IsLoop n x) (small : Small H x) (early : t₀ ≤ n + 1)
    (record : ∀ t ∈ T, IsRecord x t₀ t) : #T ≤ (n + H + 2) ^ 39 := by
  classical
  let left := {t ∈ T | t₀ ≤ t ∧ ∀ s, t₀ ≤ s → s < t → SameTurn x s t → behind x t < behind x s}
  let right := {t ∈ T | t₀ ≤ t ∧ ∀ s, t₀ ≤ s → s < t → SameTurn x s t → behind x s < behind x t}
  have hl := card_records_of_rank (T := left) (behind x) hx small early (.inl fun _ _ => Iff.rfl) fun t ht =>
    have h := mem_filter.1 ht
    ⟨h.2.1, (record t h.1).1, h.2.2⟩
  have hr := card_records_of_rank (T := right) (fun t => OrderDual.toDual (behind x t)) hx small early
    (.inr fun _ _ => Iff.rfl) fun t ht =>
      have h := mem_filter.1 ht
      ⟨h.2.1, (record t h.1).1, h.2.2⟩
  have cover : #T ≤ #(range t₀ ∪ (left ∪ right)) := card_le_card fun t ht => by
    simp only [left, right, mem_union, mem_range, mem_filter]
    exact (lt_or_ge t t₀).imp_right fun h => (record t ht).2.imp (⟨ht, h, ·⟩) (⟨ht, h, ·⟩)
  have h₁ := (card_union_le (range t₀) (left ∪ right)).trans_eq (congrArg (· + _) (card_range t₀))
  have h₂ := card_union_le left right
  have h₃ := Nat.pow_le_pow_right (n := 4 * (n + H + 2)) (by omega) (show 2 ≤ 12 by omega)
  have h₄ := Nat.le_self_pow (show 12 ≠ 0 by omega) (4 * (n + H + 2))
  calc #T ≤ 8 * (4 * (n + H + 2)) ^ 12 := by omega
    _ = 2 ^ 27 * (n + H + 2) ^ 12 := by rw [mul_pow, ← mul_assoc]; rfl
    _ ≤ (n + H + 2) ^ 27 * (n + H + 2) ^ 12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n + H + 2) ^ 39 := (pow_add ..).symm

end BraidConjugacy
