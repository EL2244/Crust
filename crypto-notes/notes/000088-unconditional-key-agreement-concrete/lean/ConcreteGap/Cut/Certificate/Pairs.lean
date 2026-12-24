import ConcreteGap.Cut.Certificate.Program
import ConcreteGap.Cut.Certificate.Slots
import ConcreteGap.Cut.Rule.Messages

/-!
# Two rounds at once

A list of stages gives a monotone rule. The code of the last two messages is itself computed by message passing. So the bounds
for the law of one message apply to the pair, and the three codes that reach the center determine the signs of its edges.
-/

namespace ConcreteGap.Certificate
open Messages

/-- A sorted list, continued by its last entry, is a monotone sequence. -/
theorem nth_monotone {l : List ℕ} (up : l.SortedLE) : Monotone (nth (l.getLastD 0) l) := fun i j le => by
  simp only [nth_eq, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, getElem?_def]
  split_ifs <;> first | omega | exact up.getElem_le_getElem_of_le (by omega)

theorem nth_le_last {l : List ℕ} (up : l.SortedLE) (i : ℕ) : nth (l.getLastD 0) l i ≤ l.getLastD 0 :=
  (nth_monotone up (Nat.le_add_right i l.length)).trans_eq (by simp [nth_eq])

namespace Stage
variable (s prev : Stage)

/-- The round of the rule. -/
def round : Round := ⟨s.offset, s.send, s.top⟩

/-- The round that acts on codes. -/
def pairRound : Round := ⟨s.pairOffset prev, s.pairSend prev, s.pairTop prev⟩

theorem offset_neg (τ : ℤ) : s.offset (-1 - τ) = -s.offset τ := by
  rw [offset, offset, show -1 - τ + 1 = -τ by ring, show -(-1 - τ) = τ + 1 by ring, Int.subNatNat_eq_coe,
    Int.subNatNat_eq_coe, neg_sub]

theorem send_neg (x : ℤ) : s.send (-x) = -s.send x := by
  rw [send, send, neg_neg, Int.subNatNat_eq_coe, Int.subNatNat_eq_coe, neg_sub]

theorem cast_stride : (s.stride : ℤ) = 2 * s.half + 1 := rfl

theorem older_bounds (n : ℤ) : -s.half ≤ s.older n ∧ s.older n ≤ s.half := by
  have stride := s.cast_stride
  have := Int.emod_def (n + s.half) s.stride
  have := Int.emod_nonneg (n + s.half) (b := s.stride) (by omega)
  have := Int.emod_lt_of_pos (n + s.half) (b := s.stride) (by omega)
  unfold older difference
  omega

/-- A code determines the difference and the older message. -/
theorem decode {n d b : ℤ} (code : n = s.stride * d + b) (small : -s.half ≤ b ∧ b ≤ s.half) :
    s.difference n = d ∧ s.older n = b := by
  have stride := s.cast_stride
  have quotient : s.difference n = d := by
    rw [difference, code, add_assoc, add_comm, Int.add_mul_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  exact ⟨quotient, by rw [older, quotient]; omega⟩

theorem decode_neg (n : ℤ) : s.difference (-n) = -s.difference n ∧ s.older (-n) = -s.older n :=
  s.decode (by unfold older; ring) (by have := s.older_bounds n; omega)

theorem sendSlot_eq (C i : ℕ) : s.sendSlot prev C i = s.pairSend prev (i - C) + s.radius := by
  obtain ⟨d, b, small, division, value⟩ : ∃ d b : ℕ, b < prev.stride ∧
      prev.stride * d + b = i + (2 * prev.half * C + prev.half) ∧ s.sendSlot prev C i =
        s.stride * s.send ((d + b : ℕ) - C - prev.half) + ((1 - s.stride) * prev.send (b - prev.half) + s.radius) :=
    ⟨_, _, Nat.mod_lt _ (Nat.succ_pos _), Nat.div_add_mod _ prev.stride, by simp only [sendSlot, withNumeral_eq]; rfl⟩
  have stride := prev.cast_stride
  obtain ⟨difference, older⟩ := prev.decode (n := i - C) (d := d - C) (b := b - prev.half)
    (by zify at division; linear_combination C * stride - division) (by omega)
  rw [value, pairSend, code, newer, difference, older, Nat.cast_add,
    show (d - C + (b - prev.half) : ℤ) = d + b - C - prev.half by ring]
  ring

theorem pairRound_isOdd : (s.pairRound prev).IsOdd where
  offset τ := by simp only [pairRound, pairOffset, code, offset_neg]; ring
  send n := by simp only [pairRound, pairSend, code, newer, decode_neg, ← neg_add, send_neg]; ring

variable {s}

theorem offset_bounds (up : s.offsets.SortedLE) (τ : ℤ) : -s.topOffset ≤ s.offset τ ∧ s.offset τ ≤ s.topOffset := by
  have := nth_le_last up (τ + 1).toNat
  have := nth_le_last up (-τ).toNat
  rw [offset, Int.subNatNat_eq_coe, topOffset]
  omega

theorem round_isMonotone (offsets : s.offsets.SortedLE) (messages : s.messages.SortedLE) : s.round.IsMonotone where
  offset a b le := by
    simp only [round, offset, Int.subNatNat_eq_coe]
    exact sub_le_sub (Nat.cast_le.2 (nth_monotone offsets (by omega))) (Nat.cast_le.2 (nth_monotone offsets (by omega)))
  send a b le := by
    simp only [round, send, Int.subNatNat_eq_coe]
    exact sub_le_sub (Nat.cast_le.2 (nth_monotone messages (by omega))) (Nat.cast_le.2 (nth_monotone messages (by omega)))
  le_top x := by
    have := nth_le_last messages x.toNat
    have := nth_le_last messages (-x).toNat
    simp only [round, send, Int.subNatNat_eq_coe, top, abs_le]
    omega

end Stage

/-! ## Lists of stages, from the last to the first -/

/-- The last of the stages. -/
def latest : List Stage → Stage
  | [] => .silent
  | s :: _ => s

/-- The rounds that compute the code of the last two messages. -/
def pairRounds : List Stage → List Round
  | [] => []
  | s :: earlier => s.pairRound (latest earlier) :: pairRounds earlier

/-- The tables increase, and the codes leave room for the sum of two older messages and an offset. -/
def wellFormed : List Stage → Bool
  | [] => true
  | s :: earlier => wellFormed earlier && decide (s.offsets.SortedLE ∧ s.messages.SortedLE ∧
      2 * (latest earlier.tail).top + (latest earlier).topOffset ≤ (latest earlier).half)

/-- The stage `s` votes the plain sum, and a pinned vertex outvotes any other. -/
abbrev IsVote (s prev : Stage) : Prop :=
  (∀ i < s.top, nth s.top s.messages i = i) ∧ 2 * s.half + s.topOffset < s.top ∧ prev.top ≤ s.half

variable {s : Stage} {stages : List Stage} {h : ℝ} {N : ℕ}

theorem wellFormed_cons : wellFormed (s :: stages) = true ↔ wellFormed stages = true ∧ s.offsets.SortedLE ∧
    s.messages.SortedLE ∧ 2 * (latest stages.tail).top + (latest stages).topOffset ≤ (latest stages).half := by
  rw [wellFormed, Bool.and_eq_true, decide_eq_true_eq]

theorem length_pairRounds (stages : List Stage) : (pairRounds stages).length = stages.length := by
  induction stages <;> simp [pairRounds, *]

theorem pairRounds_isOdd (stages : List Stage) : ∀ U ∈ pairRounds stages, U.IsOdd := by
  induction stages with
  | nil => nofun
  | cons s _ ih => exact List.forall_mem_cons.2 ⟨s.pairRound_isOdd _, ih⟩

theorem rounds_isMonotone (good : wellFormed stages = true) : ∀ U ∈ stages.map Stage.round, U.IsMonotone := by
  induction stages with
  | nil => nofun
  | cons s _ ih =>
    obtain ⟨earlier, offsets, messages, -⟩ := wellFormed_cons.1 good
    exact List.forall_mem_cons.2 ⟨Stage.round_isMonotone offsets messages, ih earlier⟩

/-- The message of a branch after the given stages. -/
noncomputable abbrev message (h : ℝ) (N : ℕ) (stages : List Stage) : Branch → ℤ := run h N (stages.map Stage.round)

theorem message_eq (stages : List Stage) (Y : Branch) :
    message h N stages Y = (latest stages).round.message N (typeOf h (Y []))
      (message h N stages.tail (fun w => Y (false :: w)) + message h N stages.tail fun w => Y (true :: w)) := by
  cases stages with
  | nil => simp [message, run, latest, Round.message, Stage.round, Stage.silent, Stage.send, Stage.top, Int.subNatNat_eq_coe]
  | cons => rfl

theorem message_bounds (good : wellFormed stages = true) (Y : Branch) :
    -(latest stages).top ≤ message h N stages Y ∧ message h N stages Y ≤ (latest stages).top := by
  cases stages with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons s _ => exact abs_le.1 ((rounds_isMonotone good s.round List.mem_cons_self).abs_message_le _ _)

/-- **The rounds on codes compute the code of the last two messages.** -/
theorem run_pairRounds (good : wellFormed stages = true) (Y : Branch) :
    run h N (pairRounds stages) Y = (latest stages).code (message h N stages Y) (message h N stages.tail Y) := by
  induction stages generalizing Y with
  | nil => rfl
  | cons s stages ih =>
    obtain ⟨earlier, -, -, room⟩ := wellFormed_cons.1 good
    obtain ⟨oldest, up⟩ : wellFormed stages.tail = true ∧ (latest stages).offsets.SortedLE := by
      cases stages with
      | nil => exact ⟨rfl, nofun⟩
      | cons => exact (wellFormed_cons.1 earlier).imp_right And.left
    have left := message_bounds (h := h) (N := N) oldest fun w => Y (false :: w)
    have right := message_bounds (h := h) (N := N) oldest fun w => Y (true :: w)
    have offset := Stage.offset_bounds up (typeOf h (Y []))
    rw [pairRounds, run, ih earlier, ih earlier, message_eq (s :: stages), List.tail_cons, message_eq stages Y]
    generalize message h N stages (fun w => Y (false :: w)) = a, message h N stages (fun w => Y (true :: w)) = b,
      message h N stages.tail (fun w => Y (false :: w)) = a', message h N stages.tail (fun w => Y (true :: w)) = b',
      typeOf h (Y []) = τ, latest stages = prev at left right offset room ⊢
    obtain ⟨difference, older⟩ := prev.decode (n := prev.code a a' + prev.code b b' + s.pairOffset prev τ)
      (d := a + b + s.offset τ - (a' + b' + prev.offset τ)) (b := a' + b' + prev.offset τ)
      (by unfold Stage.pairOffset Stage.code; ring) (by omega)
    simp only [Round.message, Stage.pairRound, Stage.round, latest, Stage.pairSend, Stage.newer, difference, older,
      sub_add_cancel]
    split_ifs
    exacts [rfl, rfl, by unfold Stage.pairTop Stage.code; ring]

/-! ## The signs of the edges at the center -/

theorem IsVote.send {prev : Stage} (vote : IsVote s prev) {x : ℤ} (small : -s.top < x ∧ x < s.top) : s.send x = x := by
  rw [Stage.send, vote.1 _ (by omega), vote.1 _ (by omega), Int.subNatNat_eq_coe]
  omega

/-- The offset of the center plus the three older messages that it receives. -/
def Stage.total (s : Stage) (τ n₀ n₁ n₂ : ℤ) : ℤ := s.offset τ + s.older n₀ + s.older n₁ + s.older n₂

section Center
variable (good : wellFormed (s :: stages) = true) (vote : IsVote s (latest stages))
include good vote

/-- An unpinned vertex votes the plain sum, which is more than the vote of a vertex pinned to the negative side. -/
theorem vote_of_free (Y : Branch) (free : Free N (typeOf h (Y []))) :
    message h N (s :: stages) Y = message h N stages (fun w => Y (false :: w)) +
      message h N stages (fun w => Y (true :: w)) + s.offset (typeOf h (Y [])) ∧ -s.top < message h N (s :: stages) Y := by
  obtain ⟨earlier, up, -⟩ := wellFormed_cons.1 good
  have left := message_bounds (h := h) (N := N) earlier fun w => Y (false :: w)
  have right := message_bounds (h := h) (N := N) earlier fun w => Y (true :: w)
  have offset := Stage.offset_bounds up (typeOf h (Y []))
  have sizes := vote.2
  rw [message_eq (s :: stages), Round.message, ite_eq_left free, List.tail_cons, latest]
  simp only [Stage.round]
  rw [vote.send (by omega)]
  omega

/-- At an unpinned center, the votes on an edge add up to the total plus the difference of the pair on that edge. -/
theorem votes_eq (Y : TreeVertex → ℝ) (free : Free N (typeOf h (Y none))) (i : Fin 3) :
    letI code (j : Fin 3) := run h N (pairRounds (s :: stages)) (farBranch Y j)
    message h N (s :: stages) (farBranch Y i) + message h N (s :: stages) (nearBranch Y i) =
      s.total (typeOf h (Y none)) (code 0) (code 1) (code 2) + s.difference (code i) := by
  have decode (j : Fin 3) := s.decode (run_pairRounds (h := h) (N := N) good (farBranch Y j)) (by
    have := message_bounds (h := h) (N := N) (wellFormed_cons.1 good).1 (farBranch Y j)
    have := vote.2.2
    rw [List.tail_cons]
    omega)
  have near : message h N (s :: stages) (nearBranch Y i) = message h N stages (farBranch Y (i + 1)) +
      message h N stages (farBranch Y (i + 2)) + s.offset (typeOf h (Y none)) := (vote_of_free good vote _ free).1
  have rotate (m : Fin 3 → ℤ) : m i + m (i + 1) + m (i + 2) = m 0 + m 1 + m 2 := by
    match i with
    | 0 => rfl
    | 1 => exact (add_rotate ..).symm
    | 2 => exact add_rotate ..
  simp only [near, Stage.total, decode, List.tail_cons]
  linarith [rotate fun j => message h N stages (farBranch Y j)]

/-- A center that is pinned to the positive side outvotes every neighbor that is not pinned to the negative side. -/
theorem votes_pos (Y : TreeVertex → ℝ) (i : Fin 3) (center : N ≤ typeOf h (Y none))
    (neighbor : -N ≤ typeOf h (farBranch Y i [])) :
    0 < message h N (s :: stages) (farBranch Y i) + message h N (s :: stages) (nearBranch Y i) := by
  have pinned (Y : Branch) (large : N ≤ typeOf h (Y [])) : message h N (s :: stages) Y = s.top :=
    (ite_eq_right (by unfold Free; omega)).trans (ite_eq_left (by omega))
  have := vote.2.1
  rw [pinned (nearBranch Y i) center]
  rcases lt_or_ge (typeOf h (farBranch Y i [])) N with free | large
  · linarith [(vote_of_free good vote (farBranch Y i) ⟨neighbor, free⟩).2]
  · rw [pinned _ large]; omega

end Center
end ConcreteGap.Certificate
