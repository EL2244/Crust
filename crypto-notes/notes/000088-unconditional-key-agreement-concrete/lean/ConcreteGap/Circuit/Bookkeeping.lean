import ConcreteGap.Protocol.Excluded
import ConcreteGap.Circuit.Strings

/-!
# What was used up, in terms of fixed wires

The rules of the conversation refer to a list of known pairs whose length varies, and to switches spent anywhere. A circuit
can look only at fixed wires. So it keeps the known pairs in a list of full length, with repetitions. And since deeper
classes come first, each earlier stage has only one visit that can have spent a switch of the present bucket.
-/

noncomputable section
namespace ConcreteGap.Layout
open Complexity Finset Circuit

variable (L : Layout) (c : Conversation)

/-- The known pairs, each as the beginning of a talk. -/
def hullRow (y : List F2) (β : ℕ) : (j : ℕ) → ℕ → Talk
  | 0 => 0
  | j + 1 => if L.word j = y then fun k i =>
      if L.hullSize y j = 0 then c j β i else if k < L.hullSize y j then hullRow y β j k i else
        hullRow y β j (k - L.hullSize y j) i +
          bitOf (IsNew (L.known c y β j) (L.position (c j β), L.tile (c j β))) * (hullRow y β j 0 i + c j β i)
    else hullRow y β j

/-- The rows list exactly the known pairs. -/
theorem mem_known_iff (y : List F2) (β j : ℕ) (w : Point L.a × Point L.a) :
    w ∈ L.known c y β j ↔ ∃ k < L.hullSize y j, (L.position (L.hullRow c y β j k), L.tile (L.hullRow c y β j k)) = w := by
  let pair (v : Talk) := (L.position v, L.tile v)
  suffices (∀ w, w ∈ L.known c y β j ↔ ∃ k < L.hullSize y j, pair (L.hullRow c y β j k) = w) ∧
    ∀ h ∈ (L.known c y β j).head?, h = pair (L.hullRow c y β j 0) from this.1 w
  induction j with
  | zero => simp [known, hullSize, earlierVisits]
  | succ j ih =>
    by_cases word : L.word j = y <;> simp only [known, hullRow, hullSize_succ, word, ite_true, ite_false, true_and, false_and]
    swap; exact ih
    generalize L.known c y β j = H, L.hullRow c y β j = row, L.hullSize y j = n at ih ⊢
    obtain ⟨mem, first⟩ := ih
    rcases H with _ | ⟨h, H⟩
    · obtain rfl : n = 0 := by_contra fun ne => by simpa using (mem _).2 ⟨0, by omega, rfl⟩
      simp [IsNew, joinHull, pair, eq_comm]
    obtain rfl := first h rfl
    have pos : n ≠ 0 := by obtain ⟨k, hk, -⟩ := (mem _).1 (.head _); omega
    have halves (P : ℕ → Prop) : (∃ k < max 1 (2 * n), P k) ↔ (∃ k < n, P k) ∨ ∃ k < n, P (n + k) :=
      ⟨fun ⟨k, hk, h⟩ => (lt_or_ge k n).imp (⟨k, ·, h⟩) fun ge => ⟨k - n, by omega, by rwa [Nat.add_sub_cancel' ge]⟩,
        by rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> exact ⟨_, by omega, h⟩⟩
    refine ⟨fun w => ?_, by split <;> simp [joinHull, pos, Nat.pos_of_ne_zero pos]⟩
    rw [halves, exists_congr fun k => and_congr_right (c := pair (row k) = w) fun hk : k < n => by
      simp only [ite_eq_right pos, ite_eq_left hk]]
    simp only [ite_eq_right pos, ite_eq_right (not_lt.2 (Nat.le_add_right n _)), Nat.add_sub_cancel_left, bitOf_eq]
    split
    · simp only [joinHull, List.mem_append, List.mem_map, mem, exists_exists_and_eq_and, one_mul, ← add_assoc]; rfl
    · simp only [mem, zero_mul, add_zero, or_self]

/-- The visit of stage `k` that covers the bucket `β` has reached the first switch that it could share with the visit `v`. -/
def Crosses (k j β : ℕ) (v : Talk) : Prop :=
  let d := L.depth k - L.depth j
  let n := meet (L.word k) (L.word j)
  L.Reaches k (c k (β / 2 ^ d)) (d + n) ∧ L.tile (c k (β / 2 ^ d)) = L.tile v ∧
    L.descend k (β / 2 ^ d) (c k (β / 2 ^ d)) (d + n) = L.descend j β v n

variable {L c} {j k β n : ℕ} {v : Talk}

theorem drop_meet_suffix (y y' : List F2) : y'.drop (meet y y' + 1) <:+ y := by
  induction y' with
  | nil => exact List.nil_suffix
  | cons b y' ih => rw [meet]; split_ifs with h; exacts [h, ih]

theorem Valid.cover_lt (valid : L.Valid) (hk : k < L.K) (deeper : L.depth j ≤ L.depth k) (hβ : β < L.buckets j) :
    β / 2 ^ (L.depth k - L.depth j) < L.buckets k := by
  obtain ⟨N, hN⟩ := valid.dvd_columns k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le deeper
  rw [buckets, hN, hd, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at hβ
  rw [buckets, hN, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), hd, Nat.add_sub_cancel_left]
  exact Nat.div_lt_of_lt_mul hβ

/-- No switch so far is spent exactly if no earlier stage has crossed the visit. -/
theorem Valid.unspent_iff (valid : L.Valid) (hj : j < L.K) (deeper : ∀ k < j, L.depth j ≤ L.depth k) (hβ : β < L.buckets j)
    (hn : n ≤ L.depth j) :
    (∀ i < n, ¬L.Spent c j (L.switchAt j β v i)) ↔ ∀ k < j, meet (L.word k) (L.word j) < n → ¬L.Crosses c k j β v := by
  constructor
  · intro unspent k hk early ⟨reaches, tile, run⟩
    have := deeper k hk
    refine unspent _ early ⟨k, hk, _, valid.cover_lt (hk.trans hj) this hβ, _, by omega, reaches, Prod.ext (Prod.ext ?_ run) tile⟩
    refine .trans (congrArg (L.word k).drop ?_) (List.suffix_iff_eq_drop.1 (drop_meet_suffix (L.word k) (L.word j))).symm
    simp only [List.length_drop, depth] at *; omega
  · rintro clear i hi ⟨k, hk, γ, -, m, hm, reaches, same⟩
    simp only [switchAt, Prod.mk.injEq] at same
    obtain ⟨⟨decisions, run⟩, tile⟩ := same
    obtain rfl : m = L.depth k - L.depth j + i := by
      have := congrArg List.length decisions
      have := deeper k hk
      simp only [List.length_drop, depth] at *; omega
    have early : meet (L.word k) (L.word j) ≤ i := meet_le (decisions ▸ List.drop_suffix _ _)
    have above (l) (hl : l ≤ i) : L.descend k γ (c k γ) (L.depth k - L.depth j + l) = L.descend j β v l := by
      rw [← descend_div_of_le hl, ← run, ← descend_div_of_le (Nat.add_le_add_left hl _), Nat.add_sub_add_left]
    obtain rfl : γ = β / 2 ^ (L.depth k - L.depth j) := (descend_div_self _).symm.trans (congrArg (· / _) (above 0 i.zero_le))
    exact clear k hk (by omega) ⟨reaches.mono (by omega), tile, above _ early⟩

variable (L c) in
/-- The visit `v` has passed `n` switches, none of them spent. -/
def Passes (j β : ℕ) (v : Talk) (n : ℕ) : Prop := L.Reaches j v n ∧ ∀ i < n, ¬L.Spent c j (L.switchAt j β v i)

theorem passes_succ : L.Passes c j β v (n + 1) ↔ L.Discloses c j β v n ∧ L.turn j v alice n = L.turn j v bob n := by
  simp only [Passes, Discloses, Reaches, ← Nat.lt_succ_iff, Nat.forall_lt_succ_right]; tauto

/-- The test that the parties make at each switch. -/
theorem Valid.discloses_iff (valid : L.Valid) (hj : j < L.K) (deeper : ∀ k < j, L.depth j ≤ L.depth k) (hβ : β < L.buckets j)
    (hn : n < L.depth j) : L.Discloses c j β v n ↔
      L.Passes c j β v n ∧ ∀ k < j, meet (L.word k) (L.word j) = n → ¬L.Crosses c k j β v := by
  simp only [Passes, Discloses, ← Nat.lt_succ_iff, valid.unspent_iff hj deeper hβ hn, valid.unspent_iff hj deeper hβ hn.le]
  grind

end ConcreteGap.Layout
