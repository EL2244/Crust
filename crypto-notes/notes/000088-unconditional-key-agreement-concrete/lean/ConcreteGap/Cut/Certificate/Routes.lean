import ConcreteGap.Cut.Certificate.Blocks

/-!
# Pairs of blocks, and their routes

Two rounded blocks share the slots of one number, and a move treats both alike. An entry that overflows is cut short, which
only lowers it. So after a checked route, each block is a lower bound for the image of its weights.
-/

namespace ConcreteGap.Certificate.Format
open scoped ENNReal

variable (F : Format)

/-- The entry in the lower half of a slot with the value `s` if `c` is even, and in its upper half if `c` is odd. -/
def part (c s : ℕ) : ℕ := (if c % 2 = 0 then s else s >>> F.lane) % 2 ^ F.bits

/-- The entry `i` of the block `c`, in a list of pairs of blocks. -/
def unpaired (pairs : List ℕ) (c i : ℕ) : ℕ := F.part c (slot F.width (nth 0 pairs (c / 2)) i)

variable {F} {x y : ℕ}

/-! ## Two blocks in one -/

@[simp] theorem part_zero (c : ℕ) : F.part c 0 = 0 := by simp [part]

theorem two_pow_lane (F : Format) : 2 ^ F.lane = 2 ^ F.bits * 2 := pow_succ _ _

theorem part_pair (low : x < 2 ^ F.lane) (c : ℕ) : F.part c (x + y <<< F.lane) ≤ if c % 2 = 0 then x else y := by
  rw [part, Nat.shiftLeft_eq]
  split
  · rw [two_pow_lane, mul_left_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, zero_add]
    exact Nat.mod_le _ _

theorem pair_lt (wide : F.bits < F.room) (low : x < 2 ^ F.lane) (high : y < 2 ^ F.lane) : x + y <<< F.lane < 2 ^ F.width := calc
  _ < (y + 1) * 2 ^ F.lane := by rw [Nat.shiftLeft_eq, add_mul]; omega
  _ ≤ 2 ^ F.lane * 2 ^ F.lane := Nat.mul_le_mul_right _ high
  _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by unfold lane width; omega)

theorem nth_unpair (n count : ℕ) (pairs : List ℕ) (c : ℕ) : nth 0 (F.unpair n count pairs) c = 0 ∨
    nth 0 (F.unpair n count pairs) c = F.round (if c % 2 = 0 then 0 else F.lane) n (nth 0 pairs (c / 2)) := by
  induction count generalizing pairs c with
  | zero => exact .inl (nth_nil 0 c)
  | succ count ih =>
    cases pairs with
    | nil => exact .inl (nth_nil 0 c)
    | cons x pairs =>
      rw [show F.unpair n (count + 1) (x :: pairs) = F.round 0 n x :: F.round F.lane n x :: F.unpair n count pairs by
        rw [round_eq, round_eq]; rfl]
      obtain _ | _ | c := c
      · exact .inr (by simp)
      · exact .inr (by simp)
      · rw [show (c + 1 + 1) / 2 = c / 2 + 1 by omega, show (c + 1 + 1) % 2 = c % 2 by omega]
        simpa only [nth_cons_succ] using ih pairs c

theorem unpair_rounded (n count : ℕ) (pairs : List ℕ) (c : ℕ) :
    Light F.width F.bits (nth 0 (F.unpair n count pairs) c) ∧ nth 0 (F.unpair n count pairs) c < 2 ^ (F.width * n) := by
  obtain same | same := F.nth_unpair n count pairs c <;> rw [same]
  exacts [⟨.zero, Nat.two_pow_pos _⟩, ⟨light_round _ _ _, round_lt _ _ _⟩]

theorem slot_unpair_le (wide : F.bits < F.room) (n count : ℕ) (pairs : List ℕ) (c i : ℕ) :
    slot F.width (nth 0 (F.unpair n count pairs) c) i ≤ F.unpaired pairs c i := by
  obtain same | same := F.nth_unpair n count pairs c
  · simp [same]
  · rw [same, slot_round, slot_shiftRight_mod (by unfold lane; split <;> omega), unpaired, part]
    split_ifs <;> simp

theorem unpaired_drop (pairs : List ℕ) (k c i : ℕ) : F.unpaired (drop pairs k) c i = F.unpaired pairs (2 * k + c) i := by
  simp only [unpaired, part, nth_drop, show (2 * k + c) / 2 = k + c / 2 by omega, show (2 * k + c) % 2 = c % 2 by omega]

/-- Rounded blocks that are put together in pairs do not disturb each other. -/
theorem unpaired_pairUp_le (wide : F.bits < F.room) {blocks : List ℕ} (light : ∀ c, Light F.width F.bits (nth 0 blocks c))
    (count c i : ℕ) : F.unpaired (F.pairUp count blocks) c i ≤ slot F.width (nth 0 blocks c) i := by
  have small (c i : ℕ) : slot F.width (nth 0 blocks c) i < 2 ^ F.lane := (light c).mono (Nat.le_succ _) i
  have raised (c i : ℕ) : slot F.width (nth 0 blocks c <<< F.lane) i = slot F.width (nth 0 blocks c) i <<< F.lane := by
    simp only [Nat.shiftLeft_eq, mul_comm _ (2 ^ F.lane)]
    exact slot_const_mul (fun i => by simpa [Nat.shiftLeft_eq, mul_comm] using pair_lt wide (Nat.two_pow_pos _) (small c i)) i
  rw [unpaired, pairUp, nth_tabulate]
  split
  case isFalse => simp
  change F.part c (slot F.width (nth 0 blocks (2 * (c / 2)) + nth 0 blocks (2 * (c / 2) + 1) <<< F.lane) i) ≤ _
  rw [slot_add fun i => by rw [raised]; exact pair_lt wide (small _ i) (small _ i), raised]
  refine (part_pair (small _ i) c).trans_eq ?_
  split
  · rw [show 2 * (c / 2) = c by omega]
  · rw [show 2 * (c / 2) + 1 = c by omega]

/-! ## Masks -/

theorem slot_mask {pattern mask : ℕ} (small : pattern < 2 ^ F.width) (check : F.isMask pattern mask = true) (i : ℕ) :
    slot F.width mask i = 0 ∨ slot F.width mask i = pattern := by
  have same := Nat.eq_of_beq_eq_true check
  generalize 2 ^ 16 = n at same
  have bit (i : ℕ) : slot F.width (mask &&& F.ones n) i ≤ 1 := by
    rw [slot_and, ← one_mul (F.ones n), slot_ones one_lt_base]
    exact Nat.and_le_right.trans (by split <;> omega)
  have slots := slot_const_mul (c := pattern) (fun i => (Nat.mul_le_mul_left _ (bit i)).trans_lt (by rwa [mul_one])) i
  rw [← same] at slots
  obtain value | value := Nat.le_one_iff_eq_zero_or_eq_one.1 (bit i) <;> simp [slots, value]

theorem slot_and_mask {pattern mask : ℕ} (small : pattern < 2 ^ F.width) (check : F.isMask pattern mask = true) (x i : ℕ) :
    slot F.width (x &&& mask) i = (if slot F.width mask i = 0 then 0 else slot F.width x i) &&& pattern := by
  rw [slot_and]
  split
  · next zero => simp [zero]
  · next nonzero => rw [(slot_mask small check i).resolve_left nonzero]

theorem and_bothLanes (s : ℕ) : s &&& F.bothLanes = s % 2 ^ F.bits + (s >>> F.lane % 2 ^ F.bits) <<< F.lane := by
  have := F.two_pow_lane
  have := Nat.mod_lt s (Nat.two_pow_pos F.bits)
  rw [bothLanes, add_comm (2 ^ F.bits - 1), add_comm (s % _), Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.and_or_distrib_left, Nat.and_two_pow_sub_one_eq_mod]
  refine congrArg (· ||| _) (Nat.eq_of_testBit_eq fun b => ?_)
  by_cases high : F.lane ≤ b <;> simp [high, Bool.and_comm]

theorem bothLanes_lt (wide : F.bits < F.room) : F.bothLanes < 2 ^ F.width := by
  have small : 2 ^ F.bits - 1 < 2 ^ F.lane := by have := Nat.two_pow_pos F.bits; rw [two_pow_lane]; omega
  exact pair_lt wide small small

/-- Two masked slots can be added, with no carry out of either half. -/
theorem part_add (wide : F.bits < F.room) (c s t : ℕ) : (s &&& F.bothLanes) + (t &&& F.bothLanes) < 2 ^ F.width ∧
    F.part c ((s &&& F.bothLanes) + (t &&& F.bothLanes)) ≤ F.part c s + F.part c t := by
  have small (s t : ℕ) : s % 2 ^ F.bits + t % 2 ^ F.bits < 2 ^ F.lane := by
    rw [two_pow_lane, mul_two]
    exact Nat.add_lt_add (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [and_bothLanes, and_bothLanes, add_add_add_comm, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← add_mul, ← Nat.shiftLeft_eq]
  refine ⟨pair_lt wide (small _ _) (small _ _), (part_pair (small _ _) c).trans_eq ?_⟩
  unfold part
  split <;> rfl

/-! ## Routes -/

theorem move_eq (m : List ℕ) (x : ℕ) :
    F.move m x = (x &&& nth 0 m 0) <<< (F.width * nth 0 m 2) + (x &&& nth 0 m 1) >>> (F.width * nth 0 m 3) := by
  unfold move
  cases nth 0 m 2 <;> cases nth 0 m 3 <;> rfl

theorem carryBack_single (m : List ℕ) (y : ℕ) : F.carryBack y [m] =
    (y >>> (F.width * nth 0 m 2) &&& nth 0 m 0) ||| (y <<< (F.width * nth 0 m 3) &&& nth 0 m 1) := rfl

theorem light_carryBack (light : Light F.width F.bits y) (route : Table) : Light F.width F.bits (F.carryBack y route) := by
  induction route with
  | nil => exact light
  | cons m route ih =>
    intro i
    change slot F.width (F.carryBack (F.carryBack y route) [m]) i < _
    rw [carryBack_single, slot_or]
    exact Nat.or_lt_two_pow ((ih.shiftRight _).and _ i) ((ih.shiftLeft _).and _ i)

/-- The two masks of a move cover whole pairs of entries, and no pair twice. -/
abbrev IsMove (F : Format) (m : List ℕ) : Prop :=
  (F.isMask F.bothLanes (nth 0 m 0) = true ∧ F.isMask F.bothLanes (nth 0 m 1) = true) ∧ nth 0 m 0 &&& nth 0 m 1 = 0

/-- Every entry that a move puts on a label of `y` started where that label is carried back to. -/
theorem IsMove.le {m : List ℕ} (is : F.IsMove m) (wide : F.bits < F.room) (light : Light F.width F.bits y) (c x : ℕ)
    (φ : ℕ → ℝ≥0∞) : ∑' i, F.part c (slot F.width (F.move m x) i) * φ (slot F.width y i) ≤
      ∑' i, F.part c (slot F.width x i) * φ (slot F.width (F.carryBack y [m]) i) := by
  obtain ⟨⟨isUp, isDown⟩, disjoint⟩ := is
  have small := bothLanes_lt wide
  rw [move_eq, carryBack_single]
  generalize nth 0 m 0 = up, nth 0 m 1 = down, nth 0 m 2 = u, nth 0 m 3 = d at isUp isDown disjoint ⊢
  let kept (mask i : ℕ) : ℕ := if slot F.width mask i = 0 then 0 else slot F.width x i
  have raised (i : ℕ) :
      slot F.width ((x &&& up) <<< (F.width * u)) i = (if u ≤ i then kept up (i - u) else 0) &&& F.bothLanes := by
    rw [slot_shiftLeft]
    split
    exacts [slot_and_mask small isUp x _, (Nat.zero_and _).symm]
  have lowered (i : ℕ) : slot F.width ((x &&& down) >>> (F.width * d)) i = kept down (d + i) &&& F.bothLanes :=
    (slot_shiftRight ..).trans (slot_and_mask small isDown x _)
  calc _ ≤ ∑' i, (if u ≤ i then F.part c (kept up (i - u)) else 0 : ℕ) * φ (slot F.width y i) +
        ∑' i, F.part c (kept down (d + i)) * φ (slot F.width (y <<< (F.width * d)) (d + i)) := ?arrive
    _ ≤ ∑' i, F.part c (kept up i) * φ (slot F.width y (i + u)) +
        ∑' i, F.part c (kept down i) * φ (slot F.width (y <<< (F.width * d)) i) :=
      add_le_add (tsum_shift u (fun i => F.part c (kept up i)) _).le <| ENNReal.tsum_comp_le_tsum_of_injective
        (add_right_injective d) fun i => F.part c (kept down i) * φ (slot F.width (y <<< (F.width * d)) i)
    _ ≤ _ := ?leave
  case arrive =>
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans_eq ENNReal.tsum_add
    rw [slot_add fun i => by rw [raised, lowered]; exact (part_add wide c _ _).1, raised, lowered, slot_shiftLeft,
      ite_eq_left (Nat.le_add_right d i), Nat.add_sub_cancel_left, ← add_mul, ← Nat.cast_add]
    refine mul_le_mul' (Nat.cast_le.2 ((part_add wide c _ _).2.trans_eq ?_)) le_rfl
    rw [apply_ite (F.part c) (u ≤ i), part_zero]
  case leave =>
    refine ENNReal.tsum_add.symm.trans_le (ENNReal.tsum_le_tsum fun i => ?_)
    have label {s : ℕ} (short : s < 2 ^ F.bits) : s &&& F.bothLanes = s := by
      simp [and_bothLanes, Nat.mod_eq_of_lt short, Nat.shiftRight_eq_zero s F.lane (by rw [two_pow_lane]; omega)]
    have apart := slot_and F.width up down i
    rw [disjoint, slot_zero] at apart
    rw [slot_or, slot_and_mask small isUp, slot_and_mask small isDown, add_comm i, ← slot_shiftRight]
    by_cases noUp : slot F.width up i = 0 <;> by_cases noDown : slot F.width down i = 0
    · simp [kept, noUp, noDown]
    · simp [kept, noUp, noDown, label (light.shiftLeft d i)]
    · simp [kept, noUp, noDown, label (light.shiftRight u i)]
    · rw [(slot_mask small isDown i).resolve_left noDown, ← (slot_mask small isUp i).resolve_left noUp, Nat.and_self] at apart
      exact absurd apart.symm noUp

theorem moves_le {route : Table} (are : ∀ m ∈ route, F.IsMove m) (wide : F.bits < F.room) (light : Light F.width F.bits y)
    (c x : ℕ) (φ : ℕ → ℝ≥0∞) : ∑' i, F.part c (slot F.width (F.moves route x) i) * φ (slot F.width y i) ≤
      ∑' i, F.part c (slot F.width x i) * φ (slot F.width (F.carryBack y route) i) := by
  induction route generalizing x with
  | nil => exact le_rfl
  | cons m route ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 are
    exact (ih later (F.move m x)).trans (first.le wide (light_carryBack light route) c x φ)

/-- **Routing.** After a route that implements `G`, each block is a lower bound for the image of its weights under `G`. -/
theorem isBlock_followAll (wide : F.bits < F.room) {route : Table} {C C' : ℕ} {goal : ℕ → ℤ}
    (check : F.implements route (2 * C' + 1) goal = true) (G : ℤ → ℤ) (aims : ∀ i, goal i = G (i - C) + C') {blocks : List ℕ}
    {E : ℕ → (ℤ → ℝ≥0∞) → ℝ≥0∞} (each : ∀ c, F.IsBlock C (nth 0 blocks c) (E c)) (c : ℕ) :
    F.IsBlock C' (nth 0 (F.followAll route (2 * C' + 1) blocks) c) fun g => E c fun n => g (G n) := by
  simp only [followAll]
  generalize (length blocks + 1) / 2 = count
  refine ⟨(unpair_rounded _ _ _ _).1, (unpair_rounded _ _ _ _).2, fun g => ?_⟩
  simp only [implements, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.blt_eq, lt_min_iff] at check
  obtain ⟨⟨moves, small, few⟩, tests⟩ := check
  have label := slot_join (n := F.width) (count := 2 * C' + 1) (f := Nat.succ) (by omega)
    fun k _ => by have := F.bits_le_base; omega
  rw [min_eq_right few.le] at label
  generalize join F.width (2 * C' + 1) Nat.succ = labels at label tests
  have light : Light F.width F.bits labels := fun i => by rw [label]; split <;> omega
  let φ (l : ℕ) : ℝ≥0∞ := if l = 0 then 0 else g (l - (C' + 1))
  refine le_trans (ENNReal.tsum_le_tsum fun i => mul_le_mul' (Nat.cast_le.2 ?entry) (le_of_eq ?ends)) <|
    (moves_le moves wide light c (nth 0 (F.pairUp count blocks) (c / 2)) φ).trans <|
    le_trans (ENNReal.tsum_le_tsum fun i => mul_le_mul'
      (Nat.cast_le.2 (unpaired_pairUp_le wide (fun c => (each c).light) count c i)) le_rfl)
      ((each c).below (fun i => φ (slot F.width (F.carryBack labels route) i)) _ fun n i place => ?starts)
  case entry =>
    refine (slot_unpair_le wide _ _ _ c i).trans ?_
    rw [unpaired, nth_map rfl]
    cases Nat.beq (nth 0 (F.pairUp count blocks) (c / 2)) 0 <;> simp
  case ends => by_cases inside : i ≤ 2 * C' <;> simp [φ, label, Nat.lt_succ_iff, inside]
  case starts =>
    simp only [φ]
    split
    · exact bot_le
    · next nonzero =>
      have test := allFields_sound tests nonzero
      have aim := aims i
      rw [place.1, add_sub_cancel_right] at aim
      rw [zero_add] at test
      cases reached : goal i <;> rw [reached] at test aim
      · have := Nat.eq_of_beq_eq_true test
        exact (congrArg g (by rw [Int.ofNat_eq_natCast] at aim; omega)).le
      · cases test

end ConcreteGap.Certificate.Format
