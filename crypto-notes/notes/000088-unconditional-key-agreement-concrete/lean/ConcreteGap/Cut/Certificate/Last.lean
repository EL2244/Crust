import ConcreteGap.Cut.Certificate.Rounds

/-!
# The last step is a lower bound

From the last table, the program finds the weight with which two edges at the center have the same sign. It is one slot of a
product of three numbers, one for each neighbor.
-/

noncomputable section
namespace ConcreteGap.Certificate
open Messages Format Finset
open scoped ENNReal

/-- Twice the probability that an edge is positive, if its votes add up to `n`. -/
def twiceChance (n : ℤ) : ℕ := (if 0 < n then 1 else 0) + if 0 ≤ n then 1 else 0

/-- The probability that two edges are positive, if their votes add up to `m` and to `n`. -/
def bothPositive (m n : ℤ) : ℝ≥0∞ := 2⁻¹ * twiceChance m * (2⁻¹ * twiceChance n)

/-- The probability that the edges with the codes `n₁` and `n₂` agree, if the total is `T`. -/
def Stage.agree (s : Stage) (T n₁ n₂ : ℤ) : ℝ≥0∞ :=
  bothPositive (T + s.difference n₁) (T + s.difference n₂) + bothPositive (-(T + s.difference n₁)) (-(T + s.difference n₂))

theorem twiceChance_add_neg (n : ℤ) : twiceChance n + twiceChance (-n) = 2 := by unfold twiceChance; split_ifs <;> omega

theorem twiceChance_le (n : ℤ) : twiceChance n ≤ 2 := Nat.le.intro (twiceChance_add_neg n)

theorem sum_le_of_single {s : Finset ℕ} {f : ℕ → ℝ≥0∞} {bound : ℝ≥0∞} (a : ℕ)
    (only : ∀ t ∈ s, f t ≠ 0 → t = a ∧ f t ≤ bound) : ∑ t ∈ s, f t ≤ bound := by
  refine (sum_le_sum (g := fun t => if t = a then bound else 0) fun t mem => ?_).trans (by rw [sum_ite_eq']; split <;> simp)
  by_cases zero : f t = 0
  · exact zero.trans_le bot_le
  · exact (only t mem zero).2.trans_eq (ite_eq_left (only t mem zero).1).symm

/-- The slot of a neighbor's coarse value and older message, for a center at the fine point `i`. -/
def State.position (S : State) (i : ℕ) (p : ℤ × ℤ) : ℤ :=
  (2 * S.stage.maxTotal + 1 : ℕ) * (p.1 - S.lowest i) + (S.stage.older p.2 + S.stage.half)

namespace Weights
variable (G : Weights) (S : State) (i : ℕ)

/-- The law of a neighbor, with each difference `d` counted `c d` times. -/
def combine (c : ℤ → ℕ) : ℕ := ∑ d ∈ range (2 * S.stage.band + 1), c (d - S.stage.band) * nth 0 (G.byDifference S i) d

variable {G S i} {stages : List Stage}

theorem sumOfSquares_eq {mean x y : ℕ} (sum : x + y = 2 * mean) : sumOfSquares mean (Nat.pow mean 2) x = x * x + y * y := by
  have saved (d : ℕ) : (if d = mean then mean ^ 2 else d ^ 2) = d ^ 2 := by split <;> simp [*]
  simp only [sumOfSquares, Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq, Nat.pow_eq, saved]
  have other : (y : ℤ) = 2 * mean - x := by omega
  split
  · next le => zify [le]; rw [other]; ring
  · next gt => zify [(not_le.1 gt).le]; rw [other]; ring

theorem length_byDifference : (G.byDifference S i).length = 2 * S.stage.band + 1 := by
  simp only [byDifference, length_tabulate]

theorem twice_all : 2 * nth 0 (tailSums (G.byDifference S i)) 0 = G.combine S i fun _ => 2 := by
  simp [nth_tailSums, combine, mul_sum, length_byDifference]

/-- For each total, the program adds the squares of the law on positive edges and the law on negative edges. -/
theorem sumOfSquares_tailSums (t : ℕ) :
    letI atLeast := nth 0 (tailSums (G.byDifference S i))
    letI plus := G.combine S i fun d => twiceChance (S.stage.maxTotal - t + d)
    letI minus := G.combine S i fun d => twiceChance (-(S.stage.maxTotal - t + d))
    sumOfSquares (atLeast 0) (Nat.pow (atLeast 0) 2)
      (atLeast (t + S.stage.band + 1 - S.stage.maxTotal) + atLeast (t + S.stage.band - S.stage.maxTotal)) =
      plus * plus + minus * minus := by
  rw [← sumOfSquares_eq (mean := nth 0 (tailSums (G.byDifference S i)) 0)]
  · simp only [nth_tailSums, combine, ← sum_add_distrib, ← add_mul, length_byDifference]
    refine congrArg _ (sum_congr rfl fun d _ => congrArg (· * _) ?_)
    exact congrArg₂ _ (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)
  · simp only [twice_all, combine, ← sum_add_distrib, ← add_mul, twiceChance_add_neg]

namespace Sound
variable (sound : G.Sound stages S)
include sound

/-- The entry `d` is a lower bound for half the law of a neighbor whose pair has the difference `d - band`. -/
theorem byDifference_spec (i d : ℕ) : Light G.width G.bits (nth 0 (G.byDifference S i) d) ∧ ∀ g : ℤ → ℝ≥0∞,
    (digits G.width (nth 0 (G.byDifference S i) d)).sum (g ·) ≤ 2 ^ G.scale * 2⁻¹ * (G.lattice.heard (pairRounds stages) i).sum
      fun p => if S.stage.difference p.2 = d - S.stage.band then g (S.position i p) else 0 := by
  simp only [byDifference, nth_tabulate]
  split
  case isFalse => exact ⟨.zero, by simp⟩
  generalize defined : map (split _) _ = pieces
  have each (t : ℕ) : (Light G.width G.bits (nth 0 (nth [] pieces t) d) ∧
      nth 0 (nth [] pieces t) d < 2 ^ (G.width * S.stage.stride)) ∧ Below G.width (nth 0 (nth [] pieces t) d)
        (fun n j => S.stage.difference n = d - S.stage.band ∧ S.stage.older n = j - S.stage.half)
        fun g => 2 ^ G.scale * 2⁻¹ * partAt (G.lattice.heard (pairRounds stages) i) (S.lowest i + t) g := by
    have halved := isBlock_round (shift := 1) (Nat.le_add_left _ _)
      (E := fun g => 2⁻¹ * partAt (G.lattice.heard (pairRounds stages) i) (S.lowest i + t) g)
      fun g => ((sound.heard_isBlock i t).le g).trans_eq (by
        rw [pow_one, mul_left_comm 2, ← mul_assoc 2, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul])
    obtain value | ⟨missing, -⟩ := nth_map_or (split (G.width * S.stage.stride)) 0 []
      (G.roundAll 1 (2 * S.stage.radius + 1) (G.heard S i)) t
    · rw [← defined, value, nth_roundAll]
      refine ⟨halved.light.split _ _, fun f g le => (digits_split_le ..).trans ?_⟩
      refine (halved.below _ g fun n k place => ?_).trans_eq (mul_assoc ..).symm
      have stride := S.stage.cast_stride
      unfold Stage.radius at place
      split
      exacts [le _ _ (S.stage.decode (by rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul]; omega) (by omega)), bot_le]
    · rw [← defined, missing, nth_nil]
      exact ⟨⟨.zero, Nat.two_pow_pos _⟩, .zero⟩
  have short (t : ℕ) : nth 0 (nth [] pieces t) d < 2 ^ (G.width * (2 * S.stage.maxTotal + 1)) := (each t).1.2.trans_le
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by unfold Stage.stride Stage.maxTotal; omega)))
  refine ⟨(Light.join (count := S.span) (fun t => (each t).1.1) short (Nat.succ_pos _) (Nat.succ_pos _)).1, fun g => ?_⟩
  refine below_join (count := S.span) (fun t => (each t).1.1) short (Nat.succ_pos _) (Nat.succ_pos _) (fun t => (each t).2) _ _ ?_
  rintro p k ⟨j, ⟨difference, older⟩, place⟩
  rw [ite_eq_left difference, State.position, older, sub_add_cancel, ← place]

variable (room : 4 * S.stage.band + 2 ≤ 2 ^ G.room)
include room

/-- A combination of these entries is a lower bound for half the law, with each difference counted `c` times. -/
theorem combine_spec (i : ℕ) {c : ℤ → ℕ} (small : ∀ d, c d ≤ 2) :
    (∀ k, slot G.width (G.combine S i c) k ≤ slot G.width (G.combine S i fun _ => 2) k) ∧ ∀ g : ℤ → ℝ≥0∞,
      (digits G.width (G.combine S i c)).sum (g ·) ≤ 2 ^ G.scale * (G.lattice.heard (pairRounds stages) i).sum
        fun p => 2⁻¹ * c (S.stage.difference p.2) * g (S.position i p) := by
  have slots {c : ℤ → ℕ} (small : ∀ d, c d ≤ 2) := (Light.linear (s := range (2 * S.stage.band + 1))
    (c := fun d => c (d - S.stage.band)) (fun d => (sound.byDifference_spec i d).1)
    ((sum_le_sum fun _ _ => small _).trans (by rw [sum_const, card_range, smul_eq_mul]; omega)) has_room.le).2
  refine ⟨fun k => ((slots small k).trans_le (sum_le_sum fun d _ => Nat.mul_le_mul_right _ (small _))).trans_eq
    (slots (c := fun _ => 2) (fun _ => le_rfl) k).symm, fun g => (digits_linear (slots small) _).trans_le ?_⟩
  refine (ENNReal.sum_le_tsum _).trans <|
    (ENNReal.tsum_le_tsum fun d => mul_le_mul' le_rfl ((sound.byDifference_spec i d).2 g)).trans ?_
  simp only [← Weighting.sum_const_mul, ← Weighting.sum_tsum]
  refine Weighting.sum_mono _ fun p => ?_
  rw [tsum_eq_single (S.stage.difference p.2 + S.stage.band).toNat fun d ne => by rw [ite_eq_right (by omega), mul_zero, mul_zero]]
  split
  · next same => exact le_of_eq (by rw [← same]; ring)
  · simp

variable (light : Light G.width G.bits (G.combine S i fun _ => 2)) (modest : Modest G.width G.room (G.combine S i fun _ => 2))
include light modest

/-- Its square is a lower bound for two such neighbors. -/
theorem square_spec {c : ℤ → ℕ} (small : ∀ d, c d ≤ 2) :
    Light G.width (G.bits + G.room) (G.combine S i c * G.combine S i c) ∧ ∀ g : ℤ → ℝ≥0∞,
      (digits G.width (G.combine S i c * G.combine S i c)).sum (g ·) ≤ 2 ^ G.scale * (2 ^ G.scale *
        (G.lattice.heard (pairRounds stages) i).sum fun p => (G.lattice.heard (pairRounds stages) i).sum fun q =>
          2⁻¹ * c (S.stage.difference p.2) * (2⁻¹ * c (S.stage.difference q.2)) * g (S.position i p + S.position i q)) := by
  obtain ⟨slots, le⟩ := sound.combine_spec room i small
  obtain ⟨product, sums⟩ := Light.mul (fun k => (slots k).trans_lt (light k))
    (fun n => (sum_le_sum fun k _ => slots k).trans (modest n)) has_room
  refine ⟨product, fun g => (sums _).trans_le ?_⟩
  refine (le fun a => (digits G.width (G.combine S i c)).sum fun b => g (a + b)).trans (mul_le_mul' le_rfl ?_)
  refine (Weighting.sum_mono _ fun p => mul_le_mul' le_rfl (le fun b => g (S.position i p + b))).trans_eq ?_
  simp only [← Weighting.sum_const_mul]
  exact Weighting.sum_congr _ fun p => Weighting.sum_congr _ fun q => by ring

/-- The two neighbors whose edges agree, for one value of the total. -/
theorem squares_le (T : ℤ) (n : ℕ) (g : ℤ → ℝ≥0∞) :
    letI plus := G.combine S i fun d => twiceChance (T + d)
    letI minus := G.combine S i fun d => twiceChance (-(T + d))
    (digits G.width (G.round G.scale n (plus * plus + minus * minus))).sum (g ·) ≤ 2 ^ G.scale *
      (G.lattice.heard (pairRounds stages) i).sum fun p => (G.lattice.heard (pairRounds stages) i).sum fun q =>
        S.stage.agree T p.2 q.2 * g (S.position i p + S.position i q) := by
  have plus := sound.square_spec room light modest fun d => twiceChance_le (T + d)
  have minus := sound.square_spec room light modest fun d => twiceChance_le (-(T + d))
  refine digits_round_le' sound.checked.valid.scale_fits (((plus.1.add minus.1 le_rfl).2 _).trans_le ?_)
  simpa only [Stage.agree, bothPositive, add_mul, Weighting.sum_add, mul_add] using add_le_add (plus.2 g) (minus.2 g)

omit room light modest

/-- **The last step.** -/
theorem agreement_le (up : S.stage.offsets.SortedLE) (i : ℕ) :
    G.agreement S i ≤ 2 ^ G.scale * (2 ^ G.scale * 2⁻¹) * G.lattice.around (pairRounds stages) i fun τ n₀ n₁ n₂ =>
      if Free G.N τ then S.stage.agree (S.stage.total τ n₀ n₁ n₂) n₁ n₂ else 0 := by
  simp only [agreement, sumOfSquares_tailSums, twice_all, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Nat.beq_eq]
  generalize (2 * S.stage.maxTotal + 1) * (2 * S.span + 1) = n
  split
  case isFalse => exact Nat.cast_zero.trans_le bot_le
  next guards =>
  obtain ⟨⟨⟨⟨nonneg, room⟩, rounded⟩, modest⟩, thirdModest⟩ := guards
  obtain ⟨place, target⟩ := Int.eq_ofNat_of_zero_le nonneg
  have light := rounded ▸ light_round (F := G.toFormat) 0 n (G.combine S i fun _ => 2)
  have bandRoom : 4 * S.stage.band + 2 ≤ 2 ^ G.room := by omega
  have all : nth 0 (tailSums (G.byDifference S i)) 0 = G.combine S i fun _ => 1 := by
    simp [nth_tailSums, combine, length_byDifference]
  rw [all] at thirdModest ⊢
  rw [target, Int.toNat_natCast]
  set H := G.lattice.heard (pairRounds stages) i with defH
  -- The third neighbor, together with the type of the center.
  have third (g : ℤ → ℝ≥0∞) : (digits G.width (G.round G.tapScale n
      ((G.combine S i fun _ => 1) * G.types i fun τ => S.stage.offset τ + S.stage.topOffset))).sum (g ·) ≤
      2 ^ G.scale * H.sum fun p => 2⁻¹ * (G.lattice.vertexWeight i * ((G.lattice.types (G.lattice.point i)).restrict
        (Free G.N)).sum fun τ => g (S.position i p + (S.stage.offset τ + S.stage.topOffset))) := by
    obtain ⟨slots, le⟩ := sound.combine_spec bandRoom i (c := fun _ => 1) fun _ => one_le_two
    obtain ⟨small, types⟩ := sound.checked.types_spec i fun τ => S.stage.offset τ + S.stage.topOffset
    refine digits_round_le' sound.checked.valid.tapScale_fits ?_
    rw [(Light.mul (fun k => (slots k).trans_lt (light k)) small has_room).2]
    refine (Weighting.sum_mono _ fun a : ℕ => types (fun b => g (a + b : ℕ))
      (fun τ => g (a + (S.stage.offset τ + S.stage.topOffset))) fun τ b here => by rw [← here, Nat.cast_add]).trans ?_
    rw [Weighting.sum_const_mul]
    exact mul_le_mul' le_rfl (by simpa only [Nat.cast_one, mul_one] using le fun a => G.lattice.vertexWeight i *
      ((G.lattice.types (G.lattice.point i)).restrict (Free G.N)).sum fun τ => g (a + (S.stage.offset τ + S.stage.topOffset)))
  -- The first two neighbors, for every value of the total.
  generalize defined : G.roundAll G.scale n _ = squares
  have agreeing (g : ℤ → ℝ≥0∞) : (digits G.width (G.round 0 n (horner G.width squares))).sum (g ·) ≤
      2 ^ G.scale * H.sum fun p => H.sum fun q => ∑ t ∈ range (2 * S.stage.maxTotal + 1),
        S.stage.agree (S.stage.maxTotal - t) p.2 q.2 * g (S.position i p + S.position i q + t) := by
    have length : squares.length = 2 * S.stage.maxTotal + 1 := by rw [← defined, roundAll, length_map, length_tabulate]
    have slots := (Light.linear (s := range (2 * S.stage.maxTotal + 1)) (c := fun _ => 1)
      (z := fun t => nth 0 squares t <<< (G.width * t))
      (fun t => by rw [← defined, nth_roundAll]; exact (light_round _ _ _).shiftLeft t)
      (by rw [sum_const, card_range, smul_eq_mul]; omega) (has_room (F := G.toFormat)).le).2
    refine digits_round_le' (Nat.zero_le _) ?_
    have expand := digits_linear slots (g ·)
    simp only [one_mul, Nat.cast_one, digits_shiftLeft] at expand
    simp only [horner_eq, length, expand, pow_zero, one_mul, Weighting.sum_finset, mul_sum]
    refine sum_le_sum fun t mem => ?_
    rw [← defined, nth_roundAll, nth_tabulate, ite_eq_left (mem_range.1 mem)]
    exact sound.squares_le bandRoom light (modest_of_check light modest) _ n fun a => g (a + t)
  -- One slot of their product.
  let hit (a : ℤ) : ℝ≥0∞ := if a = place then 1 else 0
  have read (x : ℕ) : (slot G.width x place : ℝ≥0∞) ≤ (digits G.width x).sum (hit ·) :=
    le_of_eq_of_le (by simp [hit]) (ENNReal.le_tsum place)
  refine (read _).trans ?_
  rw [((light_round _ _ _).mul (modest_of_check (light_round _ _ _) thirdModest) has_room).2, Weighting.sum_comm]
  refine (third fun b => (digits G.width _).sum fun a => hit (a + b)).trans ?_
  simp only [Lattice.around, Weighting.sum_restrict, ← H.sum_const_mul, ← (G.lattice.types _).sum_const_mul, ← defH]
  rw [H.sum_comm]
  refine Weighting.sum_mono _ fun τ => H.sum_mono fun p₀ => ?_
  split
  case isFalse => simp
  refine (mul_le_mul' le_rfl <| mul_le_mul' le_rfl <| mul_le_mul' le_rfl <| (agreeing fun a => hit (a + _)).trans <|
    mul_le_mul' le_rfl (?_ : _ ≤ (G.lattice.heardTwice (pairRounds stages) i p₀.1).sum
      fun n => S.stage.agree (S.stage.total τ p₀.2 n.1 n.2) n.1 n.2)).trans_eq (by ring)
  simp only [Lattice.heardTwice, Weighting.sum_map, Weighting.sum_restrict, Weighting.sum_prod]
  refine H.sum_mono fun p₁ => H.sum_mono fun p₂ => ?_
  -- The slot is hit only if the coarse values have the right sum, and `t` belongs to the true total.
  have only (t : ℕ) (mem : t ∈ range (2 * S.stage.maxTotal + 1)) (hits : S.position i p₁ + S.position i p₂ + t +
      (S.position i p₀ + (S.stage.offset τ + S.stage.topOffset)) = place) :
      p₀.1 + p₁.1 + p₂.1 = 2 * i + 1 ∧ S.stage.maxTotal - t = S.stage.total τ p₀.2 p₁.2 p₂.2 := by
    have largest : (S.stage.maxTotal : ℤ) = 3 * S.stage.half + S.stage.topOffset := rfl
    have multiple : (2 * S.stage.maxTotal + 1 : ℕ) * (p₀.1 + p₁.1 + p₂.1 - (2 * i + 1)) =
        S.stage.maxTotal - t - S.stage.total τ p₀.2 p₁.2 p₂.2 := by
      simp only [State.position, Stage.total] at hits ⊢
      linear_combination hits - target + largest
    have zero := eq_zero_of_small_multiple multiple (by
      have := And.intro (S.stage.older_bounds p₀.2) (And.intro (S.stage.older_bounds p₁.2) (S.stage.older_bounds p₂.2))
      have := And.intro (Stage.offset_bounds up τ) (mem_range.1 mem)
      unfold Stage.total
      omega)
    omega
  refine sum_le_of_single (S.stage.maxTotal - S.stage.total τ p₀.2 p₁.2 p₂.2).toNat fun t mem nonzero => ?_
  have hits := (ite_ne_right_iff.1 (right_ne_zero_of_mul nonzero)).1
  obtain ⟨coarse, total⟩ := only t mem hits
  exact ⟨by omega, by simp only [hit, ite_eq_left hits, ite_eq_left coarse, total, mul_one, le_refl]⟩

end Sound
end Weights
end ConcreteGap.Certificate
