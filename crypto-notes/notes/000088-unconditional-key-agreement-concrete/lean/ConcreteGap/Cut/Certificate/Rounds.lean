import ConcreteGap.Cut.Certificate.Pairs
import ConcreteGap.Cut.Certificate.Weaving

/-!
# Each table is a lower bound

If the table of one round bounds the law of the codes from below, then so does the table that is computed from it.
-/

noncomputable section
namespace ConcreteGap.Certificate
open Messages Format
open scoped ENNReal

/-- The part of `H` that has the coarse value `k`. -/
def partAt (H : Weighting (ℤ × ℤ)) (k : ℤ) (g : ℤ → ℝ≥0∞) : ℝ≥0∞ := H.sum fun p => if p.1 = k then g p.2 else 0

/-- Lower bounds for consecutive parts of `H`, side by side, are a lower bound for `H`. -/
theorem below_join {w b n count : ℕ} {z : ℕ → ℕ} {H : Weighting (ℤ × ℤ)} {lowest : ℤ} {c : ℝ≥0∞} {place : ℤ → ℕ → Prop}
    (light : ∀ t, Light w b (z t)) (short : ∀ t, z t < 2 ^ (w * n)) (pos : 0 < n) (some : 0 < count)
    (each : ∀ t : ℕ, Below w (z t) place fun g => c * partAt H (lowest + t) g) :
    Below w (join (w * n) count z) (fun (p : ℤ × ℤ) i => ∃ j, place p.2 j ∧ i = n * (p.1 - lowest) + j)
      fun g => c * H.sum g := by
  intro f g le
  refine ((Light.join light short pos some).2 f).trans <| (ENNReal.tsum_le_tsum fun t =>
    each t _ (fun m => g (lowest + t, m)) fun m j here => le _ _ ⟨j, here, by simp⟩).trans ?_
  simp only [partAt]
  rw [ENNReal.tsum_mul_left, ← H.sum_tsum]
  refine mul_le_mul' le_rfl (H.sum_mono fun p => (tsum_ray_le lowest fun k => if p.1 = k then g (k, p.2) else 0).trans ?_)
  rw [tsum_eq_single p.1 fun k ne => ite_eq_right ne.symm, ite_eq_left rfl]

/-- A multiple of `n` that is smaller than `n` is zero. -/
theorem eq_zero_of_small_multiple {n a r : ℤ} (multiple : n * a = r) (small : -n < r ∧ r < n) : a = 0 ∧ r = 0 := by
  obtain rfl := Int.eq_zero_of_abs_lt_dvd (Dvd.intro a multiple) (abs_lt.2 small)
  exact ⟨(mul_eq_zero.1 multiple).resolve_left small.2.ne', rfl⟩

namespace Weights
variable (G : Weights)

/-- **The invariant.** After filtering, the table and the pinned weights together are at most the law of the codes. -/
structure Sound (stages : List Stage) (S : State) : Prop where
  checked : G.Checked
  stage : S.stage = latest stages
  mirror : G.implements S.mirror (2 * S.stage.radius + 1) (Int.subNatNat (2 * S.stage.radius)) = true
  bound : ∃ (sent : ℕ → ℤ → (ℤ → ℝ≥0∞) → ℝ≥0∞) (share : ℕ → ℝ≥0∞),
    (∀ i, G.IsStrand S.stage.radius S.comb (nth [] S.table i) 0 (sent i) ∧
      G.IsStrand S.stage.radius S.comb (nth [] S.table i) S.stage.gap fun k => sent i (-k)) ∧
    G.BoundsNeighbors S.pinned share ∧ ∀ (i : ℕ) j g,
      ∑' k, G.lattice.filter j k * sent i k g + G.lattice.weight i j * (share i * g S.pinnedCode) ≤
        G.lattice.weight i j * (G.lattice.law (pairRounds stages) (G.lattice.point i) (G.lattice.point j)).sum g

/-- What a neighbor at the fine point `i` contributes to the coarse value `k`, for a vertex at the fine point `j`. -/
def contribution (stages : List Stage) (j k : ℤ) (g : ℤ → ℝ≥0∞) (i : ℤ) : ℝ≥0∞ := G.lattice.filter i k *
  (G.lattice.weight i j * (G.lattice.law (pairRounds stages) (G.lattice.point i) (G.lattice.point j)).sum g)

variable {G} {stages : List Stage} {S : State}

theorem partAt_heard (j k : ℤ) (g : ℤ → ℝ≥0∞) :
    partAt (G.lattice.heard (pairRounds stages) j) k g = ∑' i, G.contribution stages j k g i := by
  refine tsum_congr fun i => ?_
  simp only [Weighting.sum_prod, Weighting.sum_of]
  rw [tsum_eq_single k fun k' ne => by simp [ne], contribution, mul_left_comm]
  simp only [ite_true]

/-- Before the first round, every vertex sends the code 0. -/
theorem Checked.start (checked : G.Checked) {everyone : Table}
    (stored : Tabulates everyone (G.neighborWeights fun _ => 2 ^ 64)) {mirror : Table}
    (check : G.implements mirror 1 (Int.subNatNat 0) = true) (reach : ℕ) :
    G.Sound [] ⟨.silent, 0, everyone, [], 0, mirror, reach⟩ :=
  ⟨checked, rfl, check, fun _ _ _ => 0, fun _ => 1, fun i => by simp only [nth_nil]; exact ⟨.nil, .nil⟩,
    checked.boundsNeighbors stored fun _ => by rw [mul_one, Nat.cast_pow, Nat.cast_ofNat],
    fun i j g => by simp [pairRounds, Lattice.law]⟩

namespace Sound
variable (sound : G.Sound stages S)
include sound

/-- With the pinned weights, the two filtered strands are lower bounds for what the vertices at `j` and at `-1 - j` hear from
a neighbor with a positive value. -/
theorem heardFromAbove_isBlock {j row start : ℕ} {j' : ℤ} (stored : row - G.rows = j')
    (side : start = 0 ∧ j' = j ∨ start = S.stage.gap ∧ j' = -1 - j) (count c : ℕ) :
    G.IsBlock S.stage.radius (nth 0 (G.heardFromAbove S (G.filtered S j) row start count) c)
      fun g => ∑' i : ℕ, G.contribution stages j' (c - G.margin) g i := by
  obtain ⟨sent, share, strands, neighbors, bound⟩ := sound.bound
  obtain ⟨light, free⟩ : Light G.width (G.bits + G.room) (nth 0 (G.filtered S j) c) ∧ ∀ g,
      G.weigh S.stage.radius (nth 0 (G.filtered S j) c >>> (G.width * start) &&& S.comb) g ≤ 2 ^ G.tapScale *
        (2 ^ G.scale * ∑' i : ℕ, G.lattice.filter i (c - G.margin) * ∑' k, G.lattice.filter j' k * sent i k g) := by
    have mirror (i : ℕ) (g) : ∑' k, G.lattice.filter (-1 - j) k * sent i k g = ∑' k, G.lattice.filter j k * sent i (-k) g := by
      rw [← tsum_reflect 0]
      simp only [zero_sub, Lattice.filter_neg]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := side
    · exact sound.checked.filtered_le (fun i => (strands i).1) j c
    · simpa only [mirror] using sound.checked.filtered_le (fun i => (strands i).2) j c
  unfold heardFromAbove
  split
  · simpa only [nth_nil] using IsBlock.zero
  next place slot =>
  rw [nth_roundAll, nth_tabulate]
  refine isBlock_round sound.checked.valid.tapScale_fits fun g => ?_
  split
  case isFalse => simp [weigh]
  obtain ⟨small, pinned⟩ := neighbors row c
  have single : G.weigh S.stage.radius (nth 0 (nth [] S.pinned row) c <<< (G.width * place)) g ≤
      (nth 0 (nth [] S.pinned row) c : ℕ) * g S.pinnedCode := by
    rw [weigh, digits_single (small.trans (Nat.pow_lt_pow_right one_lt_two has_room)),
      show S.pinnedCode = place - S.stage.radius from eq_sub_of_add_eq slot]
    split <;> simp
  refine (weigh_add ((light.shiftRight start).and S.comb) ((Light.of_lt small).shiftLeft place) g).trans_le <|
    (add_le_add (free g) (single.trans (mul_le_mul' pinned le_rfl))).trans ?_
  rw [stored, mul_assoc, mul_assoc, ← mul_add, ← mul_add, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  exact mul_le_mul' le_rfl <| mul_le_mul' le_rfl <| ENNReal.tsum_le_tsum fun i =>
    le_of_eq_of_le (by ring) (mul_le_mul' le_rfl (bound i j' g))

/-- The second is mirrored, and together they are a lower bound for what is heard from any neighbor. -/
theorem heard_isBlock (j t : ℕ) : G.IsBlock S.stage.radius (nth 0 (G.heard S j) t)
    (partAt (G.lattice.heard (pairRounds stages) j) (S.lowest j + t)) := by
  simp only [heard, Bool.cond_eq_ite, Nat.ble_eq]
  split
  case isTrue => simpa only [nth_nil] using IsBlock.zero
  have above := sound.heardFromAbove_isBlock (j := j) (row := G.rows + j) (by omega) (.inl ⟨rfl, rfl⟩)
    (G.margin + S.reach + 1 + middle j)
  have below := isBlock_followAll sound.checked.valid.wide sound.mirror Neg.neg (fun i => by rw [Int.subNatNat_eq_coe]; omega) <|
    sound.heardFromAbove_isBlock (j := j) (row := G.rows - 1 - j) (by omega) (.inr ⟨rfl, rfl⟩) (G.margin + S.reach + 1 - middle j)
  simp only [nth_roundAll, nth_tabulate, Nat.add_eq, Nat.sub_eq]
  generalize G.followAll _ _ _ = negative, G.heardFromAbove S _ (G.rows + j) _ _ = positive at above below ⊢
  replace above : G.IsBlock S.stage.radius (nth 0 (0 :: positive) (G.margin + middle j + 1 + t - S.reach))
      fun g => ∑' i : ℕ, G.contribution stages j (S.lowest j + t) g i :=
    isBlock_nth_cons fun c place => by rw [show S.lowest j + t = c - G.margin by unfold State.lowest; omega]; exact above c
  replace below : G.IsBlock S.stage.radius (nth 0 (0 :: negative) (G.margin + S.reach + 1 - middle j - t))
      fun g => ∑' i : ℕ, G.contribution stages (-1 - j) (-(S.lowest j + t)) (fun n => g (-n)) i :=
    isBlock_nth_cons fun c place => by rw [show -(S.lowest j + t) = c - G.margin by unfold State.lowest; omega]; exact below c
  refine isBlock_round (Nat.zero_le _) fun g => ?_
  split
  case isFalse => simp [weigh]
  rw [weigh_add (above.light.mono (Nat.le_add_right _ _)) (below.light.mono (Nat.le_add_right _ _)), pow_zero, one_mul,
    partAt_heard]
  refine (add_le_add (above.le g) (below.le g)).trans ?_
  rw [← mul_add, ← ENNReal.tsum_add]
  refine mul_le_mul' le_rfl (le_of_eq_of_le (tsum_congr fun i => congrArg _ ?_) (tsum_halves_le _))
  rw [contribution, contribution, ← Lattice.filter_neg, ← Lattice.weight_neg, ← Lattice.law_neg (pairRounds_isOdd _)]
  simp only [neg_neg, sub_sub_cancel, Lattice.point_neg]

/-- The square is a lower bound for the sum of the codes of two neighbors. -/
theorem heardTwice_isBlock {K : ℕ} (small : K ≤ 2 * S.stage.radius) (i column : ℕ) :
    G.IsBlock K (nth 0 (G.heardTwice S K i) column)
      fun g => (G.lattice.heardTwice (pairRounds stages) i (column - G.columns)).sum fun n => g (n.1 + n.2) := by
  have blocks := sound.heard_isBlock i
  have short (t : ℕ) : nth 0 (G.heard S i) t < 2 ^ (G.width * (2 * S.stage.radius + K + 1)) :=
    (blocks t).short.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))
  have light := (Light.join (count := S.span) (fun t => (blocks t).light) short (Nat.succ_pos _) (Nat.succ_pos _)).1
  have below := below_join (count := S.span) (fun t => (blocks t).light) short (Nat.succ_pos _) (Nat.succ_pos _)
    fun t => (blocks t).below
  simp only [heardTwice, nth_roundAll, nth_tabulate]
  generalize join _ S.span _ = all at light below ⊢
  refine isBlock_round sound.checked.valid.scale_fits fun g => ?_
  split
  case isFalse => simp [weigh]
  cases Nat.ble (G.columns + middle i - S.reach) column
  case false => simp [weigh]
  cases position : Nat.sub (2 * i + 2 + G.columns + 2 * S.reach - 2 * middle i) column
  case zero => simp [weigh]
  next u =>
  replace position : 2 * i + 1 - (column - G.columns) - 2 * S.lowest i = u := by
    rw [Nat.sub_eq] at position
    unfold State.lowest
    omega
  rw [Bool.cond_true, nth_cons_succ]
  refine (digits_split_le ..).trans ((digits_shiftRight_le ..).trans ?_)
  cases check : G.isModest all
  case false => simp
  rw [Bool.cond_true, Nat.pow_eq, sq]
  simp only [Lattice.heardTwice, Weighting.sum_map, Weighting.sum_restrict, Weighting.sum_prod]
  rw [← Weighting.sum_const_mul]
  refine below.mul below light (modest_of_check light check) has_room _ _ ?_
  rintro p a ⟨a', slot₁, at₁⟩ q b ⟨b', slot₂, at₂⟩
  -- A slot that is used holds only pairs whose coarse values have the right sum.
  have multiple : (2 * S.stage.radius + K + 1 : ℕ) * (p.1 + q.1 - 2 * S.lowest i - u) =
      (a + b - ((2 * S.stage.radius + K + 1) * u : ℕ) - a' - b' : ℤ) := by rw [at₁, at₂, Nat.cast_mul]; ring
  have unique := eq_zero_of_small_multiple multiple
  clear multiple at₁ at₂
  generalize (2 * S.stage.radius + K + 1) * u = start at unique ⊢
  split_ifs <;> first | exact bot_le | exact (congrArg g (by omega)).le | omega

/-- With the offsets and the rule, this becomes a lower bound for what an unpinned vertex sends. -/
theorem sent_isBlock {s : Stage} {route : Table}
    (check : G.implements route (2 * s.radius + 1) (s.sendSlot S.stage (s.sumRadius S.stage + s.offsetRadius S.stage)) = true)
    (i column : ℕ) : G.IsBlock s.radius (nth 0 (G.sent S s route i) column)
      (G.lattice.sent (s.pairRound S.stage) (pairRounds stages) i (column - G.columns)).sum := by
  obtain ⟨modest, offsets⟩ := sound.checked.types_spec i fun τ => s.pairOffset S.stage τ + s.offsetRadius S.stage
  refine isBlock_followAll sound.checked.valid.wide check (s.pairSend S.stage) (s.sendSlot_eq _ _)
    (E := fun column g => G.lattice.vertexWeight i * ((G.lattice.types (G.lattice.point i)).restrict (Free G.N)).sum fun τ =>
      (G.lattice.heardTwice (pairRounds stages) i (column - G.columns)).sum fun n => g (n.1 + n.2 + s.pairOffset S.stage τ))
    (fun column => ?_) column
  have sums := sound.heardTwice_isBlock (K := s.sumRadius S.stage) (min_le_right _ _) i column
  rw [nth_roundAll, nth_map (f := (Nat.mul · _)) (Nat.zero_mul _)]
  refine isBlock_round sound.checked.valid.tapScale_fits fun g => ?_
  refine (sums.below.mul offsets sums.light modest has_room _ (fun n τ => g (n + s.pairOffset S.stage τ))
    fun n a sum τ b offset => ?_).trans_eq ?_
  · split
    exacts [(congrArg g (by omega)).le, bot_le]
  · simp only [Weighting.sum_const_mul]
    rw [Weighting.sum_comm, mul_left_comm]

/-- **One more round.** -/
theorem next {s : Stage} {pinned route table mirror : Table} {comb : ℕ}
    (neighbors : Tabulates pinned (G.neighborWeights G.pinnedChance))
    (stored : Tabulates table (G.nextRow S s route comb)) (check : G.routesWork s S.stage route mirror comb = true)
    (reach : ℕ) : G.Sound (s :: stages) ⟨s, s.pairTop S.stage, pinned, table, comb, mirror, reach⟩ := by
  simp only [routesWork, Bool.and_eq_true, Nat.beq_eq] at check
  obtain ⟨⟨⟨route, mirror⟩, mask⟩, disjoint⟩ := check
  refine ⟨sound.checked, rfl, mirror, fun i k => (G.lattice.sent (s.pairRound S.stage) (pairRounds stages) i k).sum,
    fun i => G.lattice.pinned i, fun i => ?_, sound.checked.boundsNeighbors neighbors sound.checked.pinnedChance_le,
    fun i j g => ?_⟩
  · obtain row | row := stored i <;> simp only [row]
    exacts [nextRow_isStrand sound.checked.valid mask disjoint (sound.sent_isBlock route i), ⟨.nil, .nil⟩]
  · rw [pairRounds, ← sound.stage]
    exact sound.checked.valid.fine.sent_le (s.pairRound S.stage) _ i j g

end Sound
end Weights
end ConcreteGap.Certificate
