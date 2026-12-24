import LossyFunctions.Permutable.Midpoint

/-!
# A long path, built by halving

The path is given at the multiples of `2 ^ H`. A rule then fills in the midpoint of each interval from the heights at
its ends, again and again. The height at one place can be found by following `H` nested intervals.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Function

/-- A path that takes `n` flat steps and `n` rising steps in each block of `2 * n`. It says how to merge two piles of
`n` cards. -/
structure IsMerge (n : ℕ) (R : ℕ → ℕ) : Prop where
  step : ∀ z, Climbs 1 (R z) (R (z + 1))
  balanced : ∀ p, R (p * (2 * n)) = p * n

/-- The path with its steps `y` and `y + 1` exchanged. Only the height between them changes. -/
def reflect (y : ℕ) (R : ℕ → ℕ) (z : ℕ) : ℕ := if z = y + 1 then R y + R (y + 2) - R (y + 1) else R z

variable {n y H i : ℕ} {R R' Q : ℕ → ℕ}

namespace IsMerge

theorem climbs (h : IsMerge n R) {z z' : ℕ} (le : z ≤ z') : R z ≤ R z' ∧ R z' + z ≤ R z + z' := by
  induction z', le using Nat.le_induction with
  | base => omega
  | succ z' _ ih => have ⟨_, _⟩ := h.step z'; omega

theorem le_self (h : IsMerge n R) (z : ℕ) : R z ≤ z := by
  have start := h.balanced 0
  have := h.climbs z.zero_le
  simp only [zero_mul] at start
  omega

theorem reflect (h : IsMerge n R) (inside : ¬ 2 * n ∣ y + 1) : IsMerge n (reflect y R) where
  step z := by
    have ⟨_, _⟩ := h.step y
    have ⟨_, _⟩ := h.step (y + 1)
    have ⟨_, _⟩ := h.step z
    unfold Climbs Permutable.reflect
    grind
  balanced p := (ite_eq_right fun e => inside ⟨p, by rw [← e, mul_comm]⟩).trans (h.balanced p)

end IsMerge

/-- The midpoint of the interval number `u` among those of length `2 ^ (i + 1)`. -/
def center (i u : ℕ) : ℕ := (2 * u + 1) * 2 ^ i

/-- A rule gives the height there, from the heights `a` and `b` at the two ends. -/
abbrev Rule : Type := (i u a b : ℕ) → ℕ

/-- One halving: the old heights `R` go to the even places, and the midpoints `M` between them. -/
def interleave (R M : ℕ → ℕ) (z : ℕ) : ℕ := if z % 2 = 0 then R (z / 2) else M (z / 2)

/-- The path after `H` halvings. -/
def fill (q : Rule) : (H : ℕ) → (R : ℕ → ℕ) → ℕ → ℕ
  | 0, R => R
  | i + 1, R => fill q i (interleave R fun u => q i u (R u) (R (u + 1)))

/-- The merge of piles of `2 ^ h` cards that a rule describes. -/
def Rule.merge (q : Rule) (h : ℕ) : ℕ → ℕ := fill q (h + 1) (· * 2 ^ h)

variable {q q' : Rule}

@[simp] theorem interleave_even (R M : ℕ → ℕ) (u : ℕ) : interleave R M (2 * u) = R u := by simp [interleave]

@[simp] theorem interleave_odd (R M : ℕ → ℕ) (u : ℕ) : interleave R M (2 * u + 1) = M u :=
  (ite_eq_right (by omega)).trans (congrArg M (by omega))

@[simp] theorem interleave_two (R M : ℕ → ℕ) (u : ℕ) : interleave R M (2 * u + 2) = R (u + 1) :=
  interleave_even R M (u + 1)

@[simp] theorem interleave_three (R M : ℕ → ℕ) (u : ℕ) : interleave R M (2 * u + 3) = M (u + 1) :=
  interleave_odd R M (u + 1)

theorem mul_two_pow_succ (u i : ℕ) : u * 2 ^ (i + 1) = 2 * u * 2 ^ i := by ring

theorem div_two_pow_succ (y i : ℕ) : y / 2 ^ (i + 1) = y / 2 ^ i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]

theorem fill_mul (u : ℕ) : fill q H R (u * 2 ^ H) = R u := by
  induction H generalizing R u with
  | zero => simp [fill]
  | succ H ih => rw [fill, mul_two_pow_succ, ih, interleave_even]

/-- The path obeys the rule at the intervals of length up to `2 ^ H`. -/
def Obeys (q : Rule) (H : ℕ) (Q : ℕ → ℕ) : Prop :=
  ∀ i < H, ∀ u, Q (center i u) = q i u (Q (u * 2 ^ (i + 1))) (Q ((u + 1) * 2 ^ (i + 1)))

theorem obeys_fill : Obeys q H (fill q H R) := by
  induction H generalizing R with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ H ih =>
    intro i lt u
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact ih i lt u
    · rw [fill_mul, fill_mul, fill, center, fill_mul, interleave_odd]

theorem Obeys.fill_eq (h : Obeys q H Q) : fill q H (fun u => Q (u * 2 ^ H)) = Q := by
  induction H with
  | zero => simp [fill]
  | succ H ih =>
    refine .trans (congrArg (fill q H) (funext fun z => ?_)) (ih fun i lt => h i (by omega))
    obtain ⟨u, rfl | rfl⟩ := z.even_or_odd'
    · rw [interleave_even, mul_two_pow_succ]
    · exact (interleave_odd _ _ u).trans (h H H.lt_succ_self u).symm

/-- The rule always chooses a height through which some path goes. -/
def Rule.Sound (q : Rule) : Prop :=
  ∀ i u a b, Climbs (2 * 2 ^ i) a b → Climbs (2 ^ i) a (q i u a b) ∧ Climbs (2 ^ i) (q i u a b) b

theorem Rule.Sound.step (hq : q.Sound) (hR : ∀ u, Climbs (2 ^ H) (R u) (R (u + 1))) (z : ℕ) :
    Climbs 1 (fill q H R z) (fill q H R (z + 1)) := by
  induction H generalizing R with
  | zero => exact hR z
  | succ H ih =>
    refine ih fun z => ?_
    have both (u) := hq H u _ _ (pow_succ' 2 H ▸ hR u)
    obtain ⟨u, rfl | rfl⟩ := z.even_or_odd'
    · simpa using (both u).1
    · simpa using (both u).2

theorem climbs_blocks (h u : ℕ) : Climbs (2 ^ (h + 1)) (u * 2 ^ h) ((u + 1) * 2 ^ h) := by
  have := Nat.two_pow_pos h
  rw [Climbs, add_one_mul, pow_succ]
  omega

theorem Rule.Sound.isMerge (hq : q.Sound) (h : ℕ) : IsMerge (2 ^ h) (q.merge h) where
  step := hq.step (climbs_blocks h)
  balanced p := by rw [← pow_succ', Rule.merge, fill_mul]

/-! ## Exchanging two steps disturbs few intervals -/

/-- The interval contains the step `y`, or follows the one that does. There are two of each length. -/
def Beside (y i u : ℕ) : Prop := u = y / 2 ^ (i + 1) ∨ u = y / 2 ^ (i + 1) + 1

instance {u : ℕ} : Decidable (Beside y i u) := inferInstanceAs (Decidable (_ ∨ _))

theorem beside_of_mem {u : ℕ} (low : u * 2 ^ (i + 1) ≤ y + 1) (high : y + 1 ≤ (u + 1) * 2 ^ (i + 1)) : Beside y i u := by
  have below := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (i + 1))).2 high
  have above := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (i + 1))).2
    (low.trans (Nat.add_le_add_left (Nat.two_pow_pos (i + 1)) y))
  rw [Nat.add_div_right _ (Nat.two_pow_pos _)] at above
  unfold Beside
  omega

/-- To change the height at `y + 1`, write out the midpoints of those intervals, and keep the rule at the others. -/
theorem fill_patched (inside : ¬ 2 ^ H ∣ y + 1) (same : ∀ z ≠ y + 1, Q z = fill q H R z)
    (patched : ∀ i < H, ∀ u a b, q' i u a b = if Beside y i u then Q (center i u) else q i u a b) : fill q' H R = Q := by
  refine .trans (congrArg _ (funext fun u => ?_)) (Obeys.fill_eq fun i lt u => ?_)
  · rw [same _ fun e => inside ⟨u, by rw [← e, mul_comm]⟩, fill_mul]
  rw [patched i lt]
  split_ifs with far
  · rfl
  have away (z) (low : u * 2 ^ (i + 1) ≤ z) (high : z ≤ (u + 1) * 2 ^ (i + 1)) :=
    same z fun e => far (beside_of_mem (e ▸ low) (e ▸ high))
  have low : u * 2 ^ (i + 1) ≤ center i u := mul_two_pow_succ u i ▸ Nat.mul_le_mul_right _ (by omega)
  have high : center i u ≤ (u + 1) * 2 ^ (i + 1) := mul_two_pow_succ _ i ▸ Nat.mul_le_mul_right _ (by omega)
  rw [away _ low high, away _ le_rfl (low.trans high), away _ (low.trans high) le_rfl, obeys_fill i lt]

/-- Those midpoints, and the two steps, depend on the rule at those intervals alone. -/
theorem fill_local (same : ∀ i < H, ∀ u, Beside y i u → q i u = q' i u)
    (start : ∀ z, y / 2 ^ H ≤ z → z ≤ y / 2 ^ H + 2 → R z = R' z) :
    (∀ z, y ≤ z → z ≤ y + 2 → fill q H R z = fill q' H R' z) ∧
      ∀ i < H, ∀ u, Beside y i u → fill q H R (center i u) = fill q' H R' (center i u) := by
  induction H generalizing R R' with
  | zero => exact ⟨by simpa [fill] using start, by simp⟩
  | succ H ih =>
    have half := div_two_pow_succ y H
    have middle (u) (h : Beside y H u) : q H u (R u) (R (u + 1)) = q' H u (R' u) (R' (u + 1)) := by
      have := h.imp id id
      rw [same H H.lt_succ_self u h, start u (by omega) (by omega), start (u + 1) (by omega) (by omega)]
    obtain ⟨steps, centers⟩ := ih (R := interleave R fun u => q H u (R u) (R (u + 1)))
      (R' := interleave R' fun u => q' H u (R' u) (R' (u + 1))) (fun i lt => same i (by omega)) fun z _ _ => by
        unfold interleave
        split_ifs
        exacts [start _ (by omega) (by omega), middle _ (by unfold Beside; omega)]
    refine ⟨steps, fun i lt u h => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact centers i lt u h
    · simpa only [fill, center, fill_mul, interleave_odd] using middle u h

end LossyFunctions.Permutable
