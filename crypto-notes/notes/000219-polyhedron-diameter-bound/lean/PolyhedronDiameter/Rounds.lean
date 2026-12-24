import PolyhedronDiameter.Rounds.Levels
import PolyhedronDiameter.Rounds.Steps

/-!
# Rounds (Section 8.1)

A round makes steps until all levels split between the same two windows (Lemma 8.2). Nearly every element can then move
down in one window or the other, so one of the windows lowers the potential by nearly a quarter (Lemma 8.3).
-/

namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {𝒦 : List (Family V)} {level : V → ℕ} {ρ ε q P : ℝ} {r : ℕ}

local notation "n" => (Fintype.card V : ℝ)

/-- What a round needs of its parameters: `P` steps are enough for `r` levels that are ε-small. -/
structure Admissible (ρ ε q P : ℝ) (r : ℕ) : Prop where
  pos : 0 < ρ
  le_one : ρ ≤ 1
  nonneg : 0 ≤ ε
  ratio : 1 ≤ q
  steps : r * (256 * ε * ℓ ρ * q / ρ ^ 4) ≤ P

theorem Admissible.mono {ε' : ℝ} (par : Admissible ρ ε q P r) (nonneg : 0 ≤ ε') (le : ε' ≤ ε) : Admissible ρ ε' q P r := by
  have hℓ := zero_le_one.trans (one_le_ℓ par.pos par.le_one)
  have hq := zero_le_one.trans par.ratio
  have pos := par.pos
  exact { par with nonneg, steps := le_trans (by gcongr) par.steps }

theorem Admissible.steps_nonneg (par : Admissible ρ ε q P r) : 0 ≤ P := by
  simpa using (par.mono le_rfl par.nonneg).steps

/-- If every element outside the sets `Y j` moves down with the `A j` or with the `B j`, then the average of the two new
potentials is about 3/4 of the old one. -/
theorem potential_moveDown {A B Y : ℕ → Finset V} {m : ℝ} (top : ∀ x, level x ≤ r) (hm : 0 ≤ m)
    (cover : ∀ j < r, atLevel level (j + 1) ⊆ A j ∪ B j ∪ Y j) (few : ∀ j < r, #(Y j) ≤ m) :
    potential (moveDown level A) + potential (moveDown level B) ≤ 3 / 2 * potential level + 2 ^ r * m := by
  have each (x : V) : height (moveDown level A x) + height (moveDown level B x) ≤
      3 / 2 * height (level x) + ∑ j ∈ range r, weightOn (Y j) (2 ^ j) x := by
    have nonneg (j) (_ : j ∈ range r) : 0 ≤ weightOn (Y j) (2 ^ j) x := weightOn_nonneg _ (by positivity) x
    obtain bottom | ⟨j, hj⟩ := (level x).eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ j, level x = j + 1)
    · simpa [moveDown, bottom, height] using sum_nonneg nonneg
    have lt : j < r := by have := top x; omega
    have aside := single_le_sum nonneg (mem_range.2 lt)
    have pos : (0 : ℝ) < 2 ^ j := by positivity
    have lower : height j ≤ 2 ^ j := by unfold height; split_ifs <;> linarith
    have upper : height (j + 1) = 2 * 2 ^ j := by simp [height, pow_succ']
    have somewhere := cover j lt (mem_atLevel.2 hj)
    simp only [moveDown, hj, Nat.add_sub_cancel, mem_union] at somewhere ⊢
    rw [weightOn_apply] at aside
    split_ifs at aside ⊢ <;> first | linarith | tauto
  have total := sum_le_sum fun x (_ : x ∈ univ) => each x
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm] at total
  refine total.trans (add_le_add le_rfl ?_)
  calc ∑ j ∈ range r, ∑ x, weightOn (Y j) (2 ^ j) x ≤ ∑ j ∈ range r, 2 ^ j * m :=
        sum_le_sum fun j hj =>
          (sum_weightOn _ _).trans_le (mul_le_mul_of_nonneg_left (few j (mem_range.1 hj)) (by positivity))
    _ = (2 ^ r - 1) * m := by rw [← sum_mul, geom_sum_eq (by norm_num)]; norm_num
    _ ≤ 2 ^ r * m := by linarith

variable [Nonempty V]

/-- The state of a round after `k` steps in all, when the union of the current minor is `K`. -/
def InRound (ρ ε q : ℝ) (r : ℕ) (level : V → ℕ) (k : ℕ) (K : Family V) : Prop :=
  ∃ steps : ℕ → ℕ, ∑ j ∈ range r, steps j = k ∧
    ∀ j < r, ∃ w, AfterSteps ρ ε q (scale V q j) (atLevel level (j + 1)) (steps j) K w

theorem Small.inRound {K : Family V} (small : Small ε q r K level) (hq : 1 ≤ q) : InRound ρ ε q r level 0 K :=
  ⟨0, by simp, fun j _ => ⟨_, (scale_succ (V := V) q j ▸ small.inside (j + 1)).afterSteps
    (scale_succ (V := V) q j ▸ (scale_pos hq _).le)⟩⟩

/-- Equation (8.5): a round has at most `P` steps. -/
theorem InRound.steps_le {k : ℕ} {K : Family V} (state : InRound ρ ε q r level k K) (par : Admissible ρ ε q P r)
    (hK : IsComplex K) : k ≤ P := by
  obtain ⟨steps, rfl, state⟩ := state
  calc ((∑ j ∈ range r, steps j : ℕ) : ℝ) ≤ ∑ _j ∈ range r, 256 * ε * ℓ ρ * q / ρ ^ 4 := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun j hj =>
          (state j (mem_range.1 hj)).choose_spec.steps_le hK par.pos par.le_one (scale_pos par.ratio j)
    _ ≤ P := by simpa using par.steps

omit [Nonempty V] in
theorem InRound.mono {k : ℕ} {K L : Family V} (state : InRound ρ ε q r level k K) (hL : IsComplex L) (le : L ⊆ K) :
    InRound ρ ε q r level k L :=
  state.imp fun _ state => ⟨state.1, fun j hj => (state.2 j hj).imp fun _ state => state.mono hL le⟩

/-- If some level does not split between the windows, then a step can be made at it. -/
theorem InRound.step {k j : ℕ} {K L R : Family V} (state : InRound ρ ε q r level k K) (par : Admissible ρ ε q P r)
    (hK : IsComplex K) (hL : IsComplex L) (hR : IsComplex R) (sub : L ⊆ K) (hj : j < r)
    (stuck : ¬AlmostSplit ρ ε (scale V q j) L R (atLevel level (j + 1))) :
    ∃ T ∈ L ∩ R, InRound ρ ε q r level (k + 1) (link K T) := by
  obtain ⟨steps, rfl, state⟩ := state
  obtain ⟨T, hT, further⟩ := ((state j hj).choose_spec.step hK hL hR sub par.pos par.le_one par.ratio
    (scale_pos par.ratio j)).resolve_left stuck
  refine ⟨T, hT, fun i => steps i + if i = j then 1 else 0, by simp [sum_add_distrib, hj], fun i hi => ?_⟩
  obtain rfl | ne := eq_or_ne i j
  · simpa using further
  · simpa [ne] using (state i hi).imp fun _ other => other.mono (hK.link (sub (mem_inter.1 hT).1)) (hK.link_subset T)

/-- **Lemma 8.2.** There are two minors of length `w` between which every positive level almost splits. -/
theorem exists_splitting_windows (par : Admissible ρ ε q P r) (convex : IsConvex 𝒦)
    (small : Small ε q r (unionOf 𝒦) level) {w : ℕ} (hw : 1 ≤ w) (long : (2 * P + 2) * w ≤ 𝒦.length) :
    ∃ ℒ ℛ, (IsMinor ℒ 𝒦 ∧ ℒ.length = w) ∧ (IsMinor ℛ 𝒦 ∧ ℛ.length = w) ∧
      ∀ j < r, AlmostSplit ρ ε (scale V q j) (unionOf ℒ) (unionOf ℛ) (atLevel level (j + 1)) := by
  -- After at most `P` steps there is still room for two windows.
  have room {k : ℕ} (hk : k ≤ P) : k * (2 * w) + 2 * w ≤ 𝒦.length := by
    have : (k * (2 * w) + 2 * w : ℝ) ≤ 𝒦.length := by linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg w)]
    exact_mod_cast this
  -- If no windows split all levels, then the steps go on for ever.
  by_contra! never
  suffices forever : ∀ k, ∃ ℳ, IsMinor ℳ 𝒦 ∧ ℳ.length + k * (2 * w) = 𝒦.length ∧ InRound ρ ε q r level k (unionOf ℳ) by
    obtain ⟨k, hk⟩ := exists_nat_gt P
    obtain ⟨ℳ, minor, -, state⟩ := forever k
    exact hk.not_ge (state.steps_le par (minor.isComplex_unionOf convex))
  intro k
  induction k with
  | zero =>
    have := room (k := 0) (by simpa using par.steps_nonneg)
    exact ⟨𝒦, .of_infix List.infix_rfl (List.ne_nil_of_length_pos (by omega)) convex, by simp, small.inRound par.ratio⟩
  | succ k ih =>
    obtain ⟨ℳ, minor, length, state⟩ := ih
    have hℳ := minor.isConvex convex
    have hK := minor.isComplex_unionOf convex
    have := room (state.steps_le par hK)
    have leftLength : (ℳ.take w).length = w := by rw [List.length_take]; omega
    have rightLength : (ℳ.drop (ℳ.length - w)).length = w := by rw [List.length_drop]; omega
    have left := IsMinor.of_infix (ℳ.take_prefix w).isInfix (List.ne_nil_of_length_pos (by omega)) hℳ
    have right := IsMinor.of_infix (ℳ.drop_suffix (ℳ.length - w)).isInfix (List.ne_nil_of_length_pos (by omega)) hℳ
    obtain ⟨j, hj, stuck⟩ := never _ _ ⟨left.trans minor, leftLength⟩ ⟨right.trans minor, rightLength⟩
    obtain ⟨T, hT, next⟩ := state.step par hK (left.isComplex_unionOf hℳ) (right.isComplex_unionOf hℳ)
      (left.unionOf_subset hℳ) hj stuck
    rw [mem_inter] at hT
    have := room (next.steps_le par (hK.link (left.unionOf_subset hℳ hT.1)))
    rw [Nat.succ_mul k] at this ⊢
    obtain ⟨𝒩, between, shorter, inside⟩ := hℳ.between_windows (by omega) hT.1 hT.2
    exact ⟨𝒩, between.trans minor, by omega, next.mono (between.isComplex_unionOf hℳ) inside⟩

/-- **Lemma 8.3, one round.** At a cost of `4 * P + 4` in length, the potential falls by nearly a quarter. -/
theorem one_round (par : Admissible ρ ε q P r) (convex : IsConvex 𝒦) (small : Small ε q r (unionOf 𝒦) level)
    (long : 2 * P + 2 ≤ 𝒦.length) :
    ∃ ℳ level', IsMinor ℳ 𝒦 ∧ 𝒦.length ≤ (4 * P + 4) * ℳ.length ∧ Small (ε + ρ) q r (unionOf ℳ) level' ∧
      potential level' ≤ 3 / 4 * potential level + 2 ^ (r + 1) * ε * n := by
  obtain ⟨w, hw, fits, wide⟩ : ∃ w : ℕ, 1 ≤ w ∧ (2 * P + 2) * w ≤ 𝒦.length ∧ 𝒦.length ≤ (4 * P + 4) * w := by
    have pos : 0 < 2 * P + 2 := by linarith [par.steps_nonneg]
    have one := (one_le_div pos).2 long
    have hw := (Nat.one_le_floor_iff _).2 one
    refine ⟨_, hw, (le_div_iff₀' pos).1 (Nat.floor_le (zero_le_one.trans one)), ?_⟩
    linarith [(div_lt_iff₀' pos).1 (Nat.lt_floor_add_one (𝒦.length / (2 * P + 2))),
      mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 hw) pos.le]
  obtain ⟨ℒ, ℛ, left, right, split⟩ := exists_splitting_windows par convex small hw fits
  choose! Y _ few A _ scarceLeft scarceRight using split
  -- Either window can be kept, with the elements that are scarce in it moved down.
  have keep {ℳ} (window : IsMinor ℳ 𝒦) {A : ℕ → Finset V}
      (scarce : ∀ j < r, SmallInside ρ (scale V q j) (unionOf ℳ) (A j)) :=
    (small.mono (window.isComplex_unionOf convex) (window.unionOf_subset convex) par.ratio).moveDown
      (window.isComplex_unionOf convex) par.pos.le par.ratio scarce
  have average := potential_moveDown (A := A) (B := fun j => (atLevel level (j + 1) \ Y j) \ A j) small.le_top
    (mul_nonneg (mul_nonneg zero_le_four par.nonneg) (Nat.cast_nonneg _))
    (fun j _ x hx => by simp only [mem_union, mem_sdiff]; tauto) few
  -- Keep the one that leaves the smaller potential.
  rw [pow_succ]
  obtain better | better := le_total (potential (moveDown level A))
    (potential (moveDown level fun j => (atLevel level (j + 1) \ Y j) \ A j))
  · exact ⟨ℒ, _, left.1, left.2 ▸ wide, keep left.1 scarceLeft, by linarith⟩
  · exact ⟨ℛ, _, right.1, right.2 ▸ wide, keep right.1 scarceRight, by linarith⟩

/-- **Many rounds.** The costs multiply, the allowance grows by ρ each time, and the potential decays geometrically. -/
theorem many_rounds (par : Admissible ρ ε q P r) (convex : IsConvex 𝒦) (small : Small ρ q r (unionOf 𝒦) level) (N : ℕ)
    (allowance : N * ρ ≤ ε) (long : (4 * P + 4) ^ N ≤ 𝒦.length) :
    ∃ ℳ level', IsMinor ℳ 𝒦 ∧ 𝒦.length ≤ (4 * P + 4) ^ N * ℳ.length ∧ Small ((N + 1) * ρ) q r (unionOf ℳ) level' ∧
      potential level' ≤ (3 / 4) ^ N * potential level + 4 * (2 ^ (r + 1) * ε * n) := by
  have hP := par.steps_nonneg
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have two : (0 : ℝ) ≤ 2 ^ (r + 1) := by positivity
  induction N with
  | zero =>
    exact ⟨𝒦, level, .of_infix List.infix_rfl (List.ne_nil_of_length_pos (by simpa using long : 1 ≤ 𝒦.length)) convex,
      by simp, by simpa using small, by linarith [mul_nonneg (mul_nonneg two par.nonneg) hn]⟩
  | succ N ih =>
    have cost : 0 < (4 * P + 4) ^ N := pow_pos (by linarith) N
    rw [Nat.cast_succ] at allowance ⊢
    rw [pow_succ] at long
    obtain ⟨ℳ, level₁, minor, length, small₁, decayed⟩ :=
      ih (by linarith [par.pos]) ((le_mul_of_one_le_right cost.le (by linarith)).trans long)
    obtain ⟨𝒩, level₂, minor₂, length₂, small₂, decayed₂⟩ :=
      one_round (par.mono (mul_nonneg (by positivity) par.pos.le) allowance) (minor.isConvex convex) small₁
        (by linarith [le_of_mul_le_mul_left (long.trans length) cost])
    refine ⟨𝒩, level₂, minor₂.trans minor, ?_, by rwa [add_one_mul], ?_⟩
    · rw [pow_succ, mul_assoc]
      exact length.trans (mul_le_mul_of_nonneg_left length₂ cost.le)
    · rw [pow_succ (3 / 4)]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left allowance two) hn]

end PolyhedronDiameter
