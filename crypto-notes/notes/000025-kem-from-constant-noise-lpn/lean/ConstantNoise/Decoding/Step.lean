import ConstantNoise.Coins.Search

/-!
# The choice of the step

The square root of the probability, in units of √α, falls from above 0.998 to 0.256 over the 20,736 hybrids. A step with
few guesses is expensive to use, so it is taken only if its fall δ is large. The required falls add up to less than
the whole, so some step has its own, and then the solver needs at most 8 · 10^11 / α runs.

Neighbouring steps share their parameters. The kernel checks the 127 ranges in exact arithmetic.
-/

namespace ConstantNoise.Decoding
open Real

/-- A lower bound on the probability of a good partition, for any number of guesses from `lo` to `hi`. -/
def goodChance (lo hi : ℕ) : ℚ := 321 * lo * (812 * (1367653 - hi : ℕ) ^ 27 / 1368000 ^ 29)

/-- An upper bound on the probability of an exceptional partition. -/
def exceptionalChance (J : ℕ) : ℚ := (321 * J ^ 3 + J * 321 ^ 3) / 6 * (29 / 1368000) ^ 4

/-- After these blocks of 128 tosses, the search holds a good partition with probability 0.5185. -/
def Finds (rule : SearchRule) (blocks J : ℕ) (p p' : ℝ) : Prop :=
  ∀ {C : Type} (draw : Law C) (toss : C → Law Bool) (good null : C → Prop), goodChance J J ≤ draw.pr good →
    (draw.pr fun c => ¬good c ∧ ¬null c) ≤ exceptionalChance J → (∀ c, null c → (toss c).pr (· = true) ≤ p) →
    (∀ c, good c → p' ≤ (toss c).pr (· = true)) → 0.5185 ≤ (search rule draw toss 128 blocks).pr good

/-- With `J` guesses, the gap between `p` and `p'` pays for the search and for the reading, which sees few heads. -/
def Affordable (J : ℕ) (α p p' : ℝ) : Prop :=
  0 ≤ p ∧ p < p' ∧ ∃ (rule : SearchRule) (blocks reads : ℕ), Finds rule blocks J p p' ∧ 272 ≤ reads * info p p' ∧
    reads * p' ≤ 124 * 10 ^ 9 + 1 ∧ (reads + blocks * 128 : ℕ) * α ≤ 8 * 10 ^ 11

section Numbers
variable {K : Type} [Field K] [LinearOrder K]

/-- A lower bound on exp(x) for x ≥ 0. -/
def expBelow (x : K) : K := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120

/-- The numerical conditions of `sequential_search`, with its letters. A partition is good with probability `t` and
exceptional with probability `ω t`. It starts with the credit `s`, and a good one is kept with probability `g`. A toss
has the information `I α`, and the search settles at the rate `ν` for each unit of information. It runs until its chance
of not having settled is exp(-x). The last two conditions bound its success and the number of runs. -/
abbrev Suitable (t ω s g ε ν x I : K) : Prop :=
  (0 < t ∧ 0 ≤ ω ∧ 0 ≤ s ∧ s ≤ 1 ∧ 0 < g ∧ 0 < ν ∧ ν ≤ 1 / 400 ∧ 0 ≤ x ∧ 1 / 2 ^ 45 ≤ I ∧ 128 * ε ≤ 1) ∧
    1 / expBelow s ≤ 1 - g ∧ ν * (s + 2 * ε) ≤ t * (g + ω) ∧ 5185 / 10000 ≤ g / (g + ω) * (1 - 1 / expBelow x) ∧
    x / (197 / 100 * ν * I) + 272 / I + 129 ≤ 8 * 10 ^ 11

end Numbers

theorem exp_neg_le {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1 / expBelow x := by
  rw [exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by unfold expBelow; positivity) (le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg h 6))
  simp [expBelow, Finset.sum_range_succ, Nat.factorial]

/-- A number of tosses is rounded up to whole units. -/
theorem exists_multiple {y unit : ℝ} (y0 : 0 ≤ y) (pos : 0 < unit) : ∃ m : ℕ, y ≤ m * unit ∧ m * unit ≤ y + unit := by
  refine ⟨⌈y / unit⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg y0 pos.le)).le pos.le
  rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this

variable {α : ℝ} {J : ℕ}

/-- A fall of the root from `c + δ` to `c` is affordable if the numerical conditions hold. -/
theorem Suitable.affordable {c δ t ω s g ε ν x I : ℝ} (h : Suitable t ω s g ε ν x I) (α0 : 1 / 2 ^ 105 ≤ α) (α1 : α ≤ 1)
    (c0 : 0 < c) (δ0 : 0 < δ) (c1 : c + δ ≤ 1) (ht : t ≤ goodChance J J) (hω : exceptionalChance J ≤ ω * t)
    (hε : 2 * δ ≤ ε * c) (hI : I ≤ δ ^ 2 * (c / (c + δ))) (heads : 272 / I * (c + δ) ^ 2 ≤ 124 * 10 ^ 9) :
    Affordable J α (c ^ 2 * α) ((c + δ) ^ 2 * α) := by
  obtain ⟨⟨t0, ω0, s0, s1, g0, ν0, ν1, x0, I0, short⟩, θ, brief, found, runs⟩ := h
  have αpos : 0 < α := lt_of_lt_of_le (by positivity) α0
  have Ipos : 0 < I := lt_of_lt_of_le (by positivity) I0
  have sq1 : (c + δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) c1
  have lt : c ^ 2 * α < (c + δ) ^ 2 * α := mul_lt_mul_of_pos_right (by nlinarith only [c0, δ0]) αpos
  have le1 : (c + δ) ^ 2 * α ≤ 1 := by nlinarith only [sq1, α1, αpos]
  -- A toss has the information I α, and the relative gap is at most ε.
  have informative : I * α ≤ info (c ^ 2 * α) ((c + δ) ^ 2 * α) := by
    rw [info_mul αpos]
    have := info_sq c0 (le_add_of_nonneg_right δ0.le)
    rw [add_sub_cancel_left] at this
    exact mul_le_mul_of_nonneg_right (hI.trans this) αpos.le
  have close : |(c + δ) ^ 2 * α - c ^ 2 * α| ≤ ε * max (c ^ 2 * α) ((c + δ) ^ 2 * α) := by
    have ε0 : 0 ≤ ε := by by_contra neg; nlinarith only [not_le.1 neg, hε, c0, δ0]
    rw [abs_of_pos (sub_pos.2 lt), max_eq_right lt.le, ← sub_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ αpos.le
    nlinarith only [mul_le_mul_of_nonneg_right hε c0.le, mul_le_mul_of_nonneg_right hε δ0.le, mul_nonneg ε0 (sq_nonneg δ)]
  have gap : NarrowGap (c ^ 2 * α) ((c + δ) ^ 2 * α) ε :=
    { range₀ := ⟨by positivity, lt.le.trans le1⟩, range₁ := ⟨by positivity, le1⟩, close, narrow := by linarith only [short]
      visible := le_trans (le_trans (by norm_num) (mul_le_mul I0 α0 (by positivity) Ipos.le)) informative }
  have tuning : Tuning ε t ω s g ν 128 :=
    { shares := ⟨t0.le, ω0⟩, credit := s1, survival := ⟨g0, (exp_neg_le s0).trans θ⟩, slow := ⟨ν0.le, ν1⟩, rate := brief
      short := mod_cast short }
  obtain ⟨rule, searches⟩ := sequential_search gap tuning
  -- Round up the numbers of tosses for the search and for the reading.
  obtain ⟨blocks, enough, few⟩ := exists_multiple (y := x / (197 / 100 * ν * I)) (unit := 128 * α) (by positivity)
    (by positivity)
  obtain ⟨reads, enough', few'⟩ := exists_multiple (y := 272 / I) (by positivity) αpos
  refine ⟨by positivity, lt, rule, blocks, reads, fun draw toss good null hgood hother low high => ?_, ?_, ?_, ?_⟩
  · -- The search has settled, except with probability exp(-x).
    refine le_trans ?_ (searches draw toss good null blocks (ht.trans hgood) (hother.trans hω)
      (fun c hc => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 lt.le) (sub_nonpos.2 (low c hc)))
      fun c hc => mul_nonneg (sub_nonneg.2 lt.le) (sub_nonneg.2 (high c hc)))
    refine le_trans (le_trans (by norm_num) found) (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (by positivity))
    refine le_trans (exp_le_exp.2 (neg_le_neg ?_)) (exp_neg_le x0)
    rw [div_le_iff₀ (by positivity)] at enough
    have := mul_le_mul_of_nonneg_left informative (show 0 ≤ ν * blocks by positivity)
    push_cast
    linarith only [enough, this]
  · rw [div_le_iff₀ Ipos] at enough'
    linarith only [enough', mul_le_mul_of_nonneg_left informative (Nat.cast_nonneg (α := ℝ) reads)]
  · linarith only [mul_le_mul_of_nonneg_right few' (sq_nonneg (c + δ)), heads, le1]
  · push_cast
    linarith only [few, few', runs, α1]

/-! ## The ranges of steps -/

/-- The fall `δ` is enough for the steps `lo` to `hi`, where the root lies between `low` and `high`. -/
abbrev Passes (lo hi : ℕ) (low high δ s x : ℚ) : Prop :=
  let t := goodChance lo hi
  let ω := exceptionalChance hi / t
  let g := 1 - 1 / expBelow s
  let ε := 2 * δ / low
  let I := δ ^ 2 * (low / (low + δ))
  0 < δ ∧ 0 < low ∧ high ≤ 1 ∧ 272 / I * high ^ 2 ≤ 124 * 10 ^ 9 ∧ Suitable t ω s g ε (t * (g + ω) / (s + 2 * ε)) x I

theorem Suitable.cast {t ω s g ε ν x I : ℚ} (h : Suitable t ω s g ε ν x I) : Suitable (t : ℝ) ω s g ε ν x I := by
  simpa only [Suitable, expBelow, ← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ), Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using h

theorem Passes.affordable {lo hi : ℕ} {low high δ s x c : ℚ} (h : Passes lo hi low high δ s x) (α0 : 1 / 2 ^ 105 ≤ α)
    (α1 : α ≤ 1) (hlo : lo ≤ J) (hhi : J ≤ hi) (above : low ≤ c) (below : c + δ ≤ high) :
    Affordable J α (c ^ 2 * α) ((c + δ) ^ 2 * α) := by
  obtain ⟨δ0, low0, high1, heads, suitable⟩ := h
  have c0 := low0.trans_le above
  have ht : goodChance lo hi ≤ goodChance J J := by unfold goodChance; gcongr
  have hω : exceptionalChance J ≤ exceptionalChance hi / goodChance lo hi * goodChance lo hi := by
    rw [div_mul_cancel₀ _ suitable.1.1.ne']; unfold exceptionalChance; gcongr
  have hε : 2 * δ ≤ 2 * δ / low * c := by rw [div_mul_eq_mul_div, le_div_iff₀ low0]; gcongr
  have hI : δ ^ 2 * (low / (low + δ)) ≤ δ ^ 2 * (c / (c + δ)) :=
    mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith only [above, δ0]))
      (sq_nonneg δ)
  have few : 272 / (δ ^ 2 * (low / (low + δ))) * (c + δ) ^ 2 ≤ 124 * 10 ^ 9 := le_trans (by gcongr) heads
  exact suitable.cast.affordable α0 α1 (mod_cast c0) (mod_cast δ0) (mod_cast below.trans high1) (mod_cast ht)
    (mod_cast hω) (mod_cast hε) (mod_cast hI) (mod_cast few)

/-- The ranges cover the steps after `J`, and take the root from `c` down to no less than 0.256. An entry gives the number
of steps, and δ, s and x in units of 10^-8, 10^-2 and 10^-3. -/
def covers : List (ℕ × ℕ × ℕ × ℕ) → (J : ℕ) → (c : ℚ) → Bool
  | [], J, c => J = 20736 ∧ 256 / 1000 ≤ c
  | (count, δ, s, x) :: rest, J, c =>
    Passes (J + 1) (J + count) (c - count * (δ / 10 ^ 8)) c (δ / 10 ^ 8) (s / 100) (x / 1000) &&
      covers rest (J + count) (c - count * (δ / 10 ^ 8))

/-- The ranges. The required fall drops from 0.002 for one guess to 0.000026 for 20,736 guesses. -/
def plan : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 195034, 12, 732), (1, 136532, 10, 732), (1, 110917, 9, 732), (1, 95746, 9, 732), (1, 85435, 8, 732),
    (1, 77851, 8, 732), (1, 71976, 8, 732), (1, 67244, 7, 732), (1, 63332, 7, 732), (1, 60030, 7, 732),
    (1, 57194, 7, 732), (1, 54724, 7, 732), (1, 52547, 6, 732), (1, 50606, 6, 732), (1, 48865, 6, 732),
    (1, 47292, 6, 732), (2, 45862, 6, 732), (2, 43350, 6, 732), (2, 41210, 6, 732), (2, 39358, 6, 732),
    (2, 37735, 6, 732), (2, 36294, 5, 732), (2, 35007, 5, 732), (2, 33847, 5, 732), (3, 32796, 5, 732),
    (3, 31388, 5, 732), (3, 30147, 5, 732), (3, 29043, 5, 732), (3, 28052, 5, 732), (3, 27156, 5, 732),
    (4, 26342, 5, 732), (4, 25362, 5, 732), (4, 24484, 4, 732), (4, 23690, 4, 732), (5, 22969, 4, 732),
    (5, 22155, 4, 732), (5, 21422, 4, 732), (6, 20758, 4, 732), (6, 20038, 4, 732), (6, 19388, 4, 732),
    (7, 18799, 4, 732), (7, 18176, 4, 732), (8, 17611, 4, 732), (8, 17027, 4, 732), (9, 16498, 4, 732),
    (9, 15959, 4, 732), (10, 15471, 4, 732), (10, 14978, 4, 732), (11, 14531, 3, 732), (12, 14082, 3, 732),
    (12, 13638, 3, 732), (13, 13234, 3, 732), (14, 12836, 3, 732), (15, 12446, 3, 732), (16, 12067, 3, 732),
    (17, 11699, 3, 732), (18, 11344, 3, 732), (19, 11003, 3, 732), (20, 10675, 3, 732), (21, 10361, 3, 732),
    (23, 10061, 3, 732), (24, 9761, 3, 732), (26, 9477, 3, 732), (27, 9197, 3, 732), (29, 8933, 3, 732),
    (31, 8680, 3, 733), (33, 8428, 3, 733), (35, 8184, 3, 733), (37, 7949, 3, 733), (39, 7723, 3, 733),
    (42, 7506, 3, 733), (44, 7294, 3, 733), (47, 7096, 3, 734), (50, 6898, 3, 734), (53, 6707, 3, 734),
    (56, 6527, 2, 736), (60, 6350, 3, 735), (64, 6177, 3, 735), (68, 6013, 3, 736), (72, 5851, 3, 736),
    (76, 5698, 3, 737), (81, 5551, 3, 738), (86, 5406, 3, 738), (92, 5268, 3, 739), (97, 5134, 3, 740),
    (103, 5006, 3, 741), (110, 4884, 3, 743), (117, 4763, 3, 744), (124, 4649, 3, 746), (132, 4538, 3, 748),
    (140, 4431, 3, 750), (149, 4328, 3, 752), (158, 4230, 3, 755), (168, 4135, 4, 751), (179, 4044, 4, 754),
    (190, 3956, 4, 757), (202, 3873, 4, 761), (214, 3792, 4, 765), (228, 3714, 4, 769), (242, 3639, 4, 774),
    (257, 3568, 5, 770), (273, 3501, 5, 776), (290, 3436, 5, 782), (308, 3373, 6, 779), (327, 3314, 6, 786),
    (348, 3258, 6, 794), (370, 3203, 7, 792), (393, 3152, 7, 801), (417, 3102, 7, 811), (443, 3056, 8, 811),
    (471, 3012, 8, 823), (501, 2970, 8, 836), (532, 2931, 10, 828), (565, 2892, 10, 842), (600, 2857, 11, 847),
    (638, 2824, 11, 865), (678, 2793, 13, 862), (720, 2764, 13, 882), (765, 2737, 15, 883), (813, 2712, 15, 907),
    (864, 2689, 16, 923), (918, 2668, 18, 930), (975, 2649, 19, 951), (1036, 2632, 21, 964), (1101, 2618, 23, 981),
    (1170, 2605, 25, 1002), (860, 2585, 26, 1018)]

theorem plan_covers : covers plan 0 (998 / 1000) = true := by decide +kernel

/-- **The choice of the step.** If `q J` is the probability in hybrid `J`, then some step has an affordable gap. -/
theorem exists_affordable_step (q : ℕ → ℝ) (α0 : 1 / 2 ^ 105 ≤ α) (α1 : α ≤ 1) (first : 0.998 ^ 2 * α < q 0)
    (last : q 20736 ≤ 0.256 ^ 2 * α) : ∃ J < 20736, ∃ p p', q (J + 1) ≤ p ∧ p' < q J ∧ Affordable (J + 1) α p p' := by
  have αpos : 0 < α := lt_of_lt_of_le (by positivity) α0
  suffices ∀ ranges J (c : ℚ), covers ranges J c = true → c ^ 2 * α < q J →
      ∃ J < 20736, ∃ p p', q (J + 1) ≤ p ∧ p' < q J ∧ Affordable (J + 1) α p p' from
    this _ _ _ plan_covers (lt_of_eq_of_lt (by norm_num) first)
  intro ranges
  induction ranges with
  | nil =>
    intro J c h high
    obtain ⟨rfl, le⟩ := of_decide_eq_true h
    have : (0.256 : ℝ) ≤ c := le_trans (by norm_num) (Rat.cast_le.2 le)
    exact absurd (last.trans (by gcongr)) (not_le.2 high)
  | cons range rest ih =>
    obtain ⟨count, units, s, x⟩ := range
    intro J c h high
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    generalize (units / 10 ^ 8 : ℚ) = δ at h
    rcases lt_or_ge (((c - count * δ : ℚ) : ℝ) ^ 2 * α) (q (J + count)) with later | fallen
    · exact ih _ _ h.2 later
    -- The root has fallen enough within this range, so one of its steps has.
    obtain ⟨i, hi, below, above⟩ := exists_step (fun i => q (J + count - i))
      (fun i => ((c - count * δ + i * δ : ℚ) : ℝ) ^ 2 * α) (K := count) (by simpa using fallen) (by simpa using high)
    have bound : ∀ ranges J c, covers ranges J c = true → J ≤ 20736 := fun ranges => by
      induction ranges with
      | nil => exact fun J c h => (of_decide_eq_true h).1.le
      | cons range rest ih => exact fun J c h => (Nat.le_add_right _ _).trans (ih _ _ (Bool.and_eq_true_iff.1 h).2)
    have := bound _ _ _ h.2
    have δ0 := h.1.1
    have steps : (i + 1 : ℚ) ≤ count := mod_cast hi
    refine ⟨J + count - (i + 1), by omega, _, _, ?_, ?_, h.1.affordable (c := c - count * δ + i * δ) α0 α1 (by omega)
      (by omega) (le_add_of_nonneg_right (by positivity)) (by nlinarith only [steps, δ0])⟩
    · rwa [show J + count - (i + 1) + 1 = J + count - i by omega]
    · exact lt_of_eq_of_lt (by push_cast; ring) above

end ConstantNoise.Decoding
