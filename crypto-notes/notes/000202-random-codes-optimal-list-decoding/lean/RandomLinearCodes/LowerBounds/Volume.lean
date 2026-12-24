import RandomLinearCodes.LowerBounds.Codes
import Shared.Algebra.Codes.Volume
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.BinaryCalculus
import Shared.LinearAlgebra.GrowthTactic

/-!
# The volume argument (Section 5.2)

Over a small alphabet, a Hamming ball whose radius is close to `1 - R` contains exponentially many codewords on average,
because one of the spheres inside it does.
-/

noncomputable section

open Finset Filter Real Topology

namespace RandomLinearCodes

variable {n q L : ℕ} {R δ ε ρ : ℝ}

/-- Count the pairs of a word and a codeword at distance `j` in two ways. -/
theorem card_mul_sphere_le {A : Type} [Fintype A] [DecidableEq A] {C : Finset (Fin n → A)} {j : ℕ}
    (h : ∀ y, #{c ∈ C | hammingDist y c = j} ≤ L) :
    #C * (n.choose j * (Fintype.card A - 1) ^ j) ≤ Fintype.card A ^ n * L := by
  simpa using card_mul_le_card_mul (s := C) (t := univ) (fun c y => hammingDist y c = j)
    (fun c _ => (Code.card_sphere c j).ge) fun y _ => h y

/-- A sphere of relative radius `x` with a random center contains about `2^(n · crowding q R x)` words of a code of
rate `R`. The sphere is *crowded* if this exponent is positive. -/
def crowding (q : ℕ) (R x : ℝ) : ℝ := binaryEntropy x + x * logb 2 (q - 1) - (1 - R) * logb 2 q

/-- The list size is at least the average number of codewords on a sphere inside the radius. -/
theorem CodeExists.crowding_le (code : CodeExists n q R δ L) (hR : 0 < R) {j : ℕ} (hjn : j ≤ n) (hj : j ≤ δ * n) :
    (2 : ℝ) ^ (n * crowding q R (j / n)) ≤ (n + 1) * L := by
  obtain ⟨hn, two⟩ := code.nontrivial hR
  obtain ⟨A, _, _, C, hq, size, decodable⟩ := code.exists_finset hR
  have count := (Nat.cast_le (α := ℝ)).2 <| card_mul_sphere_le (C := C) (j := j) fun y =>
    le_trans (card_le_card (monotone_filter_right C fun _ _ => le_of_eq)) (decodable j hj y)
  push_cast [hq, Nat.cast_sub (one_le_two.trans two)] at count
  have q_gt : (0 : ℝ) < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 two)
  have q_pos : (0 : ℝ) < q := by linarith
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have choose := (div_le_iff₀' (by positivity)).1 (two_rpow_binaryEntropy_div_le_choose hjn)
  calc (2 : ℝ) ^ (n * crowding q R (j / n))
      = (q : ℝ) ^ (R * n) * 2 ^ (n * binaryEntropy (j / n)) * ((q : ℝ) - 1) ^ j / (q : ℝ) ^ n := by
        rw [← rpow_natCast _ j, ← rpow_natCast _ n, ← two_rpow_mul_logb q_pos, ← two_rpow_mul_logb q_pos,
          ← two_rpow_mul_logb q_gt, ← rpow_add two_pos, ← rpow_add two_pos, ← rpow_sub two_pos, crowding]
        congr 1
        field_simp
        ring
    _ ≤ #C * ((n + 1) * n.choose j) * ((q : ℝ) - 1) ^ j / (q : ℝ) ^ n := by gcongr
    _ ≤ (n + 1) * L := by
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left count (show (0 : ℝ) ≤ n + 1 by positivity)]

/-- If some sphere inside the radius is crowded, then long codes have exponential lists. -/
theorem exponential_lists {x c : ℝ} (hR : 0 < R) (h0 : 0 < x) (h1 : x < 1) (hx : x ≤ δ) (hc : c < crowding q R x) :
    ∀ᶠ n : ℕ in atTop, ∀ L, CodeExists n q R δ L → (2 : ℝ) ^ (c * n) < L := by
  obtain ⟨d, hd, hcd⟩ : ∃ d > 0, d + c < crowding q R x := ⟨(crowding q R x - c) / 2, by linarith, by linarith⟩
  have rounded : Tendsto (fun n : ℕ => (⌊x * n⌋₊ / n : ℝ)) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop h0.le).comp tendsto_natCast_atTop_atTop
  have limit : Tendsto (fun n : ℕ => crowding q R (⌊x * n⌋₊ / n)) atTop (𝓝 (crowding q R x)) :=
    (Continuous.tendsto (f := crowding q R) (by unfold crowding; fun_prop) x).comp rounded
  have polynomial : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) < 2 ^ (d * n) := by growth
  filter_upwards [limit.eventually (lt_mem_nhds hcd), polynomial] with n crowded polynomial L code
  have floor_le := Nat.floor_le (show 0 ≤ x * n by positivity)
  refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ n + 1 by positivity)
  calc (n + 1 : ℝ) * 2 ^ (c * n) < 2 ^ (d * n) * 2 ^ (c * n) := mul_lt_mul_of_pos_right polynomial (by positivity)
    _ ≤ 2 ^ (n * crowding q R (⌊x * n⌋₊ / n)) := by
        rw [← rpow_add two_pos, ← add_mul, mul_comm]
        exact rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left crowded.le n.cast_nonneg)
    _ ≤ (n + 1) * L := code.crowding_le hR (Nat.cast_le.1 (floor_le.trans (mul_le_of_le_one_left n.cast_nonneg h1.le)))
        (floor_le.trans (mul_le_mul_of_nonneg_right hx n.cast_nonneg))

/-- The conclusion of Proposition 5.1. -/
def LargeAlphabet (ρ ε : ℝ) (q : ℕ) : Prop := 1 / ρ < q ∧ max (ρ * logb 2 (1 / ρ)) (binaryEntropy ρ - 2 / q) ≤ ε * logb 2 q

/-- If no sphere inside the radius `1 - ρ` is crowded, then the alphabet is large. -/
theorem largeAlphabet_of_not_crowded (two : 2 ≤ q) (hR : 0 < R) (hε : 0 < ε) (hρ : ρ = R + ε) (h1 : ρ < 1)
    (h : ∀ x, 0 < x → x ≤ 1 - ρ → crowding q R x ≤ 0) : LargeAlphabet ρ ε q := by
  have q_gt : (0 : ℝ) < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 two)
  have q_pos : (0 : ℝ) < q := by linarith
  have ρ_pos : 0 < ρ := by linarith
  have typical : 1 - (q - 1) / q = (1 / q : ℝ) := by field_simp; ring
  have log_typical := logb_div (b := 2) q_gt.ne' q_pos.ne'
  -- The sphere of radius `1 - 1/q` has `q^(n - o(n))` words, so it is crowded.
  have inside : 1 - ρ < (q - 1) / q := by
    by_contra! le
    have := h _ (div_pos q_gt q_pos) le
    rw [crowding, binaryEntropy, log_typical, congrArg (logb 2) typical, logb_one_div] at this
    linarith [mul_pos hR (logb_pos one_lt_two (sub_pos.1 q_gt))]
  have volume : binaryEntropy ρ + (1 - ρ) * logb 2 ((q - 1) / q) ≤ ε * logb 2 q := by
    have := h _ (sub_pos.2 h1) le_rfl
    rw [crowding, binaryEntropy_one_sub, show R = ρ - ε by linarith] at this
    rw [log_typical]
    linarith
  refine ⟨(one_div_lt ρ_pos q_pos).2 (by linarith), max_le (le_trans ?_ volume) (le_trans ?_ volume)⟩
  · rw [binaryEntropy, logb_one_div]
    linarith [mul_le_mul_of_nonneg_left (logb_two_le_logb_two (sub_pos.2 h1) inside.le) (sub_pos.2 h1).le]
  · have log_le : logb 2 (q / (q - 1)) ≤ (q / (q - 1) - 1) / (1 / 2) :=
      div_le_div₀ (sub_nonneg.2 ((one_le_div q_gt).2 (by linarith))) (log_le_sub_one_of_pos (div_pos q_pos q_gt))
        (by norm_num) (by linarith [one_sub_inv_le_log_of_pos (two_pos (α := ℝ))])
    have : (1 - ρ) * logb 2 (q / (q - 1)) ≤ 2 / q :=
      (mul_le_mul inside.le log_le (logb_nonneg one_lt_two ((one_le_div q_gt).2 (by linarith))) (div_pos q_gt q_pos).le).trans_eq
        (by field_simp; ring)
    rw [← inv_div, logb_inv] at this
    linarith

/-- **The volume bound,** for all alphabets at once: a long code has a large alphabet or exponential lists. -/
theorem largeAlphabet_of_short_lists (hR : 0 < R) (hε : 0 < ε) (hρ : ρ = R + ε) (h1 : ρ < 1) : ∃ c > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ q L, CodeExists n q R (1 - ρ) L → (L : ℝ) ≤ 2 ^ (c * n) → LargeAlphabet ρ ε q := by
  -- Each alphabet that is not large has a crowded sphere, and so exponential lists.
  have each (q : ℕ) : ∀ᶠ c : ℝ in 𝓝 0,
      ∀ᶠ n : ℕ in atTop, ∀ L, CodeExists n q R (1 - ρ) L → (L : ℝ) ≤ 2 ^ (c * n) → LargeAlphabet ρ ε q := by
    by_cases! h : ∀ x, 0 < x → x ≤ 1 - ρ → crowding q R x ≤ 0
    · exact .of_forall fun c => .of_forall fun n L code _ => largeAlphabet_of_not_crowded (code.nontrivial hR).2 hR hε hρ h1 h
    · obtain ⟨x, h0, hx, crowded⟩ := h
      filter_upwards [gt_mem_nhds crowded] with c hc
      exact (exponential_lists hR h0 (by linarith) hx hc).mono fun n long L code short => absurd (long L code) short.not_gt
  -- There are only finitely many such alphabets.
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ q ≥ Q, LargeAlphabet ρ ε q := by
    have size : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have bits := ((tendsto_logb_atTop one_lt_two).comp size).const_mul_atTop hε
    refine eventually_atTop.1 ((size.eventually_gt_atTop _).and ?_)
    exact (bits.eventually_ge_atTop (max (ρ * logb 2 (1 / ρ)) (binaryEntropy ρ))).mono fun q =>
      (max_le_max le_rfl (sub_le_self _ (by positivity))).trans
  obtain ⟨c, pos, small⟩ := ((eventually_all_finset (range Q)).2 fun q _ => each q).exists_gt
  refine ⟨c, pos, ?_⟩
  filter_upwards [(eventually_all_finset _).2 small] with n small q L code short
  obtain lt | ge := lt_or_ge q Q
  exacts [small q (mem_range.2 lt) L code short, hQ q ge]

end RandomLinearCodes
