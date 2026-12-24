import DelsarteLimit.Main

/-! # Checks on the definitions

The supremum that defines the program is a true one, and has the known value in a small case. The hypotheses of the
statements can be met, and the conclusions fail without them. The strength of a ripple is what one expects for a random
code and for the code of even words, and at a rational frequency it is a bias in remainders. -/

open Finset Filter Code

namespace DelsarteLimit

/-- `LP` is the least upper bound of the sizes of the solutions. -/
theorem isLUB_LP (N : ℕ) (δ : ℝ) : IsLUB (size N '' {A | Feasible N A ∧ HasDistance A (δ * N)}) (LP N δ) :=
  isLUB_csSup (Set.Nonempty.image _ (exists_solution N δ)) ⟨2 ^ N, by rintro _ ⟨A, hA, rfl⟩; exact hA.1.size_le⟩

/-- The Hamming code: four free bits and three parity bits. -/
def hammingCode : Finset (Fin 7 → Bool) :=
  univ.image fun ((a, b, c, d) : Bool × Bool × Bool × Bool) => ![a, b, c, d, a ^^ b ^^ d, a ^^ c ^^ d, b ^^ c ^^ d]

/-- At length 7 and distance 3, the value of the program is the size of the Hamming code. -/
theorem LP_hamming : LP 7 (3 / 7) = 16 := by
  refine le_antisymm ((isLUB_LP _ _).2 ?_) ?_
  · -- Add Delsarte's inequalities with the weights `(4 - j)²`. All the allowed distances drop out.
    rintro _ ⟨A, ⟨h, hd⟩, rfl⟩
    have table : ∀ w < 8, w = 0 ∨ 3 ≤ w → ∑ j ∈ range 8, (4 - j : ℤ) ^ 2 *
        ∑ i ∈ range (j + 1), (-1 : ℤ) ^ i * w.choose i * (7 - w).choose (j - i) = if w = 0 then 256 else 0 := by
      decide +kernel
    have column (w) (hw : w ∈ range (7 + 1)) :
        ∑ j ∈ range 8, (4 - j : ℝ) ^ 2 * (A w * krawtchouk 7 j w) = if w = 0 then 256 else 0 := by
      by_cases allowed : w = 0 ∨ 3 ≤ w
      · have := congrArg (Int.cast : ℤ → ℝ) (table w (mem_range.1 hw) allowed)
        push_cast at this
        simp only [mul_left_comm _ (A w), ← mul_sum, krawtchouk, this]
        split_ifs with zero <;> simp [zero, h.zero]
      · have low : (w : ℝ) < 3 := by exact_mod_cast show w < 3 by omega
        simp [hd w (by omega) (by push_cast; linarith), show w ≠ 0 by omega]
    have row (j) (_ : j ∈ range 8) : 0 ≤ (4 - j : ℝ) ^ 2 * ∑ w ∈ range (7 + 1), A w * krawtchouk 7 j w :=
      mul_nonneg (sq_nonneg _) (by linarith [(le_div_iff₀ h.size_pos).1 (dual_eq 7 A j ▸ h.dual_nonneg j)])
    have first := single_le_sum row (mem_range.2 (by omega : 0 < 8))
    simp only [krawtchouk_zero_left, mul_one, Nat.cast_zero] at first
    rw [← size] at first
    simp only [mul_sum] at first
    rw [sum_comm, sum_congr rfl column, sum_ite_eq', ite_eq_left (by simp)] at first
    linarith
  · have card : #hammingCode = 16 := by decide +kernel
    have distance : ∀ x ∈ hammingCode, ∀ y ∈ hammingCode, x ≠ y → 3 ≤ hammingDist x y := by decide +kernel
    obtain ⟨-, -, -, le⟩ := delsarte_bound 7 (3 / 7) hammingCode (card_pos.1 (by omega)) fun x hx y hy ne => by
      have : (3 : ℝ) ≤ hammingDist x y := by exact_mod_cast distance x hx y hy ne
      push_cast
      linarith
    simpa [card] using le

/-- There are sequences as near to the curve as we like. -/
theorem exists_nearCurve {δ η : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hη : 0 < η) :
    ∀ᶠ N in atTop, ∃ A, NearCurve δ η N A := by
  obtain ⟨R, above, below⟩ := _root_.exists_between (max_lt (sub_lt_self _ hη) (curve_mem hδ).1)
  rw [max_lt_iff] at above
  obtain ⟨c, -, erased⟩ := erasure δ hδ R ⟨above.2, below⟩
  exact erased.mono fun _ ⟨A, h, hd, total, _⟩ => ⟨A, nearCurve_of_le h hd total.ge above.1.le⟩

/-- There are codes of every size that are at most `N` times binomial, so the hypotheses of `CodesAreUnbiased` are met at
every rate. Start from the whole cube, and keep deleting a word that has at least its share of the weighted pairs. -/
theorem exists_atMostBinomial {N M : ℕ} (hM : M ≤ 2 ^ N) :
    ∃ code : Finset (Fin N → Bool), #code = M ∧ AtMostBinomial N (distanceDistribution code) N := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun w => if w = 0 then 0 else (N.choose w : ℝ)⁻¹ := ⟨_, rfl⟩
  have nonneg (w) : 0 ≤ g w := by rw [hg]; positivity
  obtain ⟨code, card, few⟩ : ∃ code : Finset (Fin N → Bool), #code = M ∧
      ∑ x ∈ code, ∑ y ∈ code, g (hammingDist x y) ≤ N / 2 ^ N * M ^ 2 := by
    induction hM using Nat.decreasingInduction with
    | self =>
      refine ⟨univ, by simp, ?_⟩
      have := sum_distanceDistribution_mul (univ : Finset (Fin N → Bool)) g
      have le : ∑ w ∈ range (N + 1), distanceDistribution (univ : Finset (Fin N → Bool)) w * g w ≤ N := by
        rw [sum_range_succ', hg]
        simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
        refine (sum_le_card_nsmul _ _ 1 fun w hw => mul_inv_le_one_of_le₀ ?_ (by positivity)).trans (by simp)
        exact (feasible_distanceDistribution univ_nonempty).le_choose (mem_range.1 hw)
      rw [this, div_le_iff₀ (by positivity)] at le
      refine le.trans_eq ?_
      simp [field]
    | of_succ M _ ih =>
      obtain ⟨code, card, few⟩ := ih
      obtain ⟨x, hx, share⟩ := exists_le_of_sum_le (s := code) (card_pos.1 (by omega))
        (f := fun _ => ∑ x ∈ code, ∑ y ∈ code, g (hammingDist x y))
        (g := fun x => (M + 1) * ∑ y ∈ code, g (hammingDist x y)) (by simp [← mul_sum, card])
      have total : 0 ≤ ∑ x ∈ code, ∑ y ∈ code, g (hammingDist x y) :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg _
      refine ⟨code.erase x, by rw [card_erase_of_mem hx, card]; rfl, ?_⟩
      simp only [sum_erase_eq_sub hx, sum_sub_distrib, hammingDist_self, hammingDist_comm _ x]
      rw [show g 0 = 0 by simp [hg]]
      push_cast at few
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < M + 1 by positivity)
      have : (0 : ℝ) ≤ N / 2 ^ N := by positivity
      rcases M with - | M
      · simp at share ⊢
        linarith
      · push_cast at *
        nlinarith [mul_le_mul_of_nonneg_left few (M.cast_nonneg (α := ℝ)), M.cast_nonneg (α := ℝ)]
  refine ⟨code, card, fun w pos hw => ?_⟩
  have choose : (0 : ℝ) < N.choose w := by exact_mod_cast Nat.choose_pos (by omega)
  have term := single_le_sum (f := fun w => distanceDistribution code w * g w)
    (fun w _ => mul_nonneg (distanceDistribution_nonneg code w) (nonneg w)) (mem_range.2 (show w < N + 1 by omega))
  rw [sum_distanceDistribution_mul, card] at term
  have := term.trans (div_le_div_of_nonneg_right few M.cast_nonneg)
  rw [hg, mul_div_assoc, sq, mul_self_div_self] at this
  simp only [pos.ne', ↓reduceIte, mul_inv_le_iff₀ choose] at this
  rw [binomialEntry, size_distanceDistribution, card]
  exact this.trans_eq (by ring)

/-- `BeyondElias` agrees with the definition of the Elias–Bassalygo distance in Section 13. -/
theorem beyondElias_iff {R ρ₀ x : ℝ} (h₀ : ρ₀ ∈ Set.Icc 0 (1 / 2)) (entropy : Real.binEntropy ρ₀ / Real.log 2 = 1 - R) :
    BeyondElias R x ↔ 2 * ρ₀ * (1 - ρ₀) < x ∧ x ≤ 1 / 2 := by
  have compare {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 (1 / 2)) : 1 - R < Real.binEntropy ρ / Real.log 2 ↔ ρ₀ < ρ := by
    rw [← entropy, div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two)]
    exact Real.binEntropy_strictMonoOn.lt_iff_lt (by simpa using h₀) (by simpa using hρ)
  constructor
  · rintro ⟨ρ, hρ, rfl, lt⟩
    have := (compare ⟨hρ.1.le, hρ.2⟩).1 lt
    constructor <;> nlinarith [hρ.2, h₀.2, sq_nonneg (1 - 2 * ρ)]
  · rintro ⟨lt, le⟩
    obtain ⟨r, r0, hr⟩ : ∃ r, 0 ≤ r ∧ r ^ 2 = 1 - 2 * x := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
    have above : ρ₀ < (1 - r) / 2 := by
      by_contra! below
      nlinarith [h₀.2]
    exact ⟨(1 - r) / 2, ⟨h₀.1.trans_lt above, by linarith⟩, by linarith,
      (compare ⟨h₀.1.trans above.le, by linarith⟩).2 above⟩

/-- The average histogram of a random code does not ripple. If the entries after the zeroth are `κ` times binomial,
then at every frequency but `0` the ripples are exponentially faint. -/
theorem ripple_binomial {x θ : ℝ} (hx : x ∈ Set.Ioo 0 1) (hθ : Real.cos θ < 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (N : ℕ) (A : ℕ → ℝ) (κ : ℝ), 0 < size N A →
      (∀ w ∈ Icc 1 N, A w = κ * binomialEntry N A w) → ripple N A x θ ≤ |κ| * (2 * r ^ N) := by
  have rest := sub_pos.2 hx.2
  obtain ⟨z, hz⟩ : ∃ z, z = x * Complex.exp (θ * Complex.I) + (1 - x : ℝ) := ⟨_, rfl⟩
  have inside : ‖z‖ < 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos, hz]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linarith [mul_pos (mul_pos hx.1 rest) (sub_pos.2 hθ), congrArg (x ^ 2 * ·) (Real.sin_sq_add_cos_sq θ)]
  refine ⟨max ‖z‖ (1 - x), ⟨rest.trans_le (le_max_right _ _), max_lt inside (sub_lt_self _ hx.1)⟩,
    fun N A κ pos h => ?_⟩
  have binomial : ripple N A x θ = ‖κ * (z ^ N - (1 - x : ℝ) ^ N)‖ := by
    rw [ripple, hz, add_pow, show range (N + 1) = insert 0 (Icc 1 N) by ext; simp; omega, sum_insert (by simp)]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, add_sub_cancel_left,
      mul_sum]
    refine congrArg _ (sum_congr rfl fun w hw => ?_)
    have := Nat.choose_pos (mem_Icc.1 hw).2
    rw [h w hw, mul_div_cancel_right₀ _ (by unfold binomialEntry; positivity), mul_assoc (w : ℂ), Complex.exp_nat_mul]
    push_cast
    ring
  rw [binomial, norm_mul, Complex.norm_real, Real.norm_eq_abs, two_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg κ)
  rw [norm_pow, norm_pow, Complex.norm_of_nonneg rest.le]
  gcongr <;> simp

/-- Erasing the short distances does not itself make ripples. At every rate below the curve there are solutions whose
ripples are exponentially faint, away from the minimum distance and from frequency `0`. So the conclusions of `Ripples`
and `CurveIsBiased` fail below the curve. -/
theorem exists_without_ripples {δ R x₁ a : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 2)) (hR : R ∈ Set.Ioo 0 (curve δ))
    (hx₁ : δ < x₁) (ha : a < 1) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∃ A, Feasible N A ∧ HasDistance A (δ * N) ∧ size N A = 2 ^ (R * N) ∧
      ∀ x ∈ Set.Icc x₁ (1 / 2), ∀ θ, Real.cos θ ≤ a → ripple N A x θ ≤ Real.exp (-c * N) := by
  obtain ⟨c, hc, erased⟩ := erasure δ hδ R hR
  obtain ⟨m, hm, lt⟩ := _root_.exists_between (lt_min hc (lt_min (show 0 < 2 * (x₁ - δ) ^ 2 by nlinarith)
    (mul_pos (half_pos hδ.1) (sub_pos.2 ha))))
  simp only [lt_min_iff] at lt
  refine ⟨m / 2, half_pos hm, ?_⟩
  filter_upwards [erased, eventually_poly_le_exp 3 1 (half_pos hm), eventually_gt_atTop 0]
    with N ⟨A, h, hd, total, close⟩ poly hN
  refine ⟨A, h, hd, total, fun x hx θ hθ => ?_⟩
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have x₀ : 0 < x := by linarith [hδ.1, hx.1]
  have rest : 0 < 1 - x := by linarith [hx.2]
  -- The window is a bell curve around `x N`.
  have window {w : ℕ} (hw : w ≤ N) :
      N.choose w * x ^ w * (1 - x) ^ (N - w) ≤ Real.exp (-(2 * (w / N - x) ^ 2) * N) := by
    have gap := pinsker (x := w / N) (ξ := x) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hw) pos.le⟩
      ⟨x₀, by linarith⟩
    rw [mul_assoc, mul_comm (x ^ w), Sheet.pow_mul_pow_eq_exp rest x₀ hN hw]
    refine (mul_le_mul_of_nonneg_right (choose_le_two_rpow_binaryEntropy hw) (Real.exp_pos _).le).trans ?_
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left gap pos.le, congrArg ((N : ℝ) * ·) (binaryEntropy_mul_log_two (w / N))]
  have tail {w : ℕ} (hw : w ≤ N) (low : w < δ * N) : N.choose w * x ^ w * (1 - x) ^ (N - w) ≤ Real.exp (-m * N) := by
    have := (div_lt_iff₀ pos).2 low
    refine (window hw).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ pos.le))
    nlinarith [hx.1]
  -- The binomial sequence gives `z ^ N`.
  obtain ⟨z, hz⟩ : ∃ z, z = x * Complex.exp (θ * Complex.I) + (1 - x : ℝ) := ⟨_, rfl⟩
  have inside : ‖z‖ ≤ Real.exp (-m) := by
    refine le_trans ?_ (Real.one_sub_le_exp_neg m)
    have small : m ≤ x * (1 - x) * (1 - Real.cos θ) :=
      lt.2.2.le.trans (mul_le_mul (by nlinarith [hx.1, hx.2]) (by linarith) (by linarith) (by positivity))
    have : m ≤ 1 := by nlinarith [Real.neg_one_le_cos θ, sq_nonneg (1 - 2 * x), mul_pos x₀ rest]
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_left (by linarith), hz]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linarith [congrArg (x ^ 2 * ·) (Real.sin_sq_add_cos_sq θ), sq_nonneg m]
  have split : ripple N A x θ = ‖z ^ N - (1 - x : ℝ) ^ N + ∑ w ∈ Icc 1 N,
      (N.choose w * x ^ w * (1 - x) ^ (N - w) * (A w / binomialEntry N A w - 1) : ℝ) *
        Complex.exp (w * θ * Complex.I)‖ := by
    rw [ripple, hz, add_pow, show range (N + 1) = insert 0 (Icc 1 N) by ext; simp; omega, sum_insert (by simp)]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, add_sub_cancel_left,
      ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun w hw => ?_)
    rw [mul_assoc (w : ℂ), Complex.exp_nat_mul]
    push_cast
    ring
  have first : ‖z ^ N‖ ≤ Real.exp (-m * N) := by
    rw [norm_pow, mul_comm, Real.exp_nat_mul]
    gcongr
  have second : ‖((1 - x : ℝ) ^ N : ℂ)‖ ≤ Real.exp (-m * N) := by
    rw [norm_pow, Complex.norm_of_nonneg rest.le]
    simpa using tail N.zero_le (by simpa using mul_pos hδ.1 pos)
  have third := norm_sum_weights_le (N := N) (t := Icc 1 N) (B := Real.exp (-m * N))
    (f := fun w => (N.choose w * x ^ w * (1 - x) ^ (N - w) * (A w / binomialEntry N A w - 1) : ℝ) *
      Complex.exp (w * θ * Complex.I)) (fun w hw => by grind) (Real.exp_pos _).le fun w hw => by
    obtain ⟨w₀, hw⟩ := mem_Icc.1 hw
    rw [norm_mul, show (w * θ * Complex.I : ℂ) = (w * θ : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity)]
    rcases lt_or_ge (w : ℝ) (δ * N) with low | high
    · simpa [hd w w₀ low] using tail hw low
    · have entry : 0 < binomialEntry N A w := by
        have := h.size_pos
        have := Nat.choose_pos hw
        unfold binomialEntry
        positivity
      rw [div_sub_one entry.ne', abs_div, abs_of_pos entry]
      refine (mul_le_of_le_one_left (by positivity) ((window hw).trans (Real.exp_le_one_iff.2 ?_))).trans
        (((div_le_iff₀ entry).2 (close w high)).trans (by gcongr; exact lt.1.le))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) pos.le
  calc _ ≤ 3 * (N + 1) ^ 1 * Real.exp (-m * N) := by
        rw [split]
        refine (norm_add_le _ _).trans ?_
        nlinarith [norm_sub_le (z ^ N) ((1 - x : ℝ) ^ N), Real.exp_pos (-m * N)]
    _ ≤ Real.exp (m / 2 * N) * Real.exp (-m * N) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-! ## Two codes that ripple -/

/-- The words of even weight. -/
def evenCode (N : ℕ) : Finset (Fin N → Bool) := {x | Even (hammingDist x fun _ => false)}

theorem sum_evenCode {N : ℕ} {x : Fin N → Bool} (hx : x ∈ evenCode N) (a b : ℂ) :
    2 * ∑ y ∈ evenCode N, a ^ hammingDist x y * b ^ (N - hammingDist x y) = (b + a) ^ N + (b - a) ^ N := by
  have cube (a : ℂ) : ∑ y, a ^ hammingDist x y * b ^ (N - hammingDist x y) = (b + a) ^ N := by
    simp only [← prod_ite_eq_pow]
    rw [← Fintype.prod_sum fun l c => if x l = c then b else a, prod_congr rfl (g := fun _ => b + a)]
    · simp
    · intro l _
      cases x l <;> simp [add_comm]
  have parity (y) : Even (hammingDist x y) ↔ y ∈ evenCode N := by
    have := hammingDist_eq_dotProduct (p := 2) (fun _ => false) x y
    simp only [evenCode, mem_filter, mem_univ, true_and, ← ZMod.natCast_eq_zero_iff_even] at hx ⊢
    rw [this, hx, show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_zero, zero_add]
  rw [sub_eq_add_neg b, ← cube, ← cube, ← sum_add_distrib, mul_sum, ← sum_subset (subset_univ (evenCode N))]
  · exact sum_congr rfl fun y hy => by rw [((parity y).2 hy).neg_pow]; ring
  · exact fun y _ hy => by rw [(Nat.not_even_iff_odd.1 (mt (parity y).1 hy)).neg_pow]; ring

/-- The even words of length `N = n + 1` are half of the cube and at most twice binomial, and their ripple of frequency
`π` tends to `1`. So the conclusion of `CodesAreUnbiased` fails for `p = 2`. -/
theorem evenCode_ripples (n : ℕ) (x : ℝ) :
    #(evenCode (n + 1)) = 2 ^ n ∧ AtMostBinomial (n + 1) (distanceDistribution (evenCode (n + 1))) 2 ∧
      ripple (n + 1) (distanceDistribution (evenCode (n + 1))) x Real.pi =
        |1 + (1 - 2 * x) ^ (n + 1) - 2 * (1 - x) ^ (n + 1)| := by
  have zero : (fun _ => false) ∈ evenCode (n + 1) := by simp [evenCode]
  have card : (#(evenCode (n + 1)) : ℂ) = 2 ^ n := by
    have := sum_evenCode zero 1 1
    simp only [one_pow, mul_one, sum_const, nsmul_eq_mul, sub_self, zero_pow n.succ_ne_zero] at this
    linear_combination this / 2
  have card' : #(evenCode (n + 1)) = 2 ^ n := by exact_mod_cast card
  have total := size_distanceDistribution (evenCode (n + 1))
  rw [card'] at total
  refine ⟨card', fun w _ hw => ?_, ?_⟩
  · refine ((feasible_distanceDistribution ⟨_, zero⟩).le_choose (by omega)).trans_eq ?_
    rw [binomialEntry, total]
    push_cast
    field_simp
    ring
  have pairs := pairSum_add_diagonal (evenCode (n + 1)) fun u v =>
    (-x : ℂ) ^ hammingDist u v * (1 - x) ^ (n + 1 - hammingDist u v)
  have all : ∑ u ∈ evenCode (n + 1), ∑ v ∈ evenCode (n + 1),
      (-x : ℂ) ^ hammingDist u v * (1 - x) ^ (n + 1 - hammingDist u v) = 2 ^ n * (((1 - 2 * x) ^ (n + 1) + 1) / 2) := by
    rw [sum_congr rfl (g := fun _ => ((1 - 2 * x : ℂ) ^ (n + 1) + 1) / 2) fun u hu => ?_, sum_const, nsmul_eq_mul, card]
    have := sum_evenCode hu (-x) (1 - x)
    rw [show (1 - x + -x : ℂ) = 1 - 2 * x by ring, show (1 - x - -x : ℂ) = 1 by ring, one_pow] at this
    linear_combination this / 2
  rw [all, pairSum_hammingDist _ fun w => (-x : ℂ) ^ w * (1 - x) ^ (n + 1 - w)] at pairs
  simp only [hammingDist_self, pow_zero, one_mul, Nat.sub_zero, sum_const, nsmul_eq_mul, card] at pairs
  rw [ripple, ← Real.norm_eq_abs, ← Complex.norm_real]
  refine congrArg _ (mul_left_cancel₀ (show (2 : ℂ) ^ n / 2 ≠ 0 by simp) ?_)
  rw [mul_sum, sum_congr rfl fun w hw => ?_, eq_sub_of_add_eq pairs]
  · push_cast
    ring
  · have : ((n + 1).choose w : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (mem_Icc.1 hw).2).ne'
    rw [binomialEntry, total, distanceDistribution, card', mul_assoc (w : ℂ), Complex.exp_nat_mul, Complex.exp_pi_mul_I,
      neg_pow (x : ℂ)]
    push_cast
    field_simp
    ring

/-- The words of length `2 n` whose second half is zero. -/
def halfCube (n : ℕ) : Finset (Fin (n + n) → Bool) := Fintype.piFinset fun l => if l.val < n then univ else {false}

/-- This code has rate `1/2`, and beyond its Elias–Bassalygo distance it has exponentially strong ripples at all low
frequencies. So the conclusion of `CodesAreUnbiased` fails for codes that are not at most binomial. -/
theorem halfCube_ripples (n : ℕ) {θ : ℝ} (hθ : 1 / 2 ≤ Real.cos θ) :
    #(halfCube n) = 2 ^ n ∧ BeyondElias (1 / 2) (3 / 8) ∧
      (65 / 64) ^ n - 1 ≤ ripple (n + n) (distanceDistribution (halfCube n)) (3 / 8) θ := by
  have card : #(halfCube n) = 2 ^ n := by
    simp [halfCube, Fin.prod_univ_add]
  refine ⟨card, ⟨1 / 4, by norm_num, by norm_num, ?_⟩, ?_⟩
  · have two := Real.log_pos one_lt_two
    have four : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; rfl
    have := Real.log_pos (show (1 : ℝ) < (1 - 1 / 4)⁻¹ by norm_num)
    rw [lt_div_iff₀ two, Real.binEntropy, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, four]
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 3 / 8 * Complex.exp (θ * Complex.I) := ⟨_, rfl⟩
  have row (u) (hu : u ∈ halfCube n) : ∑ v ∈ halfCube n, a ^ hammingDist u v * (5 / 8) ^ (n + n - hammingDist u v) =
      (5 / 8 + a) ^ n * (5 / 8) ^ n := by
    simp only [← prod_ite_eq_pow]
    rw [halfCube, ← prod_univ_sum (f := fun l c => if u l = c then (5 / 8 : ℂ) else a), Fin.prod_univ_add]
    congr 1
    · rw [prod_congr rfl (g := fun _ => 5 / 8 + a), prod_const, card_univ, Fintype.card_fin]
      intro l _
      cases u (Fin.castAdd n l) <;> simp [add_comm]
    · rw [prod_congr rfl (g := fun _ => 5 / 8), prod_const, card_univ, Fintype.card_fin]
      intro l _
      have := Fintype.mem_piFinset.1 hu (Fin.natAdd n l)
      simp_all
  have pairs := pairSum_add_diagonal (halfCube n) fun u v =>
    a ^ hammingDist u v * (5 / 8) ^ (n + n - hammingDist u v)
  rw [sum_congr rfl row, pairSum_hammingDist _ fun w => a ^ w * (5 / 8) ^ (n + n - w)] at pairs
  simp only [hammingDist_self, pow_zero, one_mul, Nat.sub_zero, sum_const, nsmul_eq_mul, card] at pairs
  have value : ripple (n + n) (distanceDistribution (halfCube n)) (3 / 8) θ =
      ‖(5 / 4 * (5 / 8 + a)) ^ n - (25 / 32) ^ n‖ := by
    rw [ripple_eq]
    refine congrArg _ ?_
    rw [sum_congr rfl (g := fun w => (#{pair ∈ halfCube n ×ˢ halfCube n | hammingDist pair.1 pair.2 = w} : ℂ) *
      (a ^ w * (5 / 8) ^ (n + n - w))) fun w hw => ?_, eq_sub_of_add_eq pairs]
    · rw [show (5 / 4 * (5 / 8 + a)) = 2 * ((5 / 8 + a) * (5 / 8)) by ring,
        show (25 / 32 : ℂ) = 2 * (5 / 8 * (5 / 8)) by norm_num]
      simp only [mul_pow, pow_add]
      push_cast
      rfl
    · rw [share, size_distanceDistribution, distanceDistribution, card, mul_assoc (w : ℂ), Complex.exp_nat_mul, ha,
        pow_add]
      push_cast
      field_simp
      ring
  have large : 65 / 64 ≤ ‖5 / 4 * (5 / 8 + a)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [ha, Complex.exp_ofReal_mul_I_re]
    linarith
  rw [value]
  refine le_trans (sub_le_sub ?_ ?_) (norm_sub_norm_le _ _) <;> rw [norm_pow]
  · gcongr
  · exact pow_le_one₀ (norm_nonneg _) (by norm_num)

/-! ## Biased and unbiased inner products -/

/-- Two orthogonal sets are fully biased at every frequency (Section 4). -/
theorem biasAtLeast_of_orthogonal {p N : ℕ} (m : ZMod p) {S T : Finset (Fin N → ZMod p)} (hS : S.Nonempty)
    (hT : T.Nonempty) (h : ∀ x ∈ S, ∀ y ∈ T, x ⬝ᵥ y = 0) : BiasAtLeast m S T 1 := by
  refine ⟨1, 1, by simp, by simp, ?_⟩
  rw [sum_congr rfl (g := fun _ => (#T : ℂ)) fun x hx => by
    rw [sum_congr rfl (g := fun _ => (1 : ℂ)) fun y hy => by simp [h x hx y hy]]; simp]
  simp [hS.ne_empty, hT.ne_empty]

/-- Against the whole space, no choice of phases gives a set `S` a bias above `1 / √|S|`. -/
theorem bias_univ_le {p N : ℕ} [Fact p.Prime] {m : ZMod p} (hm : m ≠ 0) {S : Finset (Fin N → ZMod p)} {b : ℝ}
    (hb : 0 < b) (h : BiasAtLeast m S univ b) : b ^ 2 * #S ≤ 1 := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  have pos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have pos' : (0 : ℝ) < #(univ : Finset (Fin N → ZMod p)) := by exact_mod_cast univ_nonempty.card_pos
  obtain ⟨f, g, hf, hg, le⟩ := biasAtLeast_iff.1 h
  rw [le_div_iff₀ (by positivity), ← le_inv_mul_iff₀ hb] at le
  have coherent := coherent_of_le univ_nonempty hf hg le
  have point (d : Fin N → ZMod p) : spectrum m univ d = if d = 0 then 1 else 0 := by
    have := (ZMod.isPrimitive_stdAddChar p).sum_dotProduct (m • d)
    simp only [smul_dotProduct, smul_eq_mul, smul_eq_zero, hm, false_or] at this
    rw [spectrum, this]
    split_ifs <;> simp [NeZero.ne p]
  simp only [Coherent, point, sub_eq_zero, sum_ite_eq] at coherent
  rw [sum_congr rfl fun a ha => ite_eq_left ha, sum_const, nsmul_one, inv_pow, le_inv_mul_iff₀ (by positivity)] at coherent
  nlinarith

/-! ## A ripple of frequency `2 π m / p` is a bias in remainders -/

variable {p : ℕ} [NeZero p] (N : ℕ) (A : ℕ → ℝ) (x : ℝ)

/-- The total, in the window around `x N`, of the weights that leave the remainder `r` modulo `p`. -/
noncomputable def remainderTotal (r : ZMod p) : ℝ :=
  ∑ w ∈ Icc 1 N with (w : ℕ) = r, N.choose w * x ^ w * (1 - x) ^ (N - w) * (A w / binomialEntry N A w)

/-- The ripples of frequency `2 π m / p` are the Fourier coefficients of the `p` totals. -/
theorem ripple_eq_remainders (m : ℕ) :
    ripple N A x (2 * Real.pi * m / p) = ‖ZMod.dft (fun r : ZMod p => (remainderTotal N A x r : ℂ)) m‖ := by
  rw [ripple, ← sum_fiberwise _ fun w : ℕ => (w : ZMod p), ← Complex.norm_conj, map_sum, ZMod.dft_apply]
  refine congrArg _ (sum_congr rfl fun r _ => ?_)
  rw [remainderTotal, Complex.ofReal_sum, smul_sum, map_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← (mem_filter.1 hw).2, AddChar.map_neg_eq_conj, ← nsmul_eq_mul w (m : ZMod p), AddChar.map_nsmul_eq_pow,
    stdAddChar_natCast, mul_assoc (w : ℂ), Complex.exp_nat_mul, map_mul, Complex.conj_ofReal, mul_comm, smul_eq_mul]

/-- So if there is such a ripple, the totals differ from any common value `μ` by at least its strength. -/
theorem ripple_le_bias_of_remainders {m : ℕ} (hm : ¬p ∣ m) (μ : ℝ) :
    ripple N A x (2 * Real.pi * m / p) ≤ ∑ r : ZMod p, |remainderTotal N A x r - μ| := by
  have cancel : ∑ r : ZMod p, ZMod.stdAddChar (-(r * m) : ZMod p) = 0 := by
    simpa [ZMod.natCast_eq_zero_iff, hm] using AddChar.sum_mulShift (-m : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  calc _ = ‖∑ r : ZMod p, ZMod.stdAddChar (-(r * m) : ZMod p) * (remainderTotal N A x r - μ : ℝ)‖ := by
        simp [ripple_eq_remainders, ZMod.dft_apply, mul_sub, ← sum_mul, cancel]
    _ ≤ _ := norm_sum_le_of_le _ fun r _ => by rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real]; rfl

/-- Conversely, if all these ripples are faint, then each total is close to the mean of the `p` totals. -/
theorem bias_of_remainders_le_ripples (r : ZMod p) :
    |p * remainderTotal N A x r - ∑ s : ZMod p, remainderTotal N A x s| ≤
      ∑ m ≠ (0 : ZMod p), ripple N A x (2 * Real.pi * m.val / p) := by
  simp only [ripple_eq_remainders, ZMod.natCast_zmod_val]
  generalize remainderTotal (p := p) N A x = T
  have inversion : ∑ m, ZMod.stdAddChar (m * r) * ZMod.dft (fun s => (T s : ℂ)) m = p * T r := by
    simpa [ZMod.dft_apply] using congrFun (ZMod.dft_dft fun s => (T s : ℂ)) (-r)
  calc _ = ‖∑ m ≠ 0, ZMod.stdAddChar (m * r) * ZMod.dft (fun s => (T s : ℂ)) m‖ := by
        rw [sum_erase_eq_sub (mem_univ _), inversion, ← Real.norm_eq_abs, ← Complex.norm_real]
        exact congrArg _ (by simp [ZMod.dft_apply_zero])
    _ ≤ _ := norm_sum_le_of_le _ fun m _ => by rw [norm_mul, AddChar.norm_apply, one_mul]

end DelsarteLimit
