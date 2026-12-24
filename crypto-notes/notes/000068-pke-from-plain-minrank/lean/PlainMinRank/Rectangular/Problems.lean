import PlainMinRank.Primitives.Hardness
import PlainMinRank.Cipher

/-!
# The three rectangular problems (Section 17.4)

All three lie in the rectangular region. The third also gives a hard square problem, by deleting rows and columns.
-/

noncomputable section
namespace PlainMinRank
open Complexity Filter

/-- Statement (ii) of Theorem 14.2. -/
abbrev ThreeProblemsAreHard (𝒞 : Circuits) (level : Growth) : Prop :=
  (HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ 100) (n ^ 300) (n ^ 350) (n ^ 26)) ∧
  (HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ 329 / 4) (3 * n ^ 294 / 32) (n ^ 36) (n ^ 294 / 32)) ∧
  (HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ 300) (n ^ 365) (n ^ 75) (n ^ 297))

/-- The three problems are hard in a regime, for `n = q ^ a`. Of the second we keep only that it is wider than its rank. -/
def ThreeProblems (l : Filter Scale) (a : ℕ) : Prop := ∀ᶠ s in l,
  s.tests.Near s.ε (minRank (s.q ^ (a * 100)) (s.q ^ (a * 300)) (s.q ^ (a * 350)) (s.q ^ (a * 26))) (unif _) ∧
  (∃ c ≤ s.q ^ (a * 294), ∃ r, s.q ^ (a * 293) + r ≤ c ∧
    s.tests.Near s.ε (minRank (s.q ^ (a * 328)) c (s.q ^ (a * 36)) r) (unif _)) ∧
  s.tests.Near s.ε (minRank (s.q ^ (a * 300)) (s.q ^ (a * 365)) (s.q ^ (a * 75)) (s.q ^ (a * 297))) (unif _)

/-! ## The sizes -/

/-- The sizes are at most `n ^ C`, and `Kr²` exceeds `mb` by about a factor `n`. -/
structure WellInside (C n m b K r : ℕ) : Prop where
  bounded : m ≤ n ^ C ∧ b ≤ n ^ C ∧ K ≤ n ^ C
  rank : n ≤ r ∧ 2 * r ≤ m ∧ 2 * r ≤ b
  many : n * m * b ≤ 36 * (K * r ^ 2)

/-- The first and third problems. -/
theorem WellInside.of_exponents {C : ℕ} (m b k r : ℕ)
    (h : m ≤ C ∧ b ≤ C ∧ k ≤ C ∧ 0 < r ∧ r < m ∧ r < b ∧ m + b < k + 2 * r := by decide) :
    ∀ᶠ n in atTop, WellInside C n (n ^ m) (n ^ b) (n ^ k) (n ^ r) := by
  filter_upwards [eventually_ge_atTop 2] with n two
  have le {i j : ℕ} (h : i ≤ j) : n ^ i ≤ n ^ j := Nat.pow_le_pow_right (by omega) h
  have lt {i j : ℕ} (h : i < j) : 2 * n ^ i ≤ n ^ j := (Nat.mul_le_mul_right _ two).trans (pow_succ' n i ▸ le h)
  refine ⟨⟨le h.1, le h.2.1, le h.2.2.1⟩, ⟨Nat.le_self_pow (by omega) n, lt (by omega), lt (by omega)⟩, ?_⟩
  rw [← pow_succ', ← pow_add, ← pow_mul, ← pow_add]
  exact (le (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The second problem is only three times as wide as its rank. -/
theorem WellInside.of_narrow {C : ℕ} (m k r : ℕ) (h : m ≤ C ∧ k ≤ C ∧ 2 ≤ r ∧ r ≤ m ∧ m + 1 = k + r := by decide) :
    ∀ᶠ n in atTop, WellInside C n (n ^ m / 4) (3 * n ^ r / 32) (n ^ k) (n ^ r / 32) := by
  filter_upwards [eventually_ge_atTop 32] with n large
  have le {i j : ℕ} (h : i ≤ j) : n ^ i ≤ n ^ j := Nat.pow_le_pow_right (by omega) h
  obtain ⟨hm, hk, two, hr, sum⟩ := h
  have square : 32 * n ≤ n ^ r := (Nat.mul_le_mul_right n large).trans (sq n ▸ le two)
  have := le hm
  have := le hr
  refine ⟨⟨by omega, by omega, le hk⟩, by omega, Nat.le_of_mul_le_mul_left (c := 4) ?_ (by omega)⟩
  calc _ = n * (4 * (n ^ m / 4)) * (3 * n ^ r / 32) := by ring
    _ ≤ n * n ^ m * (4 * (n ^ r / 32)) := Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) (by omega)
    _ = n ^ k * n ^ r * (4 * (n ^ r / 32)) := by rw [← pow_succ', sum, pow_add]
    _ ≤ n ^ k * (36 * (n ^ r / 32)) * (4 * (n ^ r / 32)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

/-! ## From the region to the problems -/

variable {𝒞 : Circuits} {level : Growth} {C : ℕ} {m b K r : ℕ → ℕ}

/-- Such sizes have the margin `n ^ (1 / 2)`. -/
theorem RectangularRegionIsHard.hard (h : RectangularRegionIsHard 𝒞 level)
    (inside : ∀ᶠ n in atTop, WellInside C n (m n) (b n) (K n) (r n)) : Hard 𝒞 level fun n => minRank (m n) (b n) (K n) (r n) := by
  have root : ∀ᶠ n : ℕ in atTop, 36 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by growth
  refine Growth.holds_of_eventually ?_
  filter_upwards [Growth.eventually_of_holds (h C (1 / 2) (by norm_num))
    fun _ _ _ _ _ h hS hε m b K r h₁ h₂ h₃ h₄ h₅ h₆ => Circuits.Indist.mono (h m b K r h₁ h₂ h₃ h₄ h₅ h₆) hS hε,
    (Lossy.tendsto level.budgets).eventually (inside.and root)] with ⟨n, S, ε⟩ hard ⟨⟨⟨hm, hb, hK⟩, ⟨hr, thin⟩, many⟩, root⟩
  dsimp only at *
  replace hr : (n : ℝ) ≤ r n := Nat.cast_le.2 hr
  replace many : (n * m n * b n : ℝ) ≤ 36 * (K n * r n ^ 2) := by exact_mod_cast many
  exact hard _ _ _ _ hm hb hK (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (le_min thin.1 thin.2)
    (by linarith [mul_le_mul_of_nonneg_right root (by positivity : (0 : ℝ) ≤ m n * b n)])

/-- In Theorem 14.2, (i) implies (ii). -/
theorem three_problems_of_rectangles (h : RectangularRegionIsHard 𝒞 level) : ThreeProblemsAreHard 𝒞 level :=
  ⟨(h.hard (WellInside.of_exponents (C := 365) 100 300 350 26)).atPowersOfTwo,
    (h.hard (WellInside.of_narrow (C := 365) 329 36 294)).atPowersOfTwo,
    (h.hard (WellInside.of_exponents (C := 365) 300 365 75 297)).atPowersOfTwo⟩

/-! ## From circuits to regimes -/

/-- A problem that is hard against circuits is hard against tests, at each power of the unit. -/
theorem HardAtPowersOfTwo.in_coarser (hard : HardAtPowersOfTwo 𝒞 level fun n => minRank (m n) (b n) (K n) (r n))
    (inside : ∀ᶠ n in atTop, WellInside C n (m n) (b n) (K n) (r n)) {B h a : ℕ} (hB : 0 < B) (hh : 0 < h) (ha : 0 < a) :
    ∀ᶠ s in coarser h (𝒞.regime B level.budgets), ∀ n, n = s.q ^ a →
      s.tests.Near s.ε (minRank (m n) (b n) (K n) (r n)) (unif _) := by
  have large : ∀ᶠ n : ℕ in atTop, len ((Fin (K n) → Mat (m n) (b n)) × Mat (m n) (b n)) ≤ n ^ (3 * C + 1) := by
    filter_upwards [inside, eventually_ge_atTop 2] with n ⟨⟨hm, hb, hK⟩, _, _⟩ two
    simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one, ← add_one_mul]
    calc _ ≤ (n ^ C + n ^ C) * (n ^ C * n ^ C) := Nat.mul_le_mul (add_le_add hK (Nat.pow_pos (by omega))) (Nat.mul_le_mul hm hb)
      _ = n ^ (3 * C) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ two
  refine eventually_coarser.2 ((hard.in_regime _ large hB (Nat.mul_pos hh ha)).mono fun s near n eq => ?_)
  obtain rfl := eq.trans (pow_mul s.q h a).symm
  exact near

theorem Tests.Near.minRank_pow {𝒟 : Tests} {ε : ℝ} {q a m b k r : ℕ}
    (h : 𝒟.Near ε (minRank ((q ^ a) ^ m) ((q ^ a) ^ b) ((q ^ a) ^ k) ((q ^ a) ^ r)) (unif _)) :
    𝒟.Near ε (minRank (q ^ (a * m)) (q ^ (a * b)) (q ^ (a * k)) (q ^ (a * r))) (unif _) :=
  h.minRank_mono (pow_mul _ _ _).le (pow_mul _ _ _).le (pow_mul _ _ _).ge (pow_mul _ _ _).ge

/-- The constant factors in the second problem cost at most a factor `n`. -/
theorem Tests.Near.minRank_narrow {𝒟 : Tests} {ε : ℝ} {q a m k r m' r' : ℕ}
    (h : 𝒟.Near ε (minRank ((q ^ a) ^ m / 4) (3 * (q ^ a) ^ r / 32) ((q ^ a) ^ k) ((q ^ a) ^ r / 32)) (unif _))
    (large : 32 ≤ q ^ a) (rows : m' < m) (gap : r' < r) :
    ∃ c ≤ q ^ (a * r), ∃ w, q ^ (a * r') + w ≤ c ∧ 𝒟.Near ε (minRank (q ^ (a * m')) c (q ^ (a * k)) w) (unif _) := by
  have next {i j : ℕ} (lt : i < j) : q ^ (a * i) * 32 ≤ (q ^ a) ^ j :=
    pow_mul q a i ▸ (Nat.mul_le_mul_left _ large).trans (Nat.pow_le_pow_right (by omega) lt)
  have := next rows
  have := next gap
  refine ⟨_, ?_, _, ?_, h.minRank_mono (by omega) le_rfl (pow_mul _ _ _).ge le_rfl⟩
  · rw [pow_mul]
    omega
  · omega

theorem ThreeProblemsAreHard.in_coarser (hard : ThreeProblemsAreHard 𝒞 level) {B h a : ℕ} (hB : 0 < B) (hh : 0 < h)
    (ha : 0 < a) : ThreeProblems (coarser h (𝒞.regime B level.budgets)) a := by
  filter_upwards [hard.1.in_coarser (WellInside.of_exponents (C := 365) 100 300 350 26) hB hh ha,
    hard.2.1.in_coarser (WellInside.of_narrow (C := 365) 329 36 294) hB hh ha,
    hard.2.2.in_coarser (WellInside.of_exponents (C := 365) 300 365 75 297) hB hh ha,
    ((level.isRegime 𝒞 hB).coarser hh).large 32] with s first second third large
  exact ⟨(first _ rfl).minRank_pow,
    (second _ rfl).minRank_narrow (large.trans (Nat.le_self_pow ha.ne' _)) (by decide) (by decide), (third _ rfl).minRank_pow⟩

/-- A rectangular problem contains a square one of any side `t` between `n ^ B` and `n ^ (B + 1)`. -/
theorem HardAtPowersOfTwo.square {m b k r : ℕ} (B : ℕ) {y : ℝ}
    (hard : HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ m) (n ^ b) (n ^ k) (n ^ r))
    (inside : ∀ᶠ n in atTop, WellInside C n (n ^ m) (n ^ b) (n ^ k) (n ^ r)) (sizes : 0 < B ∧ B < m ∧ B < b ∧ k ≤ B)
    (rank : r ≤ y * B) : Hard 𝒞 level (minRankAt 1 y) := by
  obtain ⟨pos, tall, wide, few⟩ := sizes
  have short : ∀ᶠ t : ℕ in atTop, t * (t * t) + t * t ≤ t ^ 4 := by growth
  have near := Circuits.eventually_regime.1 (eventually_coarser.1 (hard.in_coarser inside pos one_pos one_pos))
  refine Growth.holds_of_eventually ?_
  filter_upwards [Lossy.enlarge 4 near, Lossy.le_unit_pow level.budgets pos, Lossy.large (f := level.budgets) 1,
    (Lossy.tendsto level.budgets).eventually short, Lossy.pos (f := level.budgets)] with ⟨t, S, ε⟩ near above one short hS
  dsimp only at *
  have below := unit_pow_le B one
  have le {i j : ℕ} (h : i ≤ j) : unit B t ^ i ≤ unit B t ^ j := Nat.pow_le_pow_right (unit_pos _ _) h
  have all : power t 1 = t := by simp [power]
  refine ((near (unit B t) (by simp)).minRank_mono (above.trans (le tall)) (above.trans (le wide))
    (((le few).trans below).trans all.ge) ?_).indist
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos one)) (le_trans ?_ (Nat.le_mul_of_pos_right _ hS.1))
  · have nonneg : 0 ≤ y := nonneg_of_mul_nonneg_left (r.cast_nonneg.trans rank) (Nat.cast_pos.2 pos)
    exact (pow_le_power_pow (unit_pos _ _) rank).trans
      (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 below) nonneg))
  · simpa only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one, all] using short

end PlainMinRank
