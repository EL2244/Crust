import PerfectCorrectness.Hardness.Subexponential

/-!
# There are size bounds on both sides of the threshold

Theorem 4.3 applies to `2 ^ 2 ^ √(log n)`, which is far below every subexponential bound. Theorem 5.1 applies to every
bound that is at most half-exponential, such as the quasi-polynomial `2 ^ (log n)²`, which is above every polynomial.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

/-- `afterLoss` is the paper's formula, with real roots. -/
theorem afterLoss_eq_floor (s : ℕ → ℕ) {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    afterLoss s c n = ⌊(s ⌊(n : ℝ) ^ (1 / c : ℝ)⌋₊ : ℝ) ^ (1 / c : ℝ)⌋₊ := by
  have root (a : ℕ) : Nat.nthRoot c a = ⌊(a : ℝ) ^ (1 / c : ℝ)⌋₊ := eq_of_forall_le_iff fun b => by
    rw [Nat.le_nthRoot_iff hc, Nat.le_floor_iff (by positivity), one_div,
      Real.le_rpow_inv_iff_of_pos b.cast_nonneg a.cast_nonneg (by positivity), Real.rpow_natCast]
    norm_cast
  rw [afterLoss, root, root]

theorem superHalfExponential_example : SuperHalfExponential fun n => 2 ^ 2 ^ (Nat.log 2 n).sqrt := fun c pos => by
  have hc : c ≠ 0 := by omega
  have reaches {k n : ℕ} (le : 2 ^ ((k + c) * (k + c) * c) ≤ n) :
      2 ^ 2 ^ k ≤ afterLoss (fun n => 2 ^ 2 ^ (Nat.log 2 n).sqrt) c n := by
    rw [pow_mul, ← Nat.le_nthRoot_iff hc] at le
    rw [le_afterLoss_iff hc, ← pow_mul]
    refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (Nat.le_sqrt.2 (Nat.le_log_of_pow_le one_lt_two le))
  have cost : PolyBounded fun k => (k + c) * (k + c) * c :=
    .mul (.mul (.add .id (.const c)) (.add .id (.const c))) (.const c)
  obtain ⟨a, poly⟩ := (cost.comp PolyBounded.id.succ).exists_le_pow
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually
    ((eventually_polylog_le (cost.comp (PolyBounded.id.succ.mul (.const a)))).and (eventually_ge_atTop 2)),
    eventually_gt_atTop 0] with n ⟨polylog, two⟩ pos
  refine (Nat.pow_le_pow_right two_pos (Nat.lt_pow_succ_log_self one_lt_two n).le).trans <| reaches <|
    (Nat.pow_le_pow_right two_pos ((poly _ two).trans ?_)).trans (reaches (Nat.pow_le_of_le_log pos.ne' polylog))
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _).le a

theorem sizeBound_example : SizeBound fun n => 2 ^ 2 ^ (Nat.log 2 n).sqrt :=
  have le : ∀ᶠ n in atTop, 2 ^ (Nat.log 2 n).sqrt ≤ n :=
    (eventually_gt_atTop 0).mono fun _ pos => Nat.pow_le_of_le_log pos.ne' (Nat.sqrt_le_self _)
  superHalfExponential_example.sizeBound
    (fun _ _ le => Nat.pow_le_pow_right two_pos (Nat.sqrt_le_sqrt (Nat.log_mono_right le)))
    (.powNat (.const 2) (by ptime) (pbound_of_polyBounded (PolyBounded.id.of_eventually_le le))) le

/-- A half-exponential bound, for which `s (s n)` is `2 ^ n` or even `2 ^ poly(n)`, falls short. So does every smaller one. -/
theorem not_superHalfExponential_of_halfExponential {s : ℕ → ℕ} (mono : Monotone s) {k : ℕ}
    (half : ∃ᶠ n in atTop, s (s n) ≤ 2 ^ n ^ k) : ¬SuperHalfExponential s := fun h => by
  obtain ⟨n, small, twice, large⟩ :=
    (half.and_eventually ((h.two_pow_le_twice mono one_ne_zero k.succ_ne_zero).and (eventually_gt_atTop 1))).exists
  rw [afterLoss_one] at twice
  exact (twice.trans small).not_gt (Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right large k.lt_succ_self))

/-- The bound `n ^ log n`, rounded. -/
def quasiPolynomial (n : ℕ) : ℕ := 2 ^ Nat.log 2 n ^ 2

theorem pow_le_quasiPolynomial (c : ℕ) : ∀ᶠ n in atTop, n ^ c ≤ quasiPolynomial n := by
  filter_upwards [(Nat.tendsto_log_atTop one_lt_two).eventually (eventually_gt_atTop c)] with n large
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le c).trans ?_
  rw [← pow_mul, Nat.succ_mul]
  exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem sizeBound_quasiPolynomial : SizeBound quasiPolynomial where
  monotone _ _ le := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.log_mono_right le) 2)
  between := .and (by simpa only [pow_one] using pow_le_quasiPolynomial 1)
    ((eventually_polylog_le (.pow .id 2)).mono fun _ => Nat.pow_le_pow_right two_pos)
  computable := PTime.polyTime (BTime.powNat (by ptime) (by ptime))

theorem not_superHalfExponential_quasiPolynomial : ¬SuperHalfExponential quasiPolynomial := by
  refine not_superHalfExponential_of_halfExponential sizeBound_quasiPolynomial.monotone (k := 1) (Eventually.frequently ?_)
  filter_upwards [eventually_polylog_le ((PolyBounded.id.pow 2).pow 2)] with n small
  rw [quasiPolynomial, quasiPolynomial, Nat.log_pow one_lt_two, pow_one]
  exact Nat.pow_le_pow_right two_pos small

end PerfectCorrectness
