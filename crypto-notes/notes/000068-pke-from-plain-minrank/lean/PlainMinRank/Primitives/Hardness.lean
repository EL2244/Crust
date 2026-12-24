import PlainMinRank.Attackers.Levels
import PlainMinRank.Attackers.Primitives
import PlainMinRank.OnePoint
import Shared.LinearAlgebra.GrowthTactic

/-!
# Hardness against circuits, as hardness against tests

As in the paper, the hypothesis is used only at sizes that are powers of two.
-/

noncomputable section
namespace PlainMinRank
open Complexity Filter

variable {𝒞 : Circuits} {level : Growth} {x y z : ℝ} {B : ℕ}

theorem power_pow_le {q n k : ℕ} (hq : 1 ≤ q) (h : x * n ≤ k) : power (q ^ n) x ≤ q ^ k := by
  rw [power, Nat.ceil_le, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul q.cast_nonneg, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

theorem pow_le_power_pow {q n k : ℕ} (hq : 1 ≤ q) (h : k ≤ x * n) : q ^ k ≤ power (q ^ n) x := by
  refine (Nat.cast_le (α := ℝ)).1 (le_trans ?_ (Nat.le_ceil _))
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul q.cast_nonneg, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

theorem exists_power_le (x : ℝ) : ∃ c : ℕ, ∀ n, 1 ≤ n → power n x ≤ n ^ c :=
  (exists_nat_ge x).imp fun c hc n hn => by simpa using power_pow_le (n := 1) hn (by simpa using hc)

/-! ## Discarding all noisy codewords but one -/

theorem Hard.one_codeword_along (size : ℕ → ℕ) (between : ∀ n, 0 < n → 0 < size n ∧ size n ≤ n)
    (hard : Hard 𝒞 level fun n => supportLearningAt x y z (size n)) : Hard 𝒞 level fun n => minRankAt x y (size n) := by
  obtain ⟨c, hc⟩ := exists_power_le x
  refine Growth.holds_of_eventually ?_
  filter_upwards [Lossy.enlarge (c + 3) (Growth.eventually_of_holds hard fun _ _ _ _ _ h => Circuits.Indist.mono h),
    Lossy.large (f := level.budgets) 9, Lossy.pos (f := level.budgets)] with ⟨n, S, ε⟩ hard large pos
  dsimp only at hard large pos ⊢
  obtain ⟨low, high⟩ := between n (by omega)
  refine Circuits.LooksUniform.one_codeword hard (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 low) z)) ?_
  have count := Nat.mul_le_mul (add_le_add ((hc _ low).trans (Nat.pow_le_pow_left high c)) (Nat.one_le_pow c n (by omega)))
    (Nat.mul_le_mul high high)
  have eq : n ^ (c + 3) * S = n * (n ^ c * (n * n) * S) := by ring
  have positive : 0 < n ^ c * (n * n) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
  linarith [Nat.mul_le_mul_right (n ^ c * (n * n) * S) large, Nat.le_mul_of_pos_left S positive,
    Nat.le_mul_of_pos_right (n ^ c * (n * n)) pos.1]

/-- If support learning is hard, then so is MinRank at the same point. -/
theorem Hard.one_codeword (hard : Hard 𝒞 level (supportLearningAt x y z)) : Hard 𝒞 level (minRankAt x y) :=
  Hard.one_codeword_along (fun n => n) (fun _ pos => ⟨pos, le_rfl⟩) hard

namespace HardAtPowersOfTwo

theorem one_codeword (hard : HardAtPowersOfTwo 𝒞 level (supportLearningAt x y z)) : HardAtPowersOfTwo 𝒞 level (minRankAt x y) :=
  Hard.one_codeword_along (fun n => 2 ^ Nat.log 2 n) (fun _ pos => ⟨Nat.two_pow_pos _, Nat.pow_log_le_self 2 pos.ne'⟩) hard

/-! ## At the sizes that the proof uses -/

theorem supportHardAt (hard : HardAtPowersOfTwo 𝒞 level (supportLearningAt x y z)) (hB : 0 < B) :
    SupportHardAt (𝒞.regime B level.budgets) x y z := by
  intro n k r v hn hk hr hv
  obtain ⟨c, hc⟩ := exists_power_le x
  obtain ⟨c', hc'⟩ := exists_power_le z
  have near := hard.in_regime (c + c' + 3) ((eventually_ge_atTop 2).mono fun n hn => by
    simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, ← add_mul]
    calc _ ≤ (n ^ (c + c') + n ^ (c + c')) * (n * (n * 1)) := Nat.mul_le_mul_right _ (add_le_add
          ((hc n (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
          ((hc' n (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))))
      _ = n ^ (c + c' + 2) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn) hB hn
  filter_upwards [near, (level.isRegime 𝒞 hB).large 1] with s near one
  exact near.supportLearning_mono le_rfl le_rfl (power_pow_le one hk) (power_pow_le one hr) (pow_le_power_pow one hv)

theorem hardAt (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) (hB : 0 < B) : HardAt (𝒞.regime B level.budgets) x y := by
  intro n k r hn hk hr
  obtain ⟨c, hc⟩ := exists_power_le x
  have near := hard.in_regime (c + 3) ((eventually_ge_atTop 2).mono fun n hn => by
    simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, ← add_one_mul]
    calc _ ≤ (n ^ c + n ^ c) * (n * (n * 1)) := Nat.mul_le_mul_right _ (add_le_add (hc n (by omega)) (Nat.pow_pos (by omega)))
      _ = n ^ (c + 2) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn) hB hn
  filter_upwards [near, (level.isRegime 𝒞 hB).large 1] with s near one
  exact near.minRank_mono le_rfl le_rfl (power_pow_le one hk) (power_pow_le one hr)

/-- With `n` public matrices, the problem is hard at all powers of two `n` between a small power of `t` and `t`. -/
theorem between (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) (hx : x ≤ 1) (hB : 0 < B) :
    ∀ᶠ b in level.budgets, ∀ l, unit B b.t ≤ 2 ^ l → 2 ^ l ≤ b.t →
      (𝒞.tests b.S).Near b.ε (minRank (2 ^ l) (2 ^ l) (2 ^ l) (power (2 ^ l) y)) (unif _) := by
  have sizes := Growth.from_unit hard (fun _ _ _ _ _ h => Circuits.Indist.mono h) hB
  have large : ∀ᶠ t : ℕ in atTop, 14 * (t * (t * t) + t * t + 1) ≤ t ^ 4 := by growth
  filter_upwards [Lossy.enlarge 4 sizes, (Lossy.tendsto level.budgets).eventually large, Lossy.pos (f := level.budgets)]
    with b sizes large pos l low high
  have hard := (congrArg (fun l => 𝒞.LooksUniform (minRankAt x y (2 ^ l)) (b.t ^ 4 * b.S) b.ε) (Nat.log_pow one_lt_two l)).mp
    (sizes _ low)
  have few : power (2 ^ l) x ≤ 2 ^ l := power_pow_le one_le_two (mul_le_of_le_one_left l.cast_nonneg hx)
  refine (Circuits.Indist.near hard pos.2.le (Nat.mul_le_mul_right _ (le_trans ?_ large))).minRank_mono le_rfl le_rfl few le_rfl
  simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one]
  have := few.trans high
  gcongr

end HardAtPowersOfTwo
end PlainMinRank
