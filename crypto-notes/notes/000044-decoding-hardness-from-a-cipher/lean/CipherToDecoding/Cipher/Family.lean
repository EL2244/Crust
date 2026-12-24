import CipherToDecoding.Cipher.Basic
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# The cipher at all block lengths

What the proofs use of Definition 7.1: the rounds have degree `Θ(n ^ y)`, the key schedule is shallow, and there are
block lengths of every order of magnitude.
-/

namespace CipherToDecoding
open Complexity Filter

theorem Shallow.mono {n c c' : ℕ} [NeZero n] {f : Block n → Block n} (h : Shallow c f) (le : c ≤ c') :
    Shallow c' f := by
  obtain ⟨C, gates, size, ⟨level, below⟩, eval⟩ := h
  exact ⟨C, gates, size.trans (Nat.pow_le_pow_right (NeZero.pos n) le),
    ⟨fun j => (level j).castLE (Nat.mul_le_mul_right _ le), below⟩, eval⟩

theorem subexp_mono {α β : ℝ} (h : α ≤ β) (n : ℕ) [NeZero n] : subexp α n ≤ subexp β n :=
  Nat.floor_le_floor <| Real.rpow_le_rpow_of_exponent_le one_le_two <|
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.pos n) h

namespace Family
variable {y : ℝ} (E : Family y)

theorem tendsto_n : Tendsto (fun i => (E.member i).n) atTop atTop := E.increasing.tendsto_atTop

/-- One constant bounds the rounds and the key schedule at all block lengths. -/
theorem exists_bounded : ∃ c, ∀ i, (E.member i).Bounded c := by
  obtain ⟨a, rounds⟩ := E.rounds
  obtain ⟨b, schedule⟩ := E.schedule
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * |y| + a)
  have shallow (i f hf) := (schedule i f hf).imp (·.mono (Nat.le_add_left b c)) (·.mono (Nat.le_add_left b c))
  refine ⟨c + b, fun i => ⟨le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right c b)),
    fun j => shallow i _ (.inr ⟨j, rfl⟩), shallow i _ (.inl rfl)⟩⟩
  have one : (1 : ℝ) ≤ Nat.log 2 (E.member i).n := by
    exact_mod_cast Nat.log_pos (by omega) (by have := (E.member i).three_le; omega : 2 ≤ (E.member i).n)
  have below := Real.natLog_two_le_logb (E.member i).n
  have above := Real.logb_lt_natLog_two_add_one (E.member i).n
  have a0 := (abs_nonneg _).trans (rounds i)
  have main : y * Real.logb 2 (E.member i).n ≤ |y| * (2 * Nat.log 2 (E.member i).n) :=
    mul_le_mul (le_abs_self y) (by linarith) (by linarith) (abs_nonneg y)
  have : ((E.member i).rounds : ℝ) ≤ c * Nat.log 2 (E.member i).n := by nlinarith [(abs_le.1 (rounds i)).2]
  exact_mod_cast this

/-- The degree `2 ^ R` of the rounds is `Θ(n ^ y)`. -/
theorem exists_degree_bounds : ∃ C : ℝ, 0 < C ∧ ∀ i,
    2 ^ (E.member i).rounds ≤ C * ((E.member i).n : ℝ) ^ y ∧
      ((E.member i).n : ℝ) ^ y ≤ C * 2 ^ (E.member i).rounds := by
  obtain ⟨c, rounds⟩ := E.rounds
  refine ⟨2 ^ c, by positivity, fun i => ?_⟩
  have power : ((E.member i).n : ℝ) ^ y = 2 ^ (y * Real.logb 2 (E.member i).n) := by
    rw [mul_comm, Real.rpow_mul zero_le_two, Real.two_rpow_logb (by exact_mod_cast NeZero.pos _)]
  have := abs_le.1 (rounds i)
  rw [power, ← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  constructor <;> exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [this.1, this.2])

/-- There is a block length of the order `s ^ a` for each `s`. -/
theorem exists_index {a : ℝ} (ha : 0 < a) : ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ a ≤ (E.member (i s)).n ∧ (E.member (i s)).n ≤ 3 * (s : ℝ) ^ a := by
  have grows : Tendsto (fun s : ℕ => ⌈(s : ℝ) ^ a⌉₊) atTop atTop := by growth
  have rounding : ∀ᶠ s : ℕ in atTop, ((2 * ⌈(s : ℝ) ^ a⌉₊ : ℕ) : ℝ) ≤ 3 * (s : ℝ) ^ a := by growth
  obtain ⟨x₀, gaps⟩ := eventually_atTop.1 E.no_gaps
  choose i lower upper using fun s : ℕ => gaps (max ⌈(s : ℝ) ^ a⌉₊ x₀) (le_max_right _ _)
  refine ⟨i, tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [grows.eventually_ge_atTop (E.member j).n] with s hs
    exact E.increasing.le_iff_le.1 (hs.trans ((le_max_left _ _).trans (lower s)))
  · filter_upwards [grows.eventually_ge_atTop x₀, rounding] with s hs rounding
    have lower := lower s
    have upper := upper s
    rw [max_eq_left hs] at lower upper
    exact ⟨Nat.ceil_le.1 lower, (Nat.cast_le.2 upper).trans rounding⟩

end Family

end CipherToDecoding
