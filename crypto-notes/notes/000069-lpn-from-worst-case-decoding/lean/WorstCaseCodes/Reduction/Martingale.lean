import WorstCaseCodes.Background.Convolution

/-!
# One more layer changes the mean little (Lemma 3.9)

A function `D` is evaluated at a sum of independent layers of two kinds. Reveal the layers one at a time, and follow the
conditional mean `M`. Its second moment `V` only grows, and it can double only logarithmically often. So at some step a new
layer of either kind changes `M` little *compared with the size that it already has*.
-/

noncomputable section
namespace WorstCaseCodes
open Finset

/-! ## The pigeonhole argument -/

/-- A sequence that climbs from above `4 ^ (-Λ)` to at most 1 has fewer than `2 Λ N` steps that multiply it by more than
`1 + 1 / N`, since `N` such steps double it. -/
theorem card_jumps_lt {V : ℕ → ℝ} {J Λ N : ℕ} (hN : 0 < N) (climbs : ∀ p < J, V p ≤ V (p + 1)) (first : 1 < 4 ^ Λ * V 0)
    (last : V J ≤ 1) : #{p ∈ range J | (1 + 1 / N) * V p < V (p + 1)} < 2 * Λ * N := by
  have pos : (0 : ℝ) < 1 / N := one_div_pos.2 (Nat.cast_pos.2 hN)
  have growth (t : ℕ) (ht : t ≤ J) : (1 + 1 / N) ^ #{p ∈ range t | (1 + 1 / N) * V p < V (p + 1)} * V 0 ≤ V t := by
    induction t with
    | zero => simp
    | succ t ih =>
      specialize ih (by omega)
      rw [range_add_one, filter_insert]
      split_ifs with jump
      · rw [card_insert_of_notMem (by simp), pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans jump.le
      · exact ih.trans (climbs t ht)
  have doubles : (2 : ℝ) ≤ (1 + 1 / N) ^ N := by
    have bernoulli := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / N) N
    rwa [mul_one_div_cancel (Nat.cast_pos.2 hN).ne', one_add_one_eq_two] at bernoulli
  by_contra! many
  have large : (4 : ℝ) ^ Λ ≤ (1 + 1 / N) ^ #{p ∈ range J | (1 + 1 / N) * V p < V (p + 1)} :=
    calc (4 : ℝ) ^ Λ = 2 ^ (2 * Λ) := by rw [pow_mul]; norm_num
      _ ≤ ((1 + 1 / N) ^ N) ^ (2 * Λ) := pow_le_pow_left₀ (by norm_num) doubles _
      _ ≤ _ := by rw [← pow_mul, mul_comm N]; exact pow_le_pow_right₀ (by linarith) many
  have start : 0 < V 0 := (mul_pos_iff_of_pos_left (by positivity)).1 (one_pos.trans first)
  linarith [growth J le_rfl, mul_le_mul_of_nonneg_right large start.le]

/-- If less than half of each column of a table is red and less than half of each row is blue, some cell is neither. -/
theorem exists_cell_neither {a b : ℕ} (hb : 0 < b) (red blue : ℕ → ℕ → Prop) [DecidableRel red] [DecidableRel blue]
    (columns : ∀ q < 2 * b, #{p ∈ range (2 * a) | red p q} < a) (rows : ∀ p < 2 * a, #{q ∈ range (2 * b) | blue p q} < b) :
    ∃ p < 2 * a, ∃ q < 2 * b, ¬red p q ∧ ¬blue p q := by
  by_contra! covered
  have few : ∑ q ∈ range (2 * b), #{p ∈ range (2 * a) | red p q} < ∑ _q ∈ range (2 * b), a :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 (by omega)⟩ fun q hq => columns q (mem_range.1 hq)
  have many : ∑ _p ∈ range (2 * a), b ≤ ∑ p ∈ range (2 * a), #{q ∈ range (2 * b) | red p q} := sum_le_sum fun p hp => by
    have cover : range (2 * b) ⊆ {q ∈ range (2 * b) | red p q} ∪ {q ∈ range (2 * b) | blue p q} := fun q hq => by
      simpa only [mem_union, mem_filter, hq, true_and] using
        or_iff_not_imp_left.2 (covered p (mem_range.1 hp) q (mem_range.1 hq))
    have total := (card_le_card cover).trans (card_union_le _ _)
    rw [card_range] at total
    linarith [rows p (mem_range.1 hp)]
  simp only [card_filter, sum_const, card_range, smul_eq_mul] at few many
  rw [sum_comm] at many
  linarith

/-! ## The martingale -/

/-- A function `D` of the sum of `J` layers drawn from `Y` and `J'` layers drawn from `Y'`. -/
structure Layered (X : Type) where
  (Y Y' : Law X)
  (J J' : ℕ)
  D : X → ℝ

namespace Layered
variable {X : Type} [AddCommMonoid X] (L : Layered X) {p q : ℕ}

/-- The sum of `p` layers of the first kind and `q` of the second. -/
def Z (p q : ℕ) : Law X := p • L.Y + q • L.Y'

/-- The mean of `D`, given that these layers add up to `z`. -/
def M (p q : ℕ) (z : X) : ℝ := (L.Z (L.J - p) (L.J' - q)).ex fun v => L.D (z + v)

/-- Its second moment. -/
def V (p q : ℕ) : ℝ := (L.Z p q).ex fun z => L.M p q z ^ 2

/-- The correlation between the mean before and after one more layer of each kind, if these two add up to `y`. -/
def T (p q : ℕ) (y : X) : ℝ := (L.Z p q).ex fun z => L.M p q z * L.M (p + 1) (q + 1) (z + y)

/-- The same for one more layer `y` of the first kind alone. This is the paper's `T̄`. -/
def T₁ (p q : ℕ) (y : X) : ℝ := (L.Z p q).ex fun z => L.M p q z * L.M (p + 1) q (z + y)

theorem Z_succ_left (p q : ℕ) : L.Z (p + 1) q = L.Z p q + L.Y := by rw [Z, Z, succ_nsmul, add_right_comm]

theorem Z_succ_right (p q : ℕ) : L.Z p (q + 1) = L.Z p q + L.Y' := by rw [Z, Z, succ_nsmul, add_assoc]

theorem M_eq_ex_left (hp : p < L.J) (z : X) : L.M p q z = L.Y.ex fun y => L.M (p + 1) q (z + y) := by
  rw [M, show L.J - p = L.J - (p + 1) + 1 by omega, Z_succ_left, add_comm _ L.Y, add_ex]
  simp only [M, add_assoc]

theorem M_eq_ex_right (hq : q < L.J') (z : X) : L.M p q z = L.Y'.ex fun y => L.M p (q + 1) (z + y) := by
  rw [M, show L.J' - q = L.J' - (q + 1) + 1 by omega, Z_succ_right, add_comm _ L.Y', add_ex]
  simp only [M, add_assoc]

/-- At each step, the second moment grows by exactly the mean square of the change. -/
theorem moment_growth (μ ν : Law X) {F F' : X → ℝ} (mean : ∀ z, F z = ν.ex fun y => F' (z + y)) :
    ((μ + ν).ex fun z => F' z ^ 2) - (μ.ex fun z => F z ^ 2) = μ.ex fun z => ν.ex fun y => (F' (z + y) - F z) ^ 2 := by
  rw [add_ex, ← Law.ex_sub]
  exact μ.ex_congr fun z => by rw [mean]; exact (ν.variance_eq _).symm

theorem V_succ_left_sub (hp : p < L.J) :
    L.V (p + 1) q - L.V p q = (L.Z p q).ex fun z => L.Y.ex fun y => (L.M (p + 1) q (z + y) - L.M p q z) ^ 2 := by
  rw [V, V, Z_succ_left, moment_growth _ _ (L.M_eq_ex_left hp)]

theorem V_succ_right_sub (hq : q < L.J') :
    L.V p (q + 1) - L.V p q = (L.Z p q).ex fun z => L.Y'.ex fun y => (L.M p (q + 1) (z + y) - L.M p q z) ^ 2 := by
  rw [V, V, Z_succ_right, moment_growth _ _ (L.M_eq_ex_right hq)]

theorem V_le_succ_left (hp : p < L.J) : L.V p q ≤ L.V (p + 1) q := by
  rw [← sub_nonneg, L.V_succ_left_sub hp]
  exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem V_le_succ_right (hq : q < L.J') : L.V p q ≤ L.V p (q + 1) := by
  rw [← sub_nonneg, L.V_succ_right_sub hq]
  exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem sq_mean_le_V (hp : p ≤ L.J) (hq : q ≤ L.J') : (L.Z L.J L.J').ex L.D ^ 2 ≤ L.V p q := by
  have all : L.Z L.J L.J' = L.Z p q + L.Z (L.J - p) (L.J' - q) := by
    rw [Z, Z, Z, add_add_add_comm, ← add_nsmul, ← add_nsmul, Nat.add_sub_cancel' hp, Nat.add_sub_cancel' hq]
  rw [all]
  exact (L.Z p q).ex_sq_le (L.M p q)

theorem V_le_one (bounded : ∀ z, |L.D z| ≤ 1) : L.V p q ≤ 1 :=
  Law.ex_le_const _ fun _ => (sq_le_one_iff_abs_le_one _).2 (Law.abs_ex_le_const _ fun _ => bounded _)

/-- **Lemma 3.9 (a).** If `D` has a mean above `2 ^ (-Λ)`, then at some step the second moment hardly grows with one more
layer of either kind. The bound improves with the number of layers of that kind. -/
theorem exists_steady_step {Λ N N' : ℕ} (hΛ : 0 < Λ) (hN : 0 < N) (hN' : 0 < N') (hJ : L.J = 2 * (2 * Λ * N))
    (hJ' : L.J' = 2 * (2 * Λ * N')) (bounded : ∀ z, |L.D z| ≤ 1) (signal : 1 < 4 ^ Λ * (L.Z L.J L.J').ex L.D ^ 2) :
    ∃ p < L.J, ∃ q < L.J', L.V (p + 1) q ≤ (1 + 1 / N) * L.V p q ∧ L.V (p + 1) (q + 1) ≤ (1 + 1 / N') * L.V (p + 1) q := by
  have above {p q : ℕ} (hp : p ≤ L.J) (hq : q ≤ L.J') : 1 < 4 ^ Λ * L.V p q :=
    signal.trans_le (mul_le_mul_of_nonneg_left (L.sq_mean_le_V hp hq) (by positivity))
  have cell := exists_cell_neither (a := 2 * Λ * N) (b := 2 * Λ * N') (by positivity)
    (fun p q => (1 + 1 / N) * L.V p q < L.V (p + 1) q) fun p q => (1 + 1 / N') * L.V (p + 1) q < L.V (p + 1) (q + 1)
  simp only [← hJ, ← hJ', not_lt] at cell
  exact cell
    (fun q hq => card_jumps_lt (V := (L.V · q)) hN (fun _ => L.V_le_succ_left) (above L.J.zero_le hq.le)
      (L.V_le_one bounded))
    fun p hp => card_jumps_lt hN' (fun _ => L.V_le_succ_right) (above hp L.J'.zero_le) (L.V_le_one bounded)

/-- **Lemma 3.9 (b),** first part: a layer of the first kind leaves the correlation close to `V`. -/
theorem ex_sq_T₁_sub_le (hp : p < L.J) :
    (L.Y.ex fun y => (L.T₁ p q y - L.V p q) ^ 2) ≤ L.V p q * (L.V (p + 1) q - L.V p q) := by
  rw [L.V_succ_left_sub hp, Law.ex_comm, ← Law.ex_const_mul]
  refine L.Y.ex_mono fun y => le_of_eq_of_le ?_ (Law.ex_mul_sq_le _ _ _)
  simp only [T₁, V, mul_sub, Law.ex_sub, sq]

/-- **Lemma 3.9 (b),** second part: a layer of the second kind then changes it little. -/
theorem ex_sq_T_sub_le (hq : q < L.J') :
    ((L.Y.prod L.Y').ex fun y => (L.T p q (y.1 + y.2) - L.T₁ p q y.1) ^ 2) ≤
      L.V p q * (L.V (p + 1) (q + 1) - L.V (p + 1) q) := by
  rw [L.V_succ_right_sub hq, Z_succ_left, add_ex, Law.ex_comm, ← Law.ex_const_mul, Law.ex_prod]
  refine L.Y.ex_mono fun y => ?_
  rw [Law.ex_comm (L.Z p q), ← Law.ex_const_mul]
  refine L.Y'.ex_mono fun y' => le_of_eq_of_le ?_ (Law.ex_mul_sq_le _ _ _)
  simp only [T, T₁, mul_sub, Law.ex_sub, add_assoc]

end Layered
end WorstCaseCodes
