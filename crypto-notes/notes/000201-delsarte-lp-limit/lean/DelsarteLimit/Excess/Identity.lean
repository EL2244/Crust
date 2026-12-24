import DelsarteLimit.Program.Basic
import DelsarteLimit.Sheet.RealAxis

/-! # The MacWilliams identity on the sheet, and the excess of its terms (Section 10.1)

Each edge of the ring names one side of the identity. A term is *light* if its relative weight is below the limiting
distance of its side, and *heavy* if it is an `A`-term of relative weight above `1 - β`. The other terms form the
*bulk*. Every coefficient has an allowance, which in the bulk is its binomial value. We call the ratio of the
coefficient to its allowance the *excess*, where the paper takes the exponent of that ratio. -/

noncomputable section

open Set Real

namespace DelsarteLimit

namespace Edge

variable (e : Edge) {N j : ℕ}

/-- The relative weight by which a term is measured. Folding the ring in half turns a heavy `A`-term into a light one.
All `B`-terms beyond the middle are measured as the middle one is. -/
def order (N j : ℕ) : Edge → ℝ
  | inner => if 2 * j ≤ N then j / N else 1 / 2
  | outer => if 2 * j ≤ N then j / N else 1 - j / N

theorem order_of_le (h : 2 * j ≤ N) : e.order N j = j / N := by cases e <;> simp [order, h]

@[simp] theorem order_zero : e.order N 0 = 0 := by simp [e.order_of_le (N := N) (j := 0) (by omega)]

/-- A term lies below the middle, or is an `A`-term above it, or is a `B`-term above it. -/
theorem order_cases (hN : 0 < N) (j : ℕ) : 2 * j ≤ N ∧ (j / N : ℝ) ≤ 1 / 2 ∧ e.order N j = j / N ∨
    N < 2 * j ∧ 1 / 2 < (j / N : ℝ) ∧ (e = outer ∧ e.order N j = 1 - j / N ∨ e = inner ∧ e.order N j = 1 / 2) := by
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_or_gt (2 * j) N with h | h
  · have : (2 * j : ℝ) ≤ N := by exact_mod_cast h
    exact .inl ⟨h, by rw [div_le_iff₀ pos]; linarith, e.order_of_le h⟩
  · have : (N : ℝ) < 2 * j := by exact_mod_cast h
    exact .inr ⟨h, by rw [lt_div_iff₀ pos]; linarith, by cases e <;> simp [order, not_le.2 h]⟩

theorem order_mem (hN : 0 < N) (hj : j ≤ N) : e.order N j ∈ Icc 0 (1 / 2) := by
  have : (j / N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) N.cast_nonneg
  have : 0 ≤ (j / N : ℝ) := by positivity
  rcases e.order_cases hN j with ⟨-, _, _⟩ | ⟨-, _, ⟨-, _⟩ | ⟨-, _⟩⟩ <;> constructor <;> linarith

end Edge

namespace Sheet

variable (U : Sheet) (e : Edge) {N : ℕ} {s : ℝ}

/-! ## On the real axis everything is positive -/

theorem ofReal_norm_P₁ (hs : s ∈ Icc 0 1) : (‖U.P₁ e s‖ : ℂ) = U.P₁ e s := by
  rw [← (U.regular₁ e).ofReal_re U.ρ_pos hs, Complex.norm_real, norm_of_nonneg (U.P₁_pos e s hs).le]

/-- On the real axis the MacWilliams substitution holds between the moduli. -/
theorem norm_P₀_other (hs : s ∈ Icc 0 1) : ‖U.P₀ e.other s‖ = 2 ^ (-U.rate e) * (‖U.P₀ e s‖ + ‖U.P₁ e s‖) ∧
    ‖U.P₁ e.other s‖ = 2 ^ (-U.rate e) * (‖U.P₀ e s‖ - ‖U.P₁ e s‖) := by
  have κ : (0 : ℝ) < 2 ^ (-U.rate e) := by positivity
  have h₁ := U.P₁_pos e s hs
  have h₂ := U.P₁_pos e.other s hs
  rw [U.P₁_other, Complex.re_ofReal_mul, Complex.sub_re] at h₂
  have h₀ : 0 < (U.P₀ e s).re := by nlinarith
  rw [U.P₀_other, U.P₁_other, ← (U.regular₀ e).ofReal_re U.ρ_pos hs, ← (U.regular₁ e).ofReal_re U.ρ_pos hs]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real]
  rw [norm_of_nonneg h₀.le, norm_of_nonneg h₁.le, norm_of_nonneg h₂.le, norm_of_nonneg (by positivity)]
  exact ⟨rfl, rfl⟩

theorem level_other_zero : U.level e.other 0 = -U.rate e * log 2 := by
  rw [U.level_light _ (U.dist_mem _).1.le, saddle_zero, Edge.other_other, height, (U.norm_P₀_other e e.corner_mem).1,
    norm_P₀_corner, norm_P₁_corner]
  simp [log_rpow]

/-! ## The identity -/

/-- The two sides of the MacWilliams identity of a feasible sequence. The coefficients are scaled so that those of a
random code are the binomial coefficients. -/
structure Identity (N : ℕ) where
  coeff : Edge → ℕ → ℝ
  /-- Delsarte's inequalities. -/
  nonneg : ∀ e j, 0 ≤ coeff e j
  le_choose : ∀ e, ∀ j ≤ N, coeff e j ≤ N.choose j * coeff e 0
  /-- The identity itself, in homogeneous form. -/
  sum_eq : ∀ e (u v : ℂ), ∑ j ∈ Finset.range (N + 1), coeff e j * (u ^ (N - j) * v ^ j) =
    ∑ j ∈ Finset.range (N + 1), coeff e.other j *
      ((((2 : ℝ) ^ (-U.rate e) : ℝ) * (u + v)) ^ (N - j) * (((2 : ℝ) ^ (-U.rate e) : ℝ) * (u - v)) ^ j)

variable {U} in
/-- The factor `e^(N H_T)` by which a term exceeds its allowance (Definition 10.1). -/
def Identity.excess (I : U.Identity N) (e : Edge) (j : ℕ) : ℝ := I.coeff e j * exp (N * U.level e (e.order N j))

variable {U} in
theorem Identity.excess_nonneg (I : U.Identity N) (e : Edge) (j : ℕ) : 0 ≤ I.excess e j :=
  mul_nonneg (I.nonneg e j) (exp_pos _).le

variable {U} in
theorem Identity.exists_largest (I : U.Identity N) : ∃ e₀, ∃ j₀ ≤ N, ∀ e, ∀ j ≤ N, I.excess e j ≤ I.excess e₀ j₀ := by
  classical
  obtain ⟨⟨e₀, j₀⟩, mem, largest⟩ := Finset.exists_max_image (({.inner, .outer} : Finset Edge) ×ˢ Finset.range (N + 1))
    (fun T => I.excess T.1 T.2) ⟨(.inner, 0), by simp⟩
  exact ⟨e₀, j₀, Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 mem).2),
    fun e j hj => largest (e, j) (by cases e <;> simp [Nat.lt_succ_iff, hj])⟩

/-- A feasible sequence can be put on either side, with its dual on the other. The excess of its own zeroth term says
how far its size falls short of the curve. -/
theorem exists_identity {A : ℕ → ℝ} (h : Feasible N A) :
    ∃ I : U.Identity N, (∀ j, I.coeff e j = A j * (2 ^ N / size N A)) ∧
      I.excess e 0 = 2 ^ (U.rate e * N) / size N A ∧ I.excess e.other 0 = 1 := by
  classical
  have pos := h.size_pos
  let c (e' : Edge) (j : ℕ) : ℝ := if e' = e then A j * (2 ^ N / size N A) else dual N A j * 2 ^ (U.rate e * N)
  have own (j) : c e j = A j * (2 ^ N / size N A) := ite_eq_left rfl
  have other (j) : c e.other j = dual N A j * 2 ^ (U.rate e * N) := ite_eq_right e.other_ne
  have cancel : (2 : ℝ) ^ (U.rate e * N) * (2 ^ (-U.rate e)) ^ N = 1 := by
    rw [← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_add two_pos]; simp
  have half : (2 : ℝ) ^ (-U.rate e) * 2 ^ (-U.rate e.other) * 2 = 1 := by
    rw [← rpow_add two_pos, ← neg_add, U.rate_add, rpow_neg_one]; norm_num
  -- For the side `e`, this is the MacWilliams identity.
  have key (u v : ℂ) : ∑ j ∈ Finset.range (N + 1), c e j * (u ^ (N - j) * v ^ j) =
      ∑ j ∈ Finset.range (N + 1), c e.other j *
        ((((2 : ℝ) ^ (-U.rate e) : ℝ) * (u + v)) ^ (N - j) * (((2 : ℝ) ^ (-U.rate e) : ℝ) * (u - v)) ^ j) := by
    have pull (j) (z : ℂ) : c e.other j * z = dual N A j * z * (2 ^ (U.rate e * N) : ℝ) := by
      rw [other, Complex.ofReal_mul, mul_right_comm]
    simp only [own, pull, Complex.ofReal_mul, ← Finset.sum_mul]
    rw [macWilliams N A, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    generalize (2 : ℝ) ^ (-U.rate e) = κ, (2 : ℝ) ^ (U.rate e * N) = m, size N A = s at cancel
    obtain ⟨i, rfl⟩ : ∃ i, N = i + j := ⟨N - j, by grind⟩
    have cancel : (m : ℂ) * κ ^ (i + j) = 1 := by exact_mod_cast cancel
    rw [show κ * (u + v) + κ * (u - v) = 2 * κ * u by ring, show κ * (u + v) - κ * (u - v) = 2 * κ * v by ring,
      Nat.add_sub_cancel]
    push_cast
    linear_combination -(A j * 2 ^ (i + j) / s * u ^ i * v ^ j) * cancel
  refine ⟨⟨c, fun e' j => ?_, fun e' j hj => ?_, fun e' u v => ?_⟩, own, ?_, ?_⟩
  · rcases e.eq_or_eq_other e' with rfl | rfl
    · rw [own]; exact mul_nonneg (h.nonneg j) (by positivity)
    · rw [other]; exact mul_nonneg (h.dual_nonneg j) (by positivity)
  · rcases e.eq_or_eq_other e' with rfl | rfl
    · rw [own, own, h.zero, one_mul]; gcongr; exact h.le_choose hj
    · rw [other, other, h.dual_zero, one_mul]; gcongr; exact h.dual_le_choose j
  · rcases e.eq_or_eq_other e' with rfl | rfl
    · exact key u v
    -- For the other side, apply the substitution twice.
    generalize (2 : ℝ) ^ (-U.rate e) = κ, (2 : ℝ) ^ (-U.rate e.other) = κ' at *
    have half : (κ : ℂ) * κ' * 2 = 1 := by exact_mod_cast half
    rw [Edge.other_other, key,
      show κ * (κ' * (u + v) + κ' * (u - v)) = u by linear_combination u * half,
      show κ * (κ' * (u + v) - κ' * (u - v)) = v by linear_combination v * half]
  · have level := U.level_other_zero e.other
    rw [Edge.other_other] at level
    simp only [Identity.excess, own, Edge.order_zero, level, h.zero, one_mul, div_mul_eq_mul_div]
    rw [← rpow_natCast, rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add]
    congr 2
    linear_combination -(N * log 2) * U.rate_add e
  · simp only [Identity.excess, other, Edge.order_zero, level_other_zero, h.dual_zero, one_mul]
    rw [rpow_def_of_pos two_pos, ← exp_add, ← exp_zero]
    congr 1
    ring

end Sheet

end DelsarteLimit
