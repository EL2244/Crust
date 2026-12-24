import PlantedClique.Patterns
import Shared.LinearAlgebra.Positivity

/-!
# Parameters (Section 8.1)

There are three scales, ν ≪ n ≪ m. The parties can afford to lose a fixed power of ν in every message, a fixed power of
n on every edge, and a fixed power of m once. We take ℓ = lg n to be a power of two, so that ν can be exactly ℓ⁴, where
the paper rounds it up to a power of 16.

This file has Table 1 and the inequalities between its entries. The folder adds four things.

| File | Contents |
|-|-|
| `Overlap` | Lemma 8.2: the secret sets are large enough to meet, and small enough to meet in few cells. |
| `Crude` | A tactic that bounds error terms by counting powers of `m`. |
| `Overwhelming` | Events that fail too rarely to show in a mean. |
| `Large` | What holds for all large `n`. Only the proof of security needs this. |
-/

noncomputable section

namespace PlantedClique

open Finset

/-- **Definition 8.1.** Admissible parameters for patterns on the nodes 0, ..., v, with ℓ = 2 ^ b. In place of the
paper's two conditions we ask that p⁴ ≤ ℓ. This implies the first of them, and the second with the constant 400. -/
@[ext] structure Params : Type where
  (v b : ℕ)
  nodes : 1 ≤ v
  admissible : (100 * (v + 1) ^ 2) ^ 4 ≤ 2 ^ b

namespace Params

variable (L : Params)

/-! ## Table 1 -/

/-- The logarithm of `n`. -/
def ℓ : ℕ := 2 ^ L.b

/-- The factor by which each round divides the dimension. -/
def n : ℕ := 2 ^ L.ℓ

/-- The number of factors `n` in `m`. -/
def p : ℕ := 100 * (L.v + 1) ^ 2

/-- Each node has `m` points. -/
def m : ℕ := L.n ^ L.p

/-- The number of rounds, which is the paper's T - 1. Alice's first secret vector has `n ^ (R + 1) = m²` entries. -/
irreducible_def R : ℕ := 2 * L.p - 1

/-- A bound that Gaussian noise almost never exceeds. -/
def ν : ℕ := L.ℓ ^ 4

/-- This is √(n / ν). -/
def s₀ : ℕ := 2 ^ (L.ℓ / 2 - 2 * L.b)

/-- The secret sets have `s` points. -/
def s : ℕ := L.s₀ ^ L.p

/-- The coefficient of the signal in the first message. -/
def ρ : ℝ := 1 / ((L.n : ℝ) ^ 6 * √L.m)

/-- The number of signs that imitate one Gaussian. -/
def K : ℕ := L.m ^ 200

/-- The number of signs in the noisy copy of one number. -/
def K' : ℕ := L.m ^ 2000

/-- A bound on the probability of each exceptional event. It is far below every inverse power of `m` that we meet. -/
def tiny : ℝ := Real.exp (-((L.ℓ : ℝ) ^ 2 / 100))

/-! ## All of them are positive -/

theorem ℓ_pos : 0 < L.ℓ := Nat.two_pow_pos _
theorem n_pos : 0 < L.n := Nat.two_pow_pos _
theorem m_pos : 0 < L.m := Nat.pow_pos L.n_pos
theorem ν_pos : 0 < L.ν := Nat.pow_pos L.ℓ_pos
theorem s₀_pos : 0 < L.s₀ := Nat.two_pow_pos _
theorem s_pos : 0 < L.s := Nat.pow_pos L.s₀_pos
theorem K_pos : 0 < L.K := Nat.pow_pos L.m_pos
theorem K'_pos : 0 < L.K' := by rw [K']; exact pow_pos L.m_pos 2000

positivity_lemma ℓ_pos n_pos m_pos ν_pos s₀_pos s_pos K_pos K'_pos

theorem sqrt_K_pos : 0 < √L.K := by positivity
theorem ρ_pos : 0 < L.ρ := by unfold ρ; positivity
theorem tiny_pos : 0 < L.tiny := Real.exp_pos _

positivity_lemma ρ_pos tiny_pos

theorem one_le_ν : (1 : ℝ) ≤ L.ν := Nat.one_le_cast.2 L.ν_pos
theorem one_le_n : (1 : ℝ) ≤ L.n := Nat.one_le_cast.2 L.n_pos
theorem one_le_m : (1 : ℝ) ≤ L.m := Nat.one_le_cast.2 L.m_pos

theorem one_div_n_pow_le_one (e : ℕ) : 1 / (L.n : ℝ) ^ e ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ L.one_le_n) (by positivity)

theorem one_div_n_le_one : 1 / (L.n : ℝ) ≤ 1 := by simpa only [pow_one] using L.one_div_n_pow_le_one 1

/-! ## The scales: 400 ≤ p ≪ ℓ ≪ ν ≪ n ≪ m -/

theorem le_p : 400 ≤ L.p := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.succ_le_succ L.nodes) 2)

theorem v_lt_p : L.v < L.p := by unfold p; nlinarith only

/-- A pattern has at most p / 200 edges, since that exceeds the number of pairs of nodes. -/
theorem card_edges_le (H : Pattern L.v) : 200 * #H.edges ≤ L.p := by
  have pairs := card_le_card fun e mem => mem_filter.2 ⟨mem_univ e, H.increasing e mem⟩
  rw [Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel] at pairs
  unfold p
  nlinarith only [Nat.mul_le_of_le_div _ _ _ pairs]

theorem p_pow_le : L.p ^ 4 ≤ L.ℓ := L.admissible

theorem p_le_ℓ : L.p ≤ L.ℓ := (Nat.le_self_pow (by decide) _).trans L.p_pow_le

theorem le_ℓ : 10 ^ 10 ≤ L.ℓ := le_trans (by norm_num) ((Nat.pow_le_pow_left L.le_p 4).trans L.p_pow_le)

theorem ℓ_large : (100 : ℝ) ≤ L.ℓ := by exact_mod_cast le_trans (by norm_num) L.le_ℓ

private theorem b_sq_le : (400 * L.b) ^ 2 ≤ L.ℓ := by
  have large : 30 ≤ L.b := (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by norm_num) L.le_ℓ)
  unfold ℓ
  generalize L.b = b at large
  induction b, large using Nat.le_induction with
  | base => norm_num
  | succ b large ih => rw [pow_succ 2]; nlinarith only [large, ih]

theorem ν_eq : (L.ν : ℝ) = (L.ℓ : ℝ) ^ 4 := by rw [ν, Nat.cast_pow]

theorem ℓ_le_ν : L.ℓ ≤ L.ν := Nat.le_self_pow (by decide) _

theorem ν_large : (100 : ℝ) ≤ L.ν := L.ℓ_large.trans (Nat.cast_le.2 L.ℓ_le_ν)

theorem ℓ_le_half_ν : (L.ℓ : ℝ) ≤ L.ν / 2 := by
  rw [ν_eq]
  nlinarith only [L.ℓ_large, pow_le_pow_left₀ (by norm_num) L.ℓ_large 3]

/-- The losses of all the rounds together are at most one factor `n`. -/
theorem ν_pow_le {e : ℕ} (he : e ≤ 100 * L.p ^ 2) : L.ν ^ e ≤ L.n := by
  rw [ν, n, ℓ, ← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_)
  calc (L.b * (4 * e)) ^ 2 ≤ (L.b * (4 * (100 * L.p ^ 2))) ^ 2 := by gcongr
    _ = (400 * L.b) ^ 2 * L.p ^ 4 := by ring
    _ ≤ L.ℓ ^ 2 := sq L.ℓ ▸ Nat.mul_le_mul L.b_sq_le L.p_pow_le

theorem ν_le_n : L.ν ≤ L.n := by simpa using L.ν_pow_le (e := 1) (by nlinarith only [L.le_p])

theorem ℓ_le_n : L.ℓ ≤ L.n := L.ℓ_le_ν.trans L.ν_le_n

theorem two_le_n : 2 ≤ L.n := le_trans (by norm_num) (L.le_ℓ.trans L.ℓ_le_n)

theorem n_le_m : L.n ≤ L.m := Nat.le_self_pow (by have := L.le_p; omega) _

theorem ℓ_le_m : L.ℓ ≤ L.m := L.ℓ_le_n.trans L.n_le_m

theorem two_le_m_pow {e : ℕ} (pos : e ≠ 0) : 2 ≤ L.m ^ e := (L.two_le_n.trans L.n_le_m).trans (Nat.le_self_pow pos _)

theorem sqrt_K : √L.K = (L.m : ℝ) ^ 100 := by
  rw [K, Nat.cast_pow, show 200 = 100 * 2 from rfl, pow_mul, Real.sqrt_sq (by positivity)]

theorem sqrt_K' : √L.K' = (L.m : ℝ) ^ 1000 := by
  rw [K', Nat.cast_pow, show 2000 = 1000 * 2 from rfl, pow_mul, Real.sqrt_sq (by positivity)]

/-! ## The dimensions of the secret vectors -/

theorem R_add_one : L.R + 1 = 2 * L.p := by have := L.le_p; rw [R_def]; omega

theorem n_pow_R_add_one : L.n ^ (L.R + 1) = L.m ^ 2 := by rw [R_add_one, m, ← pow_mul, mul_comm]

theorem n_pow_le {t : ℕ} (ht : t ≤ L.R + 1) : L.n ^ t ≤ L.m ^ 2 :=
  L.n_pow_R_add_one ▸ Nat.pow_le_pow_right L.n_pos ht

/-! ## The size and the strength of a signal -/

theorem s₀_sq_mul : L.s₀ ^ 2 * L.ν = L.n := by
  have room := (Nat.le_self_pow two_ne_zero _).trans L.b_sq_le
  have even : 2 ∣ L.ℓ := dvd_pow_self 2 fun zero => by simpa [ℓ, zero] using L.le_ℓ
  rw [s₀, n, show L.ν = 2 ^ (L.b * 4) from (pow_mul _ _ _).symm, ← pow_mul, ← pow_add]
  exact congrArg _ (by omega)

/-- The secret sets are smaller than √m by a polylogarithmic factor. -/
theorem s_sq_mul : L.s ^ 2 * L.ν ^ L.p = L.m := by rw [s, pow_right_comm, ← mul_pow, s₀_sq_mul, m]

theorem s_sq_le_m : L.s ^ 2 ≤ L.m := L.s_sq_mul ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos L.ν_pos)

theorem s_le_m : L.s ≤ L.m := (Nat.le_self_pow two_ne_zero _).trans L.s_sq_le_m

theorem ρ_sq_mul : L.ρ ^ 2 * ((L.n : ℝ) ^ 12 * L.m) = 1 := by
  rw [ρ, div_pow, mul_pow, Real.sq_sqrt L.m.cast_nonneg]
  field_simp

/-- On one edge a signal φ has the length `s`, so ρ φ has a length of at most n⁻⁶. -/
theorem ρ_mul_s_le : L.ρ * L.s * (L.n : ℝ) ^ 6 ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  calc _ = L.ρ ^ 2 * ((L.n : ℝ) ^ 12 * (L.s : ℝ) ^ 2) := by ring
    _ ≤ L.ρ ^ 2 * ((L.n : ℝ) ^ 12 * L.m) := by gcongr; exact_mod_cast L.s_sq_le_m
    _ = _ := by rw [ρ_sq_mul, one_pow]

/-! ## Tiny probabilities -/

theorem tiny_le_one_div_n_pow {e : ℕ} (room : 100 * e ≤ L.ℓ) : L.tiny ≤ 1 / (L.n : ℝ) ^ e := by
  have room : (100 * e : ℝ) ≤ L.ℓ := by exact_mod_cast room
  rw [tiny, Real.exp_neg, one_div]
  gcongr
  calc (L.n : ℝ) ^ e = 2 ^ (L.ℓ * e) := by simp [n, pow_mul]
    _ ≤ Real.exp 1 ^ (L.ℓ * e) := by grw [Real.exp_one_gt_two]
    _ ≤ Real.exp ((L.ℓ : ℝ) ^ 2 / 100) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_left room L.ℓ.cast_nonneg]

/-- A tiny probability pays for a large power of `m` on each edge. -/
theorem tiny_le {e : ℕ} (he : e ≤ 100 * L.p) : L.tiny ≤ 1 / (L.m : ℝ) ^ e := by
  rw [m, Nat.cast_pow, ← pow_mul]
  refine L.tiny_le_one_div_n_pow ?_
  calc 100 * (L.p * e) ≤ L.p * (L.p * (L.p * L.p)) := by have := L.le_p; gcongr <;> nlinarith only [this, he]
    _ = L.p ^ 4 := by ring
    _ ≤ L.ℓ := L.p_pow_le

/-- Our tail bounds have this form. -/
theorem two_mul_exp_le_tiny {x : ℝ} (large : (L.ℓ : ℝ) ^ 2 / 50 ≤ x) : 2 * Real.exp (-x) ≤ L.tiny :=
  calc _ ≤ Real.exp 1 * Real.exp (-x) := by grw [Real.exp_one_gt_two]
    _ ≤ _ := by rw [tiny, ← Real.exp_add, Real.exp_le_exp]; nlinarith only [large, L.ℓ_large]

attribute [irreducible] ℓ n p m ν s₀ s ρ K K' tiny

end Params

end PlantedClique
