import VrfRefine.LatticeVrf.Proof.OddsNat
import Vrf.Lattice.Proof.Walk.Precision
import Vrf.Math.Edges.Numbers
/-! # The three fractions of a step against the numbers of SPEC.md -/
noncomputable section
namespace VrfRefine.LatticeVrf.Odds
open Finset Vrf.Lattice

/-- The crate reads the low bits of t as a word of 64 bits. -/
def decayOf (t : ℤ) : ℕ := decay (t % 2 ^ 64).toNat 34
def one (N : ℤ) : ℕ := decayOf N
def awayOf (N I : ℤ) : ℕ := (series (decayOf (2 * (N + |I|))) (one N) 24).1
def backOf (N I : ℤ) : ℕ := if -N ≤ I ∧ I < N then (series (decayOf (2 * (N - |I|))) (one N) 24).1 else one N - awayOf N I
def totalOf (N : ℤ) : ℕ := one N + one N / 2 ^ 7
/-- Where the walk can be. -/
def Reached (N I : ℤ) : Prop := (1948492 ≤ N ∧ N ≤ 2971980) ∧ |I| ≤ 6 * 10 ^ 9

theorem decayOf_lt (t : ℤ) : decayOf t < 2 ^ 128 := decay_lt ..
theorem decayOf_near {t : ℤ} (h0 : 0 ≤ t) (h : t < 2 ^ 34) : Under (decayOf t) (E t) 69 := by
  lift t to ℕ using h0
  rw [decayOf, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Int.cast_natCast]
  exact decay_near (by omega)
theorem E_range {N : ℝ} (h : 1948492 ≤ N ∧ N ≤ 2971980) : 0.6 ≤ E N ∧ E N ≤ 0.775 := by
  constructor
  · linarith [Real.add_one_le_exp (-N / 7615400), show E N = Real.exp (-N / 7615400) from rfl]
  · have h1 := Real.sum_le_exp_of_nonneg (x := 0.2558) (by norm_num) 4
    have h2 : Real.exp 0.2558 ≤ Real.exp (N / 7615400) := Real.exp_le_exp.2 (by linarith)
    rw [E, neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h1
    norm_num at h1
    linarith
theorem S_eq : (cat1.S : ℝ) = 3807700 := by norm_num [cat1, Params.S, Masked.Λ]
theorem term_eq (N I ε : ℤ) (hε : ε ^ 2 = 1) (k : ℕ) :
    E (2 * (N + ε * |I|) : ℤ) ^ (k + 1) * E N ^ k ^ 2 = E N * g cat1 N I (ε * (k + 1)) := by
  have : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε
  simp only [E, g, S_eq, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; rw [mul_pow, this]; ring
theorem sum_near {N I : ℤ} (h : Reached N I) (ε : ℤ) (hε : ε ^ 2 = 1) (h0 : 0 ≤ N + ε * |I|) (h1 : ε * |I| ≤ |I|) :
    |(series (decayOf (2 * (N + ε * |I|))) (one N) 24).1 -
      2 ^ 128 * E N * ∑ k ∈ range 24, (-1) ^ k * g cat1 N I (ε * (k + 1))| ≤ 7465 := by
  obtain ⟨hN, hI⟩ := h
  have r := E_range (N := N) (by exact_mod_cast hN)
  obtain ⟨a, b, -⟩ := series_near (decayOf_lt _) (decayOf_lt N) (decayOf_near (t := 2 * (N + ε * |I|)) (by omega) (by omega))
    (decayOf_near (by omega) (by omega)) (E_pos _).le (E_le_one (by exact_mod_cast (by omega : 0 ≤ 2 * (N + ε * |I|)))) (E_pos _).le r.2 24
  have t0 : 0 ≤ E (2 * (N + ε * |I|) : ℤ) ^ (24 + 1) * E N ^ 24 ^ 2 := mul_nonneg (pow_nonneg (E_pos _).le _) (pow_nonneg (E_pos _).le _)
  generalize E _ ^ (24 + 1) * E N ^ 24 ^ 2 = T at *
  simp only [term_eq N I ε hε, mul_left_comm _ (E N), ← mul_sum (a := E N)] at a
  rw [← mul_assoc, mul_comm (E N)] at a
  unfold one
  push_cast at a ⊢
  linarith
theorem away_near {N I : ℤ} (h : Reached N I) : |awayOf N I - 2 ^ 128 * E N * away cat1 N I| ≤ 7465 := by
  simpa only [one_mul, awayOf, away] using sum_near h 1 (by norm_num) (by have := h.1.1; have := abs_nonneg I; omega) (by omega)
theorem one_near {N I : ℤ} (h : Reached N I) : Under (one N) (E N) 69 := decayOf_near (by have := h.1; omega) (by have := h.1; omega)
theorem away_le {N I : ℤ} (h : Reached N I) : awayOf N I ≤ one N := by
  have o := (series_order (decayOf_lt (2 * (N + |I|))) (decayOf_lt N) 24).2
  have r := E_range (N := N) (by exact_mod_cast h.1)
  have i0 := abs_nonneg I
  have u := (decayOf_near (t := 2 * (N + |I|)) (by have := h.1; omega) (by have := h.1; have := h.2; omega)).1
  rw [show ((2 * (N + |I|) : ℤ) : ℝ) = N + (N + 2 * |I|) by push_cast; ring, E_add, E_add] at u
  have e : E N * E (2 * |I|) ≤ 0.775 := (mul_le_of_le_one_right (E_pos _).le (E_le_one (by positivity))).trans r.2
  have : (decayOf (2 * (N + |I|)) : ℝ) ≤ one N := by
    push_cast at u e
    linarith [(one_near h).2, mul_le_mul_of_nonneg_left e (E_pos N).le]
  have : decayOf (2 * (N + |I|)) ≤ one N := by exact_mod_cast this
  rw [if_pos rfl] at o
  unfold awayOf one at *
  omega
theorem back_near {N I : ℤ} (h : Reached N I) : |backOf N I - 2 ^ 128 * E N * back cat1 N I| ≤ 7534 := by
  unfold backOf back
  split_ifs with c
  · have : |I| ≤ N := abs_le.2 ⟨c.1, c.2.le⟩
    have := sum_near h (-1) (by norm_num) (by omega) (by have := abs_nonneg I; omega)
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    exact this.trans (by norm_num)
  · have a := abs_le.1 (away_near h)
    have o := one_near h
    rw [Nat.cast_sub (away_le h), abs_le]
    constructor <;> linarith [o.1, o.2]
theorem total_near {N I : ℤ} (h : Reached N I) : Under (totalOf N) (E N * cat1.μ) 71 := by
  obtain ⟨l, u⟩ := floor_near (one N) (2 ^ 7) (by norm_num)
  have o := one_near h
  have : cat1.μ = 1 + 1 / 128 := by norm_num [Params.μ, cat1]
  rw [Under, totalOf, Nat.cast_add, this]
  generalize ((one N / 2 ^ 7 : ℕ) : ℝ) = q at *
  push_cast at l u
  constructor <;> linarith [o.1, o.2]
theorem total_lt {N I : ℤ} (h : Reached N I) : totalOf N < 2 ^ 128 := by
  have r := E_range (N := N) (by exact_mod_cast h.1)
  have : (one N : ℝ) ≤ 2 ^ 127 + 2 ^ 126 + 2 ^ 125 := by linarith [(one_near h).1]
  have : one N ≤ 2 ^ 127 + 2 ^ 126 + 2 ^ 125 := by exact_mod_cast this
  unfold totalOf; omega

open Real Vrf.Math.Edges in
theorem excess_one : excess 1 ≤ 0.2 := by
  have q : exp (-4) ≤ 1 / 50 := by
    have := sum_le_exp_of_nonneg (x := 4) (by norm_num) 9
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num at this ⊢; linarith
  have geo := (hasSum_geometric_of_lt_one (r := 1 / 50) (by norm_num) (by norm_num)).mul_left (1 / 50)
  have sum : ∑' k : ℕ, exp (-(π ^ 2 * 1 * (2 * k + 1) ^ 2 / 2)) ≤ 1 / 50 * (1 - 1 / 50)⁻¹ := by
    refine hasSum_le (fun k => ?_) (summable_odd one_pos).hasSum geo
    rw [← pow_succ']
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le q _)
    rw [← exp_nat_mul, exp_le_exp]
    have : 8 ≤ π ^ 2 := by nlinarith [pi_gt_three]
    have : (k : ℝ) + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have root : √(2 * π) ≤ 2.6 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d2]
  have half : exp (1 / (2 * 1)) ≤ 1.7 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9]
  calc excess 1 ≤ 2 * 1 * 2.6 * 1.7 * (1 / 50 * (1 - 1 / 50)⁻¹) := by
        unfold excess; rw [sqrt_one]; gcongr
    _ ≤ 0.2 := by norm_num
theorem room {N I : ℤ} (h : Reached N I) : awayOf N I + backOf N I < 2 ^ 128 := by
  have hN : (1948492 : ℝ) ≤ N ∧ (N : ℝ) ≤ 2971980 := by exact_mod_cast h.1
  have r := E_range hN
  have p := abs_le.1 ((Vrf.Math.Edges.parity 3807700 N I 1 (by norm_num) (by linarith) (by norm_num) (by linarith)).trans excess_one)
  obtain ⟨c1, c2, c3, -⟩ := Vrf.Math.Edges.cut 3807700 N I (by norm_num) (by linarith)
  replace c3 := c3 (by linarith)
  have a := abs_le.1 (away_near h)
  have b := abs_le.1 (back_near h)
  rw [Walk.away_eq, S_eq] at a
  rw [Walk.back_eq, S_eq] at b
  have s : Vrf.Math.Edges.awayCut 3807700 N I + Vrf.Math.Edges.backCut 3807700 N I ≤ 1.21 := by
    linarith [(abs_le.1 c1).1, (abs_le.1 c2).1]
  have : (awayOf N I : ℝ) + backOf N I < 2 ^ 128 := by linarith [mul_le_mul_of_nonneg_left s (E_pos N).le]
  exact_mod_cast this
end VrfRefine.LatticeVrf.Odds
