import VrfRefine.LatticeVrf.Proof.Abs
import Vrf.Lattice.Exec.Proof.Rule
/-! # The fractions of the walk as functions on ℕ, and their errors in units of 2^-128 -/
noncomputable section
namespace VrfRefine.LatticeVrf.Odds
open Finset

def times (a b : ℕ) : ℕ := a * b / 2 ^ 128
def factor (i : ℕ) : ℕ := (lattice_vrf.tables.DECAY_FACTORS.val[i]!).val
/-- The product after i bits of t. -/
def decay (t : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 128 - 1
  | i + 1 => times (decay t i) (if t / 2 ^ i % 2 = 1 then factor i else 2 ^ 128 - 1)
/-- The sum, the term and the ratio after n turns. -/
def series (f z : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, f, times f z)
  | n + 1 => let x := series f z n
    (if n % 2 = 0 then x.1 + x.2.1 else x.1 - x.2.1, times x.2.1 x.2.2, times x.2.2 (times z z))

theorem times_le (a : ℕ) {b : ℕ} (h : b < 2 ^ 128) : times a b ≤ a :=
  Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h.le)
theorem factor_lt (i : ℕ) : factor i < 2 ^ 128 := (lattice_vrf.tables.DECAY_FACTORS.val[i]!).hBounds
theorem decay_lt (t : ℕ) : ∀ i, decay t i < 2 ^ 128
  | 0 => by simp [decay]
  | i + 1 => (times_le _ (by split_ifs; exacts [factor_lt i, by norm_num])).trans_lt (decay_lt t i)
/-- The terms fall, so the sum stays between 0 and the first term. -/
theorem series_order {f z : ℕ} (hf : f < 2 ^ 128) (hz : z < 2 ^ 128) : ∀ n, let x := series f z n
    x.2.2 < 2 ^ 128 ∧ if n % 2 = 0 then x.1 + x.2.1 ≤ f else x.2.1 ≤ x.1 ∧ x.1 ≤ f
  | 0 => ⟨(times_le _ hz).trans_lt hf, by simp [series]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := series_order hf hz n
    have := times_le (series f z n).2.1 h1
    refine ⟨(times_le _ ((times_le _ hz).trans_lt hz)).trans_lt h1, ?_⟩
    simp only [series]
    split_ifs at h2 ⊢ <;> omega

/-- a is below 2^128·x by at most e. -/
def Under (a : ℕ) (x e : ℝ) : Prop := (a : ℝ) ≤ 2 ^ 128 * x ∧ 2 ^ 128 * x ≤ a + e
theorem Under.mono {a x e e'} (h : Under a x e) (l : e ≤ e') : Under a x e' := ⟨h.1, by linarith [h.2]⟩
theorem floor_near (c d : ℕ) (hd : 0 < d) : ((c / d : ℕ) : ℝ) * d ≤ c ∧ (c : ℝ) ≤ ((c / d : ℕ) + 1) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self c d
  · exact_mod_cast ((Nat.lt_div_mul_add hd).trans_eq (Nat.succ_mul ..).symm).le
theorem Under.times {a b x y e f} (h : Under a x e) (h' : Under b y f) (y0 : 0 ≤ y) :
    Under (times a b) (x * y) (e * y + f * x + 1) := by
  obtain ⟨l, u⟩ := floor_near (a * b) (2 ^ 128) (by positivity)
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  unfold Under Odds.times
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at l u
  generalize ((a * b / 2 ^ 128 : ℕ) : ℝ) = q at *
  have m0 : (0 : ℝ) < 2 ^ 128 := by positivity
  generalize (2 : ℝ) ^ 128 = m at *
  have a0 : (0 : ℝ) ≤ a := by positivity
  have b0 : (0 : ℝ) ≤ b := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ m0
    linarith [mul_le_mul h1 h3 b0 (a0.trans h1)]
  · refine le_of_mul_le_mul_right ?_ m0
    linarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg m0.le y0), mul_le_mul_of_nonneg_left h4 a0,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ f by linarith)]

/-- exp(−t/2S). -/
def E (t : ℝ) : ℝ := Real.exp (-t / 7615400)
theorem E_pos (t : ℝ) : 0 < E t := Real.exp_pos _
theorem E_add (s t : ℝ) : E (s + t) = E s * E t := by rw [E, E, E, ← Real.exp_add]; congr 1; ring
theorem E_le_one {t : ℝ} (h : 0 ≤ t) : E t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
theorem table : ∀ i < 34, let F := Vrf.Lattice.Exec.fixedExp 160 (-2 ^ i) 7615400
    (factor i = 0 ∨ factor i * 2 ^ 32 + 2 ≤ F) ∧ F + 2 ≤ (factor i + 1) * 2 ^ 32 := by decide +kernel
theorem factor_under (i : ℕ) (hi : i < 34) : Under (factor i) (E (2 ^ i)) 1 := by
  obtain ⟨l, u⟩ := table i hi
  have c := abs_le.1 (Vrf.Lattice.Exec.fixedExp_close 160 (-2 ^ i) 7615400)
  have p := E_pos (2 ^ i)
  rw [show Real.exp _ = E (2 ^ i) by simp [E]] at c
  generalize Vrf.Lattice.Exec.fixedExp _ _ _ = F at *
  have u' : (F : ℝ) + 2 ≤ (factor i + 1) * 2 ^ 32 := by exact_mod_cast u
  refine ⟨?_, by linarith [c.1]⟩
  rcases l with l | l
  · rw [l, Nat.cast_zero]; positivity
  · have l' : (factor i : ℝ) * 2 ^ 32 + 2 ≤ F := by exact_mod_cast l
    linarith [c.2]
theorem one_under : Under (2 ^ 128 - 1) 1 1 := by norm_num [Under]
theorem decay_under (t : ℕ) : ∀ i ≤ 34, Under (decay t i) (E (t % 2 ^ i : ℕ)) (1 + 2 * i)
  | 0, _ => by simpa [decay, E, Nat.mod_one] using one_under
  | i + 1, hi => by
    have h := decay_under t i (by omega)
    have x1 := E_le_one (t := (t % 2 ^ i : ℕ)) (by positivity)
    rw [decay, Nat.mod_pow_succ]
    split_ifs with c
    · have y1 := E_le_one (t := 2 ^ i) (by positivity)
      rw [c, mul_one, Nat.cast_add, E_add, Nat.cast_pow, Nat.cast_ofNat]
      refine (h.times (factor_under i (by omega)) (E_pos _).le).mono ?_
      push_cast at *
      nlinarith [mul_le_of_le_one_right (show (0 : ℝ) ≤ 1 + 2 * i by positivity) y1]
    · rw [show t / 2 ^ i % 2 = 0 by omega, mul_zero, add_zero]
      have := h.times one_under zero_le_one
      rw [mul_one] at this
      refine this.mono ?_
      push_cast at *; linarith
theorem decay_near {t : ℕ} (h : t < 2 ^ 34) : Under (decay t 34) (E t) 69 := by
  have := decay_under t 34 le_rfl
  rw [Nat.mod_eq_of_lt h] at this
  exact this.mono (by norm_num)

theorem series_near {f z : ℕ} {x y : ℝ} (hf : f < 2 ^ 128) (hz : z < 2 ^ 128) (uf : Under f x 69) (uz : Under z y 69)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 0.775) : ∀ n, let s := series f z n; let T := x ^ (n + 1) * y ^ n ^ 2
    |s.1 - 2 ^ 128 * ∑ k ∈ range n, (-1) ^ k * (x ^ (k + 1) * y ^ k ^ 2)| + 5 * (2 ^ 128 * T - s.2.1) + 7000 * T ≤ 7345 + 5 * n ∧
      s.2.1 ≤ 2 ^ 128 * T ∧ Under s.2.2 (x * y ^ (2 * n + 1)) 280
  | 0 => by
    simp only [series, range_zero, sum_empty]
    refine ⟨by norm_num; linarith [uf.2], by simpa using uf.1, ?_⟩
    simpa using (uf.times uz y0).mono (by linarith)
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := series_near hf hz uf uz x0 x1 y0 y1 n
    have o := (series_order hf hz n).2
    have r0 : 0 ≤ x * y ^ (2 * n + 1) := by positivity
    have r1 : x * y ^ (2 * n + 1) ≤ 0.775 := by
      have := pow_le_one₀ (n := 2 * n) y0 (y1.trans (by norm_num))
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_of_le_one_left y0 (mul_le_one₀ x1 (by positivity) this)).trans y1
    have t0 : 0 ≤ x ^ (n + 1) * y ^ n ^ 2 := by positivity
    have eT : x ^ (n + 1 + 1) * y ^ (n + 1) ^ 2 = x ^ (n + 1) * y ^ n ^ 2 * (x * y ^ (2 * n + 1)) := by ring
    have eR : x * y ^ (2 * (n + 1) + 1) = x * y ^ (2 * n + 1) * (y * y) := by ring
    simp only [series, sum_range_succ, eT, eR]
    generalize x ^ (n + 1) * y ^ n ^ 2 = T at *
    generalize x * y ^ (2 * n + 1) = R at *
    generalize series f z n = s at *
    obtain ⟨s, t, r⟩ := s
    dsimp only at *
    obtain ⟨k1, k2⟩ := (show Under t T (2 ^ 128 * T - t) from ⟨h2, by linarith⟩).times h3 r0
    have zz := (uz.times uz y0).mono (show _ ≤ 108 by linarith)
    refine ⟨?_, k1, (h3.times zz (by positivity)).mono (by nlinarith)⟩
    have a1 := mul_le_mul_of_nonneg_left r1 (sub_nonneg.2 h2)
    have a2 := mul_le_mul_of_nonneg_left r1 t0
    generalize ∑ k ∈ range n, (-1) ^ k * (x ^ (k + 1) * y ^ k ^ 2) = A at *
    have key : |((if n % 2 = 0 then s + t else s - t : ℕ) : ℝ) - 2 ^ 128 * (A + (-1) ^ n * T)| ≤
        |s - 2 ^ 128 * A| + (2 ^ 128 * T - t) := by
      have := le_abs_self (s - 2 ^ 128 * A)
      have := neg_abs_le (s - 2 ^ 128 * A)
      split_ifs at o ⊢ with c
      · rw [Even.neg_one_pow (Nat.even_iff.2 c), abs_le]; push_cast; constructor <;> linarith
      · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), Nat.cast_sub o.1, abs_le]; constructor <;> linarith
    push_cast at *
    linarith
end VrfRefine.LatticeVrf.Odds
