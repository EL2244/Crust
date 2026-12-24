import NumberPartitioning.Background.Machines.Reals

/-!
# Cosines in polynomial time

The cosine of a bounded number is given by its Taylor series. The iteration `y ↦ y + cos y` then finds `π / 2`, one binary
digit at a time. Together they give `cos (2πx)` for every rational `x`.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Real

universe u
variable {α : Type u} {e : α → Tree}

/-! ## The Taylor series -/

/-- The first `n` terms of the series of `cos x`. -/
def cosSeries (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, x ^ j / j.factorial * if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0

theorem cosSeries_eq_re (x : ℚ) (n : ℕ) :
    (cosSeries x n : ℝ) = (∑ j ∈ Finset.range n, ((x : ℝ) * Complex.I) ^ j / j.factorial : ℂ).re := by
  rw [cosSeries, Rat.cast_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have split : (((x : ℝ) * Complex.I) ^ j / j.factorial : ℂ) = ((x : ℝ) ^ j / j.factorial : ℝ) * Complex.I ^ (j % 4) := by
    rw [← Complex.I_pow_eq_pow_mod, mul_pow]
    push_cast
    ring
  rw [split, Complex.re_ofReal_mul]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h <;> simp [h]

/-- For `|x| ≤ b`, each term after the first `2 b` gains a binary digit. -/
theorem abs_cosSeries_sub_le {x : ℚ} {b : ℕ} (small : |(x : ℝ)| ≤ b) (t : ℕ) :
    |cosSeries x (t + 2 * b) - cos x| ≤ 2 * exp (2 * b) * (1 / 2 ^ t) := by
  have norm : ‖((x : ℝ) * Complex.I : ℂ)‖ = |(x : ℝ)| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
  have many : (2 * b : ℝ) ≤ ((t + 2 * b).succ : ℕ) := by exact_mod_cast (by omega : 2 * b ≤ (t + 2 * b).succ)
  have digits : (1 : ℝ) / 2 ^ (t + 2 * b) ≤ 1 / 2 ^ t := one_div_pow_le_one_div_pow_of_le one_le_two (by omega)
  generalize t + 2 * b = n at many digits
  have remainder := Complex.exp_bound' (x := (x : ℝ) * Complex.I) (n := n)
    (by rw [norm, div_le_iff₀ (by positivity)]; linarith)
  rw [abs_sub_comm, cosSeries_eq_re, ← Complex.exp_ofReal_mul_I_re, ← Complex.sub_re]
  calc _ ≤ |(x : ℝ)| ^ n / n.factorial * 2 := (Complex.abs_re_le_norm _).trans (norm ▸ remainder)
    _ ≤ (b : ℝ) ^ n / n.factorial * 2 := by gcongr
    _ = 2 * ((2 * b : ℝ) ^ n / n.factorial) * (1 / 2 ^ n) := by rw [mul_pow]; field_simp
    _ ≤ 2 * exp (2 * b) * (1 / 2 ^ t) :=
        mul_le_mul (by linarith [pow_div_factorial_le_exp (2 * b : ℝ) (by positivity) n]) digits (by positivity)
          (by positivity)

/-- The cosine of a bounded number. -/
protected theorem PReal.cos {x : α → ℝ} (h : PReal e x) (b : ℕ) (small : ∀ a, |x a| ≤ b) : PReal e fun a => cos (x a) := by
  obtain ⟨y, hy, close⟩ := h
  obtain ⟨C, hC⟩ := exists_nat_ge (2 * exp (2 * (b + 1 : ℕ)) + 1)
  refine .of_approx (y := fun a t => cosSeries (y a t) (t + 2 * (b + 1))) (by unfold cosSeries; polytime) (.const (C : ℚ))
    fun a t => ?_
  have bounded : |(y a t : ℝ)| ≤ (b + 1 : ℕ) := by
    push_cast
    linarith [abs_sub_abs_le_abs_sub (y a t : ℝ) (x a), close a t, small a, one_div_two_pow_le_one t]
  have series := abs_cosSeries_sub_le bounded t
  have argument := (abs_cos_sub_cos_le (y a t) (x a)).trans (close a t)
  have constant := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ 1 / 2 ^ t)
  rw [Rat.cast_natCast]
  exact (abs_sub_le _ (cos (y a t)) _).trans (by linarith)

/-! ## The number π -/

/-- Near `π / 2`, the map `y ↦ y + cos y` divides the distance by four. -/
theorem abs_add_cos_sub_le {y : ℝ} (near : |y - π / 2| ≤ 1) : |y + cos y - π / 2| ≤ |y - π / 2| / 4 := by
  obtain ⟨δ, rfl⟩ : ∃ δ, y = δ + π / 2 := ⟨y - π / 2, by ring⟩
  rw [add_sub_cancel_right] at near ⊢
  have cube : |δ| ^ 3 ≤ |δ| := pow_le_of_le_one (abs_nonneg δ) near (by decide)
  rw [cos_add_pi_div_two, show δ + π / 2 + -sin δ - π / 2 = δ - sin δ by ring]
  linarith [abs_sub_sin_le δ, abs_nonneg δ]

/-- One step of that map, rounded, gains a binary digit of `π / 2`. -/
theorem exists_next_digit_of_pi : ∃ step : ℕ × Binary ℕ → ℕ, BTime enc step ∧ ∀ i n : ℕ,
    |n / 2 ^ (i + 1) - π / 2| ≤ 1 / 2 ^ i → |step (i, ⟨n⟩) / 2 ^ (i + 2) - π / 2| ≤ 1 / 2 ^ (i + 1) := by
  let y (v : ℕ × Binary ℕ) : ℚ := min (v.2.val / 2 ^ (v.1 + 1)) 4
  have hy : PReal enc fun v => y v := .ratCast (by dsimp only [y]; polytime)
  have cast (v) : (y v : ℝ) = min (v.2.val / 2 ^ (v.1 + 1) : ℝ) 4 := by dsimp only [y]; push_cast; rfl
  have small (v) : |(y v : ℝ)| ≤ (4 : ℕ) := by
    rw [cast, abs_of_nonneg (le_min (by positivity) (by norm_num))]
    exact (min_le_right _ _).trans (by norm_num)
  obtain ⟨step, hstep, close⟩ := (hy.add (hy.cos 4 small)).exists_nat (k := fun v => v.1 + 2) (by ptime)
  refine ⟨step, hstep, fun i n near => ?_⟩
  have one := one_div_two_pow_le_one i
  have contracts := abs_add_cos_sub_le (near.trans one)
  have rounding := close (i, ⟨n⟩)
  rw [cast, min_eq_left (by linarith [(abs_le.1 near).2, pi_le_four])] at rounding
  have rounding := rounding (by linarith [(abs_le.1 contracts).1, two_le_pi])
  have quarter : (1 : ℝ) / 2 ^ (i + 2) = 1 / 2 ^ i / 4 := by rw [pow_add, ← div_div]; norm_num
  have half : (1 : ℝ) / 2 ^ (i + 1) = 1 / 2 ^ i / 2 := by rw [pow_succ, ← div_div]
  exact (abs_sub_le _ (n / 2 ^ (i + 1) + cos (n / 2 ^ (i + 1))) _).trans (by dsimp only at rounding; linarith)

protected theorem PReal.pi : PReal e fun _ => π := by
  obtain ⟨step, hstep, gains⟩ := exists_next_digit_of_pi
  obtain ⟨σ, start, next⟩ : ∃ σ : ℕ → ℕ, σ 0 = 3 ∧ ∀ i, σ (i + 1) = step (i, ⟨σ i⟩) :=
    ⟨fun i => Nat.rec 3 (fun i n => step (i, ⟨n⟩)) i, rfl, fun _ => rfl⟩
  have near (i : ℕ) : |(σ i : ℝ) / 2 ^ (i + 1) - π / 2| ≤ 1 / 2 ^ i := by
    induction i with
    | zero => rw [start, abs_le]; constructor <;> push_cast <;> linarith [two_le_pi, pi_le_four]
    | succ i ih => exact next i ▸ gains i _ ih
  have short (i : ℕ) : σ i < 2 ^ (i + 3) := by
    have : (σ i : ℝ) / 2 ^ (i + 1) < 4 := by linarith [(abs_le.1 (near i)).2, pi_le_four, one_div_two_pow_le_one i]
    have : σ i < 4 * 2 ^ (i + 1) := by exact_mod_cast (div_lt_iff₀ (by positivity)).1 this
    exact this.trans_eq (by ring)
  have round : BTime (ext (ext (ext e fun _ => ℕ) fun _ => ℕ) fun _ => Binary ℕ) fun p => step (p.1.2, p.2) :=
    hstep.pull (fun p : Σ _ : Σ _ : Σ _ : α, ℕ, ℕ, Binary ℕ => (p.1.2, p.2)) (PTree.node PTree.self.fst.snd PTree.self.snd)
  have digits : BTime (ext e fun _ => ℕ) fun p => σ p.2 :=
    BTime.recurrence (σ := fun _ => σ) (k := fun p => p.2 + 3) (fun _ i n => step (i, ⟨n⟩)) (fun _ i _ => next i)
      (PTime.pbound (by ptime)) (fun p i hi => (short i).trans_le (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hi 3)))
      .var (.const _) round
  refine .of_approx (y := fun _ t => σ t / 2 ^ t) (digits.natCastRat.divRat ((BTime.const 2).powRat .var)) (.const 2)
    fun _ t => ?_
  push_cast
  rw [show (σ t : ℝ) / 2 ^ t - π = 2 * (σ t / 2 ^ (t + 1) - π / 2) by rw [pow_succ]; field_simp, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (near t) zero_le_two

/-- **The cosine of any rational number of turns** is computed to any precision in polynomial time. -/
theorem PReal.cos_turn {x : α → ℚ} (hx : BTime e x) : PReal e fun a => cos (2 * π * x a) := by
  have angle : PReal e fun a => π * (2 * Int.fract (x a) : ℚ) :=
    PReal.pi.mul (.ratCast ((BTime.const 2).mulRat (hx.subRat hx.floorRat.intCastRat)))
  refine (angle.cos 8 fun a => ?_).congr fun a => ?_
  · have fraction : |(2 * Int.fract (x a) : ℚ)| ≤ 2 :=
      abs_le.2 ⟨by linarith [Int.fract_nonneg (x a)], by linarith [Int.fract_lt_one (x a)]⟩
    rw [abs_mul, abs_of_pos pi_pos]
    exact (mul_le_mul pi_le_four (by exact_mod_cast fraction : _ ≤ (2 : ℝ)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [← cos_sub_int_mul_two_pi _ ⌊x a⌋, Int.fract]
    exact congrArg cos (by push_cast; ring)

end NumberPartitioning
