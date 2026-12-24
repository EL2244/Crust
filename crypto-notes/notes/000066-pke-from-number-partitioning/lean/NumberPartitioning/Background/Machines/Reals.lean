import Shared.Complexity.PolyTime.Rules

/-!
# Real numbers that are computed to any precision in polynomial time

The library's judgement `BTime e y` says that the rational `y a` is computed, in binary, in time polynomial in the length of
the code `e a`. The judgement `PReal` is its counterpart for real numbers. Each rule hides the choice of a working precision.
-/

noncomputable section
namespace NumberPartitioning
open Complexity

universe u v
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {x x' : α → ℝ} {k : α → ℕ}

/-- Given the code `e a` and `t` in unary, a rational within `2 ^ (-t)` of `x a` is computed in polynomial time. -/
def PReal (e : α → Tree) (x : α → ℝ) : Prop :=
  ∃ y : α → ℕ → ℚ, (BTime (ext e fun _ => ℕ) fun p => y p.1 p.2) ∧ ∀ a t, |y a t - x a| ≤ 1 / 2 ^ t

theorem one_div_two_pow_le_one (t : ℕ) : (1 : ℝ) / 2 ^ t ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)

namespace PReal

theorem congr (h : PReal e x) (eq : ∀ a, x' a = x a) : PReal e x' := (funext eq : x' = x) ▸ h

theorem pull (h : PReal e x) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PReal e' fun a => x (φ a) :=
  let ⟨y, hy, close⟩ := h
  ⟨fun a => y (φ a), hy.pull (fun p : Σ _ : α', ℕ => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => ℕ), fun a => close (φ a)⟩

/-- The error may be larger by any computed factor. -/
theorem of_approx {y : α → ℕ → ℚ} {C : α → ℚ} (hy : BTime (ext e fun _ => ℕ) fun p => y p.1 p.2) (hC : BTime e C)
    (close : ∀ a t, |y a t - x a| ≤ C a * (1 / 2 ^ t)) : PReal e x := by
  obtain ⟨k, hk, lt⟩ := hC.ceilRat.toNat.exists_length
  have precision : PTime (ext e fun _ => ℕ) fun p => k p.1 + p.2 := hk.weaken.addNat .var
  refine ⟨fun a t => y a (k a + t), hy.pull (fun p : Σ _ : α, ℕ => ⟨p.1, k p.1 + p.2⟩) (ptree_ext.node precision),
    fun a t => ?_⟩
  have ceil : ⌈C a⌉ ≤ (2 ^ k a : ℕ) := Int.toNat_le.1 (lt a).le
  have small : (C a : ℝ) ≤ 2 ^ k a := by exact_mod_cast Int.ceil_le.1 ceil
  calc |y a (k a + t) - x a| ≤ 2 ^ k a * (1 / 2 ^ (k a + t)) :=
        (close a _).trans (mul_le_mul_of_nonneg_right small (by positivity))
    _ = 1 / 2 ^ t := by rw [pow_add]; field_simp

/-! ## Using an approximation -/

theorem exists_rat (h : PReal e x) (hk : PTime e k) : ∃ y : α → ℚ, BTime e y ∧ ∀ a, |y a - x a| ≤ 1 / 2 ^ k a :=
  let ⟨y, hy, close⟩ := h
  ⟨fun a => y a (k a), hy.pull (fun a => ⟨a, k a⟩) (PTime.ptree_ext (ι := fun _ => ℕ) hk), fun a => close a (k a)⟩

theorem exists_bound (h : PReal e x) : ∃ C : α → ℚ, BTime e C ∧ ∀ a, |x a| ≤ C a := by
  obtain ⟨y, hy, close⟩ := h.exists_rat (.const 0)
  refine ⟨fun a => |y a| + 1, hy.absRat.addRat (.const 1), fun a => ?_⟩
  have near : |x a - y a| ≤ 1 := by simpa [abs_sub_comm] using close a
  push_cast
  linarith [abs_sub_abs_le_abs_sub (x a) (y a)]

/-- A number that is not negative, with `k` binary digits after the point. -/
theorem exists_nat (h : PReal e x) (hk : PTime e k) :
    ∃ n : α → ℕ, BTime e n ∧ ∀ a, 0 ≤ x a → |n a / 2 ^ k a - x a| ≤ 1 / 2 ^ k a := by
  obtain ⟨y, hy, close⟩ := h.exists_rat (hk.addNat (.const 1))
  refine ⟨fun a => ⌊2 ^ k a * y a + 1 / 2⌋.toNat,
    ((((BTime.const 2).powRat hk).mulRat hy).addRat (.const _)).floorRat.toNat, fun a nonneg => ?_⟩
  have pos : (0 : ℝ) < 2 ^ k a := by positivity
  have near : |2 ^ k a * y a - 2 ^ k a * x a| ≤ 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left (close a) pos.le).trans_eq (by rw [pow_succ]; field_simp)
  obtain ⟨above, below⟩ := abs_le.1 near
  have cast : ((2 ^ k a * y a + 1 / 2 : ℚ) : ℝ) = 2 ^ k a * y a + 1 / 2 := by push_cast; rfl
  dsimp only
  generalize (2 ^ k a * y a + 1 / 2 : ℚ) = z at cast
  have hz : 0 ≤ z := by exact_mod_cast (by linarith [mul_nonneg pos.le nonneg] : (0 : ℝ) ≤ z)
  have floor_le : (⌊z⌋₊ : ℝ) ≤ z := by exact_mod_cast Nat.floor_le hz
  have lt_floor : (z : ℝ) < ⌊z⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one z
  rw [Int.floor_toNat, div_sub' pos.ne', abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) pos.le

/-! ## Arithmetic -/

theorem ratCast {y : α → ℚ} (hy : BTime e y) : PReal e fun a => y a :=
  ⟨fun a _ => y a, hy.weaken, fun a t => by rw [sub_self, abs_zero]; positivity⟩

protected theorem add (h : PReal e x) (h' : PReal e x') : PReal e fun a => x a + x' a := by
  obtain ⟨y, hy, close⟩ := h
  obtain ⟨y', hy', close'⟩ := h'
  refine of_approx (y := fun a t => y a t + y' a t) (hy.addRat hy') (.const 2) fun a t => ?_
  push_cast
  rw [add_sub_add_comm]
  linarith [abs_add_le (y a t - x a) (y' a t - x' a), close a t, close' a t]

protected theorem mul (h : PReal e x) (h' : PReal e x') : PReal e fun a => x a * x' a := by
  obtain ⟨C, hC, bound⟩ := h.exists_bound
  obtain ⟨C', hC', bound'⟩ := h'.exists_bound
  obtain ⟨y, hy, close⟩ := h
  obtain ⟨y', hy', close'⟩ := h'
  refine of_approx (y := fun a t => y a t * y' a t) (hy.mulRat hy') ((hC'.addRat (.const 1)).addRat hC) fun a t => ?_
  have small : |(y' a t : ℝ)| ≤ C' a + 1 := by
    linarith [abs_sub_abs_le_abs_sub (y' a t : ℝ) (x' a), close' a t, bound' a, one_div_two_pow_le_one t]
  have first := mul_le_mul small (close a t) (abs_nonneg _) ((abs_nonneg _).trans small)
  have second := mul_le_mul (bound a) (close' a t) (abs_nonneg _) ((abs_nonneg _).trans (bound a))
  push_cast
  calc |y a t * y' a t - x a * x' a| = |y' a t * (y a t - x a) + x a * (y' a t - x' a)| := congrArg _ (by ring)
    _ ≤ |(y' a t : ℝ)| * |y a t - x a| + |x a| * |y' a t - x' a| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ _ := by linarith

protected theorem sum {ι : α → Type} [∀ a, Coded (ι a)] {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → ℝ} (hs : PTime e s)
    (h : PReal (ext e ι) fun p => f p.1 p.2) : PReal e fun a => ∑ i ∈ s a, f a i := by
  obtain ⟨y, hy, close⟩ := h
  have count : PTime e fun a => (s a).card := by ptime
  refine of_approx (y := fun a t => ∑ i ∈ s a, y ⟨a, i⟩ t)
    (.sumRat (f := fun (p : Σ _ : α, ℕ) i => y ⟨p.1, i⟩ p.2) hs.weaken
      (hy.pull (fun p : Σ p : Σ _ : α, ℕ, ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap)) count.btime.natCastRat
      fun a t => ?_
  push_cast
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => close ⟨a, i⟩ t)

end PReal
end NumberPartitioning
