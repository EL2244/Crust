import Shared.Complexity.PolyTime
import Shared.LinearAlgebra.Estimates

/-!
# Real numbers that a machine can compute to any precision

The probabilities in both protocols are given by formulas in real arithmetic, and a machine needs only polynomially many
of their digits. This file shows, for one operation after another, how precisely the machine has to know the arguments.
The tactic `polytime` applies these rules along the shape of a formula, so that we never have to follow the rounding
errors through a whole formula.
-/

noncomputable section

namespace PlantedClique

open Complexity Finset

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {ι : α → Type} [∀ a, Coded (ι a)] {x y : α → ℝ}

/-- The real number `x a` can be computed in polynomial time, as in the work of Ko and Friedman. Given the code `e a`
and a fraction `ε > 0` in binary, a polynomial-time machine finds a fraction within `ε` of it. -/
def RealTime (e : α → Tree) (x : α → ℝ) : Prop :=
  ∃ q : α → ℚ → ℚ, (BTime (ext e fun _ => Binary ℚ) fun p => q p.1 p.2.val) ∧ ∀ a (ε : ℚ), 0 < ε → |q a ε - x a| ≤ ε

namespace RealTime

/-! ## Approximations -/

theorem congr (h : RealTime e x) (eq : ∀ a, y a = x a) : RealTime e y := (funext eq : y = x) ▸ h

/-- The parameter may be computed from another one. -/
theorem pull (h : RealTime e x) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : RealTime e' fun a => x (φ a) :=
  let ⟨q, hq, near⟩ := h
  ⟨fun a => q (φ a), hq.pull _ (hφ.ext_map fun _ => Binary ℚ), fun a => near (φ a)⟩

/-- A further input may be ignored. -/
theorem weaken (h : RealTime e x) : RealTime (ext e ι) fun p => x p.1 := h.pull _ ptree_ext

/-- A machine finds `k` digits after the point, in a time that is polynomial in `k` too. -/
theorem exists_digits (h : RealTime e x) :
    ∃ q : α → ℕ → ℚ, (BTime (ext e fun _ => ℕ) fun p => q p.1 p.2) ∧ ∀ a k, |q a k - x a| ≤ 1 / 2 ^ k :=
  let ⟨q, _, near⟩ := h
  ⟨fun a k => q a (1 / 2 ^ k), by polytime, fun a k => by simpa using near a (1 / 2 ^ k) (by positivity)⟩

/-- A machine finds an upper bound. -/
theorem exists_bound (h : RealTime e x) : ∃ B : α → ℚ, BTime e B ∧ (∀ a, 0 < B a) ∧ ∀ a, |x a| ≤ B a := by
  obtain ⟨q, hq, near⟩ := h
  refine ⟨fun a => |q a 1| + 1, by polytime, fun a => by positivity, fun a => ?_⟩
  have near : |x a - q a 1| ≤ 1 := by simpa [abs_sub_comm] using near a 1 one_pos
  push_cast
  linarith [abs_sub_abs_le_abs_sub (x a) (q a 1)]

/-- It is enough to find approximations that are themselves computable. -/
theorem of_near (y : α → ℚ → ℝ) (hy : RealTime (ext e fun _ => Binary ℚ) fun p => y p.1 p.2.val)
    (near : ∀ a (ε : ℚ), 0 < ε → |y a ε - x a| ≤ ε) : RealTime e x := by
  obtain ⟨q, hq, near'⟩ := hy
  refine ⟨fun a ε => q ⟨a, ⟨ε / 2⟩⟩ (ε / 2), by polytime, fun a ε pos => ?_⟩
  calc _ ≤ |q ⟨a, ⟨ε / 2⟩⟩ (ε / 2) - y a (ε / 2)| + |y a (ε / 2) - x a| := abs_sub_le _ _ _
    _ ≤ (ε / 2 : ℚ) + (ε / 2 : ℚ) := add_le_add (near' _ _ (half_pos pos)) (near _ _ (half_pos pos))
    _ = ε := by rw [← Rat.cast_add, add_halves]

/-- The limit of a sequence that gains a digit at every step is computable. -/
theorem of_limit {y : α → ℕ → ℝ} (hy : RealTime (ext e fun _ => ℕ) fun p => y p.1 p.2)
    (near : ∀ a k, |y a k - x a| ≤ 1 / 2 ^ k) : RealTime e x := by
  -- Take as many steps as the denominator of ε has digits.
  refine of_near (fun a ε => y a (ε.den.log2 + 1)) (by polytime) fun a ε pos => (near _ _).trans ?_
  have num : (1 : ℝ) ≤ ε.num := by exact_mod_cast Rat.num_pos.2 pos
  have den : (ε.den : ℝ) ≤ 2 ^ (ε.den.log2 + 1) := by exact_mod_cast Nat.lt_log2_self.le
  grw [Rat.cast_def, ← num, den]

/-! ## Numbers and arithmetic -/

@[ptime] theorem ratCast {q : α → ℚ} (h : BTime e q) : RealTime e fun a => (q a : ℝ) :=
  ⟨fun a _ => q a, h.weaken, fun _ _ pos => by simpa using pos.le⟩

@[ptime] theorem intCast {z : α → ℤ} (h : BTime e z) : RealTime e fun a => (z a : ℝ) :=
  (ratCast h.intCastRat).congr (by simp)

@[ptime] theorem natCast {n : α → ℕ} (h : BTime e n) : RealTime e fun a => (n a : ℝ) :=
  (ratCast h.natCastRat).congr (by simp)

@[ptime] theorem zero : RealTime e fun _ => 0 := (natCast (.const 0)).congr (by simp)

@[ptime] theorem one : RealTime e fun _ => 1 := (natCast (.const 1)).congr (by simp)

@[ptime] theorem numeral (k : ℕ) [k.AtLeastTwo] : RealTime e fun _ => OfNat.ofNat k := natCast (.const k)

@[ptime] theorem add (hx : RealTime e x) (hy : RealTime e y) : RealTime e fun a => x a + y a := by
  obtain ⟨q, hq, near⟩ := hx
  obtain ⟨r, hr, near'⟩ := hy
  refine ⟨fun a ε => q a (ε / 2) + r a (ε / 2), by polytime, fun a ε pos => ?_⟩
  rw [Rat.cast_add, add_sub_add_comm]
  calc _ ≤ |q a (ε / 2) - x a| + |r a (ε / 2) - y a| := abs_add_le _ _
    _ ≤ (ε / 2 : ℚ) + (ε / 2 : ℚ) := add_le_add (near _ _ (half_pos pos)) (near' _ _ (half_pos pos))
    _ = ε := by rw [← Rat.cast_add, add_halves]

private theorem abs_mul_le_of_le_div {c d : ℝ} {B ε : ℚ} (pos : 0 < B) (hc : |c| ≤ B) (hd : |d| ≤ (ε / B : ℚ)) :
    |c * d| ≤ ε := by
  grw [abs_mul, hc, hd, ← Rat.cast_mul, mul_div_cancel₀ _ pos.ne']

/-- To multiply by a fraction `c`, it is enough to know `x` within `ε / (|c| + 1)`. -/
private theorem ratCast_mul {c : α → ℚ} (hc : BTime e c) (hx : RealTime e x) : RealTime e fun a => c a * x a := by
  obtain ⟨q, hq, near⟩ := hx
  refine ⟨fun a ε => c a * q a (ε / (|c a| + 1)), by polytime, fun a ε pos => ?_⟩
  rw [Rat.cast_mul, ← mul_sub]
  exact abs_mul_le_of_le_div (B := |c a| + 1) (by positivity) (by simp) (near _ _ (by positivity))

/-- If `|y| ≤ B`, then `x` may be replaced by a fraction within `ε / B`. -/
@[ptime] theorem mul (hx : RealTime e x) (hy : RealTime e y) : RealTime e fun a => x a * y a := by
  obtain ⟨B, hB, large, bound⟩ := hy.exists_bound
  obtain ⟨q, hq, near⟩ := hx
  refine of_near (fun a ε => q a (ε / B a) * y a) (ratCast_mul (by polytime) hy.weaken) fun a ε pos => ?_
  rw [← sub_mul, mul_comm]
  exact abs_mul_le_of_le_div (large a) (bound a) (near _ _ (div_pos pos (large a)))

@[ptime] theorem neg (h : RealTime e x) : RealTime e fun a => -x a := ((intCast (.const (-1))).mul h).congr (by simp)

@[ptime] theorem sub (hx : RealTime e x) (hy : RealTime e y) : RealTime e fun a => x a - y a :=
  (hx.add hy.neg).congr fun _ => sub_eq_add_neg _ _

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hx : RealTime e x)
    (hy : RealTime e y) : RealTime e fun a => if c a then x a else y a := by
  obtain ⟨q, hq, near⟩ := hx
  obtain ⟨r, hr, near'⟩ := hy
  refine ⟨fun a ε => if c a then q a ε else r a ε, by polytime, fun a ε pos => ?_⟩
  dsimp only
  split_ifs
  exacts [near a ε pos, near' a ε pos]

@[ptime] protected theorem max (hx : RealTime e x) (hy : RealTime e y) : RealTime e fun a => max (x a) (y a) := by
  obtain ⟨q, hq, near⟩ := hx
  obtain ⟨r, hr, near'⟩ := hy
  refine ⟨fun a ε => max (q a ε) (r a ε), by polytime, fun a ε pos => ?_⟩
  rw [Rat.cast_max]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (near a ε pos) (near' a ε pos))

@[ptime] protected theorem abs (h : RealTime e x) : RealTime e fun a => |x a| :=
  (h.max h.neg).congr fun _ => abs_eq_max_neg

/-! ## Long sums and products -/

variable {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → ℝ}

/-- A machine can approximate many numbers so well that the errors add up to at most `ε`. -/
private theorem exists_near_all (hs : PTime e s) (hf : RealTime (ext e ι) fun p => f p.1 p.2) :
    ∃ q : (Σ a, ι a) → ℚ → ℚ, (BTime (ext (ext e ι) fun _ => Binary ℚ) fun p => q p.1 p.2.val) ∧
      ∀ a (ε : ℚ), 0 < ε → ∑ i ∈ s a, |q ⟨a, i⟩ ε - f a i| ≤ ε := by
  obtain ⟨q, hq, near⟩ := hf
  refine ⟨fun p ε => q p (ε / (#(s p.1) + 1 : ℕ)), by polytime, fun a ε pos => ?_⟩
  calc _ ≤ #(s a) • ((ε / (#(s a) + 1 : ℕ) : ℚ) : ℝ) := sum_le_card_nsmul _ _ _ fun i _ => near ⟨a, i⟩ _ (by positivity)
    _ ≤ ε := by push_cast [nsmul_eq_mul]; field_simp; linarith

@[ptime] protected theorem sum (hs : PTime e s) (hf : RealTime (ext e ι) fun p => f p.1 p.2) :
    RealTime e fun a => ∑ i ∈ s a, f a i := by
  obtain ⟨q, hq, near⟩ := exists_near_all hs hf
  refine ⟨fun a ε => ∑ i ∈ s a, q ⟨a, i⟩ ε, by polytime, fun a ε pos => ?_⟩
  rw [Rat.cast_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (near a ε pos)

/-- A machine finds one bound for all the members of a family. -/
theorem exists_bound_all (hs : PTime e s) (hf : RealTime (ext e ι) fun p => f p.1 p.2) :
    ∃ B : α → ℚ, BTime e B ∧ (∀ a, 0 < B a) ∧ ∀ a, ∀ i ∈ s a, |f a i| ≤ B a := by
  obtain ⟨B, hB, pos, bound⟩ := (RealTime.sum (f := fun a i => |f a i|) hs hf.abs).exists_bound
  exact ⟨B, hB, pos, fun a i mem =>
    (single_le_sum (f := fun i => |f a i|) (fun _ _ => abs_nonneg _) mem).trans (le_of_abs_le (bound a))⟩

/-- The errors of factors in [-1, 1] add up, if their approximations are kept in that range. -/
private theorem prod_of_abs_le_one (hs : PTime e s) (hf : RealTime (ext e ι) fun p => f p.1 p.2)
    (small : ∀ a, ∀ i ∈ s a, |f a i| ≤ 1) : RealTime e fun a => ∏ i ∈ s a, f a i := by
  obtain ⟨q, hq, near⟩ := exists_near_all hs hf
  refine ⟨fun a ε => ∏ i ∈ s a, max (-1) (min 1 (q ⟨a, i⟩ ε)), by polytime, fun a ε pos => ?_⟩
  push_cast
  calc _ ≤ ∑ i ∈ s a, |max (-1) (min 1 (q ⟨a, i⟩ ε : ℝ)) - f a i| :=
        Real.abs_prod_sub_prod_le_sum _ (fun i _ => by grind) (small a)
    _ ≤ ∑ i ∈ s a, |q ⟨a, i⟩ ε - f a i| := sum_le_sum fun i mem => by have := small a i mem; grind
    _ ≤ ε := near a ε pos

/-- Other factors are first scaled into that range. -/
@[ptime] protected theorem prod (hs : PTime e s) (hf : RealTime (ext e ι) fun p => f p.1 p.2) :
    RealTime e fun a => ∏ i ∈ s a, f a i := by
  obtain ⟨B, hB, pos, bound⟩ := hf.exists_bound_all hs
  replace pos (a) : (0 : ℝ) < B a := Rat.cast_pos.2 (pos a)
  have scaled : RealTime e fun a => ∏ i ∈ s a, f a i * ((B a)⁻¹ : ℚ) := by
    refine prod_of_abs_le_one hs (hf.mul (ratCast hB.invRat).weaken) fun a i mem => ?_
    rw [Rat.cast_inv, ← div_eq_mul_inv, abs_div, abs_of_pos (pos a), div_le_one (pos a)]
    exact bound a i mem
  exact (scaled.mul (ratCast (q := fun a => B a ^ #(s a)) (by polytime))).congr fun a => by
    simp [prod_mul_distrib, (pos a).ne']

@[ptime] protected theorem pow {k : α → ℕ} (hx : RealTime e x) (hk : PTime e k) : RealTime e fun a => x a ^ k a :=
  (RealTime.prod (f := fun a _ => x a) hk.finsetRange hx.weaken).congr (by simp)

/-! ## Square roots -/

/-- The integer part of a root can be computed in integers. -/
private theorem floor_sqrt (t : ℝ) : ⌊√t⌋₊ = ⌊t⌋₊.sqrt := eq_of_forall_le_iff fun n => by
  obtain rfl | pos := n.eq_zero_or_pos
  · simp
  · rw [Nat.le_sqrt', Nat.le_floor_iff' pos.ne', Nat.le_floor_iff' (by positivity), Real.le_sqrt' (by positivity),
      Nat.cast_pow]

/-- The root of a fraction `q` is `ε` times that of `q / ε²`, which the machine finds to within 1. -/
private theorem sqrt_ratCast {q : α → ℚ} (h : BTime e q) : RealTime e fun a => √(q a : ℝ) := by
  refine ⟨fun a ε => ε * (⌊q a / ε ^ 2⌋.toNat.sqrt : ℕ), by polytime, fun a ε pos => ?_⟩
  replace pos : (0 : ℝ) < ε := Rat.cast_pos.2 pos
  have scale : √(q a : ℝ) = ε * √((q a / ε ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_pow, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, mul_div_cancel₀ _ pos.ne']
  have near := Nat.abs_floor_sub_le (Real.sqrt_nonneg (q a / ε ^ 2 : ℚ))
  rw [floor_sqrt, ← Int.floor_toNat, Rat.floor_cast] at near
  simp only [Rat.cast_mul, Rat.cast_natCast, scale, ← mul_sub, abs_mul, abs_of_pos pos]
  exact mul_le_of_le_one_right pos.le near

/-- An error of `ε²` changes a square root by at most `ε`. -/
@[ptime] protected theorem sqrt (h : RealTime e x) : RealTime e fun a => √(x a) := by
  obtain ⟨q, hq, near⟩ := h
  refine of_near (fun a ε => √(q a (ε ^ 2) : ℝ)) (sqrt_ratCast (by polytime)) fun a ε pos => ?_
  grw [Real.abs_sqrt_sub_sqrt_le, near a _ (pow_pos pos 2), Rat.cast_pow, Real.sqrt_sq (by positivity)]

end RealTime

/-! ## Division -/

/-- A machine can divide by `x a`. It cannot divide by every computable number, since that may be extremely small. -/
structure Divisor (e : α → Tree) (x : α → ℝ) : Prop where
  realTime : RealTime e fun a => (x a)⁻¹

@[ptime] protected theorem RealTime.inv (h : Divisor e x) : RealTime e fun a => (x a)⁻¹ := h.realTime

@[ptime] protected theorem RealTime.div (hx : RealTime e x) (hy : Divisor e y) : RealTime e fun a => x a / y a :=
  (hx.mul hy.realTime).congr fun _ => div_eq_mul_inv _ _

namespace Divisor

theorem pull (h : Divisor e x) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Divisor e' fun a => x (φ a) :=
  ⟨h.realTime.pull φ hφ⟩

@[ptime] theorem natCast {n : α → ℕ} (h : BTime e n) : Divisor e fun a => (n a : ℝ) :=
  ⟨(RealTime.ratCast h.natCastRat.invRat).congr (by simp)⟩

@[ptime] theorem numeral (k : ℕ) [k.AtLeastTwo] : Divisor e fun _ => OfNat.ofNat k := natCast (.const k)

@[ptime] theorem mul (hx : Divisor e x) (hy : Divisor e y) : Divisor e fun a => x a * y a :=
  ⟨(hx.realTime.mul hy.realTime).congr fun _ => mul_inv _ _⟩

@[ptime] protected theorem pow {k : α → ℕ} (hx : Divisor e x) (hk : PTime e k) : Divisor e fun a => x a ^ k a :=
  ⟨(hx.realTime.pow hk).congr fun _ => (inv_pow _ _).symm⟩

@[ptime] protected theorem sqrt (h : Divisor e x) : Divisor e fun a => √(x a) :=
  ⟨h.realTime.sqrt.congr fun _ => (Real.sqrt_inv _).symm⟩

/-- Above 1, the reciprocal does not enlarge errors. -/
theorem of_one_le (h : RealTime e x) (large : ∀ a, 1 ≤ x a) : Divisor e x := by
  have contracts {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) : |s⁻¹ - t⁻¹| ≤ |s - t| := by
    rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm]
    exact div_le_self (abs_nonneg _) ((one_le_mul_of_one_le_of_one_le hs ht).trans (le_abs_self _))
  obtain ⟨q, hq, near⟩ := h
  refine ⟨fun a ε => (max 1 (q a ε))⁻¹, ((BTime.const 1).maxRat hq).invRat, fun a ε pos => ?_⟩
  push_cast
  calc _ ≤ |max 1 (q a ε : ℝ) - x a| := contracts (le_max_left _ _) (large a)
    _ ≤ |q a ε - x a| := by simpa [large a] using abs_max_sub_max_le_max 1 (q a ε : ℝ) 1 (x a)
    _ ≤ ε := near a ε pos

@[ptime] theorem max_one (h : RealTime e x) : Divisor e fun a => max 1 (x a) :=
  of_one_le (RealTime.one.max h) fun _ => le_max_left _ _

omit [∀ a, Coded (ι a)] in
@[ptime] theorem one_add_dotProduct [∀ a, Fintype (ι a)] {v : ∀ a, ι a → ℝ} (h : RealTime e fun a => v a ⬝ᵥ v a) :
    Divisor e fun a => 1 + v a ⬝ᵥ v a :=
  of_one_le (RealTime.one.add h) fun _ => le_add_of_nonneg_right (dotProduct_self_star_nonneg _)

end Divisor

end PlantedClique
