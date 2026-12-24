import EKEX.DirectProduct.Height

/-! # Evaluating the recursion for the potential

The recursion is homogeneous, so one table serves for a range of sizes of Eve. Its entries are whole multiples of a unit λ / 2⁶⁰,
where λ is her size relative to the largest, and every step rounds up. -/

namespace EKEX.Table
open Finset

/-- `f n`, with `n` evaluated first. -/
def force {β : Type} (n : ℕ) (f : ℕ → β) : β := Nat.casesOn n (f 0) fun k => f k.succ

@[simp] theorem force_eq {β : Type} (n : ℕ) (f : ℕ → β) : force n f = f n := by cases n <;> rfl

/-- One step of Newton's method, which never falls below the square root. -/
def newton (r x : ℕ) : ℕ := ((x.add (r.div x)).div 2).succ

theorem sqrt_le_newton (r : ℕ) {x : ℕ} (pos : 0 < x) : √r ≤ newton r x := by
  have half : x + r / x + 1 ≤ 2 * newton r x := by show _ ≤ 2 * ((x + r / x) / 2 + 1); omega
  have le : r + x * x ≤ 2 * newton r x * x := by nlinarith [Nat.lt_mul_div_succ r pos]
  have : (r + x * x : ℝ) ≤ 2 * newton r x * x := by exact_mod_cast le
  exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (newton r x - x : ℝ)])).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

/-- An upper bound on √r. Two steps come close enough, and the kernel has thousands of roots to take. -/
def root (r : ℕ) : ℕ := force (Nat.pow 2 (r.log2.succ.div 2)) fun x => force (newton r x) (newton r)

theorem sqrt_le_root (r : ℕ) : √r ≤ root r := by
  simp only [root, force_eq]
  exact sqrt_le_newton r (Nat.succ_pos _)

/-- The list has `n + 1` entries, and they bound the first values of `f`. -/
def Above (scale : ℝ) (n : ℕ) (l : List ℕ) (f : ℕ → ℝ) : Prop := l.length = n + 1 ∧ ∀ i ≤ n, f i ≤ scale * l.getD i 0 / 2 ^ 60

/-- The running sum, from `z`, of A r / 2²⁰ + B √r / 2¹⁰ over the list. -/
def rise (A B : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: later, z => z :: force r fun r =>
      force (((z.add ((A.mul r).div 1048576)).add ((B.mul (root r)).div 1024)).add 2) (rise A B later)

theorem length_rise (A B : ℕ) (l : List ℕ) (z : ℕ) : (rise A B l z).length = l.length := by
  induction l generalizing z <;> simp [rise, *]

theorem Above.rise {scale z₀ : ℝ} {n A B z : ℕ} {l : List ℕ} {ρ : ℕ → ℝ} (h : Above scale n l ρ) (nonneg : 0 ≤ scale)
    (start : z₀ ≤ scale * z / 2 ^ 60) :
    Above scale n (Table.rise A B l z) fun i => z₀ + ∑ j ∈ range i, (A / 2 ^ 20 * ρ j + B / 2 ^ 40 * √scale * √(ρ j)) := by
  refine ⟨(length_rise ..).trans h.1, fun i => ?_⟩
  induction i generalizing n l z z₀ ρ with
  | zero =>
    obtain _ | ⟨r, later⟩ := l
    · exact absurd h.1 (by simp)
    · simpa [Table.rise] using start
  | succ i ih =>
    intro le
    obtain _ | ⟨r, later⟩ := l
    · exact absurd h.1 (by simp)
    obtain _ | n := n
    · omega
    have first : ρ 0 ≤ scale * r / 2 ^ 60 := h.2 0 (by omega)
    have roots : √scale * √(ρ 0) ≤ scale * root r / 2 ^ 30 := calc
      _ ≤ √scale * √(scale * r / (2 ^ 30) ^ 2) := by gcongr; linarith
      _ = scale * √r / 2 ^ 30 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul nonneg, mul_div_assoc', ← mul_assoc,
          Real.mul_self_sqrt nonneg]
      _ ≤ _ := by gcongr; exact sqrt_le_root r
    have up (x d : ℕ) (pos : 0 < d) : scale * x ≤ scale * (d * ((x / d : ℕ) + 1)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_mul_div_succ x pos).le) nonneg
    simp only [Table.rise, force_eq, List.getD_cons_succ, sum_range_succ']
    rw [add_comm (∑ _ ∈ _, _), ← add_assoc]
    refine ih (n := n) (ρ := fun j => ρ (j + 1)) ⟨by simpa using h.1, fun j hj => by simpa using h.2 (j + 1) (by omega)⟩ ?_ (by omega)
    show _ ≤ scale * ((z + A * r / 1048576 + B * root r / 1024 + 2 : ℕ) : ℝ) / 2 ^ 60
    have one := up (A * r) 1048576 (by decide)
    have two := up (B * root r) 1024 (by decide)
    push_cast at one two ⊢
    linarith [mul_le_mul_of_nonneg_left first A.cast_nonneg, mul_le_mul_of_nonneg_left roots B.cast_nonneg]

/-- Divides by `gain h`, and cuts off at `cap`. -/
def lower (cap h : ℕ) (l : List ℕ) : List ℕ :=
  force cap fun cap => force (max (100 + 69 * h) (99 * h - 52)) fun g => l.map fun z => cap.sub (cap.sub ((z.mul 100).div g).succ)

theorem Above.lower {scale : ℝ} {n cap : ℕ} {l : List ℕ} {Z : ℕ → ℝ} (above : Above scale n l Z) (nonneg : 0 ≤ scale)
    (high : 1 ≤ scale * cap / 2 ^ 60) (h : ℕ) : Above scale n (Table.lower cap h l) fun i => min 1 (Z i / gain h) := by
  simp only [Table.lower, force_eq]
  have small : ((max (100 + 69 * h) (99 * h - 52) : ℕ) : ℝ) ≤ 100 * gain h := by
    have one : 1 + 0.69 * h ≤ gain h := le_max_left _ _
    have two : 0.99 * h - 0.52 ≤ gain h := le_max_right _ _
    rcases le_total (99 * h - 52) (100 + 69 * h) with le | le
    · rw [max_eq_left le]; push_cast; linarith
    · rw [max_eq_right le, Nat.cast_sub (by omega)]; push_cast; linarith
  have pos : 0 < max (100 + 69 * h) (99 * h - 52) := by omega
  generalize max (100 + 69 * h) (99 * h - 52) = g at small pos
  refine ⟨by simpa using above.1, fun i le => ?_⟩
  have lt : i < l.length := by have := above.1; omega
  have entry := above.2 i le
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] at entry ⊢
  generalize l[i] = z at entry
  show _ ≤ scale * ((cap - (cap - (z * 100 / g + 1)) : ℕ) : ℝ) / 2 ^ 60
  have up : (z * 100 : ℝ) ≤ g * ((z * 100 / g + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ (z * 100) pos).le
  generalize z * 100 / g + 1 = y at up
  rcases le_total cap y with le | le
  · rw [show cap - (cap - y) = cap by omega]
    exact (min_le_left _ _).trans high
  · rw [show cap - (cap - y) = y by omega]
    refine (min_le_right _ _).trans ((div_le_iff₀ (gain_pos h)).mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_right small y.cast_nonneg)) nonneg]

/-- The numbers that a table depends on. -/
structure Rates where
  /-- The degree bound, and the bounds on the other runs with one bit and on the hidden runs in a half-batch. -/
  (degree M s : ℕ)
  /-- A bound on the square root of the probability of being near the limit. -/
  near : ℕ → ℚ
  /-- Prediction costs at most τ ρ + k √(λ ρ), and there are at most λ q guesses. -/
  (τ k q : ℚ)
  /-- λ is at least 1 / range. -/
  range : ℕ
  /-- The number of positions, and the finest scale. -/
  (n finest : ℕ)

namespace Rates
variable (X : Rates)

def weight (c : ℕ) : ℚ := X.s * (2 / (X.degree - X.M - c + 1))

/-- From bounds on the lean to bounds on the potential, with `c` fixed views and on the scale `e`. -/
def step (c e : ℕ) (leans : List ℕ) : List ℕ :=
  force ⌈(1 + X.weight c) * X.τ * 2 ^ 20⌉₊ fun A => force ⌈(1 + X.weight c * X.near c) * X.k * 2 ^ 40⌉₊ fun B =>
    force ⌈X.q / 2 ^ e / (7 / 10) * 2 ^ 60⌉₊ (rise A B leans)

/-- Bounds on the potential with `c` fixed views. Each further fixed view goes with a finer scale, by the listed gaps. -/
def potentials : List ℕ → ℕ → List ℕ
  | [], c => X.step c X.finest (List.replicate (X.n + 1) (X.range * 2 ^ 60))
  | h :: gaps, c => X.step c (X.finest + gaps.sum + h) (lower (X.range * 2 ^ 60) h (potentials gaps (c + 1)))

end Rates
end EKEX.Table
