import Shared.Complexity.Math.F2

/-!
# Two fixed-point problems

The way from a line to a game leads through two problems. In both, some quantities are pushed up or down, and a solution is a
place where nothing moves any more. They are variants of the problems known as Strong Sperner and as threshold games.
-/

noncomputable section
namespace NashFromLpn
open Complexity

/-! ## A rule on a grid -/

namespace Grid

/-- The grid has the axes `ι`, and each coordinate runs from 0 to 8. At each point, a rule pushes each coordinate down (0) or
up (1). -/
abbrev Rule (ι : Type) : Type := (ι → ℕ) → ι → F2

/-- Where a coordinate stops if it is pushed in the direction `b`. -/
def wall (b : F2) : ℕ := 8 * b.val

/-- A *stable cluster* is the discrete form of a fixed point. It is a set of neighboring points that agree on the push of a
coordinate only if that coordinate can go no further. -/
structure IsStable {ι : Type} (rule : Rule ι) (Q : Set (ι → ℕ)) : Prop where
  nonempty : Q.Nonempty
  adjacent : ∀ p ∈ Q, ∀ q ∈ Q, ∀ i, p i ≤ q i + 1
  pinned : ∀ i b, (∀ p ∈ Q, rule p i = b) → ∀ p ∈ Q, p i = wall b

end Grid

/-! ## A network of threshold gates -/

/-- An affine form in the variables `V`: a list of terms, and a constant. -/
abbrev Form (V : Type) : Type := List (ℤ × V) × ℤ

namespace Form
variable {V : Type} (f : Form V)

def eval (x : V → ℚ) : ℚ := (f.1.map fun t => t.1 * x t.2).sum + f.2

/-- The sum of the absolute values of all coefficients. -/
def norm : ℕ := (f.1.map fun t => t.1.natAbs).sum + f.2.natAbs

@[simp] theorem eval_nil (c : ℤ) (x : V → ℚ) : eval ([], c) x = c := zero_add _

@[simp] theorem eval_cons (t : ℤ × V) (l : List (ℤ × V)) (c : ℤ) (x : V → ℚ) :
    eval (t :: l, c) x = t.1 * x t.2 + eval (l, c) x := add_assoc ..

theorem norm_cons (t : ℤ × V) (l : List (ℤ × V)) (c : ℤ) : (norm (t :: l, c) : ℚ) = |(t.1 : ℚ)| + norm (l, c) := by
  simp only [norm, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, add_assoc]

theorem abs_eval_le {x : V → ℚ} {B : ℚ} (large : 1 ≤ B) (bounded : ∀ v, |x v| ≤ B) : |f.eval x| ≤ f.norm * B := by
  obtain ⟨l, c⟩ := f
  induction l with
  | nil => simpa [norm, Nat.cast_natAbs] using le_mul_of_one_le_right (abs_nonneg (c : ℚ)) large
  | cons t l ih =>
    rw [eval_cons, norm_cons, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (bounded _) (abs_nonneg _))

theorem abs_eval_sub_le {x x' : V → ℚ} {δ : ℚ} (nonneg : 0 ≤ δ) (close : ∀ v, |x v - x' v| ≤ δ) :
    |f.eval x - f.eval x'| ≤ f.norm * δ := by
  obtain ⟨l, c⟩ := f
  induction l with
  | nil => simpa using mul_nonneg (Nat.cast_nonneg _) nonneg
  | cons t l ih =>
    rw [eval_cons, eval_cons, add_sub_add_comm, ← mul_sub, norm_cons, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (close _) (abs_nonneg _))

/-- The average of the values of a form is its value at the average. -/
theorem sum_eval_mul {S : Type} [Fintype S] (x : S → V → ℚ) {y : S → ℚ} (total : ∑ s, y s = 1) :
    ∑ s, f.eval (x s) * y s = f.eval fun v => ∑ s, x s v * y s := by
  obtain ⟨l, c⟩ := f
  induction l with
  | nil => simp only [eval_nil, ← Finset.mul_sum, total, mul_one]
  | cons t l ih => simp only [eval_cons, add_mul, Finset.sum_add_distrib, ih, mul_assoc, Finset.mul_sum]

end Form

/-- Each node of a network has an affine form in the values of the nodes. There may be cycles. -/
abbrev Network (V : Type) : Type := V → Form V

/-- In a *stable state* every node has a value between 0 and 1. A node is fully on if its form is at least 1, and fully off if its
form is at most 0. In between, it may have any value. -/
structure Network.IsStable {V : Type} (net : Network V) (x : V → ℚ) : Prop where
  between : ∀ v, 0 ≤ x v ∧ x v ≤ 1
  on : ∀ v, 1 ≤ (net v).eval x → x v = 1
  off : ∀ v, (net v).eval x ≤ 0 → x v = 0

end NashFromLpn
