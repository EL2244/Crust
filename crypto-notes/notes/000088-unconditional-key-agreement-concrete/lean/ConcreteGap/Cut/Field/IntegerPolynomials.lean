import ConcreteGap.Cut.Field.Profile

/-!
# Polynomials that the kernel can compute with

A polynomial is the list of its integer coefficients, with the constant term first.
-/

namespace ConcreteGap.IntPoly
open Polynomial

/-- The polynomial that a list stands for. -/
noncomputable def toReal : List ℤ → ℝ[X]
  | [] => 0
  | a :: p => C (a : ℝ) + X * toReal p

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def scale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => c * a :: scale c p

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

@[simp] theorem toReal_add : ∀ p q, toReal (add p q) = toReal p + toReal q
  | [], _ => by simp [add, toReal]
  | _ :: _, [] => by simp [add, toReal]
  | a :: p, b :: q => by simp only [add, toReal, toReal_add p q, Int.cast_add, C_add]; ring

@[simp] theorem toReal_scale (c : ℤ) : ∀ p, toReal (scale c p) = C (c : ℝ) * toReal p
  | [] => (mul_zero _).symm
  | a :: p => by simp only [scale, toReal, toReal_scale c p, Int.cast_mul, C_mul]; ring

@[simp] theorem toReal_mul : ∀ p q, toReal (mul p q) = toReal p * toReal q
  | [], _ => (zero_mul _).symm
  | a :: p, q => by simp only [mul, toReal, toReal_add, toReal_scale, toReal_mul p q, Int.cast_zero, C_0]; ring

/-! ## From weights to polynomials and back -/

/-- The sum of the weights times the polynomials of the spheres from radius `d` on, the first two of which are given. -/
def ofWeightsFrom : List ℤ → (d : ℕ) → (S S' : List ℤ) → List ℤ
  | [], _, _, _ => []
  | c :: k, d, S, S' => add (scale c S) (ofWeightsFrom k (d + 1) S' (add (0 :: S') (scale (if d = 0 then -3 else -2) S)))

/-- The moving average with the given weight at each distance. -/
def ofWeights (k : List ℤ) : List ℤ := ofWeightsFrom k 0 [1] [0, 1]

theorem majorizes_ofWeights (k : List ℤ) : Majorizes (toReal (ofWeights (k.map fun c => c.natAbs))) (toReal (ofWeights k)) := by
  suffices ∀ d S S', toReal S = spherePolynomial d → toReal S' = spherePolynomial (d + 1) →
      Majorizes (toReal (ofWeightsFrom (k.map fun c => c.natAbs) d S S')) (toReal (ofWeightsFrom k d S S')) from
    this 0 _ _ (by simp [toReal, spherePolynomial]) (by simp [toReal, spherePolynomial])
  induction k with
  | nil => exact fun _ _ _ _ _ => .zero
  | cons c k ih =>
    intro d S S' hS hS'
    rw [List.map_cons, ofWeightsFrom, ofWeightsFrom, toReal_add, toReal_add, toReal_scale, toReal_scale, hS, Int.natCast_natAbs,
      Int.cast_abs]
    refine ((Majorizes.sphere d).C_mul c).add (ih _ _ _ hS' ?_)
    rw [toReal_add, toReal_scale, toReal, hS, hS', spherePolynomial]
    split_ifs <;> simp [sub_eq_add_neg]

theorem getD_add : ∀ p q d, (add p q).getD d 0 = p.getD d 0 + q.getD d 0
  | [], _, _ => (zero_add _).symm
  | _ :: _, [], _ => (add_zero _).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: q, d + 1 => getD_add p q d

theorem getD_scale (c : ℤ) : ∀ p d, (scale c p).getD d 0 = c * p.getD d 0
  | [], _ => (mul_zero c).symm
  | _ :: _, 0 => rfl
  | _ :: p, d + 1 => getD_scale c p d

/-- The weights of a moving average. -/
def weights : List ℤ → List ℤ
  | [] => []
  | a :: p => (a + 3 * (weights p).getD 1 0) :: add (weights p) (scale 2 ((weights p).drop 2))

theorem profile_toReal (p : List ℤ) (d : ℕ) : profile (toReal p) d = ((weights p).getD d 0 : ℤ) := by
  induction p generalizing d with
  | nil => simp [toReal, profile, weights]
  | cons a p ih =>
    have step : profile (toReal (a :: p)) d = a * (if d = 0 then 1 else 0) + radialSum (profile (toReal p)) d := by
      rw [toReal, profile, map_add, map_mul, aeval_C, aeval_X]; rfl
    rw [step, weights]
    cases d with
    | zero => simp [radialSum, ih]
    | succ d => rw [List.getD_cons_succ, getD_add, getD_scale]; simp [radialSum, ih, add_comm 2]

/-! ## Positivity on an interval -/

/-- The value at a real number. -/
noncomputable def value (p : List ℤ) (x : ℝ) : ℝ := (toReal p).eval x

@[simp] theorem value_nil (x : ℝ) : value [] x = 0 := eval_zero

@[simp] theorem value_cons (a : ℤ) (p : List ℤ) (x : ℝ) : value (a :: p) x = a + x * value p x := by
  simp only [value, toReal, eval_add, eval_C, eval_mul, eval_X]

/-- `a + (c + x) q`. -/
def hornerStep (c a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: q => a.add (c.mul b) :: hornerStep c b q

/-- The expansion around `c`. -/
def around (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => hornerStep c a (around c p)

theorem value_around (c : ℤ) (p : List ℤ) (x : ℝ) : value (around c p) x = value p (c + x) := by
  have step (q : List ℤ) : ∀ a, value (hornerStep c a q) x = a + (c + x) * value q x := by
    induction q with
    | nil => simp [hornerStep]
    | cons b q ih => intro a; simp only [hornerStep, value_cons, ih, Int.add_def, Int.mul_def]; push_cast; ring
  induction p with
  | nil => simp [around]
  | cons a p ih => rw [around, step, ih, value_cons]

/-- A bound for the values within distance `r` of zero. -/
def bound (r : ℕ) : List ℤ → ℕ
  | [] => 0
  | a :: p => a.natAbs + r * bound r p

theorem abs_value_le {r : ℕ} {x : ℝ} (near : |x| ≤ r) : ∀ p, |value p x| ≤ bound r p
  | [] => by simp
  | a :: p => by
    rw [value_cons, bound, Nat.cast_add, Nat.cast_mul, ← Int.cast_natCast a.natAbs, Int.natCast_natAbs, Int.cast_abs]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_mul _ _).trans_le
      (mul_le_mul near (abs_value_le near p) (abs_nonneg _) r.cast_nonneg)))

/-- Intervals of the given radii cover `[low, high]`, and in the expansion around each center the constant term outweighs the
others. -/
def isNonnegOn (p : List ℤ) (low high : ℤ) : List ℕ → Bool
  | [] => high < low
  | r :: radii =>
    ((r * bound r (around (low + r) p).tail : ℕ) ≤ (around (low + r) p).headD 0) && isNonnegOn p (low + 2 * r) high radii

theorem nonneg_of_isNonnegOn {p : List ℤ} {low high : ℤ} {radii : List ℕ} (check : isNonnegOn p low high radii) {x : ℝ}
    (above : low ≤ x) (below : x ≤ high) : 0 ≤ value p x := by
  induction radii generalizing low with
  | nil => exact absurd (Int.cast_le.1 (above.trans below)) (not_le.2 (of_decide_eq_true check))
  | cons r radii ih =>
    rw [isNonnegOn, Bool.and_eq_true, decide_eq_true_eq] at check
    rcases le_total ((low + 2 * r : ℤ) : ℝ) x with later | here
    · exact ih check.2 later
    have near : |x - (low + r : ℤ)| ≤ r := by push_cast at here ⊢; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [← add_sub_cancel ((low + r : ℤ) : ℝ) x, ← value_around]
    generalize x - (low + r : ℤ) = y at near ⊢
    rcases expansion : around (low + r) p with _ | ⟨a, q⟩
    · simp
    have outweighs : (r : ℝ) * bound r q ≤ a := by
      have := check.1
      rw [expansion] at this
      exact_mod_cast this
    rw [value_cons]
    linarith [neg_abs_le (y * value q y), abs_mul y (value q y),
      mul_le_mul near (abs_value_le near q) (abs_nonneg _) r.cast_nonneg]

/-- A positive multiple of `p (x / D)`. -/
def stretch (D : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: p => a * (D ^ (p.length + 1) : ℕ) :: stretch D p

theorem value_stretch (D : ℕ) (x : ℝ) : ∀ p, value (stretch D p) (D * x) = D ^ p.length * value p x
  | [] => by simp [stretch]
  | a :: p => by simp only [stretch, value_cons, value_stretch D x p, List.length_cons]; push_cast; ring

end ConcreteGap.IntPoly
