import ConcreteGap.Cut.Field.IntegerPolynomials
import ConcreteGap.Cut.Field.MovingAverage

/-!
# Checking the coefficients of a moving average

The stored weights give covariances very slightly short of those of the Markov field. The rest is made up exactly by further
averages over one sphere or two adjacent ones, with tiny weights. The other conditions are inequalities between rational
numbers, on finitely many intervals.

Lean's kernel files a number under its lowest 64 bits, and is slow if many numbers share them. So the units below avoid
needless powers of two.
-/

namespace ConcreteGap
open Polynomial Finset IntPoly

/-- A Markov field with rational parameters, and the data of a moving average for it. -/
structure Coefficients where
  (b₁ b₂ σ : ℚ)
  (R Λ : ℕ)
  /-- The weights of each average by distance, in units of `2⁻⁸⁰`. -/
  kernels : List (List ℤ)
  /-- The scales and the step variances of the random walk whose covariances are dominated. -/
  (p t : List ℚ)
  /-- The coefficients of the quadratic form that bounds the price of an edge, in thousandths. -/
  (α β : ℕ)
  /-- The points at which the ratio of the values on an edge is tested. -/
  ratios : List ℚ
  /-- The radii of the intervals that cover `[-3, 3]`, in units of `3⁻⁹`. -/
  radii : List ℕ

theorem sq_posPart_mix_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    max (a * x + b * y) 0 ^ 2 ≤ (a + b) * (a * max x 0 ^ 2 + b * max y 0 ^ 2) := by
  have le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  linarith [pow_le_pow_left₀ (le_max_right _ _) le 2, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max x 0 - max y 0))]

/-- The price of an arc is convex, and homogeneous of degree two. -/
theorem arcCost_mix_le (R : ℕ) (p : ℕ → ℝ) {t : ℕ → ℝ} (ht : ∀ d, 0 < t d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x x' y y' : ℝ) :
    arcCost R p t (a * x + b * y) (a * x' + b * y') ≤ (a + b) * a * arcCost R p t x x' + (a + b) * b * arcCost R p t y y' := by
  have term (d : ℕ) {z : ℝ} (u v : ℝ) (e : z = a * u + b * v) :
      max z 0 ^ 2 / t d ≤ (a + b) * a * (max u 0 ^ 2 / t d) + (a + b) * b * (max v 0 ^ 2 / t d) :=
    e ▸ (div_le_div_of_nonneg_right (sq_posPart_mix_le ha hb u v) (ht d).le).trans_eq (by ring)
  unfold arcCost
  rw [mul_add ((a + b) * a), mul_add ((a + b) * b), add_add_add_comm, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine add_le_add (by linarith [term 0 (z := (a * x + b * y) / p 0) (x / p 0) (y / p 0) (by ring)]) (sum_le_sum fun d _ => ?_)
  exact (mul_le_mul_of_nonneg_left (term (d + 1) (x' / p (d + 1) - x / p d) (y' / p (d + 1) - y / p d) (by ring))
    (by positivity)).trans_eq (by ring)

namespace Coefficients
variable (D : Coefficients)

/-- Two consecutive values of `ρ`. -/
def ρ : ℕ → ℚ × ℚ
  | 0 => (1, D.b₁ / (1 + D.b₂))
  | d + 1 => ((ρ d).2, D.b₁ * (ρ d).2 - D.b₂ * (ρ d).1)

/-- The covariance of the noisy field, as a rational number. -/
def covariance (d : ℕ) : ℚ := (D.ρ d).1 + if d = 0 then D.σ ^ 2 else 0

/-- This times `2¹⁶⁰` is a common denominator of the covariances, with room for halving. -/
def denominator : ℕ :=
  (List.range (2 * D.R + 3)).foldl (fun m d => m.lcm (D.covariance d).den) (2 ^ 160) / 2 ^ 160 * 2 ^ (D.R + 2)

/-- The covariance of independent averages with the given variances, as a polynomial. -/
def sumOfSquares : List (ℕ × List ℤ) → List ℤ
  | [] => []
  | (w, k) :: rest => add (scale w (mul (ofWeights k) (ofWeights k))) (sumOfSquares rest)

/-- Averages that supply the `missing` covariances at the listed distances. The one for an odd distance changes no larger odd
distance, and the one for an even distance changes only even distances up to its own. -/
def corrections (missing : List ℤ) : List ℕ → List (ℕ × List ℤ)
  | [] => []
  | d :: later =>
    let next := ((missing.getD d 0).toNat / (d % 2 + 1), List.replicate (d / 2) 0 ++ List.replicate (d % 2 + 1) 1)
    next :: corrections (add missing (scale (-1) (weights (sumOfSquares [next])))) later

/-- All the averages, with their variances in units of `1 / denominator`. -/
def averages : List (ℕ × List ℤ) :=
  let main := D.kernels.map fun k => (D.denominator, k)
  let wanted := (List.range (2 * D.R + 3)).map fun d => (D.covariance d * (D.denominator * 2 ^ 160 : ℕ)).num
  main ++ corrections (add wanted (scale (-1) (weights (sumOfSquares main))))
    (List.range' 0 (D.R + 2) 2 ++ List.range' 1 (D.R + 1) 2).reverse

/-- The same with the absolute values of the weights. -/
def majorants : List (ℕ × List ℤ) := D.averages.map fun a => (a.1, a.2.map fun c => (c.natAbs : ℤ))

/-- The price of an arc, as a rational number. -/
def arcCost (s s' : ℚ) : ℚ :=
  max (s / D.p.getD 0 1) 0 ^ 2 / D.t.getD 0 1 / 3 +
    ∑ d ∈ range (D.R + 1), 2 ^ d * (max (s' / D.p.getD (d + 1) 1 - s / D.p.getD d 1) 0 ^ 2 / D.t.getD (d + 1) 1)

/-- By how much the inequality for an edge holds, if its ends have the values `1` and `r`. -/
def edgeSlack (r : ℚ) : ℚ := D.α / 1000 * (1 + r) ^ 2 + D.β / 1000 * (1 - r) ^ 2 - D.arcCost 1 r - D.arcCost r 1

/-- At the ends of each interval the slack covers the curvature of the quadratic form. -/
def edgesPass (r : ℚ) : List ℚ → Bool
  | [] => 1 < r
  | r' :: rest => decide (r < r' ∧ (D.α + D.β) / 4000 * (r' - r) ^ 2 ≤ min (D.edgeSlack r) (D.edgeSlack r')) && edgesPass r' rest

/-- The conditions of `MovingAverage`, in a form that can be evaluated. -/
def Pass : Prop :=
  (0 < D.b₂ ∧ D.b₂ < 1 / 2 ∧ 0 < D.b₁ ∧ D.b₁ < 1 + D.b₂ ∧ 0 < D.σ) ∧ 2 ≤ D.Λ ∧ (∀ x ∈ D.p, 0 < x) ∧ (∀ x ∈ D.t, 0 < x) ∧
  (∀ d ∈ List.range (2 * D.R + 3),
    ((weights (sumOfSquares D.averages)).getD d 0 : ℤ) = D.covariance d * (D.denominator * 2 ^ 160 : ℕ)) ∧
  0 < D.denominator ∧
  (∀ i ∈ List.range (D.R + 2), ∀ j ∈ List.range (i + 1), ∀ l ∈ List.range (j + 1),
    D.p.getD i 1 * D.p.getD j 1 * ∑ k ∈ range (l + 1), D.t.getD k 1 ≤ D.covariance (i + j - 2 * l)) ∧
  D.edgesPass 0 D.ratios ∧
  isNonnegOn (stretch (3 ^ 9) (add [(1000 * D.Λ * (D.denominator * 2 ^ 160) : ℕ)]
    (mul [-3 * (D.α + D.β), D.β - D.α] (sumOfSquares D.majorants)))) (-3 * 3 ^ 9) (3 * 3 ^ 9) D.radii

instance : Decidable D.Pass := by unfold Pass; infer_instance

/-- The Markov field. -/
noncomputable def field : MarkovField := ⟨D.b₁, D.b₂, D.σ⟩

theorem cast_covariance (d : ℕ) : (D.covariance d : ℝ) = D.field.covariance d := by
  have both : ((D.ρ d).1 : ℝ) = D.field.ρ d ∧ ((D.ρ d).2 : ℝ) = D.field.ρ (d + 1) := by
    induction d with
    | zero => simp [ρ, MarkovField.ρ, field]
    | succ d ih => exact ⟨ih.2, by rw [MarkovField.ρ_add_two, ← ih.1, ← ih.2]; simp [ρ, field]⟩
  rw [covariance, MarkovField.covariance, ← both.1]
  split_ifs <;> simp [field]

/-- By convexity, the inequality for an edge holds between the ratios at which it was tested. -/
theorem edge_of_edgesPass (ht : ∀ d, (0 : ℝ) < (D.t.getD d 1 : ℚ)) {r : ℚ} {ratios : List ℚ} (pass : D.edgesPass r ratios)
    {s s' : ℝ} (s0 : 0 ≤ s) (above : r * s ≤ s') (below : s' ≤ s) :
    ConcreteGap.arcCost D.R (fun d => (D.p.getD d 1 : ℚ)) (fun d => (D.t.getD d 1 : ℚ)) s s' +
        ConcreteGap.arcCost D.R (fun d => (D.p.getD d 1 : ℚ)) (fun d => (D.t.getD d 1 : ℚ)) s' s ≤
      D.α / 1000 * (s + s') ^ 2 + D.β / 1000 * (s - s') ^ 2 := by
  induction ratios generalizing r with
  | nil =>
    have large : (1 : ℝ) < r := by exact_mod_cast of_decide_eq_true pass
    obtain rfl : s = 0 := by nlinarith
    obtain rfl : s' = 0 := by linarith
    simp [ConcreteGap.arcCost]
  | cons r' rest ih =>
    rw [edgesPass, Bool.and_eq_true, decide_eq_true_eq, le_min_iff] at pass
    rcases le_total (r' * s) s' with later | here
    · exact ih pass.2 later
    obtain ⟨lt, left, right⟩ := pass.1
    have width : (0 : ℝ) < r' - r := sub_pos.2 (by exact_mod_cast lt)
    obtain ⟨a, b, ha, hb, rfl, rfl⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a * 1 + b * 1 ∧ s' = a * r + b * r' :=
      ⟨(r' * s - s') / (r' - r), (s' - r * s) / (r' - r), div_nonneg (by linarith) width.le, div_nonneg (by linarith) width.le,
        by field_simp; ring, by field_simp; ring⟩
    have cast (x y : ℚ) : (D.arcCost x y : ℝ) =
        ConcreteGap.arcCost D.R (fun d => (D.p.getD d 1 : ℚ)) (fun d => (D.t.getD d 1 : ℚ)) x y := by
      unfold arcCost ConcreteGap.arcCost; push_cast; rfl
    rw [← Rat.cast_le (K := ℝ), edgeSlack] at left right
    push_cast [cast] at left right
    linarith [arcCost_mix_le D.R (fun d => (D.p.getD d 1 : ℚ)) ht ha hb 1 r 1 r',
      arcCost_mix_le D.R (fun d => (D.p.getD d 1 : ℚ)) ht ha hb r 1 r' 1,
      mul_le_mul_of_nonneg_left left (show 0 ≤ (a + b) * a by positivity),
      mul_le_mul_of_nonneg_left right (show 0 ≤ (a + b) * b by positivity),
      show 0 ≤ (D.α + D.β : ℝ) * ((r' - r) * (a - b)) ^ 2 by positivity]

theorem toReal_sumOfSquares (f : List ℤ → List ℤ) (l : List (ℕ × List ℤ)) :
    toReal (sumOfSquares (l.map fun a => (a.1, f a.2))) =
      ∑ a : Fin l.length, C ((l.get a).1 : ℝ) * toReal (ofWeights (f (l.get a).2)) ^ 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    refine .trans ?_ (Fin.sum_univ_succ _).symm
    rw [List.map_cons, sumOfSquares, toReal_add, toReal_scale, toReal_mul, ih, Int.cast_natCast, ← sq]
    rfl

variable {D}

theorem Pass.valid (pass : D.Pass) : D.field.Valid := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := pass.1
  rw [← Rat.cast_lt (K := ℝ)] at h₁ h₂ h₃ h₄ h₅
  push_cast at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem Pass.movingAverage (pass : D.Pass) : Nonempty (MovingAverage D.field D.R D.Λ) := by
  obtain ⟨-, two, hp, ht, covariances, denominator, walk, edges, spectrum⟩ := pass
  have unit : 0 < D.denominator * 2 ^ 160 := by positivity
  generalize D.denominator * 2 ^ 160 = N at covariances spectrum unit
  have unit : (0 : ℝ) < N := Nat.cast_pos.2 unit
  have positive {l : List ℚ} (h : ∀ x ∈ l, 0 < x) (d : ℕ) : (0 : ℝ) < (l.getD d 1 : ℚ) := by
    rw [Rat.cast_pos, List.getD_eq_getElem?_getD]
    rcases entry : l[d]? with _ | x
    exacts [one_pos, h x (List.mem_of_getElem? entry)]
  let average (f : List ℤ → List ℤ) (a : Fin D.averages.length) : ℝ[X] :=
    C √((D.averages.get a).1 / N) * toReal (ofWeights (f (D.averages.get a).2))
  have squares (f : List ℤ → List ℤ) :
      ∑ a, average f a * average f a = C (N : ℝ)⁻¹ * toReal (sumOfSquares (D.averages.map fun a => (a.1, f a.2))) := by
    rw [toReal_sumOfSquares, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [average]
    rw [mul_mul_mul_comm, ← C_mul, Real.mul_self_sqrt (by positivity), div_eq_inv_mul, C_mul, mul_assoc, sq]
  refine ⟨{
    n := D.averages.length, kernel := average id, majorant := average (List.map fun c => (c.natAbs : ℤ))
    p := fun d => (D.p.getD d 1 : ℚ), t := fun d => (D.t.getD d 1 : ℚ), α := D.α / 1000, β := D.β / 1000
    majorizes := fun a => ?_, α_nonneg := by positivity, β_nonneg := by positivity, two_le := by exact_mod_cast two
    covariance := fun d hd => ?_, walk := ⟨positive hp, positive ht, fun i hi j hj l hl => ?_⟩
    edge := fun s s' s0 s0' => ?_, spectrum := fun μ above below => ?_ }⟩
  · have := (majorizes_ofWeights (D.averages.get a).2).C_mul √((D.averages.get a).1 / N)
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
  · have linear : ∑ a, profile (average id a * average id a) d = (N : ℝ)⁻¹ * profile (toReal (sumOfSquares D.averages)) d := by
      simpa [profile, Module.algebraMap_end_apply] using congrArg (profile · d) (squares id)
    have exact := congrArg (Rat.cast : ℚ → ℝ) (covariances d (List.mem_range.2 (by omega)))
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, cast_covariance] at exact
    rw [linear, profile_toReal, exact]
    field_simp
  · have ordered (i j : ℕ) (hi : i ≤ D.R + 1) (hj : j ≤ i) (hl : l ≤ j) := (Rat.cast_le (K := ℝ)).2
      (walk i (List.mem_range.2 (by omega)) j (List.mem_range.2 (by omega)) l (List.mem_range.2 (by omega)))
    simp only [cast_covariance, Rat.cast_mul, Rat.cast_sum] at ordered
    rcases le_total j i with le | le
    · exact ordered i j hi le (by omega)
    · rw [add_comm i, mul_comm ((D.p.getD i 1 : ℚ) : ℝ)]; exact ordered j i hj le (by omega)
  · rcases le_total s' s with le | le
    · exact D.edge_of_edgesPass (positive ht) edges s0 (by simpa using s0') le
    · linarith [D.edge_of_edgesPass (positive ht) edges s0' (by simpa using s0) le]
  · have nonneg := nonneg_of_isNonnegOn spectrum (x := (3 ^ 9 : ℕ) * μ) (by push_cast; linarith) (by push_cast; linarith)
    rw [value_stretch] at nonneg
    replace nonneg := nonneg_of_mul_nonneg_right nonneg (by positivity)
    have sum := congrArg (eval μ) (squares (List.map fun c => (c.natAbs : ℤ)))
    simp only [eval_finsetSum, eval_mul, eval_C] at sum
    simp only [value, toReal_add, toReal_mul, toReal, eval_add, eval_mul, eval_C, eval_X, eval_zero, majorants] at nonneg
    simp only [sq, sum]
    generalize eval μ (toReal (sumOfSquares _)) = T at nonneg ⊢
    push_cast at nonneg
    rw [mul_left_comm, inv_mul_le_iff₀ unit]
    linarith

/-- **The check is sound.** -/
theorem Pass.hasMovingAverage (pass : D.Pass) {F : MarkovField} {Λ : ℝ} (field : D.field = F) (constant : (D.Λ : ℝ) = Λ) :
    F.HasMovingAverage D.R Λ :=
  field ▸ constant ▸ ⟨pass.valid, pass.movingAverage⟩

end Coefficients
end ConcreteGap
