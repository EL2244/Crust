import ConcreteGap.Cut.Rule.Comparison

/-!
# The sums as convolutions

Up to a weight on each edge, the density of the field is a product of one narrow Gaussian for each vertex, which says that
the values at its three neighbors add up to about `μ z`. Such a Gaussian is the convolution of three *filters*. So each
neighbor can pass its value through a filter, onto a coarser lattice, and the vertex then asks for three coarse values that add
up to exactly `μ z`. What is left of a round is a convolution of the children's tables, in the coarse value and in the
message at once.

The points of the fine lattice have the numbers `i` and `j`, and those of the coarse lattice the number `k`.
-/

noncomputable section
namespace ConcreteGap.Messages.Lattice
open Real
open ENNReal (ofReal)
open scoped ENNReal

variable (L : Lattice)

/-- The eigenvalue that the field nearly has. -/
def μ : ℝ := L.b₁ * (1 + 2 * L.b₂) / (2 * L.b₂)

/-- The step of the coarse lattice. With it, `μ` times the fine point `i` is the coarse point `2 i + 1`. -/
def step : ℝ := L.μ * L.h / 2

/-- The variance of a filter. -/
def vFilter : ℝ := 2 * L.vMean / (3 * L.b₂)

/-- The small coefficient of `z²` that is left over at a vertex. -/
def δ : ℝ := (1 - 2 * L.b₂) / (4 * L.vDiff) * (1 - L.b₁ ^ 2 / (4 * L.b₂))

/-- The weight of an edge from a vertex with the value `z` to its parent with the value `z₀`. -/
def ω (z z₀ : ℝ) : ℝ := exp (-((z ^ 2 - L.b₁ * z * z₀ + L.b₂ * z₀ ^ 2) / (4 * L.vDiff))) / √(4 * π * L.b₂ * L.vDiff)

/-- The density of the values at the ends of an edge, divided by the weights in both directions. -/
def edgeFactor : ℝ := L.b₂ * (1 + L.b₂) * √L.vEdge

/-- The fine point with the number `i`. -/
def point (i : ℤ) : ℝ := (i + 1 / 2) * L.h

/-- The share of the fine point `i` that goes to the coarse point `k`. -/
def filter (i k : ℤ) : ℝ≥0∞ := ofReal L.step * ofReal (bell L.vFilter (L.point i - k * L.step))

/-- The weight of an edge between two fine points. -/
def weight (i j : ℤ) : ℝ≥0∞ := ofReal (L.h * L.ω (L.point i) (L.point j))

/-- The weight of a vertex. It includes the losses from two fine and two coarse sums. -/
def vertexWeight (i : ℤ) : ℝ≥0∞ := ofReal (L.keep ^ 4 * (2 / L.μ) * exp (-(L.δ * L.point i ^ 2)))

/-- The coarse value and the message of a neighbor, for a vertex at the fine point `j`. -/
def heard (Us : List Round) (j : ℤ) : Weighting (ℤ × ℤ) :=
  (Weighting.of fun i => L.weight i j).bind fun i => (Weighting.of (L.filter i)).prod (L.law Us (L.point i) (L.point j))

/-- The messages of two neighbors, for a vertex at the fine point `i` whose third neighbor has the coarse value `k`. -/
def heardTwice (Us : List Round) (i k : ℤ) : Weighting (ℤ × ℤ) :=
  (((L.heard Us i).prod (L.heard Us i)).restrict fun p => k + p.1.1 + p.2.1 = 2 * i + 1).map fun p => (p.1.2, p.2.2)

/-- What such a vertex sends if it is not pinned. -/
def sent (U : Round) (Us : List Round) (i k : ℤ) : Weighting ℤ :=
  .scale (L.vertexWeight i) <| ((L.types (L.point i)).restrict (Free L.N)).bind fun τ =>
    (L.heardTwice Us i k).map fun n => U.send (n.1 + n.2 + U.offset τ)

/-- The probability that a vertex at the fine point `i` is pinned to the positive side. -/
def pinned (i : ℤ) : ℝ≥0∞ := (L.types (L.point i)).sum fun τ => if L.N ≤ τ then 1 else 0

/-- The sum of `Φ` over the type of a vertex at the fine point `i` and the three messages that it receives. -/
def around (Us : List Round) (i : ℤ) (Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  (L.types (L.point i)).sum fun τ => (L.heard Us i).sum fun p =>
    L.vertexWeight i * (L.heardTwice Us i p.1).sum fun n => Φ τ p.2 n.1 n.2

/-- Both lattices are fine enough. -/
structure BothFine : Prop extends L.Fine where
  coarse : Resolves L.keep L.step (L.vFilter / 2)

variable {L} {Us : List Round}

theorem ω_nonneg (z z₀ : ℝ) : 0 ≤ L.ω z z₀ := by unfold ω; positivity

theorem point_neg (i : ℤ) : L.point (-1 - i) = -L.point i := by unfold point; push_cast; ring

theorem filter_neg (i k : ℤ) : L.filter (-1 - i) (-k) = L.filter i k := by
  rw [filter, filter, point_neg, ← bell_neg, Int.cast_neg]
  congr 3
  ring

theorem weight_neg (i j : ℤ) : L.weight (-1 - i) (-1 - j) = L.weight i j := by simp [weight, point_neg, ω]

theorem star_neg (odd : ∀ U ∈ Us, U.IsOdd) (z : ℝ) (g : ℤ → ℤ → ℤ → ℝ≥0∞) :
    L.star Us (-z) g = L.star Us z fun n₀ n₁ n₂ => g (-n₀) (-n₁) (-n₂) := by
  refine (sum_points_neg _).symm.trans (Weighting.sum_congr _ fun z₀ => ?_)
  refine (sum_points_neg _).symm.trans (Weighting.sum_congr _ fun z₁ => ?_)
  refine (sum_points_neg _).symm.trans (Weighting.sum_congr _ fun z₂ => ?_)
  simp only [density_neg, law_neg odd, show -z₀ - L.ρ 1 * -z = -(z₀ - L.ρ 1 * z) by ring, bell_neg]

namespace Fine
variable (fine : L.Fine)
include fine

theorem μ_pos : 0 < L.μ := by
  have := fine.b₁_pos
  have := fine.b₂_pos
  unfold μ
  positivity

theorem step_pos : 0 < L.step := half_pos (mul_pos fine.μ_pos fine.h_pos)

theorem vFilter_pos : 0 < L.vFilter := div_pos (mul_pos two_pos fine.vMean_pos) (mul_pos three_pos fine.b₂_pos)

/-- With the weights of the edges, the density at a vertex is symmetric in its three neighbors. -/
theorem ω_mul_density (z z₀ z₁ z₂ : ℝ) :
    L.ω z z₀ * (bell (4 * L.vMean) (z₁ + z₂ - 2 * (L.b₁ * z - L.b₂ * z₀)) * bell L.vDiff ((z₁ - z₂) / 2)) =
      exp (-(L.δ * z ^ 2)) * L.ω z₁ z * (L.ω z₂ z * bell (3 * L.vFilter) (z₀ + z₁ + z₂ - L.μ * z)) := by
  have b₂ := fine.b₂_pos
  have diff := fine.vDiff_pos
  have mean := fine.vMean_pos
  have gap : 1 - 2 * L.b₂ ≠ 0 := by linarith [fine.b₂_lt]
  have roots : √(4 * π * L.b₂ * L.vDiff) * √(2 * π * (3 * L.vFilter)) = √(4 * π ^ 2 * (4 * L.vMean * L.vDiff)) := by
    rw [← sqrt_mul (by positivity), vFilter]
    exact congrArg _ (by field_simp; ring)
  rw [bell_mul_bell (by positivity) diff]
  simp only [ω, bell_eq]
  rw [div_mul_div_comm, div_mul_div_comm, roots, mul_div_assoc' (exp _), div_mul_div_comm]
  simp only [← exp_add, δ, μ, vFilter, vMean]
  congr 2
  generalize hg : 1 - 2 * L.b₂ = g at gap
  field_simp
  subst hg
  ring

/-- The density of the values at the ends of an edge splits into the weights of its two directions. -/
theorem edge_density (z z₀ : ℝ) :
    bell 1 z * bell L.vEdge (z₀ - L.ρ 1 * z) = L.edgeFactor * (L.ω z₀ z * L.ω z z₀) := by
  have b₂ := fine.b₂_pos
  have edge := fine.vEdge_pos
  have diff := fine.vDiff_pos
  have b₁ : L.b₁ = L.ρ 1 * (1 + L.b₂) := (div_mul_cancel₀ _ (by positivity)).symm
  have exponent : -((z₀ ^ 2 - L.b₁ * z₀ * z + L.b₂ * z ^ 2) / (4 * L.vDiff)) +
      -((z ^ 2 - L.b₁ * z * z₀ + L.b₂ * z₀ ^ 2) / (4 * L.vDiff)) = -(z ^ 2 / 1 + (z₀ - L.ρ 1 * z) ^ 2 / L.vEdge) / 2 := by
    rw [vDiff, b₁]
    field_simp
    rw [vEdge]
    ring
  rw [bell_mul_bell one_pos edge, ω, ω, div_mul_div_comm, ← exp_add, exponent, mul_self_sqrt (by positivity), one_mul,
    sqrt_mul (by positivity), show 4 * π ^ 2 = (2 * π) ^ 2 by ring, sqrt_sq (by positivity), edgeFactor, vDiff]
  generalize exp _ = E
  field_simp
  rw [sq_sqrt edge.le]
  ring

end Fine

namespace BothFine
variable (fine : L.BothFine)
include fine

/-- Three filters make the Gaussian at a vertex. -/
theorem filters_le (i j i₁ i₂ : ℤ) :
    ofReal L.keep ^ 2 * ∑' k₀, L.filter j k₀ * ∑' k₁, L.filter i₁ k₁ * L.filter i₂ (2 * i + 1 - k₀ - k₁) ≤
      ofReal L.step * ofReal (bell (3 * L.vFilter) (L.point j + L.point i₁ + L.point i₂ - L.μ * L.point i)) := by
  have v := fine.vFilter_pos
  have outer := fine.coarse.convolution v (add_pos v v) (by rw [le_div_iff₀ (by positivity)]; nlinarith) (L.point j)
    ((2 * i + 1) * L.step - L.point i₁ - L.point i₂)
  rw [show L.vFilter + (L.vFilter + L.vFilter) = 3 * L.vFilter by ring,
    show L.point j - ((2 * i + 1) * L.step - L.point i₁ - L.point i₂) =
      L.point j + L.point i₁ + L.point i₂ - L.μ * L.point i by unfold point step; ring] at outer
  refine le_trans ?_ (mul_le_mul' le_rfl outer)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k₀ => ?_
  have inner := fine.coarse.convolution v v (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    ((2 * i + 1 - k₀) * L.step - L.point i₂) (L.point i₁)
  rw [show (2 * i + 1 - k₀) * L.step - L.point i₂ - L.point i₁ =
    (2 * i + 1) * L.step - L.point i₁ - L.point i₂ - k₀ * L.step by ring] at inner
  refine le_of_eq_of_le ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl inner)))
  simp only [← ENNReal.tsum_mul_left, filter, ENNReal.ofReal_mul fine.keep_nonneg]
  refine tsum_congr fun k₁ => ?_
  rw [show L.point i₂ - (2 * i + 1 - k₀ - k₁ : ℤ) * L.step =
    -((2 * i + 1 - k₀) * L.step - L.point i₂ - k₁ * L.step) by push_cast; ring, bell_neg]
  ring

theorem filters_le_density (i j i₁ i₂ : ℤ) :
    L.vertexWeight i * (L.weight i₁ i * L.weight i₂ i) *
        ∑' k₀, L.filter j k₀ * ∑' k₁, L.filter i₁ k₁ * L.filter i₂ (2 * i + 1 - k₀ - k₁) ≤
      L.weight i j * ofReal (L.keep * L.h) ^ 2 * L.density (L.point i) (L.point j) (L.point i₁) (L.point i₂) := by
  have μ := fine.μ_pos
  have keep := fine.keep_nonneg
  have symmetric := congrArg ofReal (fine.ω_mul_density (L.point i) (L.point j) (L.point i₁) (L.point i₂))
  simp only [mul_assoc, ENNReal.ofReal_mul (ω_nonneg _ _), ENNReal.ofReal_mul (bell_nonneg _ _),
    ENNReal.ofReal_mul (exp_pos _).le] at symmetric
  have steps : ofReal (L.keep * L.h) ^ 2 = ofReal L.keep ^ 2 * ofReal L.h * (ofReal (2 / L.μ) * ofReal L.step) := by
    rw [← ENNReal.ofReal_mul (p := 2 / L.μ) (by positivity), show 2 / L.μ * L.step = L.h by unfold step; field_simp,
      ENNReal.ofReal_mul keep]
    ring
  rw [mul_right_comm (L.weight i j), steps, vertexWeight, density]
  simp only [weight, ENNReal.ofReal_mul fine.h_pos.le]
  rw [mul_assoc (ofReal L.h) (ofReal (L.ω (L.point i) _)), symmetric, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow keep]
  refine le_of_eq_of_le ?_ (le_of_le_of_eq (mul_le_mul' (le_refl (ofReal L.keep ^ 2 * ofReal (2 / L.μ) * ofReal L.h ^ 2 *
    ofReal (exp (-(L.δ * L.point i ^ 2))) * ofReal (L.ω (L.point i₁) (L.point i)) *
    ofReal (L.ω (L.point i₂) (L.point i)))) (fine.filters_le i j i₁ i₂)) ?_) <;> ring

/-- The convolution on the coarse lattice is at most the sum over the children. -/
theorem heardTwice_le (Us : List Round) (i j : ℤ) (g : ℤ × ℤ → ℝ≥0∞) :
    ∑' k, L.filter j k * (L.vertexWeight i * (L.heardTwice Us i k).sum g) ≤
      L.weight i j * (L.children (L.law Us) (L.point i) (L.point j)).sum g := by
  let M (i₁ i₂ : ℤ) := ((L.law Us (L.point i₁) (L.point i)).prod (L.law Us (L.point i₂) (L.point i))).sum g
  have expand (k : ℤ) : (L.heardTwice Us i k).sum g = ∑' i₁, L.weight i₁ i * ∑' i₂, L.weight i₂ i *
      ((∑' k₁, L.filter i₁ k₁ * L.filter i₂ (2 * i + 1 - k - k₁)) * M i₁ i₂) := by
    simp only [heardTwice, heard, Weighting.sum_map, Weighting.sum_restrict, Weighting.sum_prod, Weighting.sum_bind]
    refine Weighting.sum_congr _ fun i₁ => ?_
    simp only [(L.law Us (L.point i₁) (L.point i)).sum_comm (.of _)]
    refine (Weighting.sum_comm _ _ _).trans (Weighting.sum_congr _ fun i₂ => ?_)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun k₁ => ?_
    simp only [Weighting.sum_of]
    rw [tsum_eq_single (2 * i + 1 - k - k₁) fun k₂ ne => by simp [show k + k₁ + k₂ ≠ 2 * i + 1 by omega], mul_assoc]
    simp only [show k + k₁ + (2 * i + 1 - k - k₁) = 2 * i + 1 by omega, ite_true, M, Weighting.sum_prod]
  generalize hS : (fun k i₁ i₂ => ∑' k₁, L.filter i₁ k₁ * L.filter i₂ (2 * i + 1 - k - k₁)) = S
  have inner (k i₁ i₂ : ℤ) := congrFun (congrFun (congrFun hS k) i₁) i₂
  have bound := fine.filters_le_density i j
  simp only [inner] at expand bound
  change _ ≤ _ * ∑' i₁ : ℤ, _ * ∑' i₂ : ℤ, _ * (L.density _ _ (L.point i₁) (L.point i₂) * M i₁ i₂)
  simp only [expand, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_comm.trans_le (ENNReal.tsum_le_tsum fun i₁ => ?_)
  refine ENNReal.tsum_comm.trans_le (ENNReal.tsum_le_tsum fun i₂ => ?_)
  refine le_of_eq_of_le ?_ (le_of_le_of_eq (mul_le_mul' (bound i₁ i₂) (le_refl (M i₁ i₂))) (by ring))
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => by ring

/-- **One round on the coarse lattice.** -/
theorem sent_le (U : Round) (Us : List Round) (i j : ℤ) (f : ℤ → ℝ≥0∞) :
    ∑' k, L.filter j k * (L.sent U Us i k).sum f + L.weight i j * (L.pinned i * f U.top) ≤
      L.weight i j * (L.law (U :: Us) (L.point i) (L.point j)).sum f := by
  rw [sum_law_cons, ← Weighting.sum_of fun τ => typeChance L.h L.σ τ (L.point i)]
  simp only [sent, pinned, Weighting.sum_scale, Weighting.sum_map, Weighting.sum_bind, Weighting.sum_restrict,
    ← (L.types (L.point i)).sum_const_mul, ← (L.types (L.point i)).sum_mul_const, ← (L.types (L.point i)).sum_tsum,
    ← Weighting.sum_add]
  refine Weighting.sum_mono _ fun τ => ?_
  by_cases free : Free L.N τ
  · simpa only [Round.message, ite_eq_left free, ite_eq_right (not_le.2 free.2), zero_mul, mul_zero, add_zero] using
      fine.heardTwice_le Us i j _
  · simp only [Round.message, ite_eq_right free, mul_zero, tsum_zero, zero_add]
    split
    · rw [ite_eq_left (by omega), one_mul]
    · simp

/-- The convolution around the center is at most the sum over its three neighbors. -/
theorem around_le (Us : List Round) (i : ℤ) (Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞) :
    ofReal (L.keep ^ 2 * L.edgeFactor) * L.around Us i Φ ≤ ofReal (L.keep * L.h) *
      (ofReal (bell 1 (L.point i)) * (L.types (L.point i)).sum fun τ => L.star Us (L.point i) (Φ τ)) := by
  simp only [around, ← (L.types (L.point i)).sum_const_mul]
  refine Weighting.sum_mono _ fun τ => ?_
  have star : L.star Us (L.point i) (Φ τ) = L.points.sum fun z₀ => ofReal (bell L.vEdge (z₀ - L.ρ 1 * L.point i)) *
      (L.law Us z₀ (L.point i)).sum fun n₀ => (L.children (L.law Us) (L.point i) z₀).sum fun n => Φ τ n₀ n.1 n.2 := by
    refine Weighting.sum_congr _ fun z₀ => ?_
    simp only [sum_children, (L.law Us z₀ (L.point i)).sum_comm L.points, mul_assoc, Weighting.sum_const_mul]
  rw [star]
  simp only [heard, midpoints, points, Weighting.sum_bind, Weighting.sum_map, Weighting.sum_prod,
    (Weighting.of (L.filter _)).sum_comm]
  simp only [Weighting.sum_of, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Weighting.sum_mono _ fun n₀ => fine.heardTwice_le Us i j _))).trans_eq ?_
  simp only [Weighting.sum_const_mul, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ rfl
  have nonneg (a b : ℝ) := mul_nonneg fine.h_pos.le (ω_nonneg (L := L) a b)
  rw [weight, weight, ← ENNReal.ofReal_mul' (nonneg _ _), ← ENNReal.ofReal_mul' (nonneg _ _),
    ← ENNReal.ofReal_mul' (bell_nonneg _ _), ← ENNReal.ofReal_mul' (mul_nonneg fine.keep_nonneg fine.h_pos.le),
    ← ENNReal.ofReal_mul' (bell_nonneg _ _), ← point]
  exact congrArg _ (by linear_combination -(L.keep * L.h) ^ 2 * fine.edge_density (L.point i) (L.point j))

/-- **The center on the coarse lattice.** Its negative values are the mirror images of the positive ones. -/
theorem le_center (odd : ∀ U ∈ Us, U.IsOdd) (Φ : ℤ → ℤ → ℤ → ℤ → ℝ≥0∞) :
    ofReal (L.keep ^ 2 * L.edgeFactor) *
      ∑' i : ℕ, L.around Us i (fun τ n₀ n₁ n₂ => Φ τ n₀ n₁ n₂ + Φ (-1 - τ) (-n₀) (-n₁) (-n₂)) ≤ L.center Us Φ := by
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (tsum_halves_le _)
  simp only [around, Weighting.sum_add, mul_add]
  refine add_le_add (fine.around_le Us i Φ) ((fine.around_le Us i fun τ n₀ n₁ n₂ => Φ (-1 - τ) (-n₀) (-n₁) (-n₂)).trans_eq ?_)
  rw [Weighting.sum_point, ← point, point_neg, bell_neg, ← tsum_reflect (-1)]
  simp only [typeChance_neg, star_neg odd, Weighting.sum_of]

end BothFine
end ConcreteGap.Messages.Lattice
