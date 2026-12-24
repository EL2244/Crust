import WorstCaseEquivalence.Background.SpanningSets
import WorstCaseEquivalence.Sensitivity.Blur
import WorstCaseEquivalence.Sensitivity.Hybrid

/-!
# The attacker's sensitivity (Section 8.2)

The paper's form `H` is the Hessian of the blurred response, integrated over all levels of noise. After an integration by
parts, that is the integral of displacement ⊗ gradient along a random path from a striped cell to a uniform one. We take this
as the definition, with a path that follows the axes of the grid. So the trace of `H` telescopes to the whole change in the
response, and `H` vanishes on every direction in which the response is flat.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Grid

variable {n : ℕ} {Sub : Type}

/-! ## A path along the axes -/

/-- The path from `0` to `y` raises one entry after another. This is its point where the entry `c` has reached `s`. -/
def waypoint (y : Shift n) (c : Position n) (s : ℤ) : Shift n := fun p =>
  if (finProdFinEquiv p).val < (finProdFinEquiv c).val then y p else if p = c then s else 0

/-- The changes of a function along the path add up. -/
theorem sum_waypoint (f : Shift n → ℝ) {y : Shift n} {N : ℕ} (hy : ∀ p, 0 ≤ y p ∧ y p ≤ N) :
    ∑ c, ∑ s ∈ Finset.range (N + 1), (if s < y c then f (waypoint y c s + Pi.single c 1) - f (waypoint y c s) else 0) =
      f y - f 0 := by
  let corner (j : ℕ) : Shift n := fun p => if (finProdFinEquiv p).val < j then y p else 0
  have same (p c : Position n) : p = c ↔ (finProdFinEquiv p).val = (finProdFinEquiv c).val :=
    (Fin.val_inj.trans finProdFinEquiv.injective.eq_iff).symm
  have edge (c : Position n) : ∑ s ∈ Finset.range (N + 1),
      (if s < y c then f (waypoint y c s + Pi.single c 1) - f (waypoint y c s) else 0) =
        f (corner (finProdFinEquiv c + 1)) - f (corner (finProdFinEquiv c)) := by
    have range : (Finset.range (N + 1)).filter (fun s : ℕ => s < y c) = Finset.range (y c).toNat := by
      ext s
      have := hy c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have step (s : ℕ) : waypoint y c s + Pi.single c 1 = waypoint y c (s + 1 : ℕ) := funext fun p => by
      simp only [waypoint, Pi.add_apply, Pi.single_apply, same p c]
      split_ifs <;> omega
    simp only [← Finset.sum_filter, range, step]
    rw [Finset.sum_range_sub fun s => f (waypoint y c s)]
    congr 2 <;> funext p
    · by_cases h : p = c
      · subst h
        simp only [waypoint, corner, lt_irrefl, Nat.lt_add_one, ite_true, ite_false, Int.toNat_of_nonneg (hy p).1]
      · have := mt (same p c).2 h
        simp only [waypoint, corner, ite_eq_right h]
        split_ifs <;> omega
    · simp only [waypoint, corner, Nat.cast_zero, ite_self]
  simp only [edge]
  rw [finProdFinEquiv.sum_comp fun j : Fin (n * n) => f (corner (j + 1)) - f (corner j),
    Fin.sum_univ_eq_sum_range fun j => f (corner (j + 1)) - f (corner j), Finset.sum_range_sub fun j => f (corner j)]
  simp only [corner, Fin.is_lt, ite_true, Nat.not_lt_zero, ite_false]
  rfl

/-! ## The response and its gradient -/

namespace Stripes
variable (S : Stripes n Sub) (T : Test n) (D₁ D₂ : Sub)

/-- A planted cell is the cell of a point of the dual lattice, with noise. -/
def planted : Law (Cell n) := (noise (Position n) S.width (n + 1)).bind (S.cell D₁ D₂)

/-- A matrix of independent planted cells. -/
def plantedMatrix : Law (KeyMatrix n) := ((S.planted D₁ D₂).iid (Place n)).map ofCells

/-- The probability that the test accepts, if the cell that we vary is displaced by `x` (Definition 8.2, before permuting). -/
def response (x : Shift n) : ℝ := (((S.cell D₁ D₂ x).bind (matrixAround (S.planted D₁ D₂))).bind T).pr (· = 1)

theorem abs_response_sub_le (x y : Shift n) : |S.response T D₁ D₂ x - S.response T D₁ D₂ y| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

/-- The gradient of the response, after it has been blurred by the noise of a planted cell. -/
def gradient : Shift n → Position n → ℝ := Grid.slope S.width ((blur S.width)^[n] (S.response T D₁ D₂))

/-- Row `c` is the integral of the gradient over the part of the path that raises the entry `c`. -/
def pathIntegral (c p : Position n) : ℝ :=
  S.far.ex fun y => (upTo (n ^ 15 * S.width)).ex fun s => if s < y c then S.gradient T D₁ D₂ (waypoint y c s) p else 0

/-- The trace is the whole change of the blurred response along the path, up to scale. -/
theorem trace_pathIntegral_eq_change (far_le : ∀ y ∈ S.far.support, ∀ p, 0 ≤ y p ∧ y p ≤ n ^ 15 * S.width) :
    ∑ c, S.pathIntegral T D₁ D₂ c c = (S.width + 1) / (n ^ 15 * S.width + 1) *
      S.far.ex fun y => (blur S.width)^[n + 1] (S.response T D₁ D₂) y - (blur S.width)^[n + 1] (S.response T D₁ D₂) 0 := by
  unfold pathIntegral
  rw [← Law.ex_sum, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun y hy => ?_
  rw [← sum_waypoint _ (N := n ^ 15 * S.width) (by exact_mod_cast far_le y hy)]
  simp only [ex_upTo, Finset.sum_div, Finset.mul_sum, Function.iterate_succ_apply', blur_step, gradient]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => ?_
  push_cast
  split_ifs
  · field_simp
  · simp

/-- The path leads from a planted cell to a uniform one. So the trace measures how well the test tells a uniform matrix from
one of planted cells. -/
theorem trace_pathIntegral (far_le : ∀ y ∈ S.far.support, ∀ p, 0 ≤ y p ∧ y p ≤ n ^ 15 * S.width)
    (uniform : ∀ x, (S.far.bind fun y => S.cell D₁ D₂ (x + y)) = unif (Cell n)) :
    ∑ c, S.pathIntegral T D₁ D₂ c c = (S.width + 1) / (n ^ 15 * S.width + 1) *
      ((((unif (KeyMatrix n)).bind T).pr (· = 1) - ((S.plantedMatrix D₁ D₂).bind T).pr (· = 1)) / (n ^ 7 + 1)) := by
  rw [S.trace_pathIntegral_eq_change T D₁ D₂ far_le, Law.pr_bind, Law.pr_bind, plantedMatrix, ← matrixAround_gap]
  simp only [iterate_blur, zero_add]
  rw [Law.ex_sub, Law.ex_const]
  congr 2
  rw [Law.ex_comm]
  refine (Law.ex_congr _ fun z => ?_).trans (Law.ex_const _ _)
  simp only [← uniform z, add_comm z]
  rfl

/-! ## The sensitivity -/

variable [MulAction (Perm (Fin n)) Sub] (G : Subgroup (Perm (Fin n)))

/-- **The sensitivity `H(D₁, D₂)`** (compare equation 8.1). Both subspaces are permuted at random, and the result is recorded
under the original numbers of the coordinates. -/
def sensitivity (D₁ D₂ : Sub) (c p : Position n) : ℝ :=
  (uniformIn G).ex fun g => (uniformIn G).ex fun g' => S.pathIntegral T (g • D₁) (g' • D₂) (g c.1, g' c.2) (g p.1, g' p.2)

variable {G}

/-- **Lemma 8.3.** The sensitivity is permuted along with the subspaces, whatever the test does. -/
theorem sensitivity_smul {h h' : Perm (Fin n)} (hh : h ∈ G) (hh' : h' ∈ G) (c p : Position n) :
    S.sensitivity T G (h • D₁) (h' • D₂) (h c.1, h' c.2) (h p.1, h' p.2) = S.sensitivity T G D₁ D₂ c p := by
  refine ((ex_uniformIn_mul hh _).symm.trans (Law.ex_congr _ fun g => (ex_uniformIn_mul hh' _).symm.trans ?_)).symm
  simp only [mul_smul, Perm.mul_apply]

end Stripes
end WorstCaseEquivalence
