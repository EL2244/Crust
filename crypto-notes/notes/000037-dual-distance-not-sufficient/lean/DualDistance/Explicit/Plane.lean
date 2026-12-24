import DualDistance.Explicit.Group
import Shared.Algebra.MvPolynomial.Leading

/-!
# The addition table, and the number 3/16

The polynomials of degree at most `c` in two variables span about `c² / 2` dimensions. More polynomials than these have
degree at most `c` on every line in our three directions, because the cubic `x₁ x₂ (x₁ + x₂)` has degree 2 on each. Its
multiples bring the count to `3c² / 4`, which for `c = q / 2` is `3/16` of the plane.
-/

noncomputable section
namespace DualDistance.Explicit
open Filtration Finset MvPolynomial
variable {F : Type} {r : ℕ} [Field F]

variable (F r) in
/-- The functions on the plane that have degree at most `c`, or weight at most `r c`, on each line in the three
directions. -/
def planeMultipliers (c : ℕ) : LinearCode F (Fin 2 → F) where
  carrier := {f | ∀ d x, (fun p : Curve F r => f (x + p.t • direction d)) ∈ Curve.weight F r (r * c)}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' hf hg d x := Submodule.add_mem _ (hf d x) (hg d x)
  smul_mem' a _ hf d x := Submodule.smul_mem _ a (hf d x)

variable (F) in
/-- A power of the cubic, times a monomial. -/
def cubicTimes (i a b : ℕ) : MvPolynomial (Fin 2) F := (X 0 * X 1 * (X 0 + X 1)) ^ i * X 0 ^ a * X 1 ^ b

variable [Fintype F] [SquareField F r] in
/-- On each line, one of the three factors of the cubic is constant. -/
theorem cubicTimes_mem {i a b c : ℕ} (h : 2 * i + a + b ≤ c) :
    (fun x => eval x (cubicTimes F i a b)) ∈ planeMultipliers F r c := by
  intro d x
  let 𝓦 := Curve.weight F r
  have constant (u : F) : (fun _ => u) ∈ 𝓦 0 := 𝓦.algebraMap_mem u le_rfl
  have linear (u v : F) : (fun p => u + p.t * v) ∈ 𝓦 r :=
    add_mem (𝓦.mono (constant u) (by simp)) (𝓦.mul_mem_of_le (a := Curve.t) left_mem_ofPair (constant v) (by simp))
  let y (j : Fin 2) (p : Curve F r) : F := x j + p.t * direction d j
  have cubic : y 0 * y 1 * (y 0 + y 1) ∈ 𝓦 (2 * r) := by
    obtain ⟨u, v, w, eq⟩ : ∃ u v w : F, ∀ p, y 0 p * y 1 p * (y 0 p + y 1 p) = u * (v + p.t * 1) * (w + p.t * 1) := by
      fin_cases d
      · exact ⟨x 1, x 0, x 0 + x 1, fun p => by simp [y, direction]; ring⟩
      · exact ⟨x 0, x 1, x 0 + x 1, fun p => by simp [y, direction, add_assoc]⟩
      · refine ⟨x 0 + x 1, x 0, x 1, fun p => ?_⟩
        change (x 0 + p.t * 1) * (x 1 + p.t * 1) * (x 0 + p.t * 1 + (x 1 + p.t * 1)) = _
        linear_combination (x 0 + p.t) * (x 1 + p.t) * CharTwo.add_self_eq_zero p.t
    rw [show y 0 * y 1 * (y 0 + y 1) = _ from _root_.funext eq]
    exact 𝓦.mul_mem_of_le (𝓦.mul_mem (constant u) (linear v 1)) (linear w 1) (by linarith)
  have : (fun p : Curve F r => eval (x + p.t • direction d) (cubicTimes F i a b)) =
      (y 0 * y 1 * (y 0 + y 1)) ^ i * y 0 ^ a * y 1 ^ b := by ext; simp [cubicTimes, y]
  have h : (r : ℤ) * (2 * i + a + b) ≤ r * c := by exact_mod_cast Nat.mul_le_mul_left r h
  rw [this]
  exact 𝓦.mul_mem_of_le (𝓦.mul_mem (𝓦.pow_mem cubic i) (𝓦.pow_mem (linear _ _) a)) (𝓦.pow_mem (linear _ _) b)
    (by linarith)

theorem totalDegree_cubicTimes_le (i a b : ℕ) : totalDegree (cubicTimes F i a b) ≤ i * 3 + a * 1 + b * 1 :=
  have x (j : Fin 2) : totalDegree (X j : MvPolynomial (Fin 2) F) ≤ 1 := totalDegree_X_le j
  have pow {p : MvPolynomial (Fin 2) F} {d} (h : totalDegree p ≤ d) (n : ℕ) : totalDegree (p ^ n) ≤ n * d :=
    (totalDegree_pow p n).trans (Nat.mul_le_mul_left n h)
  have cubic := totalDegree_mul_le (totalDegree_mul_le (x 0) (x 1)) (totalDegree_add_le (x 0) (x 1))
  totalDegree_mul_le (totalDegree_mul_le (pow cubic i) (pow (x 0) a)) (pow (x 1) b)

/-- The monomial with the highest power of `x₁`. -/
theorem exists_leading_cubicTimes (i a b : ℕ) :
    ∃ s, IsLeadingMonomial ![1, 0] (cubicTimes F i a b) s ∧ s 0 = 2 * i + a ∧ s 1 = i + b := by
  have x (j : Fin 2) : IsLeadingMonomial ![1, 0] (X j : MvPolynomial (Fin 2) F) (.single j 1) :=
    isLeadingMonomial_monomial one_ne_zero
  have sum : IsLeadingMonomial ![1, 0] (X 0 + X 1 : MvPolynomial (Fin 2) F) (.single 0 1) := by
    rw [← Fin.sum_univ_two X]
    exact isLeadingMonomial_sum_monomial (s := fun j : Fin 2 => .single j 1) (a := fun _ => (1 : F)) (mem_univ 0)
      one_ne_zero (by simp [Fin.forall_fin_two, Finsupp.weight_single])
  exact ⟨_, (((((x 0).mul (x 1)).mul sum).pow i).mul ((x 0).pow a)).mul ((x 1).pow b), by simp; omega, by simp⟩

variable [Fintype F] [SquareField F r] in
/-- For `c = 2b`, the plane has `3c² / 4` independent multipliers. -/
theorem le_dim_planeMultipliers {b : ℕ} (hb : 3 * b ≤ r ^ 2) : 3 * b ^ 2 ≤ (planeMultipliers F r (2 * b)).dim := by
  -- In each degree `n < 3b`, take the `(n - c)`th power of the cubic times all monomials of the remaining degree.
  let I := (range (3 * b)).sigma fun n => range (n - 3 * (n - 2 * b) + 1)
  have bounds (s : I) : s.1.1 < 3 * b ∧ s.1.2 < s.1.1 - 3 * (s.1.1 - 2 * b) + 1 :=
    (mem_sigma.1 s.2).imp mem_range.1 mem_range.1
  let p (s : I) := cubicTimes F (s.1.1 - 2 * b) s.1.2 (s.1.1 - 3 * (s.1.1 - 2 * b) - s.1.2)
  have count : 3 * b ^ 2 ≤ #I := calc
    _ = ∑ _j ∈ range b, 3 * b := by simp; ring
    _ ≤ _ := by
      rw [card_sigma, show range (3 * b) = range (b + b + b) by ring_nf, sum_range_add, sum_range_add,
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun j hj => by have := mem_range.1 hj; simp only [card_range]; omega
  have independent : LinearIndependent F p := by
    choose leading isLeading first second using exists_leading_cubicTimes (F := F)
    refine IsLeadingMonomial.linearIndependent (fun _ => isLeading _ _ _) fun s s' same => ?_
    have h₀ := DFunLike.congr_fun same 0
    have h₁ := DFunLike.congr_fun same 1
    simp only [first, second] at h₀ h₁
    have := bounds s
    have := bounds s'
    exact Subtype.ext (Sigma.ext (by omega) (heq_of_eq (by omega)))
  -- They stay independent as functions, because their degrees are less than `q`.
  let f (s : I) : planeMultipliers F r (2 * b) := ⟨fun x => eval x (p s), cubicTimes_mem (by have := bounds s; omega)⟩
  have as_functions : LinearIndependent F f := Fintype.linearIndependent_iff.2 fun c zero => by
    refine Fintype.linearIndependent_iff.1 independent c <|
      eq_zero_of_eval_zero_at_prod_finset _ (fun _ => univ) (fun j => ?_) fun x _ => ?_
    · have degree : totalDegree (∑ s, c s • p s) ≤ r ^ 2 - 1 := totalDegree_finsetSum_le fun s _ =>
        (totalDegree_smul_le ..).trans ((totalDegree_cubicTimes_le ..).trans (by have := bounds s; omega))
      rw [← SquareField.card_eq (F := F)] at degree
      exact ((degreeOf_le_totalDegree ..).trans degree).trans_lt (Nat.sub_lt Fintype.card_pos one_pos)
    · simpa [f, smul_eval] using congrFun (congrArg Subtype.val zero) x
  exact count.trans (Fintype.card_coe I ▸ as_functions.fintype_card_le_finrank)

end DualDistance.Explicit
