import RandomizedEncodings.Labels.Definitions
import Shared.Algebra.MvPolynomial.Lines
import Shared.Algebra.Fields.Basic

/-! # Reed–Muller codes (Lemma 8.2)

A homogeneous polynomial of degree `|F| - 1` has the same sum on all lines in a given direction, and up to sign that sum
is its value at the direction. So its values fall into groups that each add up to a given value. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset MvPolynomial

/-- Symbols represent `v` if many disjoint groups of them each add up to `v`. -/
theorem Represents.of_groups {Y Ω σ G : Type} [Fintype Ω] [Fintype σ] [Fintype G] {q : Ω → Y → F2} {r : ℕ} {v : Y → F2}
    {g : σ × G → Ω} (hg : Function.Injective g) (hcard : Fintype.card Ω ≤ r * Fintype.card σ)
    (h : ∀ i y, ∑ z, q (g (i, z)) y = v y) : Represents q r v := by
  classical
  let e := (Fintype.equivFin σ).symm
  let B : Matrix (Fin (Fintype.card σ)) Ω F2 := .of fun i ω => ∑ z, if g (e i, z) = ω then 1 else 0
  refine ⟨_, B.transpose, B, hcard, fun y => ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, B, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, hg.eq_iff, Prod.mk.injEq, e.injective.eq_iff]
  by_cases hij : i = j
  · simp [hij, h]
  · simp [hij, Ne.symm hij]

namespace Junk

variable {F n : Type} [Field F]

/-- The lines in the direction `x` partition the space. Each meets the hyperplane `w l = 0` once, if `x l ≠ 0`. -/
def parallelLines {x : n → F} {l : n} (hl : x l ≠ 0) : {w : n → F // w l = 0} × F ≃ (n → F) where
  toFun p := p.1.val + p.2 • x
  invFun w := (⟨w - (w l / x l) • x, by simp [hl]⟩, w l / x l)
  left_inv := fun ⟨⟨w, hw⟩, z⟩ => by simp [hw, hl]
  right_inv w := by simp

/-- On a line, the top coefficient of a homogeneous polynomial is its value at the direction. -/
theorem coeff_restrictLine {P : MvPolynomial n F} {d : ℕ} (hP : P.IsHomogeneous d) (w x : n → F) :
    (restrictLine w x P).coeff d = eval x P := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hP hQ => simp [hP, hQ]
  | monomial e c he =>
    have top := Polynomial.coeff_prod_of_natDegree_le (e.support.sigma fun i => range (e i))
      (fun p => .C (w p.1) + .X * .C (x p.1)) 1 fun _ _ => by compute_degree
    simpa [restrictLine, aeval_monomial, eval_monomial, ← he, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      prod_sigma] using congrArg (c * ·) top

/-- The sum over a finite field kills all powers below `|F| - 1`, and so leaves only the top coefficient. -/
theorem sum_eval_line [Fintype F] {P : MvPolynomial n F} (hP : P.IsHomogeneous (Fintype.card F - 1)) (w x : n → F) :
    ∑ z : F, eval (w + z • x) P = -eval x P := by
  have degree := (natDegree_restrictLine_le w x P).trans hP.totalDegree_le
  simp only [← eval_restrictLine, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le degree)]
  rw [sum_comm, sum_range_succ, sum_eq_zero, ← mul_sum, FiniteField.sum_pow, coeff_restrictLine hP]
  · simp [Nat.sub_ne_zero_of_lt Fintype.one_lt_card]
  · intro i hi
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one (h := mem_range.1 hi), mul_zero]

end Junk

variable {F n : Type} [Field F] [Fintype F]

/-- **Lemma 8.2.** Let the symbols be the bits `χ γ` of the values of a homogeneous polynomial of degree `|F| - 1`. The
family represents each of its symbols at a nonzero point. -/
theorem reedMuller_represents {Y Γ : Type} [Fintype Γ] [Fintype n] [DecidableEq n] (P : Y → MvPolynomial n F)
    (hP : ∀ y, (P y).IsHomogeneous (Fintype.card F - 1)) (χ : Γ → F →+ F2) (γ : Γ) {x : n → F} (hx : x ≠ 0) :
    Represents (fun (ω : Γ × (n → F)) y => χ ω.1 (eval ω.2 (P y))) (Fintype.card Γ * Fintype.card F)
      fun y => χ γ (eval x (P y)) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := Function.ne_iff.1 hx
  refine .of_groups (g := fun p => (γ, Junk.parallelLines hl p))
    (fun _ _ h => (Junk.parallelLines hl).injective (congrArg Prod.snd h)) ?_ fun w y => ?_
  · rw [Fintype.card_prod, ← Fintype.card_congr (Junk.parallelLines hl), Fintype.card_prod]
    exact le_of_eq (by ring)
  · change ∑ z : F, χ γ (eval (w.val + z • x) (P y)) = _
    rw [← map_sum, Junk.sum_eval_line (hP y), map_neg, CharTwo.neg_eq]

end RandomizedEncodings
