import Shared.LinearAlgebra.Rank

/-!
# The monomials are linearly independent

Over a field with `Q²` elements, `(z + s) ^ c * (z ^ Q) ^ d` is a monic polynomial in `z` of degree `c + Q d`. For
digits `c, d < Q` these degrees are distinct and less than `Q²`. So small exponents already give `Q²` independent
functions of `z`, whatever the shift `s`. Independence is then carried over to products in several variables.
-/

namespace HyperbolicNonsofic

open Finset Polynomial

variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Over a field with `q` elements, polynomials of degrees `0, 1, …, q - 1` are independent as functions. -/
theorem linearIndependent_eval [Fintype F] (p : Sequence F) {q : ℕ} (card : Fintype.card F = q) :
    LinearIndependent F fun (n : Fin q) t => (p n).eval t := by
  refine (p.linearIndependent.comp _ Fin.val_injective).map (f := LinearMap.pi leval)
    (Submodule.disjoint_def.2 fun f combination zero => ?_)
  have low : f ∈ degreeLT F q := Submodule.span_le.2 (by simp [Set.range_subset_iff, mem_degreeLT]) combination
  exact eq_zero_of_degree_lt_of_eval_finset_eq_zero univ (by simpa [mem_degreeLT, card] using low)
    fun t _ => congrFun zero t

/-- Products of independent functions of `a` with functions of `(a, b)` that are independent for each fixed `a`. -/
theorem linearIndependent_mul_of_fibres {A B : Type} {f : ι → A → F} {h : A → κ → B → F} (hf : LinearIndependent F f)
    (hh : ∀ a, LinearIndependent F (h a)) :
    LinearIndependent F fun (j : ι × κ) (p : A × B) => f j.1 p.1 * h p.1 j.2 p.2 := by
  simp only [Fintype.linearIndependent_iff] at hf hh ⊢
  rintro c hc ⟨j, k⟩
  refine hf (fun j => c (j, k)) (funext fun a => ?_) j
  have := hh a (fun k => ∑ j, c (j, k) * f j a) <| funext fun b => by
    simpa [Fintype.sum_prod_type_right, sum_mul, mul_assoc] using congrFun hc (a, b)
  simpa using this k

/-- Products of independent functions, one in each variable. -/
theorem linearIndependent_prod_of_forall [DecidableEq ι] {B : Type} [Fintype B] {f : ι → κ → B → F}
    (hf : ∀ l, LinearIndependent F (f l)) :
    LinearIndependent F fun (j : ι → κ) (z : ι → B) => ∏ l, f l (j l) (z l) := by
  classical
  have criterion {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n F) :
      LinearIndependent F A.row ↔ ∃ R : Matrix n m F, A * R = 1 :=
    Matrix.rank_eq_card_height_iff_linearIndependent.symm.trans Matrix.rank_eq_card_height_iff_exists_right_inverse
  choose R hR using fun l => (criterion (.of (f l))).1 (hf l)
  refine (criterion (.of fun (j : ι → κ) (z : ι → B) => ∏ l, f l (j l) (z l))).2
    ⟨.of fun z k => ∏ l, R l (z l) (k l), Matrix.ext fun j k => ?_⟩
  calc _ = ∏ l, (Matrix.of (f l) * R l) (j l) (k l) := by simp [Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]
    _ = _ := by simp [hR, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- The exponents of a monomial in one main variable and the extra variables `ι`. -/
abbrev Exponents (q Q : ℕ) (ι : Type) := Fin q × (ι → Fin Q)

/-- The value of that monomial. -/
def Exponents.eval {q Q : ℕ} {R : Type} [CommRing R] (e : Exponents q Q ι) (x : R) (z : ι → R) : R :=
  x ^ e.1.val * ∏ l, z l ^ (e.2 l).val

/-- The products of a monomial in `x` and the `z l + shift x y l` with a monomial in `y` and the `z l ^ Q` are linearly
independent functions of `x`, `y` and `z`. -/
theorem linearIndependent_monomials [Fintype F] [DecidableEq ι] {q Q : ℕ} (card : Fintype.card F = q) (hq : q = Q * Q)
    (shift : F → F → ι → F) :
    LinearIndependent F fun (e : Exponents q Q ι × Exponents q Q ι) (((x, y), z) : (F × F) × (ι → F)) =>
      e.1.eval x (z + shift x y) * e.2.eval y (z ^ Q) := by
  have powers : LinearIndependent F fun (a : Fin q) (t : F) => t ^ a.val := by
    simpa using linearIndependent_eval ⟨(X ^ ·), degree_X_pow⟩ card
  have digits (s : F) : LinearIndependent F fun (e : Fin Q × Fin Q) t => (t + s) ^ e.2.val * (t ^ Q) ^ e.1.val := by
    let p : Sequence F := ⟨fun n => (X + C s) ^ (n % Q) * (X ^ Q) ^ (n / Q), fun n => by
      simpa using congrArg (Nat.cast (R := WithBot ℕ)) (Nat.mod_add_div' n Q)⟩
    rw [← linearIndependent_equiv finProdFinEquiv.symm]
    simpa [p, Function.comp_def] using linearIndependent_eval p (card.trans hq)
  have all := linearIndependent_mul_of_fibres (linearIndependent_mul_of_fibres powers fun _ => powers)
    fun p => linearIndependent_prod_of_forall fun l => digits (shift p.1 p.2 l)
  convert all.comp (fun e : Exponents q Q ι × Exponents q Q ι => ((e.1.1, e.2.1), fun l => (e.2.2 l, e.1.2 l)))
    (fun e e' h => by simp only [Prod.ext_iff, funext_iff] at h ⊢; grind) using 1
  ext e ⟨⟨x, y⟩, z⟩
  simp only [Exponents.eval, Function.comp, prod_mul_distrib, Pi.add_apply, Pi.pow_apply]
  ring

end HyperbolicNonsofic
