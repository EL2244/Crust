import ConstantDepthEncryption.Security.Hessenberg
import ConstantDepthEncryption.Security.Prover

/-!
# A product level removes a product

The coefficients of a polynomial fill the upper triangle of a Hessenberg matrix, and its value is the determinant. The prover
sends the randomized encoding of a product, whose entries are affine in the factors.
-/

noncomputable section

namespace ConstantDepthEncryption

open Polynomial Finset

variable {F V : Type} [Field F] {h : ℕ}

/-- The places on and above the diagonal of a matrix with `H = h + 1` rows. -/
abbrev Triangle (h : ℕ) : Type := {p : Fin (h + 1) × Fin (h + 1) // p.1 ≤ p.2}

/-- The number of the coefficient that goes to a place. -/
def Triangle.index : Triangle h ≃ Fin (Fintype.card (Triangle h)) := Fintype.equivFin _

variable (h) in
/-- The Hessenberg matrix of a polynomial. -/
def matrixOf (g : F[X]) : Matrix (Fin (h + 1)) (Fin (h + 1)) F :=
  .of fun i j => if le : i ≤ j then g.coeff (Triangle.index ⟨(i, j), le⟩) else if i.val = j.val + 1 then -1 else 0

theorem isHessenberg_matrixOf (g : F[X]) : IsHessenberg (matrixOf h g) := fun _ _ _ => dite_eq_right (by omega)

theorem matrixOf_triangle (g : F[X]) (p : Triangle h) : matrixOf h g p.1.1 p.1.2 = g.coeff (Triangle.index p) := dite_eq_left p.2

variable (F h) in
/-- At a product level, the polynomials of degree below `H (H + 1) / 2` are admissible. The value of one is the determinant of
its matrix. -/
def productRule : Rule F where
  length := Fintype.card (Triangle h)
  val g := (matrixOf h g).det
  unit := X ^ (Triangle.index ⟨(0, Fin.last h), Fin.zero_le _⟩).val
  unit_admissible := mem_degreeLT_of_natDegree_lt (by simp)
  val_add g a := by
    rw [← (isHessenberg_matrixOf g).det_add_corner]
    congr 1 with i j
    by_cases le : i ≤ j
    · simp [matrixOf, le, Matrix.single_apply, Fin.val_inj, eq_comm]
    · have : ¬(0 = i ∧ Fin.last h = j) := fun corner => le (corner.1 ▸ Fin.zero_le j)
      simp [matrixOf, le, this]

/-- The admissible polynomials of the value `a` are the Hessenberg matrices of the determinant `a`. -/
theorem exists_equiv_hessenberg (a : F) :
    ∃ e : Hessenberg h a ≃ (productRule F h).Mask, ∀ N, matrixOf h ((productRule F h).poly a (e N)) = N := by
  let r := productRule F h
  let f (τ : r.Mask) : Hessenberg h a := ⟨matrixOf h (r.poly a τ), isHessenberg_matrixOf _, r.val_poly a τ⟩
  have injective : f.Injective := fun τ τ' eq => by
    refine (r.poly_inj.1 (Subtype.ext_iff.1 ((degreeLTEquiv F _).injective
      (a₁ := ⟨_, r.poly_admissible a τ⟩) (a₂ := ⟨_, r.poly_admissible a τ'⟩) (funext fun k => ?_)))).2
    obtain ⟨p, rfl⟩ := Triangle.index.surjective k
    exact (matrixOf_triangle _ p).symm.trans ((congrArg (·.1 p.1.1 p.1.2) eq).trans (matrixOf_triangle _ p))
  have surjective : f.Surjective := fun ⟨N, hN, det⟩ => by
    obtain ⟨g, coefficients⟩ := (degreeLTEquiv F _).surjective fun k => N (Triangle.index.symm k).1.1 (Triangle.index.symm k).1.2
    have eq : matrixOf h g.1 = N := by
      ext i j
      by_cases le : i ≤ j
      · simpa [matrixOf, le] using congrFun coefficients (Triangle.index ⟨(i, j), le⟩)
      · rw [hN i j (by omega), isHessenberg_matrixOf _ i j (by omega)]
    have value : r.val g = a := (congrArg Matrix.det eq).trans det
    exact ⟨r.maskOf g g.2, Subtype.ext ((congrArg (matrixOf h) (value ▸ r.poly_maskOf g g.2)).trans eq)⟩
  let e := Equiv.ofBijective f ⟨injective, surjective⟩
  exact ⟨e.symm, fun N => congrArg Subtype.val (e.apply_symm_apply N)⟩

/-- The value of a child is a linear combination of the entries of the matrix. -/
theorem eval_eq_sum_triangle {g : F[X]} (admissible : g ∈ degreeLT F (Fintype.card (Triangle h))) (x : F) :
    g.eval x = ∑ p : Triangle h, x ^ (Triangle.index p).val * matrixOf h g p.1.1 p.1.2 := by
  rw [eval_eq_sum_of_mem_degreeLT admissible, ← Triangle.index.sum_comp]
  simp only [matrixOf_triangle, mul_comm]

/-- A constant plus a single product becomes, at each child, an affine function of the factors. -/
theorem product_level [Fintype F] {W : Submodule F (V → F)} (one : 1 ∈ W) {a : V → F} (ha : a ∈ sumsOfProducts (h + 1) W 0) :
    Reduces [productRule F h] a W := by
  obtain ⟨β, u, factors, value⟩ := ha
  have const (c : F) : (fun _ => c) ∈ W := by simpa [Pi.smul_def] using W.smul_mem c one
  have combination {ι : Type} [Fintype ι] (c : ι → F) {f : ι → V → F} (mem : ∀ i, f i ∈ W) :
      (fun v => ∑ i, c i * f i v) ∈ W := by
    simpa [Finset.sum_fn] using W.sum_mem (t := univ) fun i _ => W.smul_mem (c i) (mem i)
  let N v : Hessenberg h (a v) := ⟨chain (u default · v) β, isHessenberg_chain _ _, by
    rw [det_chain, value, Fintype.sum_subsingleton _ default]⟩
  have entries i j : (fun v => (N v).1 i j) ∈ W := by
    refine W.add_mem (x := fun v => if i = j then u default i v else _) ?_ (const _)
    by_cases diagonal : i = j <;> simp only [diagonal, ite_true, ite_false]
    exacts [factors _ _, const _]
  choose mask matrix_eq using fun v => exists_equiv_hessenberg (h := h) (a v)
  refine ⟨law fun U v => mask v (scramble U (N v)), fun v => ?_, fun _ mem x => ?_⟩
  · exact (law_comp (law_scramble (N v)) (mask v)).trans (law_bijective (mask v).bijective)
  · obtain ⟨U, rfl⟩ := mem_support_law.1 mem
    simp only [Reduces, eval_eq_sum_triangle ((productRule F h).poly_admissible _ _), matrix_eq, scramble, Matrix.mul_apply,
      mul_comm _ (U.2.1 _ _)]
    exact combination _ fun p => combination _ fun j => combination _ fun i => entries i j

end ConstantDepthEncryption
