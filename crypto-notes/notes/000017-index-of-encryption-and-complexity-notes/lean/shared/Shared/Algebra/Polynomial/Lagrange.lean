import Shared.Algebra.Polynomial.Roots

/-! The polynomials of degree less than `n` form a space of dimension `n`, and exactly one of them takes given values at
`n` distinct points. These are supplements to Mathlib's `Polynomial.degreeLT` and `Lagrange.interpolate`. -/

noncomputable section

open Finset Polynomial

namespace Polynomial

section Semiring
variable {R : Type*} [Semiring R] {n m : ℕ} {p : R[X]}

theorem mem_degreeLT_iff_coeff : p ∈ degreeLT R n ↔ ∀ k, n ≤ k → p.coeff k = 0 :=
  mem_degreeLT.trans (degree_lt_iff_coeff_zero p n)

theorem mem_degreeLT_succ : p ∈ degreeLT R (n + 1) ↔ p.natDegree ≤ n :=
  mem_degreeLT_iff_coeff.trans natDegree_le_iff_coeff_eq_zero.symm

theorem mem_degreeLT_of_natDegree_lt (h : p.natDegree < n) : p ∈ degreeLT R n :=
  mem_degreeLT_iff_coeff.2 fun _ hk => coeff_eq_zero_of_natDegree_lt (h.trans_le hk)

theorem natDegree_lt_of_mem_degreeLT (h : p ∈ degreeLT R n) (hp : p ≠ 0) : p.natDegree < n :=
  (natDegree_lt_iff_degree_lt hp).2 (mem_degreeLT.1 h)

theorem coeff_sum_fin_monomial (c : Fin n → R) (k : ℕ) :
    (∑ i : Fin n, monomial i (c i)).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [sum_eq_single (⟨k, h⟩ : Fin n) (fun i _ hi => ite_eq_right fun e => hi (Fin.ext e)) (by simp), ite_eq_left rfl]
  · exact sum_eq_zero fun i _ => ite_eq_right (by omega)

@[simp] theorem degreeLTEquiv_apply (p : degreeLT R n) (i : Fin n) : degreeLTEquiv R n p i = p.1.coeff i := rfl

theorem degreeLTEquiv_symm_apply (c : Fin n → R) : ((degreeLTEquiv R n).symm c : R[X]) = ∑ i : Fin n, monomial i (c i) := rfl

theorem eval_degreeLTEquiv_symm (c : Fin n → R) (x : R) :
    ((degreeLTEquiv R n).symm c : R[X]).eval x = ∑ i : Fin n, c i * x ^ (i : ℕ) := by
  simp only [degreeLTEquiv_symm_apply, eval_finsetSum, eval_monomial]

theorem eval_eq_sum_of_mem_degreeLT (hp : p ∈ degreeLT R n) (x : R) : p.eval x = ∑ i : Fin n, p.coeff i * x ^ (i : ℕ) :=
  eval_eq_sum_degreeLTEquiv hp x

instance [Fintype R] : Fintype (degreeLT R n) := Fintype.ofEquiv _ (degreeLTEquiv R n).symm.toEquiv

@[simp] theorem card_degreeLT [Fintype R] : Fintype.card (degreeLT R n) = Fintype.card R ^ n := by
  rw [Fintype.card_congr (degreeLTEquiv R n).toEquiv, Fintype.card_fun, Fintype.card_fin]

end Semiring

@[simp] theorem finrank_degreeLT (F : Type*) [Field F] (n : ℕ) : Module.finrank F (degreeLT F n) = n := by
  rw [(degreeLTEquiv F n).finrank_eq, Module.finrank_fin_fun]

end Polynomial

namespace Lagrange

variable {ι : Type*} {s : Finset ι} {i j : ι}

theorem nodal_dvd {R : Type*} [CommRing R] {v : ι → R} [IsDomain R] {f : R[X]} (hv : Set.InjOn v s)
    (h : ∀ i ∈ s, f.eval (v i) = 0) : nodal s v ∣ f := by
  classical
  rw [nodal, ← prod_image (f := fun a => X - C a) hv]
  exact prod_X_sub_C_dvd_of_eval_eq_zero (forall_mem_image.2 h)

variable {F : Type*} [Field F] [DecidableEq ι] {v : ι → F} {f : F[X]}

theorem eval_basis (x : F) : (Lagrange.basis s v i).eval x = ∏ j ∈ s.erase i, (x - v j) / (v i - v j) := by
  simp only [Lagrange.basis, basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X, div_eq_inv_mul]

theorem basis_eq_C_mul_nodal : Lagrange.basis s v i = C (∏ j ∈ s.erase i, (v i - v j))⁻¹ * nodal (s.erase i) v := by
  simp only [Lagrange.basis, basisDivisor, prod_mul_distrib, nodal, ← prod_inv_distrib, map_prod]

theorem prod_sub_ne_zero (hv : Set.InjOn v s) (hi : i ∈ s) : ∏ j ∈ s.erase i, (v i - v j) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hj => sub_ne_zero.2 fun e => ne_of_mem_erase hj (hv (mem_of_mem_erase hj) hi e.symm)

theorem eval_interpolate (r : ι → F) (x : F) :
    (interpolate s v r).eval x = ∑ i ∈ s, r i * ∏ j ∈ s.erase i, (x - v j) / (v i - v j) := by
  simp only [interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_basis]

theorem interpolate_mem_degreeLT (r : ι → F) : interpolate s v r ∈ degreeLT F #s :=
  Submodule.sum_mem _ fun i hi => mem_degreeLT_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by
    rw [basis_eq_C_mul_nodal]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_nodal.trans_lt (card_erase_lt_of_mem hi))))

theorem natDegree_interpolate_le (r : ι → F) : (interpolate s v r).natDegree ≤ #s - 1 :=
  mem_degreeLT_succ.1 (degreeLT_mono (by omega) (interpolate_mem_degreeLT r))

/-- Lagrange's formula for a value of a polynomial in terms of its values at the nodes. -/
theorem eval_eq_sum (hv : Set.InjOn v s) (hf : f.degree < #s) (x : F) :
    f.eval x = ∑ i ∈ s, f.eval (v i) * ∏ j ∈ s.erase i, (x - v j) / (v i - v j) :=
  (congrArg (eval x) (eq_interpolate hv hf)).trans (eval_interpolate _ x)

/-- Each coefficient of a polynomial is a fixed linear combination of its values at the nodes. -/
theorem coeff_eq_sum_basis (hv : Set.InjOn v s) (hf : f.degree < #s) (k : ℕ) :
    f.coeff k = ∑ i ∈ s, f.eval (v i) * (Lagrange.basis s v i).coeff k :=
  (congrArg (coeff · k) (eq_interpolate hv hf)).trans (by simp only [interpolate_apply, finsetSum_coeff, coeff_C_mul])

end Lagrange

namespace Polynomial

variable {F ι : Type*} [Field F]

/-- Any values at `n` distinct points are taken by a polynomial of degree less than `n`. -/
theorem exists_mem_degreeLT_eval_eq {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) (r : ι → F) :
    ∃ p ∈ degreeLT F #s, ∀ i ∈ s, p.eval (v i) = r i := by
  classical
  exact ⟨_, Lagrange.interpolate_mem_degreeLT r, fun i => Lagrange.eval_interpolate_at_node r hv⟩

/-- A polynomial of degree less than `n` is the list of its values at `n` distinct points. -/
def degreeLTEvalEquiv [Fintype ι] {v : ι → F} (hv : Function.Injective v) : degreeLT F (Fintype.card ι) ≃ₗ[F] (ι → F) :=
  .ofBijective (LinearMap.pi fun i => (leval (v i)).comp (Submodule.subtype _))
    ⟨fun p q h => Subtype.ext (eq_of_degrees_lt_of_eval_index_eq univ hv.injOn (mem_degreeLT.1 p.2) (mem_degreeLT.1 q.2)
      fun i _ => congrFun h i),
    fun r => let ⟨p, hp, h⟩ := exists_mem_degreeLT_eval_eq (s := univ) hv.injOn r
      ⟨⟨p, hp⟩, _root_.funext fun i => h i (mem_univ i)⟩⟩

@[simp] theorem degreeLTEvalEquiv_apply [Fintype ι] {v : ι → F} (hv : Function.Injective v)
    (p : degreeLT F (Fintype.card ι)) (i : ι) : degreeLTEvalEquiv hv p i = p.1.eval (v i) := rfl

/-- Every function on the field with `q` elements is a polynomial of degree less than `q`. -/
theorem exists_eval_eq_of_finite [Fintype F] (f : F → F) : ∃ p : F[X], p.natDegree < Fintype.card F ∧ ∀ x, p.eval x = f x := by
  classical
  exact ⟨Lagrange.interpolate univ id f, (Lagrange.natDegree_interpolate_le f).trans_lt (Nat.sub_lt Fintype.card_pos one_pos),
    fun x => Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) (mem_univ x)⟩

end Polynomial
