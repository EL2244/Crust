import Foundations.Circuit.Boolean
import Foundations.Extra

/-! # Gaussian elimination by a circuit

Lemma 12.3. From a vectors of length c over F₂, a circuit with at most (a + c + 1)^5 gates computes one matrix M that
writes every vector of their span as a combination of them (`exists_solver`). The circuit starts from M = 0 and makes
one correction for each pair of a vector and a position. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (v : ι → κ → F2) (M : κ → ι → F2)

/-- The error that remains when b is written as a combination of the vectors v, with the coefficients bM. -/
private def residual (b : κ → F2) (k : κ) : F2 := b k - ∑ i, (∑ k', b k' * M k' i) * v i k

/-- One step of the elimination: M is corrected with the vector `p.1` at the position `p.2`. -/
private def pivot (p : ι × κ) (k' : κ) (i : ι) : F2 :=
  M k' i + ((if k' = p.2 then 1 else 0) + ∑ i', M k' i' * v i' p.2) *
    ((if i = p.1 then 1 else 0) + ∑ k, v p.1 k * M k i)

/-- The step subtracts from each residual the residual of the vector `p.1`, times the entry at the position `p.2`. -/
private theorem residual_pivot (p : ι × κ) (b : κ → F2) (l : κ) :
    residual v (pivot v M p) b l = residual v M b l - residual v M b p.2 * residual v M (v p.1) l := by
  have single : ∑ k', b k' * ((if k' = p.2 then 1 else 0) + ∑ i', M k' i' * v i' p.2) = residual v M b p.2 := by
    simp only [residual, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul, mul_assoc, CharTwo.sub_eq_add]
    rw [Finset.sum_comm]
  have coeff (i) : ∑ k', b k' * pivot v M p k' i =
      ∑ k', b k' * M k' i + residual v M b p.2 * ((if i = p.1 then 1 else 0) + ∑ k, v p.1 k * M k i) := by
    rw [← single, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [pivot, mul_add, mul_assoc]
  generalize residual v M b p.2 = c at coeff
  simp only [residual, coeff, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, CharTwo.sub_eq_add, add_assoc]

/-- A residual that is zero stays zero. -/
private theorem residual_foldl (l : List (ι × κ)) {b : κ → F2} (h : residual v M b = 0) :
    residual v (l.foldl (pivot v) M) b = 0 := by
  induction l generalizing M with
  | nil => exact h
  | cons p l ih => exact ih _ (funext fun k => by simp [residual_pivot, h])

/-- The steps for one vector, at all positions where its residual may be nonzero, make that residual zero. -/
private theorem residual_column (j : ι) (l : List κ) (h : ∀ k ∉ l, residual v M (v j) k = 0) :
    residual v ((l.map (Prod.mk j)).foldl (pivot v) M) (v j) = 0 := by
  induction l generalizing M with
  | nil => exact funext fun k => h k (by simp)
  | cons k l ih =>
    refine ih _ fun k' hk' => ?_
    rw [residual_pivot]
    by_cases e : k' = k
    · subst e
      rcases F2.eq_zero_or_one (residual v M (v j) k') with e | e <;> simp [e]
    · simp [h k' (by simp [e, hk'])]

/-- After the steps for a list of vectors, each of them has residual zero. -/
private theorem residual_product (l : List ι) {j : ι} (h : j ∈ l) :
    residual v ((l ×ˢ Finset.univ.toList).foldl (pivot v) M) (v j) = 0 := by
  induction l generalizing M with
  | nil => simp at h
  | cons i l ih =>
    rw [List.product_cons, List.foldl_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact residual_foldl _ _ _ (residual_column _ _ _ _ fun k hk => by simp at hk)
    · exact ih _ h

/-- The size of the circuit for one step. -/
private theorem hasCirc_pivot (p : ι × κ) : HasCirc (fun q : (ι → κ → F2) × (κ → ι → F2) => pivot q.1 q.2 p)
    (Fintype.card κ * (Fintype.card ι * (2 * Fintype.card ι + 2 * Fintype.card κ + 4))) := by
  refine HasCirc.pi_const fun k' => HasCirc.pi_const fun i => ?_
  have M (k i) : IsProj fun q : (ι → κ → F2) × (κ → ι → F2) => q.2 k i := by fun_prop
  have v (i k) : IsProj fun q : (ι → κ → F2) × (κ → ι → F2) => q.1 i k := by fun_prop
  have c (b : F2) : HasCirc (fun _ : (ι → κ → F2) × (κ → ι → F2) => b) 0 := (IsProj.const b).hasCirc
  exact (((M k' i).hasCirc (s := 0)).add (((c _).add (HasCirc.sum Finset.univ fun i' _ =>
    (M k' i').op (· * ·) (v i' p.2))).mul ((c _).add (HasCirc.sum Finset.univ fun k _ =>
      (v p.1 k).op (· * ·) (M k i))))).mono (by simp; omega)

omit [DecidableEq ι] [DecidableEq κ] in
variable (ι κ) in
/-- Lemma 12.3: a circuit of polynomial size computes, from the vectors v, a matrix that gives the coefficients of every
vector b in their span. -/
theorem exists_solver : ∃ M : (ι → κ → F2) → κ → ι → F2,
    HasCirc M ((Fintype.card ι + Fintype.card κ + 1) ^ 5) ∧
      ∀ v b, b ∈ Submodule.span F2 (Set.range v) → b = ∑ i, (∑ k, b k * M v k i) • v i := by
  classical
  -- The sizes of the steps add up.
  have fold (l : List (ι × κ)) {M : (ι → κ → F2) → κ → ι → F2} {t : ℕ} (h : HasCirc M t) :
      HasCirc (fun v => l.foldl (pivot v) (M v)) (t + l.length *
        (Fintype.card κ * (Fintype.card ι * (2 * Fintype.card ι + 2 * Fintype.card κ + 4)))) := by
    induction l generalizing M t with
    | nil => simpa using h
    | cons p l ih => exact (ih (h.share (hasCirc_pivot p))).mono (by rw [List.length_cons, add_mul l.length 1]; omega)
  refine ⟨fun v => (Finset.univ.toList ×ˢ Finset.univ.toList).foldl (pivot v) 0,
    (fold _ ((IsProj.const 0).hasCirc (s := 0))).mono ?_, fun v b hb => ?_⟩
  -- There are ac steps, of ac(2a + 2c + 4) gates each.
  · rw [List.length_product, Finset.length_toList, Finset.length_toList, Finset.card_univ, Finset.card_univ]
    generalize Fintype.card ι = a
    generalize Fintype.card κ = c
    have h : 4 * (a * c) ≤ (a + c + 1) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - c)]
    have := Nat.mul_le_mul (Nat.mul_le_mul h h) (show 2 * a + 2 * c + 4 ≤ 16 * (a + c + 1) by omega)
    nlinarith
  -- In the end each of the given vectors has residual zero, and by linearity so has their span.
  · beta_reduce
    generalize hM : (Finset.univ.toList ×ˢ Finset.univ.toList).foldl (pivot v) 0 = M
    have col (j : ι) : residual v M (v j) = 0 := hM ▸ residual_product v 0 _ (by simp)
    induction hb using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨j, rfl⟩ := hb
      exact funext fun k => by simpa [residual, sub_eq_zero, Finset.sum_apply] using congrFun (col j) k
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
      rw [← hx, ← hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_smul, ← Finset.smul_sum]
      rw [← hx]

end Pke.Keys.W
