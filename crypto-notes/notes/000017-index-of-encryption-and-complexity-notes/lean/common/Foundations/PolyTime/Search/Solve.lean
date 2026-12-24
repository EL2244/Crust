import Foundations.PolyTime.Calculus.Algebra
import Foundations.PolyTime.Calculus.Finset

/-! Gaussian elimination gives polynomial-time linear algebra over the two-element field. -/

noncomputable section

namespace Pke.Unif

universe u

section Elimination
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (v : ι → κ → F2) (M : κ → ι → F2)

/-- For the system with columns `v` and right-hand side `b`, the error of the candidate solution given by `M`. -/
private def residual (b : κ → F2) : κ → F2 := fun k => b k - ∑ i, (∑ k', b k' * M k' i) * v i k

/-- The candidate solver after its correction using column `j` with pivot `k`. -/
private def pivot (j : ι) (k : κ) : κ → ι → F2 := fun k' i =>
  M k' i + residual v M (Pi.single k' 1) k * ((Pi.single j 1 : ι → F2) i - ∑ k'', v j k'' * M k'' i)

/-- A single elimination step, which incorporates column `j`. -/
private noncomputable def eliminate [Coded κ] (j : ι) : κ → ι → F2 :=
  ((allOf κ).find? fun k => decide (residual v M (v j) k = 1)).elim M (pivot v M j)

omit [DecidableEq ι] in
private theorem sum_mul_residual_single (b : κ → F2) (k : κ) :
    ∑ k', b k' * residual v M (Pi.single k' 1) k = residual v M b k := by
  simp only [residual, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]

private theorem residual_pivot (j : ι) (k : κ) (b : κ → F2) (l : κ) :
    residual v (pivot v M j k) b l = residual v M b l - residual v M b k * residual v M (v j) l := by
  have coeff (i) : ∑ k', b k' * pivot v M j k k' i =
      ∑ k', b k' * M k' i + residual v M b k * ((Pi.single j 1 : ι → F2) i - ∑ k'', v j k'' * M k'' i) := by
    simp only [pivot, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, sum_mul_residual_single]
  generalize residual v M b k = c at coeff
  simp only [residual, coeff, add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_add_eq_sub_sub]

variable [Coded κ]

private theorem residual_eliminate {j : ι} {b : κ → F2} (h : b = v j ∨ residual v M b = 0) :
    residual v (eliminate v M j) b = 0 := by
  unfold eliminate
  cases found : (allOf κ).find? fun k => decide (residual v M (v j) k = 1) with
  | none =>
    refine h.elim (fun h => funext fun k => (F2.eq_zero_or_one _).resolve_right ?_) id
    simpa [h] using List.find?_eq_none.1 found k (mem_allOf k)
  | some k =>
    have one : residual v M (v j) k = 1 := by simpa using List.find?_some found
    funext l
    rcases h with rfl | h <;> simp [residual_pivot, *]

private theorem residual_foldl (l : List ι) {b : κ → F2} (h : b ∈ l.map v ∨ residual v M b = 0) :
    residual v (l.foldl (fun M => eliminate v M) M) b = 0 := by
  induction l generalizing M with
  | nil => simpa using h
  | cons j l ih =>
    rw [List.map_cons, List.mem_cons, or_right_comm] at h
    exact ih _ (h.symm.imp_right (residual_eliminate v M))

omit [DecidableEq ι] [DecidableEq κ] [Coded κ] in
private theorem residual_of_mem_span (h : ∀ j, residual v M (v j) = 0) {b : κ → F2}
    (hb : b ∈ Submodule.span F2 (Set.range v)) : residual v M b = 0 := by
  funext k
  induction hb using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨j, rfl⟩ := hb
    exact congrFun (h j) k
  | zero => simp [residual]
  | add x y _ _ hx hy =>
    simp only [residual, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.zero_apply] at hx hy ⊢
    rw [add_sub_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [residual, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Pi.zero_apply] at hx ⊢
    rw [← mul_sub, hx, mul_zero]
end Elimination

variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {v : ∀ a, ι a → κ a → F2} {b : ∀ a, κ a → F2}

/-- For fixed columns, a single map solves every solvable system, and it is linear on those systems. -/
theorem PTime.exists_solver (hv : PTime e v) (hκ : Listed e κ) : ∃ M : ∀ a, κ a → ι a → F2, PTime e M ∧
    ∀ a (b : κ a → F2), b ∈ Submodule.span F2 (Set.range (v a)) → b = ∑ i, (∑ k, b k * M a k i) • v a i := by
  classical
  have hι := hv.listed
  refine ⟨fun a => (Unif.allOf (ι a)).foldl (fun M => eliminate (v a) M) fun _ _ => 0, ?_,
    fun a b hb => funext fun k => ?_⟩
  · refine PTime.foldl (by ptime) hι (by ptime) ?_
    unfold eliminate pivot residual
    ptime
  · have := residual_of_mem_span _ _ (fun j => residual_foldl (v a) (fun _ _ => 0) (Unif.allOf (ι a))
      (.inl (List.mem_map_of_mem (mem_allOf j)))) hb
    simpa [residual, sub_eq_zero] using congrFun this k

theorem PTime.exists_solution (hv : PTime e v) (hb : PTime e b) (ex : ∀ a, ∃ c : ι a → F2, b a = ∑ i, c i • v a i) :
    ∃ c : ∀ a, ι a → F2, PTime e c ∧ ∀ a, b a = ∑ i, c a i • v a i := by
  have hι := hv.listed
  have hκ := hb.listed
  obtain ⟨M, hM, solve⟩ := hv.exists_solver hκ
  refine ⟨fun a i => ∑ k, b a k * M a k i, by ptime, fun a => solve a _ ?_⟩
  obtain ⟨c, hc⟩ := ex a
  exact (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨c, hc.symm⟩

@[ptime] theorem PDec.mem_span (hv : PTime e v) (hb : PTime e b) :
    PDec e fun a => b a ∈ Submodule.span F2 (Set.range (v a)) := by
  have hι := hv.listed
  have hκ := hb.listed
  obtain ⟨M, hM, solve⟩ := hv.exists_solver hκ
  refine PDec.congr (p := fun a => b a = ∑ i, (∑ k, b a k * M a k i) • v a i) (by ptime) fun a => ⟨solve a _, ?_⟩
  exact fun h => (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨_, h.symm⟩

omit [∀ a, Fintype (ι a)] in
@[ptime] theorem PDec.mem_span_image [∀ a, Finite (ι a)] {s : ∀ a, Finset (ι a)} (hv : PTime e v) (hs : PTime e s)
    (hb : PTime e b) : PDec e fun a => b a ∈ Submodule.span F2 (v a '' s a) :=
  have := hv.listed
  (PDec.mem_span (v := fun a (i : {i // i ∈ s a}) => v a i.1) (by ptime) hb).congr fun a => by
    rw [Set.image_eq_range]
    rfl

end Pke.Unif
