import SeededPolynomialPin.OpeningHalfInteractive
/-! Completeness of the row rounds and of the challenge b (Theorem 3), and hints (Lemma 7). -/
open Polynomial Finset EvaluationGadget
set_option linter.unusedSectionVars false
namespace OneTreeOpening
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma lw_deg {ν : ℕ → F} {R : ℕ} (hν : Function.Injective fun i : Fin R => ν i) (c : Fin R → F) :
    (∑ i, C (c i) * lw ν R i).natDegree ≤ R - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (by
    classical
    rw [lw, Lagrange.natDegree_basis hν.injOn (mem_univ i)]; simp)

lemma lw_eval {ν : ℕ → F} {R : ℕ} (hν : Function.Injective fun i : Fin R => ν i) (i i' : Fin R) :
    (lw ν R i).eval (ν i') = if i = i' then 1 else 0 := by
  classical
  split_ifs with e
  · subst e; exact Lagrange.eval_basis_self hν.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (v := fun i : Fin R => ν i) e (mem_univ i')

/-- completeness of a padded row round -/
theorem complete_row {J : Type*} [Fintype J] {k R : ℕ} (D Np Nm : F[X])
    (ν : ℕ → F) (hν : Function.Injective fun i : Fin R => ν i)
    (N : Fin R × J → F[X]) (a : Fin R × J → ℕ → F) (l : ℕ → F) (c : F)
    (h : Alive k D Np Nm N a l c) (pad : ℕ → F[X])
    (hpad : ∀ d, (pad d).natDegree ≤ 2 * (R - 1) ∧ ∑ i : Fin R, (pad d).eval (ν i) = l d) :
    ∃ s : F[X], s.natDegree ≤ 2 * (R - 1) ∧ ∑ i : Fin R, s.eval (ν i) = c ∧ ∀ ρ, Alive k D Np Nm
      (fun t => ∑ i, C ((lw ν R i).eval ρ) * N (i, t))
      (fun t d => ∑ i, (lw ν R i).eval ρ * a (i, t) d) (fun d => (pad d).eval ρ) (s.eval ρ) := by
  obtain ⟨p, hp, e, hm, g, hg, hy⟩ := h
  refine ⟨(∑ t, ∑ d ∈ range k, (∑ i, C (a (i, t) d) * lw ν R i) * ∑ i, C ((g (i, t)).coeff d) * lw ν R i)
    + ∑ d ∈ range k, C (p.coeff d) * pad d, ?_, ?_, fun ρ => ⟨p, hp, e, hm,
      fun t => ∑ i, C ((lw ν R i).eval ρ) * g (i, t), fun t => ⟨?_, ?_⟩, ?_⟩⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_sum_le_of_forall_le _ _ fun d _ =>
      (natDegree_C_mul_le _ _).trans (hpad d).1))
    refine natDegree_sum_le_of_forall_le _ _ fun t _ =>
      natDegree_sum_le_of_forall_le _ _ fun d _ => natDegree_mul_le.trans ?_
    have h1 := lw_deg hν fun i => a (i, t) d
    have h2 := lw_deg hν fun i => (g (i, t)).coeff d
    omega
  · have h1 : ∑ i : Fin R, (∑ d ∈ range k, C (p.coeff d) * pad d).eval (ν i) = ip k l p := by
      simp only [eval_finsetSum, eval_mul, eval_C]
      rw [sum_comm]
      simp only [← Finset.mul_sum, fun d => (hpad d).2]
      simp only [ip, mul_comm]
    simp only [eval_add, sum_add_distrib, h1]
    rw [← eq_sub_iff_add_eq, ← hy, Fintype.sum_prod_type]
    simp [eval_finsetSum, lw_eval hν, ip]
  · rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [C_mul']
    exact Submodule.smul_mem _ _ (mem_degreeLT.2 (hg _).1)
  · simp only [Finset.mul_sum, fun t => (hg t).2]
    exact sum_congr rfl fun i _ => by ring
  · simp [eval_finsetSum, ip, mul_comm]

/-- completeness of the merge at b -/
theorem complete_b (k : ℕ) (a l : ℕ → F) (f p m : F[X]) {b : F} (hb : b ≠ 0) :
    ip k (fun d => a d + l d / b) (f + b • p + b ^ 2 • m) = (ip k a f + ip k l p)
      + b * (ip k a p + ip k l m) + ip k l f / b + b ^ 2 * ip k a m := by
  simp only [ip, Finset.mul_sum, Finset.sum_div, ← sum_add_distrib, coeff_add, coeff_smul, smul_eq_mul]
  exact sum_congr rfl fun d _ => by field_simp; ring

/-- For a generator ζ any hinted decomposition computes π_x -/
theorem hint_unique (pb : PowerBasis B F) (mu : ℕ) (x : B) (v : F) (c : Fin pb.dim → B)
    (h : ∑ a, c a • pb.gen ^ (a : ℕ) = v) : ∑ a, c a * x ^ ((a : ℕ) * mu) = piX pb mu x v := by
  rw [← h]
  simp only [map_sum, map_smul, ← pb.basis_eq_pow, piX, Module.Basis.constr_basis, smul_eq_mul]

/-- Without a generator: if ζ has degree < n over B and ζ ≠ y = x^mu, hints of length n for v = 0 reach any value -/
theorem hint_free [Module.Finite B F] (z : F) {n : ℕ} (hz : (minpoly B z).natDegree < n) (y : B)
    (hy : algebraMap B F y ≠ z) (tgt : B) :
    ∃ c : B[X], c.natDegree < n ∧ aeval z c = 0 ∧ c.eval y = tgt := by
  have h0 : (minpoly B z).eval y ≠ 0 := fun h =>
    hy (minpoly.root (Algebra.IsIntegral.isIntegral z) h)
  refine ⟨C (tgt / (minpoly B z).eval y) * minpoly B z,
    lt_of_le_of_lt (natDegree_C_mul_le _ _) hz, by simp, by simp [h0]⟩
end OneTreeOpening
#print axioms OneTreeOpening.complete_row
#print axioms OneTreeOpening.complete_b
#print axioms OneTreeOpening.hint_unique
#print axioms OneTreeOpening.hint_free
