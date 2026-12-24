import PatternDimensions
/-! Fractions with d_0 = d_1 = (c-1)^2, c = n+1. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {F : Type*} [Field F]

lemma deg_det {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m F[X]) (d : m → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j) : M.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans
    ((natDegree_prod_le _ _).trans (sum_le_sum fun j _ => h _ j))

variable {n : ℕ} {ι : Type*} [Fintype ι] (a : ι → Fin (n + 1) → F)
  (ha : ∀ z, Function.Injective (a z)) (hb : ∀ j, Function.Injective fun z => a z j)
  (hι : n * n < Fintype.card ι)

/-- Lagrange basis at the nodes a z -/
noncomputable def Lg (z : ι) (j : Fin (n + 1)) : F[X] := Lagrange.basis univ (a z) j

include ha in
lemma Lg_deg (z : ι) (j) : (Lg a z j).natDegree ≤ n := by
  rw [Lg, Lagrange.natDegree_basis (ha z).injOn (mem_univ _)]; simp

include ha in
lemma Lg_eval (z : ι) (j l) : (Lg a z j).eval (a z l) = if j = l then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact Lagrange.eval_basis_self (ha z).injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

include ha hb hι in
lemma exists_det (i : ℕ) : ∀ col : Fin i → Fin (n + 1), Function.Injective col →
    ∃ p : Fin i → ι, (Matrix.of fun r s => Lg a (p r) (col s)).det ≠ 0 := by
  induction i with
  | zero => exact fun _ _ => ⟨Fin.elim0, by simp⟩
  | succ i ih =>
    intro col hc
    obtain ⟨p, hp⟩ := ih (col ∘ Fin.succ) (hc.comp (Fin.succ_injective _))
    have hi : i ≤ n := by simpa using Fintype.card_le_of_injective _ hc
    obtain ⟨z, hz⟩ := not_forall.1 fun h => hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (hb (col 0)) h ((deg_det _ (fun _ => n) fun r s => Lg_deg a ha _ _).trans_lt
        (lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right n hi) hι)))
    refine ⟨Fin.cons z p, fun e => hz ?_⟩
    have := congrArg (eval (a z (col 0))) e
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, eval_add, eval_finsetSum,
      sum_eq_zero fun s _ => by simp [Lg_eval a ha, hc.eq_iff, Fin.succ_ne_zero]] at this
    simpa [Lg_eval a ha, Matrix.submatrix] using this

include ha hb hι in
/-- **Fractions** (d_0 = d_1). W j is the j-th conjugate word, g z the fit for the point a z. -/
theorem fraction {k μ : ℕ} (σ : F[X]) (hσ : σ.natDegree ≤ μ) (T : Finset F) (hT : k + n * n * μ ≤ #T)
    (hk : 1 ≤ k) (W : Fin (n + 1) → F → F) (g : ι → F[X]) (hg : ∀ z, (g z).natDegree < k)
    (hfit : ∀ z, ∀ x ∈ T, (g z).eval x = ∑ j, W j x * (Lg a z j).eval (σ.eval x)) :
    ∃ Δ P : F[X], Δ ≠ 0 ∧ Δ.natDegree ≤ n * n ∧ P.natDegree < k + n * n * μ ∧
      (∀ x ∈ T, Δ.eval (σ.eval x) * W 0 x = P.eval x) ∧
      ∀ z, σ - C (a z 0) ∣ C (Δ.eval (a z 0)) * g z - P := by
  obtain ⟨p, hp⟩ := exists_det a ha hb hι (n + 1) id Function.injective_id
  let L : ι → Fin (n + 1) → F[X] := fun z j => if j = 0 then 1 else Lg a z j
  let V : Fin (n + 1) → F → F := fun j x => if j = 0 then W 0 x else W j x - W 0 x
  let d : Fin (n + 1) → ℕ := fun j => if j = 0 then 0 else n
  have hsum : ∀ z, ∑ j, Lg a z j = 1 := fun z => Lagrange.sum_basis (ha z).injOn univ_nonempty
  have hd : ∑ j, d j = n * n := by simp [d, Fin.sum_univ_succ]
  have hL : ∀ z j, (L z j).natDegree ≤ d j := fun z j => by
    simp only [L, d]; split_ifs; exacts [by simp, Lg_deg a ha z j]
  have hLc : ∀ z j, ((L z j).comp σ).natDegree ≤ d j * μ := fun z j =>
    natDegree_comp_le.trans (Nat.mul_le_mul (hL z j) hσ)
  have hV : ∀ z, ∀ x ∈ T, (g z).eval x = ∑ j, (L z j).eval (σ.eval x) * V j x := fun z x hx => by
    have := congrArg (eval (σ.eval x)) (hsum z)
    rw [eval_finsetSum, Fin.sum_univ_succ, eval_one] at this
    rw [hfit z x hx, Fin.sum_univ_succ, Fin.sum_univ_succ, ← sub_eq_of_eq_add this.symm]
    simp only [L, V, if_true, Fin.succ_ne_zero, if_false, mul_sub, sum_sub_distrib, mul_sum, eval_one]
    simp only [mul_comm]; ring
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F[X] := Matrix.of fun r s => L (p r) s
  have hM : M.det ≠ 0 := by
    have := Matrix.det_updateCol_sum (Matrix.of fun r s => Lg a (p r) (id s)) 0 (fun _ => 1)
    rw [one_smul] at this
    rw [← this] at hp
    convert hp using 2
    ext r s : 2
    simp [M, L, Matrix.updateCol_apply, hsum]
  let P : Fin (n + 1) → F[X] := fun j => ((M.map (·.comp σ)).updateCol j fun r => g (p r)).det
  have hP : ∀ j, (P j).natDegree + d j * μ ≤ k - 1 + n * n * μ := fun j => by
    have h1 := deg_det ((M.map (·.comp σ)).updateCol j fun r => g (p r))
      (Function.update (fun s => d s * μ) j (k - 1)) fun r s => by
        rw [Matrix.updateCol_apply, Function.update_apply]
        split_ifs
        · have := hg (p r); omega
        · exact hLc _ _
    rw [sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase] at h1
    have h2 := add_sum_erase univ (fun s => d s * μ) (mem_univ j)
    rw [← sum_mul univ d μ, hd] at h2
    simp only [P]; omega
  have hC : ∀ x ∈ T, ∀ j, M.det.eval (σ.eval x) * V j x = (P j).eval x := fun x hx j => by
    let A := M.map (eval (σ.eval x))
    have h1 : M.det.eval (σ.eval x) = A.det := by
      rw [← coe_evalRingHom, RingHom.map_det]; rfl
    have h2 : (P j).eval x = A.cramer (A.mulVec fun s => V s x) j := by
      rw [← coe_evalRingHom, RingHom.map_det, Matrix.cramer_apply]
      congr 1
      ext r s
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, coe_evalRingHom]
      split_ifs
      · exact hV _ x hx
      · simp [A, eval_comp]
    rw [h1, h2, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have hΔ : M.det.natDegree ≤ n * n := hd ▸ deg_det M d fun r s => hL _ _
  refine ⟨M.det, P 0, hM, hΔ, by have := hP 0; omega, fun x hx => by simpa [V] using hC x hx 0,
    fun z => ?_⟩
  have hE : M.det.comp σ * g z - ∑ j, (L z j).comp σ * P j = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T (fun x hx => ?_)
      (lt_of_le_of_lt (b := k - 1 + n * n * μ) ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (by omega))
    · simp only [eval_sub, eval_mul, eval_comp, eval_finsetSum, ← hC x hx, hV z x hx, mul_sum]
      rw [sub_eq_zero]; exact sum_congr rfl fun j _ => by ring
    · have := (natDegree_comp_le (p := M.det) (q := σ)).trans (Nat.mul_le_mul hΔ hσ)
      have := hg z
      exact natDegree_mul_le.trans (by omega)
    · exact natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans
        (by have := hP j; have := hLc z j; omega)
  have hq : ∀ q : F[X], σ - C (a z 0) ∣ q.comp σ - C (q.eval (a z 0)) := fun q => by
    simpa using map_dvd (compRingHom σ) (X_sub_C_dvd_sub_C_eval (p := q) (a := a z 0))
  have : C (M.det.eval (a z 0)) * g z - P 0 = ∑ j : Fin n, (L z j.succ).comp σ * P j.succ -
      (M.det.comp σ - C (M.det.eval (a z 0))) * g z := by
    rw [Fin.sum_univ_succ] at hE
    have h0 : (L z 0).comp σ = 1 := by simp [L]
    rw [h0] at hE
    linear_combination hE
  rw [this]
  refine dvd_sub (dvd_sum fun j _ => Dvd.dvd.mul_right ?_ _) ((hq _).mul_right _)
  simpa [L, Lg_eval a ha, Fin.succ_ne_zero] using hq (L z j.succ)
#print axioms fraction
end ShortAgreementSets
