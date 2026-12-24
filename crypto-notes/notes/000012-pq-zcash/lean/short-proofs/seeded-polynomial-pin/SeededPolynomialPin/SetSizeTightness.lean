import SeededPolynomialPin.SeededPolynomialPin
/-! Tightness of the set-size bound (three_points_tight); algebraic steps of the opening soundness between the pin and the gadget. -/
namespace SeededPinCounts
open Polynomial Finset

/-- The three-point lemma (Lemma 2) fails at |S| = k+3r-1 for every field, every k, r ≥ 1 and every S avoiding 0. -/
theorem three_points_tight {E ι : Type*} [Field E] {pt : ι → E} (hpt : Function.Injective pt)
    {k r : ℕ} (hr : 1 ≤ r) {S : Finset ι} (hS : #S + 1 = k + 3 * r) (h0 : ∀ x ∈ S, pt x ≠ 0) :
    ∃ U : Fin 2 → ι → E,
      (∀ a : Fin 2 → E, ∃ D P, Sol pt k r S (fun x => ∑ i, a i * U i x) D P) ∧
      ¬ ∃ D, ∀ i, ∃ P, Sol pt k r S (U i) D P := by
  classical
  set Z : E[X] := Lagrange.nodal S pt with hZ
  have hZd : Z.natDegree = #S := Lagrange.natDegree_nodal
  have hm : (X ^ r : E[X]).Monic := monic_X_pow r
  set P2 := Z %ₘ X ^ r with hP2
  set g := (Z /ₘ X ^ r) %ₘ X ^ r with hg
  set P1 := (Z /ₘ X ^ r) /ₘ X ^ r with hP1
  have e : Z = P2 + X ^ r * (g + X ^ r * P1) := by
    rw [hP2, hg, hP1, modByMonic_add_div, modByMonic_add_div]
  have hle : ((r : ℕ) : WithBot ℕ) ≤ (k + r : ℕ) := by exact_mod_cast Nat.le_add_left r k
  have d2 : P2.degree < (k + r : ℕ) :=
    lt_of_lt_of_le (by simpa using degree_modByMonic_lt Z hm) hle
  have dg : g.degree < (k + r : ℕ) :=
    lt_of_lt_of_le (by simpa using degree_modByMonic_lt (Z /ₘ X ^ r) hm) hle
  have n1 : P1.natDegree + 1 = k + r := by
    rw [hP1, natDegree_divByMonic _ hm, natDegree_divByMonic _ hm, natDegree_X_pow, hZd]; omega
  have d1 : P1.degree < (k + r : ℕ) := (deg_lt_iff _ _).2 (Or.inr (by omega))
  have ev : ∀ x ∈ S, P2.eval (pt x) + pt x ^ r * (g.eval (pt x) + pt x ^ r * P1.eval (pt x)) = 0 := by
    intro x hx
    have : Z.eval (pt x) = 0 := Lagrange.eval_nodal_at_node hx
    rw [e] at this; simpa using this
  have hZ0 : Z.eval 0 ≠ 0 := Lagrange.eval_nodal_not_at_node fun i hi => (h0 i hi).symm
  have s1 : Sol pt k r S (fun x => P1.eval (pt x)) 1 P1 := ⟨one_ne_zero, by simp, d1, by simp⟩
  have s2 : Sol pt k r S (fun x => P2.eval (pt x) / pt x ^ r) (X ^ r) P2 :=
    ⟨hm.ne_zero, by simp, d2, fun x hx => by have := h0 x hx; simp; field_simp⟩
  refine ⟨![fun x => P1.eval (pt x), fun x => P2.eval (pt x) / pt x ^ r], fun a => ?_, ?_⟩
  · by_cases ha : a 1 = 0
    · exact ⟨1, C (a 0) * P1, one_ne_zero, by simp, deg_mul_lt (d := 0) (by simp) d1 le_rfl,
        by simp [ha]⟩
    · refine ⟨C (a 1) * X ^ r + C (a 0), C (a 0 * a 0) * P1 + C (a 1 * a 1) * P2 - C (a 0 * a 1) * g,
        fun h => ha ?_, ?_, ?_, fun x hx => ?_⟩
      · have := congrArg (fun p => p.coeff r) h
        simpa [coeff_C, show r ≠ 0 by omega] using this
      · rw [natDegree_add_C]; exact natDegree_C_mul_X_pow_le _ _
      · exact deg_sub_lt (deg_add_lt (deg_mul_lt (natDegree_C _).le d1 le_rfl)
          (deg_mul_lt (natDegree_C _).le d2 le_rfl)) (deg_mul_lt (natDegree_C _).le dg le_rfl)
      · have := h0 x hx
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_sub,
          eval_mul, eval_C, eval_pow, eval_X]
        field_simp
        linear_combination (a 0 * a 1) * ev x hx
  · rintro ⟨D, hD⟩
    obtain ⟨Q1, q1⟩ := hD 0
    obtain ⟨Q2, q2⟩ := hD 1
    have c1 := Sol.cross hpt q1 s1 (by omega)
    have c2 := Sol.cross hpt q2 s2 (by omega)
    have hP10 : P1 ≠ 0 := by
      intro h
      have h3 : (P2 + X ^ r * (g + X ^ r * P1)).degree < ((r + r : ℕ) : WithBot ℕ) := by
        rw [h, mul_zero, add_zero]
        refine deg_add_lt (lt_of_lt_of_le (b := ((r : ℕ) : WithBot ℕ)) (by simpa using degree_modByMonic_lt Z hm)
          (by exact_mod_cast Nat.le_add_left r r)) (deg_mul_lt (d := r) (n := r) (by simp)
          (by simpa using degree_modByMonic_lt (Z /ₘ X ^ r) hm) le_rfl)
      rw [← e, deg_lt_iff] at h3
      rcases h3 with h3 | h3
      · exact hZ0 (by simp [h3])
      · omega
    have hD0 : D.natDegree = 0 := by
      have h3 := q1.2.2.1
      rw [one_mul] at c1
      rw [← c1, deg_lt_iff, natDegree_mul q1.1 hP10] at h3
      rcases h3 with h3 | h3
      · exact absurd h3 (mul_ne_zero q1.1 hP10)
      · omega
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hD0
    have hc : c ≠ 0 := fun h => q1.1 (by simp [h])
    have h4 := congrArg (eval 0) c2
    apply hZ0
    rw [e]
    simpa [hc, show r ≠ 0 by omega] using h4

section OpeningAlgebra
variable {B F : Type*} [Field B] [Field F] [Algebra B F]

/-- numerators N with N/D a polynomial of degree < k -/
def PolyK (D : F[X]) (k : ℕ) : Submodule F F[X] where
  carrier := {N | ∃ q : F[X], q.degree < (k : ℕ) ∧ N = D * q}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, deg_add_lt hP hQ, by ring⟩
  smul_mem' := by
    rintro c _ ⟨P, hP, rfl⟩
    exact ⟨C c * P, deg_mul_lt (d := 0) (by simp) hP le_rfl, by rw [smul_eq_C_mul]; ring⟩

lemma desc_mul (f : F →ₗ[B] B) (D : B[X]) (q : F[X]) :
    desc f (D.map (algebraMap B F) * q) = D * desc f q := by
  ext n
  simp only [desc_coeff, coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Components over B are independent over B(X): if ∑ θ_a N_a / D is a polynomial of degree < k
over F with θ B-independent, then every N_a / D is one over B. (A single row is θ = (1).) -/
theorem comp_poly {α : Type*} [Fintype α] {θ : α → F} (hθ : LinearIndependent B θ) (D : B[X]) (k : ℕ)
    (N : α → B[X]) (h : ∑ a, θ a • (N a).map (algebraMap B F) ∈ PolyK (D.map (algebraMap B F)) k)
    (a : α) : N a ∈ PolyK D k := by
  classical
  obtain ⟨q, hq, e⟩ := h
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination B θ)
    (LinearMap.ker_eq_bot.2 hθ)
  let f : F →ₗ[B] B := (Finsupp.lapply a).comp L
  have hf : ∀ b, f (θ b) = if b = a then 1 else 0 := by
    intro b
    have := LinearMap.congr_fun hL (Finsupp.single b 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at this
    simp [f, this, Finsupp.single_apply]
  refine ⟨desc f q, lt_of_le_of_lt (desc_deg f q) hq, ?_⟩
  rw [← desc_mul, ← e]
  ext n
  simp only [desc_coeff, finsetSum_coeff, coeff_smul, coeff_map, smul_eq_mul, map_sum,
    mul_comm (θ _), ← Algebra.smul_def, map_smul, hf]
  simp

variable [Fintype F]
open Classical in
/-- At b: if one of f_r, p, m is outside the subspace, G = f_r + b p + b² m is inside for ≤ 2 b -/
theorem mask_fold {M : Type*} [AddCommGroup M] [Module F M] (H : Submodule F M) (f p m : M)
    (h : f ∉ H ∨ p ∉ H ∨ m ∉ H) : #{b : F | f + b • p + b ^ 2 • m ∈ H} ≤ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → F, ∑ i, c i • ![f, p, m] i ∉ H := by
    rcases h with h | h | h
    · exact ⟨![1, 0, 0], by simpa [Fin.sum_univ_three] using h⟩
    · exact ⟨![0, 1, 0], by simpa [Fin.sum_univ_three] using h⟩
    · exact ⟨![0, 0, 1], by simpa [Fin.sum_univ_three] using h⟩
  have := mom_bad (RingHom.id F) ![f, p, m] H c hc
  simp only [mom, Fin.sum_univ_three] at this
  simp at this
  omega

open Classical in
/-- Row round: fold with Lagrange weights on R distinct nodes; a vector with a class outside H
folds into H for ≤ R-1 challenges (take M = ι → F[X], H = product of PolyK, for a whole round). -/
theorem row_fold {M : Type*} [AddCommGroup M] [Module F M] (H : Submodule F M) {R : ℕ}
    {node : Fin R → F} (hn : Function.Injective node) (v : Fin R → M) (h : ∃ i, v i ∉ H) :
    #{s : F | ∑ i, (Lagrange.basis univ node i).eval s • v i ∈ H} + 1 ≤ R := by
  obtain ⟨i0, hi0⟩ := h
  have key : ∀ s : F, mom (RingHom.id F)
      (fun j : Fin R => ∑ i, (Lagrange.basis univ node i).coeff j • v i) s
      = ∑ i, (Lagrange.basis univ node i).eval s • v i := by
    intro s
    simp only [mom, RingHom.id_apply, Finset.smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hd : (Lagrange.basis univ node i).natDegree < R := by
      rw [Lagrange.natDegree_basis hn.injOn (mem_univ i)]
      have := i.2; simp; omega
    rw [← Finset.sum_smul, eval_eq_sum_range' hd, Finset.sum_range]
    congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
  have := mom_bad (RingHom.id F) (fun j : Fin R => ∑ i, (Lagrange.basis univ node i).coeff j • v i)
    H (fun j => node i0 ^ (j : ℕ)) (by
      have := key (node i0)
      simp only [mom, RingHom.id_apply] at this
      rw [this, Finset.sum_eq_single i0, Lagrange.eval_basis_self hn.injOn (mem_univ _), one_smul]
      · exact hi0
      · intro j _ hj; rw [Lagrange.eval_basis_of_ne hj (mem_univ _), zero_smul]
      · simp)
  simpa only [key] using this

open Classical in
/-- soundness of the merge at b: a false claim a'(f)+l(p)=c survives the merge at b except for ≤ 3 values,
whatever e1, e2, e3 the prover sent. -/
theorem merge_b_sound {M : Type*} [AddCommGroup M] [Module F M] (a l : M →ₗ[F] F) (f p m : M)
    (c e1 e2 e3 : F) (h : a f + l p ≠ c) :
    #{b : F | b ≠ 0 ∧ (a + b⁻¹ • l) (f + b • p + b ^ 2 • m) = c + b * e1 + e2 / b + b ^ 2 * e3} ≤ 3 := by
  have := mom_bad (RingHom.id F) ![l f - e2, a f + l p - c, a p + l m - e1, a m - e3]
    (⊥ : Submodule F F) ![0, 1, 0, 0] (by simpa [Fin.sum_univ_four, sub_eq_zero] using h)
  refine le_trans (card_le_card fun b hb => ?_) (Nat.le_of_succ_le_succ this)
  obtain ⟨hb, e⟩ := (mem_filter.1 hb).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul] at e
  field_simp at e
  simp [mom, Fin.sum_univ_four]
  linear_combination e

open Classical in
/-- merge rule α, α², ..: a nonzero error vector misses any fixed shift except for ≤ n values -/
theorem merge_shift {n : ℕ} (err : Fin n → F) (h : ∃ i, err i ≠ 0) (shift : F) :
    #{α : F | ∑ i : Fin n, α ^ ((i : ℕ) + 1) * err i = shift} ≤ n := by
  obtain ⟨i, hi⟩ := h
  have := mom_bad (RingHom.id F) (Fin.cons (-shift) err : Fin (n + 1) → F)
    (⊥ : Submodule F F) (Pi.single i.succ 1) (by simpa [Pi.single_apply] using hi)
  refine le_trans (card_le_card fun b hb => ?_) (Nat.le_of_succ_le_succ this)
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  simp [mom, Fin.sum_univ_succ, (mem_filter.1 hb).2]
end OpeningAlgebra

#print axioms three_points_tight
#print axioms comp_poly
#print axioms mask_fold
#print axioms row_fold
#print axioms merge_b_sound
#print axioms merge_shift
end SeededPinCounts
