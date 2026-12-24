import RowLevels.InnerLevelDefs
import PolyMultipliers.FractionSubstitution
/-! Conjugates and traces on coefficients. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
lemma pow_hom {F : Type} [Field F] {q : ℕ} (f : F →+* F) (hf : ∀ a, f a = a ^ q) (i : ℕ) (a : F) : (f ^ i) a = a ^ q ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hf, ih, pow_succ, pow_mul]

lemma fix {E F : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F] (a : F) :
    a ^ Fintype.card E ^ finrank E F = a := by
  rw [← Module.card_eq_pow_finrank, FiniteField.pow_card]

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

noncomputable def cj (B : Type) [Field B] [Algebra B F] [Fintype B] (i : ℕ) : F →ₐ[B] F :=
  FiniteField.frobeniusAlgHom B F ^ i
lemma cj_eq (i : ℕ) (a : F) : cj B i a = conj B i a := by
  rw [cj, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]; rfl
lemma conj_conj {i : ℕ} (h : i ≤ finrank B F) (a : F) : conj B (finrank B F - i) (conj B i a) = a := by
  rw [conj, conj, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h, fix]
lemma rank_pos : 0 < finrank B F :=
  have : Module.Finite B F := Module.Finite.of_finite
  finrank_pos

lemma tr_sum (a : F) :
    algebraMap B F (Algebra.trace B F a) = ∑ i ∈ range (finrank B F), conj B (finrank B F - i) a := by
  have h : cj B 1 (algebraMap B F (Algebra.trace B F a)) = _ := AlgHom.commutes _ _
  rw [← h, FiniteField.algebraMap_trace_eq_sum_pow, map_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [cj_eq, conj, conj, Nat.card_eq_fintype_card, ← pow_mul, ← pow_add]
  congr 2; omega

lemma conj_inj {ζ : F} (h : IsGenerator B ζ) : Set.InjOn (fun i => conj B i ζ) (range (finrank B F)) := by
  intro i hi j hj e
  have : Module.Finite B F := Module.Finite.of_finite
  have h2 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite B ζ)
  rw [show IntermediateField.adjoin B {ζ} = ⊤ from h] at h2
  have : cj (F := F) B i = cj B j := AlgHom.ext_of_adjoin_eq_top h2.symm (by
    rintro _ rfl; simpa only [cj_eq] using e)
  exact congrArg Fin.val ((FiniteField.bijective_frobeniusAlgHom_pow B F).1
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) this)

lemma mz_eq {ζ : F} (h : IsGenerator B ζ) : mz B ζ = (minpoly B ζ).map (algebraMap B F) := by
  have : Module.Finite B F := Module.Finite.of_finite
  refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
    ((minpoly.monic (IsIntegral.of_finite B ζ)).map _) ?_ ?_).symm
  · refine Finset.prod_dvd_of_coprime (fun i hi j hj e => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne fun h' => e (conj_inj h hi hj h')).isUnit) fun i _ => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_map_algebraMap, ← cj_eq, aeval_algHom_apply, minpoly.aeval, map_zero]
  · rw [natDegree_map, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simpa using minpoly.natDegree_le ζ

/-- a form applied to each coefficient -/
noncomputable def lx (τ : F →ₗ[B] B) (P : F[X]) : B[X] := P.sum fun n a => monomial n (τ a)
variable (τ : F →ₗ[B] B)
lemma lx_coeff (P : F[X]) (n : ℕ) : (lx τ P).coeff n = τ (P.coeff n) := by
  simp only [lx, Polynomial.sum, finsetSum_coeff, coeff_monomial, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]
lemma lx_add (P Q : F[X]) : lx τ (P + Q) = lx τ P + lx τ Q := by ext; simp [lx_coeff]
lemma lx_sum {ι : Type} (t : Finset ι) (P : ι → F[X]) : lx τ (∑ i ∈ t, P i) = ∑ i ∈ t, lx τ (P i) := by
  ext; simp [lx_coeff, finsetSum_coeff]
lemma lx_mul (g : B[X]) (P : F[X]) : lx τ (g.map (algebraMap B F) * P) = g * lx τ P := by
  ext; simp only [lx_coeff, coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
lemma lx_C (a : F) : lx τ (C a) = C (τ a) := by
  ext n; simp only [lx_coeff, coeff_C]; split_ifs <;> simp
lemma lx_deg {P : F[X]} {n : ℕ} (h : P.degree < n) : (lx τ P).degree < n := by
  rw [degree_lt_iff_coeff_zero] at h ⊢
  intro m hm; rw [lx_coeff, h m hm, map_zero]
lemma lx_comp (s : B[X]) (P : F[X]) : lx τ (P.comp (s.map (algebraMap B F))) = aeval s (lx τ P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, lx_add, lx_add, hp, hq, map_add]
  | monomial n a =>
    rw [monomial_comp, ← Polynomial.map_pow, mul_comm, lx_mul, ← C_mul_X_pow_eq_monomial, mul_comm (C a),
      ← Polynomial.map_X (algebraMap B F), ← Polynomial.map_pow, lx_mul, lx_C, map_mul, map_pow, aeval_X, aeval_C]
    rfl
lemma lx_eval (P : F[X]) (x : B) : (lx τ P).eval x = τ (P.eval (algebraMap B F x)) := by
  rw [eval_eq_sum (p := P)]
  simp only [lx, Polynomial.sum, eval_finsetSum, eval_monomial, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← map_pow, mul_comm (P.coeff n), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
lemma lx_basis {A : Type} [Fintype A] (θ : Basis A B F) (P : F[X]) :
    ∑ a, (lx (θ.coord a) P).map (algebraMap B F) * C (θ a) = P := by
  ext n
  simp only [finsetSum_coeff, coeff_mul_C, coeff_map, lx_coeff, ← Algebra.smul_def, Basis.coord_apply,
    Basis.sum_repr]

lemma trX_eq (P : F[X]) : trX B P = lx (Algebra.trace B F) P := rfl
/-- the value of a trace at a point of F -/
lemma trX_at (χ : F) (P : F[X]) : aeval χ (trX B P) =
    ∑ i ∈ range (finrank B F), conj B (finrank B F - i) (P.eval (conj B i χ)) := by
  simp only [trX, eval_eq_sum (p := P), Polynomial.sum, map_sum, aeval_monomial, tr_sum, ← cj_eq (finrank B F - _),
    map_mul, map_pow, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun n _ => ?_
  rw [cj_eq _ (conj _ _ _), conj_conj (mem_range.1 hi).le]

lemma trX_split {A : Type} [Fintype A] (θ : Basis A B F) (Λ f : F[X]) :
    trX B (Λ * f) = ∑ a, trX B (C (θ a) * Λ) * lx (θ.coord a) f := by
  conv_lhs => rw [← lx_basis θ f, mul_sum, trX_eq, lx_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, lx_mul, mul_comm, mul_comm Λ]; rfl

/-- the Lagrange polynomial of ζ among its conjugates -/
noncomputable def Lz (B : Type) [Field B] [Algebra B F] [Fintype B] (ζ : F) : F[X] :=
  C ((mz B ζ /ₘ (X - C ζ)).eval ζ)⁻¹ * (mz B ζ /ₘ (X - C ζ))
lemma mhat (ζ : F) : mz B ζ /ₘ (X - C ζ) = ∏ i ∈ (range (finrank B F)).erase 0, (X - C (conj B i ζ)) := by
  rw [mz, ← mul_prod_erase _ _ (mem_range.2 rank_pos), show conj B 0 ζ = ζ by simp [conj],
    mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
lemma Lz_deg (a ζ : F) : (C a * Lz B ζ).degree < finrank B F := by
  have := rank_pos (B := B) (F := F)
  refine (deg_lt_iff _ _).2 (.inr ((natDegree_C_mul_le _ _).trans_lt ((natDegree_C_mul_le _ _).trans_lt ?_)))
  rw [mhat, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [this]
lemma Lz_at {ζ : F} (h : IsGenerator B ζ) (a : F) : aeval ζ (trX B (C a * Lz B ζ)) = a := by
  have h0 : conj B 0 ζ = ζ := by simp [conj]
  have hp := mem_range.2 (rank_pos (B := B) (F := F))
  rw [trX_at, sum_eq_single_of_mem 0 hp fun i hi h1 => ?_]
  · rw [h0, Lz, eval_mul, eval_mul, eval_C, eval_C, inv_mul_cancel₀, mul_one, Nat.sub_zero, conj, fix]
    rw [mhat, eval_prod, prod_ne_zero_iff]
    intro i hi
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => (mem_erase.1 hi).1 (conj_inj h (mem_erase.1 hi).2 hp (e.symm.trans h0.symm))
  · rw [Lz, eval_mul, eval_mul, mhat, eval_prod (x := conj B i ζ),
      prod_eq_zero (f := fun j => eval (conj B i ζ) (X - C (conj B j ζ))) (mem_erase.2 ⟨h1, hi⟩) (by simp), mul_zero, mul_zero, ← cj_eq, map_zero]

/-- Z ↦ (Tr θ_a Z) -/
noncomputable def zmap {c e : ℕ} (θ : Basis (Fin c) B F) (Z : Fin e → F) (a : Fin c) (i : Fin e) : B :=
  Algebra.trace B F (θ a * Z i)
lemma zmap_bij {c e : ℕ} (θ : Basis (Fin c) B F) : Function.Bijective (zmap (e := e) θ) := by
  have : Module.Finite B F := Module.Finite.of_finite
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun Z Z' h => funext fun i => θ.traceDual.ext_elem fun a => ?_, ?_⟩
  · simpa [zmap, mul_comm] using congrFun (congrFun h a) i
  · simp [Module.card_fintype θ, ← pow_mul, mul_comm]
lemma trX_poly {c e : ℕ} (θ : Basis (Fin c) B F) (Z : Fin e → F) (a : Fin c) :
    trX B (C (θ a) * poly Z) = poly (zmap θ Z a) := by
  rw [poly, poly, mul_sum, trX_eq, lx_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← C_mul, mul_comm, ← Polynomial.map_X (algebraMap B F), ← Polynomial.map_pow, lx_mul, lx_C,
    mul_comm]; rfl

lemma psi_eq (l : Lvl B F) {c : ℕ} (θ : Basis (Fin c) B F) {ζ : F} (h : IsGenerator B ζ) (Z : Fin l.e → F) :
    lateMult (fun a => aeval l.σ.sg (trX B (C (θ a) * Lz B ζ))) (aeval l.σ.sg (minpoly B ζ)) (zmap θ Z) =
      fun a => trX B (C (θ a) * l.Lam ζ Z) := by
  funext a
  rw [lateMult, Lvl.Lam, mul_add, trX_eq (_ + _), lx_add, trX_eq, ← lx_comp, mul_comp, C_comp, ← trX_poly,
    trX_eq, ← lx_mul, ← comp_eq_aeval, map_comp, ← mz_eq h, mul_left_comm]
  rfl
end BlockRowFolds.BlockRowProofs
