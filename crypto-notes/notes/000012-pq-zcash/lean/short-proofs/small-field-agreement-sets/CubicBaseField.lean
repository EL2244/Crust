import PlaceExistence
import KrullPointCount
/-! The cubic lemma for 28 points, with no geometric hypothesis; then over the base field B. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {K ι : Type*} [Field K] [IsAlgClosed K] [Fintype ι]

theorem cubic28 (hι : Fintype.card ι = 28) (φ : K →+* K) (a : ι → Fin 3 → K)
    (ha : ∀ z, Function.Injective (a z)) (hb : ∀ j, Function.Injective fun z => a z j)
    {N0 N1 N2 D : K[X]} {d : ℕ} (f0 : N0.map φ = N1) (f1 : N1.map φ = N2) (f2 : N2.map φ = N0)
    (fD : D.map φ = D) (hD : D.Monic)
    (cop : ∀ y, D.eval y = 0 → N0.eval y = 0 → N1.eval y = 0 → N2.eval y = 0 → False)
    (h : ∀ z, D ∣ Wd (a z 0) (a z 1) (a z 2) N0 N1 N2 ∧
      (Wd (a z 0) (a z 1) (a z 2) N0 N1 N2).natDegree ≤ d + D.natDegree) :
    D.natDegree ≤ 2 ∧ N0.natDegree ≤ d + 2 := by
  obtain ⟨z, p, hp, hz, h3, hc⟩ := generic_point hι a hb
  let E := FractionRing (MvPolynomial (Fin 3) K ⧸ p)
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] E := (IsScalarTower.toAlgHom K _ E).comp (Ideal.Quotient.mkₐ K p)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ p := fun f => (map_eq_zero_iff _
    (IsFractionRing.injective (MvPolynomial (Fin 3) K ⧸ p) E)).trans
    Ideal.Quotient.eq_zero_iff_mem
  clear_value ψ
  let x : Fin 3 → MvPolynomial (Fin 3) K := MvPolynomial.X
  let m : Fin 3 × Fin 3 → MvPolynomial (Fin 3) K := fun k => (x (k.1 + 1) - x (k.1 + 2)) *
    ![x (k.1 + 1) * x (k.1 + 2), -(x (k.1 + 1) + x (k.1 + 2)), 1] k.2
  let q : Fin 3 × Fin 3 → K[X] := fun k => ![N0, N1, N2] k.1 * X ^ (k.2 : ℕ)
  have hm : ∀ k, (m k).totalDegree ≤ 1 + 2 := fun ⟨j, l⟩ => (MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add ((MvPolynomial.totalDegree_sub _ _).trans (by simp [x])) (by
      fin_cases l
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [x])
      · exact (MvPolynomial.totalDegree_neg _).trans_le
          ((MvPolynomial.totalDegree_add _ _).trans (by simp [x]))
      · simp))
  have e1 : Wd (ψ (x 0)) (ψ (x 1)) (ψ (x 2)) N0 N1 N2 = ∑ k, C (ψ (m k)) * (q k).map (algebraMap K E) := by
    simp [Wd, m, q, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
  have e2 : ∀ z, Wd (a z 0) (a z 1) (a z 2) N0 N1 N2 = ∑ k, MvPolynomial.eval (a z) (m k) • q k :=
    fun z => by simp [Wd, m, q, x, Fintype.sum_prod_type, Fin.sum_univ_three, smul_eq_C_mul]; ring
  have tr : ∀ (T : K[X] →ₗ[K] K[X]) i, (∀ z, (T (Wd (a z 0) (a z 1) (a z 2) N0 N1 N2)).coeff i = 0) →
      (∑ k, C (ψ (m k)) * (T (q k)).map (algebraMap K E)).coeff i = 0 := fun T i hT => by
    have := (hψ _).2 (h3 (∑ k, (T (q k)).coeff i • m k) (MvPolynomial.totalDegree_finsetSum_le
      fun k _ => (MvPolynomial.totalDegree_smul_le _ _).trans (hm k)) fun z => by
        simpa only [e2, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul,
          MvPolynomial.smul_eval, mul_comm] using hT z)
    rw [map_sum] at this
    rw [finsetSum_coeff, ← this]
    exact sum_congr rfl fun k _ => by rw [coeff_C_mul, coeff_map, map_smul, Algebra.smul_def, mul_comm]
  have t : ∀ j c, ψ (x j) ≠ algebraMap K E c := fun j c e => hc j c ((hψ _).1 (by
    rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_eq_zero]; exact e))
  have n : ∀ i j, i ≠ j → ψ (x i) ≠ ψ (x j) := fun i j hij e => hij (ha z (by
    simpa [x, sub_eq_zero] using hz ((hψ (x i - x j)).1 (by rw [map_sub, e, sub_self]))))
  refine cubic ⟨t 0, t 1, t 2, n 0 1 (by decide), n 1 2 (by decide), n 2 0 (by decide), f0, f1, f2, fD,
    hD.ne_zero, cop, ?_, ?_, exists_place⟩
  · have := Polynomial.ext (q := 0) fun i => tr ((modByMonicHom D).restrictScalars K) i fun z => by
      simp [(modByMonic_eq_zero_iff_dvd hD).2 (h z).1]
    rw [e1, ← sub_zero (∑ k, _), ← this, ← sum_sub_distrib]
    refine dvd_sum fun k _ => ?_
    rw [← mul_sub, ← Polynomial.map_sub]
    exact (Polynomial.map_dvd _ ⟨q k /ₘ D, sub_eq_of_eq_add' (modByMonic_add_div _ _).symm⟩).mul_left _
  · rw [e1]
    exact natDegree_le_iff_coeff_eq_zero.2 fun i hi => tr LinearMap.id i fun z =>
      coeff_eq_zero_of_natDegree_lt ((h z).2.trans_lt hi)

variable {B : Type*} [Field B] [Algebra B K] (φ : K →ₐ[B] K)

/-- t has exactly three conjugates -/
def Three (t : K) : Prop := φ (φ (φ t)) = t ∧ φ t ≠ t

variable {φ} {t : K}
lemma Three.inj (h : Three φ t) : Function.Injective ![t, φ t, φ (φ t)] := by
  have h1 := φ.injective.ne h.2
  have h2 := φ.injective.ne h1
  have h3 := h.2
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h.1] at h1 h2
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

lemma Three.zero (h : Three φ t) {p : K[X]} (hp : p.natDegree ≤ 2) (h0 : p.eval t = 0)
    (h1 : p.eval (φ t) = 0) (h2 : p.eval (φ (φ t)) = 0) : p = 0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero p h.inj (fun i => by fin_cases i <;> assumption)
    (by simp; omega)

lemma Three.van (h : Three φ t) {c0 c1 c2 : K} (h0 : c0 + t * c1 + t ^ 2 * c2 = 0)
    (h1 : c0 + φ t * c1 + φ t ^ 2 * c2 = 0) (h2 : c0 + φ (φ t) * c1 + φ (φ t) ^ 2 * c2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have := h.zero (p := C c0 + X * C c1 + X ^ 2 * C c2) (by compute_degree)
    (by simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h0)
    (by simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h1)
    (by simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h2)
  exact ⟨by simpa using congrArg (coeff · 0) this, by simpa [coeff_X_pow] using congrArg (coeff · 1) this,
    by simpa [coeff_X, coeff_C] using congrArg (coeff · 2) this⟩

/-- c0 + t c1 + t² c2 -/
noncomputable def Nt (t : K) (c0 c1 c2 : B[X]) : K[X] :=
  c0.map (algebraMap B K) + C t * c1.map (algebraMap B K) + C (t ^ 2) * c2.map (algebraMap B K)

lemma Three.coeff (h : Three φ t) {c0 c1 c2 : B[X]} {i : ℕ} (h0 : (Nt t c0 c1 c2).coeff i = 0) :
    c0.coeff i = 0 ∧ c1.coeff i = 0 ∧ c2.coeff i = 0 := by
  simp only [Nt, coeff_add, coeff_C_mul, coeff_map] at h0
  simpa using h.van h0 (by simpa using congrArg φ h0) (by simpa using congrArg (fun x => φ (φ x)) h0)

/-- **The cubic lemma over B.** p z = [t] and q z = [t²] at ζ z. -/
theorem cubicB (hι : Fintype.card ι = 28) (ht : Three φ t) (ζ : ι → K) (hζ : ∀ z, Three φ (ζ z))
    (hi : Function.Injective ζ) (p q : ι → B[X]) (hp : ∀ z, (p z).natDegree ≤ 2 ∧ aeval (ζ z) (p z) = t)
    (hq : ∀ z, (q z).natDegree ≤ 2 ∧ aeval (ζ z) (q z) = t ^ 2) {c0 c1 c2 D : B[X]} {d : ℕ}
    (hD : D.Monic) (cop : ∀ y : K, aeval y D = 0 → aeval y c1 = 0 → aeval y c2 = 0 → False)
    (h : ∀ z, D ∣ c0 + p z * c1 + q z * c2 ∧ (c0 + p z * c1 + q z * c2).natDegree ≤ d + D.natDegree) :
    D.natDegree ≤ 2 ∧ c0.natDegree ≤ d + 2 ∧ c1.natDegree ≤ d + 2 ∧ c2.natDegree ≤ d + 2 := by
  have mp : ∀ s, (Nt s c0 c1 c2).map (φ : K →+* K) = Nt (φ s) c0 c1 c2 := fun s => by
    simp [Nt, Polynomial.map_map]
  obtain ⟨h1, h2⟩ := cubic28 (d := d) hι φ (fun z => ![ζ z, φ (ζ z), φ (φ (ζ z))]) (fun z => (hζ z).inj)
    (fun j => by
      fin_cases j
      exacts [hi, φ.injective.comp hi, φ.injective.comp (φ.injective.comp hi)])
    (mp t) (mp _) ((mp _).trans (by rw [ht.1])) (D := D.map (algebraMap B K))
    (by simp [Polynomial.map_map]) (hD.map _) (fun y a b c e => by
      simp only [Nt, eval_add, eval_mul, eval_C, eval_map_algebraMap] at a b c e
      exact cop y a (ht.van b c e).2.1 (ht.van b c e).2.2) fun z => by
    have ip : ∀ r : B[X], r.natDegree ≤ 2 → Wd (ζ z) (φ (ζ z)) (φ (φ (ζ z))) (C (aeval (ζ z) r))
        (C (φ (aeval (ζ z) r))) (C (φ (φ (aeval (ζ z) r)))) + C ((ζ z - φ (ζ z)) * (φ (ζ z) - φ (φ (ζ z)))
          * (φ (φ (ζ z)) - ζ z)) * r.map (algebraMap B K) = 0 := fun r hr => by
      refine (hζ z).zero ((natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans
        (natDegree_map_le.trans hr)))) ?_ ?_ ?_
      · simp only [Wd, map_C]; compute_degree
      all_goals simp [Wd, eval_map_algebraMap, aeval_algHom_apply, -map_sub, -map_mul]; ring
    have i0 := ip 1 (by simp); have i1 := ip _ (hp z).1; have i2 := ip _ (hq z).1
    rw [(hp z).2] at i1; rw [(hq z).2] at i2
    have : Wd (ζ z) (φ (ζ z)) (φ (φ (ζ z))) (Nt t c0 c1 c2) (Nt (φ t) c0 c1 c2) (Nt (φ (φ t)) c0 c1 c2) =
        C (-((ζ z - φ (ζ z)) * (φ (ζ z) - φ (φ (ζ z))) * (φ (φ (ζ z)) - ζ z))) *
          (c0 + p z * c1 + q z * c2).map (algebraMap B K) := by
      simp only [Wd, Nt, Algebra.algebraMap_self, Polynomial.map_id, map_one, map_pow, map_neg,
        Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul] at i0 i1 i2 ⊢
      linear_combination c0.map (algebraMap B K) * i0 + c1.map (algebraMap B K) * i1 +
        c2.map (algebraMap B K) * i2
    refine this ▸ ⟨(Polynomial.map_dvd _ (h z).1).mul_left _, (natDegree_C_mul_le _ _).trans ?_⟩
    simpa only [natDegree_map] using (h z).2
  have := fun i (hi : d + 2 < i) => ht.coeff (coeff_eq_zero_of_natDegree_lt (h2.trans_lt hi))
  simp only [natDegree_le_iff_coeff_eq_zero (n := d + 2)]
  exact ⟨by rwa [natDegree_map] at h1, fun i hi => (this i hi).1, fun i hi => (this i hi).2.1,
    fun i hi => (this i hi).2.2⟩
#print axioms cubicB
end ShortAgreementSets
