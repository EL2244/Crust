import MaskedHiding.Interpolation
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem dual_trace {k K : Type} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K] (φ : K →ₗ[k] k) :
    ∃ μ : K, ∀ x, φ x = Algebra.trace k K (x * μ) := by
  obtain ⟨μ, rfl⟩ := ((Algebra.traceForm k K).toDual (traceForm_nondegenerate k K)).surjective φ
  exact ⟨μ, fun x => by rw [mul_comm]; rfl⟩

variable {K : Type} [Field K] [Finite K] [Algebra (ZMod 2) K]

omit [Finite K] in
theorem char2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

/-- Λ(x) = Σ σ_j a_j x^(2^j) -/
def lam {n : ℕ} (a σ : Fin n → K) : K →ₗ[ZMod 2] K :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun x => ∑ j : Fin n, σ j * a j * x ^ 2 ^ (j : ℕ)
      map_zero' := by simp
      map_add' := fun x y => by
        have := char2 (K := K)
        simp only [add_pow_char_pow, mul_add, sum_add_distrib] }

omit [Finite K] in
theorem lam_apply {n : ℕ} (a σ : Fin n → K) (x : K) :
    lam a σ x = ∑ j : Fin n, σ j * a j * x ^ 2 ^ (j : ℕ) := rfl

def moore {n m : ℕ} (a : Fin n → K) (x : Fin m → K) : (Fin n → K) →+ (Fin m → K) where
  toFun σ i := lam a σ (x i)
  map_zero' := by funext i; simp [lam_apply]
  map_add' σ τ := by funext i; simp [lam_apply, add_mul, sum_add_distrib]

theorem moore_sq {m : ℕ} (a : Fin m → K) (ha : ∀ j, a j ≠ 0) (x : Fin m → K)
    (hx : LinearIndependent (ZMod 2) x) : Function.Surjective (moore a x) := by
  refine Finite.injective_iff_surjective.mp ((injective_iff_map_eq_zero _).mpr fun σ h => ?_)
  let P : Polynomial K := ∑ j : Fin m, Polynomial.monomial (2 ^ (j : ℕ)) (σ j * a j)
  let S := Submodule.span (ZMod 2) (Set.range x)
  have := Fintype.ofFinite S
  have hS : S ≤ LinearMap.ker (lam a σ) := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact congrFun h i)
  have hc : Fintype.card S = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_span_eq_card hx]
    simp
  have P0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := fun s : S => (s : K))
      Subtype.val_injective (fun s => ?_) ?_
    · have : lam a σ s = 0 := hS s.2
      simpa [P, Polynomial.eval_finsetSum, lam_apply] using this
    · rw [hc]
      have : P.natDegree ≤ 2 ^ m - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_monomial_le _).trans
          (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right one_lt_two j.2))
      have : 0 < 2 ^ m := by positivity
      omega
  funext j
  have := congrArg (fun p => p.coeff (2 ^ (j : ℕ))) P0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [sum_eq_single j (fun b _ hb => if_neg fun e => hb (Fin.ext (Nat.pow_right_injective le_rfl e)))
    (by simp)] at this
  simpa [ha j] using this

theorem moore_surj {m l : ℕ} (a : Fin (m + l) → K) (ha : ∀ j, a j ≠ 0) (x : Fin m → K)
    (hx : LinearIndependent (ZMod 2) x) : Function.Surjective (moore a x) := fun y => by
  obtain ⟨σ, rfl⟩ := moore_sq (fun j => a (Fin.castAdd l j)) (fun j => ha _) x hx y
  refine ⟨Fin.append σ 0, funext fun i => ?_⟩
  show lam _ _ _ = lam _ _ _
  simp [lam_apply, Fin.sum_univ_add]

def ringC (r : Ring K) (z : Fin 7 → K) (j : Fin 32) : K :=
  (∏ i, r.2.2 i) ^ 2 ^ (j : ℕ) * ∑ ρ, eqv r.1 ρ ^ 2 ^ (j : ℕ) * eqv z ρ

omit [Finite K] in
theorem ringA_eq (r : Ring K) (σ : Fin 32 → K) (z : Fin 7 → K) (c : Fin 6 → Bool) :
    ringA r σ z c = lam (ringC r z) σ (eqv r.2.1 c) := by
  simp only [ringA, lam_apply, ringC, ringX, mul_sum, sum_mul, mul_pow]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun ρ _ => by ring

theorem one_form (hK : Nat.card K = 2 ^ 128) (r : Ring K) (z : Fin 7 → K) (ha : ∀ j, ringC r z j ≠ 0)
    (h1 : 16 ≤ finrank (ZMod 2) (eqSpan (ZMod 2) r.2.1)) (h2 : 32 ≤ finrank (ZMod 2) (eqSpan (ZMod 2) z))
    (tg : (Fin 7 → Bool) → (Fin 6 → Bool) → ZMod 2) {μ : K} (hμ : μ ≠ 0) :
    ((unif (Fin 32 → K)).Pr fun σ => ∀ ρ c, Algebra.trace (ZMod 2) K (ringA r σ z c * eqv z ρ * μ) = tg ρ c)
      ≤ (1 / 2 ^ 32) ^ 16 := by
  by_cases h0 : ∃ σ, ∀ ρ c, Algebra.trace (ZMod 2) K (ringA r σ z c * eqv z ρ * μ) = tg ρ c
  swap
  · exact (Pr_false _ fun σ h => h0 ⟨σ, h⟩).le.trans (by positivity)
  obtain ⟨σ₀, h0⟩ := h0
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank h1
  have sj := moore_surj (m := 16) (l := 16) (ringC r z) ha _ (hx.map' _ (Submodule.ker_subtype _))
  rw [← Pr_equiv (Equiv.addRight σ₀)]
  refine (Pr_le _ fun δ hδ => ?_).trans ((unif_map_surj _ sj
    fun y => ∀ i, y i * μ ∈ ann (eqSpan (ZMod 2) z)).le.trans ?_)
  · have a : eqSpan (ZMod 2) r.2.1 ≤ (ann (eqSpan (ZMod 2) z)).comap
        (LinearMap.mulRight (ZMod 2) μ ∘ₗ lam (ringC r z) δ) := Submodule.span_le.mpr (by
      rintro _ ⟨c, rfl⟩
      show lam (ringC r z) δ (eqv r.2.1 c) * μ ∈ ann (eqSpan (ZMod 2) z)
      have b : eqSpan (ZMod 2) z ≤ LinearMap.ker (Algebra.trace (ZMod 2) K ∘ₗ
          LinearMap.mulRight (ZMod 2) (lam (ringC r z) δ (eqv r.2.1 c) * μ)) := Submodule.span_le.mpr (by
        rintro _ ⟨ρ, rfl⟩
        show Algebra.trace (ZMod 2) K (eqv z ρ * (lam (ringC r z) δ (eqv r.2.1 c) * μ)) = 0
        have e1 := hδ ρ c
        have e2 : ringA r (δ + σ₀) z c = lam (ringC r z) δ (eqv r.2.1 c) + ringA r σ₀ z c := by
          simp [ringA_eq, lam_apply, add_mul, sum_add_distrib]
        rw [Equiv.coe_addRight] at e1
        simp only [e2, add_mul, map_add, h0 ρ c, add_eq_right] at e1
        rw [← e1]; congr 1; ring)
      exact mem_ann.mpr fun u hu => b hu)
    exact fun i => a (x i).2
  · rw [Pr_all fun (_ : Fin 16) (y : K) => y * μ ∈ ann (eqSpan (ZMod 2) z), prod_const, card_univ,
      Fintype.card_fin]
    refine pow_le_pow_left₀ (Pr_nonneg _ _) ?_ _
    rw [Pr_mul_mem _ hμ, card_sub, finrank_ann, rank2 hK, hK, Nat.card_zmod]
    have : (2 : ℝ) ^ (128 - finrank (ZMod 2) (eqSpan (ZMod 2) z)) ≤ 2 ^ 96 :=
      pow_le_pow_right₀ one_le_two (by omega)
    push_cast
    rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)

omit [Finite K] [Algebra (ZMod 2) K] in
theorem eqv_append {m n : ℕ} (r : Fin m → K) (s : Fin n → K) (b : Fin (m + n) → Bool) :
    eqv (Fin.append r s) b = eqv r (fun i => b (Fin.castAdd n i)) * eqv s fun i => b (Fin.natAdd m i) := by
  simp [eqv, Fin.prod_univ_add]

theorem ring_span_inner (hK : Nat.card K = 2 ^ 128) (r : Ring K) (z : Fin 7 → K) (ha : ∀ j, ringC r z j ≠ 0)
    (h1 : 16 ≤ finrank (ZMod 2) (eqSpan (ZMod 2) r.2.1)) (h2 : 32 ≤ finrank (ZMod 2) (eqSpan (ZMod 2) z))
    (h3 : eqSpan (ZMod 2) (Fin.append r.1 r.2.1) = ⊤) :
    ((unif (Fin 32 → K)).Pr fun σ => ¬ T2 r σ z) ≤ 1 / 2 ^ 256 := by
  have hκ : ∏ i, r.2.2 i ≠ 0 := fun e => ha 0 (by simp [ringC, e])
  have u := Pr_ex (unif (Fin 32 → K)) (fun (μ : K × K) σ => μ.2 ≠ 0 ∧ ∀ ρ c,
    Algebra.trace (ZMod 2) K (ringA r σ z c * eqv z ρ * μ.2)
      = -Algebra.trace (ZMod 2) K (ringX r ρ c * μ.1)) (x := (1 / 2 ^ 32) ^ 16) fun μ => by
    by_cases hμ : μ.2 = 0
    · exact (Pr_false _ fun σ h => h.1 hμ).le.trans (by positivity)
    · exact (Pr_le _ fun σ h => h.2).trans (one_form hK r z ha h1 h2 _ hμ)
  refine (Pr_le _ fun σ hσ => ?_).trans (u.trans (by rw [Nat.card_prod, hK]; norm_num))
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hσ)
  obtain ⟨μ0, e0⟩ := dual_trace (φ ∘ₗ LinearMap.inl (ZMod 2) K K)
  obtain ⟨μ, e1⟩ := dual_trace (φ ∘ₗ LinearMap.inr (ZMod 2) K K)
  have e : ∀ x y, φ (x, y) = Algebra.trace (ZMod 2) K (x * μ0) + Algebra.trace (ZMod 2) K (y * μ) :=
    fun x y => by rw [← e0, ← e1]; simp [← map_add]
  have kill : ∀ ρ c, φ (ringX r ρ c, ringA r σ z c * eqv z ρ) = 0 := fun ρ c =>
    hφ (Submodule.subset_span ⟨(ρ, c), rfl⟩)
  refine ⟨(μ0, μ), fun m0 => φ0 ?_, fun ρ c => eq_neg_of_add_eq_zero_right ((e _ _).symm.trans (kill ρ c))⟩
  have m0 : μ = 0 := m0
  have b : eqSpan (ZMod 2) (Fin.append r.1 r.2.1) ≤ LinearMap.ker (Algebra.trace (ZMod 2) K ∘ₗ
      LinearMap.mulRight (ZMod 2) ((∏ i, r.2.2 i) * μ0)) := Submodule.span_le.mpr (by
    rintro _ ⟨b, rfl⟩
    have := kill (fun i => b (Fin.castAdd 6 i)) fun i => b (Fin.natAdd 7 i)
    rw [e, m0, mul_zero, map_zero, add_zero] at this
    show Algebra.trace (ZMod 2) K (eqv _ b * ((∏ i, r.2.2 i) * μ0)) = 0
    rw [← this, eqv_append, ringX]; congr 1; ring)
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  have : Algebra.trace (ZMod 2) K (x / (∏ i, r.2.2 i) * ((∏ i, r.2.2 i) * μ0)) = 0 :=
    b (h3.ge (Submodule.mem_top (x := x / ∏ i, r.2.2 i)))
  rw [← mul_assoc, div_mul_cancel₀ _ hκ] at this
  simp [e, m0, this]

theorem T2_fail (hK : Nat.card K = 2 ^ 128) :
    ((unif ((Ring K × (Fin 7 → K)) × (Fin 32 → K))).Pr fun c => ¬ T2 c.1.1 c.2 c.1.2)
      ≤ 227 * (Nat.card K : ℝ)⁻¹ + 2.02 / 2 ^ 96 := by
  have a1 : ((unif (Ring K × (Fin 7 → K))).Pr fun c => ∃ i, c.1.2.2 i = 0) ≤ _ :=
    Pr_ex _ _ fun i => ((Pr_fst fun r : Ring K => r.2.2 i = 0).trans
      ((Pr_snd fun r : (Fin 6 → K) × (Fin 3 → K) => r.2 i = 0).trans
      ((Pr_snd fun r : Fin 3 → K => r i = 0).trans ((Pr_coord i fun x : K => x = 0).trans (Pr_eq _))))).le
  have a2 : ((unif (Ring K × (Fin 7 → K))).Pr fun c => ∃ j : Fin 32,
      ∑ ρ, eqv c.1.1 ρ ^ 2 ^ (j : ℕ) * eqv c.2 ρ = 0) ≤ _ :=
    Pr_ex _ _ (x := (7 : ℕ) * (Nat.card K : ℝ)⁻¹) fun j => by
      rw [Pr_prod]
      refine E_le _ fun r => ml_zero 7 (fun ρ => eqv r.1 ρ ^ 2 ^ (j : ℕ)) fun e => ?_
      have h : eqv r.1 (fun i => decide (r.1 i ≠ 0)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ => by by_cases c : r.1 i = 0 <;> simp [c]
      exact pow_ne_zero _ h (congrFun e _)
  have a3 : ((unif (Ring K × (Fin 7 → K))).Pr fun c =>
      finrank (ZMod 2) (eqSpan (ZMod 2) c.1.2.1) < 16) ≤ 1 / 2 ^ 111 :=
    ((Pr_fst fun r : Ring K => finrank (ZMod 2) (eqSpan (ZMod 2) r.2.1) < 16).trans
      ((Pr_snd fun r : (Fin 6 → K) × (Fin 3 → K) => finrank (ZMod 2) (eqSpan (ZMod 2) r.1) < 16).trans
      (Pr_fst fun r : Fin 6 → K => finrank (ZMod 2) (eqSpan (ZMod 2) r) < 16))).le.trans (PS_mono.trans (PS_mono.trans (PS_small hK).2.2.2.1))
  have a4 : ((unif (Ring K × (Fin 7 → K))).Pr fun c =>
      finrank (ZMod 2) (eqSpan (ZMod 2) c.2) < 32) ≤ 1.0001 / 2 ^ 96 :=
    (Pr_snd _).le.trans (PS_mono.trans (PS_mono.trans (PS_small hK).2.2.2.2))
  have a5 : ((unif (Ring K × (Fin 7 → K))).Pr fun c =>
      finrank (ZMod 2) (eqSpan (ZMod 2) (Fin.append c.1.1 c.1.2.1)) < 128) ≤ 1.01 / 2 ^ 96 := by
    refine (Pr_fst fun r : Ring K => finrank (ZMod 2) (eqSpan (ZMod 2) (Fin.append r.1 r.2.1)) < 128).le.trans ?_
    rw [← Pr_equiv (Equiv.prodAssoc _ _ _)]
    refine (Pr_fst fun r : (Fin 7 → K) × (Fin 6 → K) =>
      finrank (ZMod 2) (eqSpan (ZMod 2) (Fin.append r.1 r.2)) < 128).le.trans ?_
    exact (Pr_equiv (Fin.appendEquiv 7 6) fun r : Fin (7 + 6) → K =>
      finrank (ZMod 2) (eqSpan (ZMod 2) r) < 128).le.trans (PS_13 hK)
  have b := (Pr_or _ _ _).trans (add_le_add a1 ((Pr_or _ _ _).trans (add_le_add a2
    ((Pr_or _ _ _).trans (add_le_add a3 ((Pr_or _ _ _).trans (add_le_add a4 a5)))))))
  rw [Pr_prod]
  refine (E_le_bad _ (x := 1 / 2 ^ 256) (by positivity) (fun _ => Pr_le_one _ _) fun c hc => ?_).trans
    ((add_le_add b le_rfl).trans ?_)
  · simp only [not_or, not_exists, not_lt] at hc
    refine ring_span_inner hK c.1 c.2 (fun j => mul_ne_zero (pow_ne_zero _
      (prod_ne_zero_iff.mpr fun i _ => hc.1 i)) (hc.2.1 j)) hc.2.2.1 hc.2.2.2.1
      (top_of_rank (by rw [rank2 hK]; omega))
  · rw [hK, Nat.card_fin, Nat.card_fin]; norm_num

theorem pass_fail {k : Type} [Field k] [Finite k] [Algebra k K] (hk : Nat.card k = 2 ^ 32)
    (hK : Nat.card K = 2 ^ 128) {t m : ℕ} (ht : t ≤ 63) (hm : m ≤ 11) (i₀ : Fin 20 → Bool)
    (val : Fin t → Low → k) (hv : ∀ a : Fin t → k, ∃ h : Low → k, ∀ i, ∑ c, h c * val i c = a i)
    (con : Fin 14 → Fin 2 → k) :
    ((unif (Coins K m)).Pr fun c => ¬ Pass i₀ val con c) ≤ 409 / 2 ^ 96 := by
  have a1 : ((unif (Coins K m)).Pr fun c => ¬ T1 i₀ c.2.1.1 c.2.1.2) ≤ _ :=
    ((Pr_snd fun c : ((Fin 20 → K) × K) × ((Ring K × (Fin 7 → K)) × (Fin 32 → K)) => ¬ T1 i₀ c.1.1 c.1.2).trans
      (Pr_fst fun c : (Fin 20 → K) × K => ¬ T1 i₀ c.1 c.2)).le.trans (T1_fail i₀)
  have a2 : ((unif (Coins K m)).Pr fun c => ¬ T2 c.2.2.1.1 c.2.2.2 c.2.2.1.2) ≤ _ :=
    ((Pr_snd fun c : ((Fin 20 → K) × K) × ((Ring K × (Fin 7 → K)) × (Fin 32 → K)) =>
      ¬ T2 c.2.1.1 c.2.2 c.2.1.2).trans (Pr_snd fun c : (Ring K × (Fin 7 → K)) × (Fin 32 → K) => ¬ T2 c.1.1 c.2 c.1.2)).le.trans (T2_fail hK)
  have a3 : ((unif (Coins K m)).Pr fun c => ¬ T3 k c.2.2.1.2) ≤ _ :=
    ((Pr_snd fun c : ((Fin 20 → K) × K) × ((Ring K × (Fin 7 → K)) × (Fin 32 → K)) =>
      ¬ T3 k c.2.1.2).trans ((Pr_snd fun c : (Ring K × (Fin 7 → K)) × (Fin 32 → K) => ¬ T3 k c.1.2).trans
      ((Pr_fst fun c : Ring K × (Fin 7 → K) => ¬ T3 k c.2).trans (Pr_snd fun c : Fin 7 → K => ¬ T3 k c)))).le.trans (T3_fail hk hK)
  have a4 : ((unif (Coins K m)).Pr fun c => ¬ T4 val con c.1) ≤ _ :=
    (Pr_fst fun c : Fin 14 → Pin K m => ¬ T4 val con c).le.trans (T4_fail hk hK ht hm val hv con)
  refine (Pr_le_or _ (fun c hc => ?_) a1 ((Pr_or _ _ _).trans (add_le_add a2
    ((Pr_or _ _ _).trans (add_le_add a3 a4))))).trans (by rw [hK]; norm_num)
  unfold Pass at hc; tauto
end MaskedHiding
