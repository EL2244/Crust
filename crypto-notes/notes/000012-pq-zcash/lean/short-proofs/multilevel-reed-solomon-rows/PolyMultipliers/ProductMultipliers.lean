import PolyMultipliers.LiveResponseCount
import PolyMultipliers.ProductSpaces
import PolyMultipliers.CommonDenominator
import PolyMultipliers.PolynomialCommitment
/-! Product multipliers. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {K : Type} [Field K] {ρ e r : ℕ}
lemma monic_divisors {ψ : K[X]} (h : ψ ≠ 0) :
    ∃ Ds : Finset K[X], #Ds ≤ 2 ^ ψ.natDegree ∧ ∀ D, D ∈ Ds ↔ D.Monic ∧ D ∣ ψ := by
  have := fintypeSubtypeMonicDvd ψ h
  let φ := algebraMap K (AlgebraicClosure K)
  refine ⟨univ.image (Subtype.val : {g : K[X] // g.Monic ∧ g ∣ ψ} → _), ?_, by simp⟩
  refine (card_le_card_of_injOn (t := (ψ.map φ).roots.powerset.toFinset) (fun D => (D.map φ).roots)
    (fun D hD => ?_) fun D hD D' hD' e => map_injective φ φ.injective ?_).trans
    ((Multiset.toFinset_card_le _).trans ?_)
  · simp at hD
    simpa using roots.le_of_dvd (map_ne_zero h) (Polynomial.map_dvd φ hD.2)
  · simp at hD hD'
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hD.1.map φ),
      (IsAlgClosed.splits _).eq_prod_roots_of_monic (hD'.1.map φ), show (D.map φ).roots = _ from e]
  · rw [Multiset.card_powerset]
    exact Nat.pow_le_pow_right two_pos ((card_roots' _).trans natDegree_map_le)

variable [Fintype K]
lemma card_low (n : ℕ) : ∃ A : Finset K[X], #A ≤ Fintype.card K ^ n ∧ ∀ p, p ∈ A ↔ p.degree < n :=
  ⟨univ.image (poly : (Fin n → K) → _), card_image_le.trans (by simp), fun p =>
    ⟨fun h => let ⟨c, _, e⟩ := mem_image.1 h; e ▸ poly_degree c, fun h => mem_image.2 ⟨fun j => p.coeff j,
      mem_univ _, (sum_fin (fun n a => C a * X ^ n) (by simp) h).trans (sum_C_mul_X_pow_eq _)⟩⟩⟩

lemma card_pos' : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos

lemma Pr_multiple {D : K[X]} (hD : D ≠ 0) {t : ℕ} (h : D.natDegree + t ≤ ρ) :
    Pr (fun c : Fin ρ → K => D ∣ poly c ∧ (poly c).degree < (ρ - t : ℕ)) ≤
      (1 / Fintype.card K) ^ (D.natDegree + t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨A, a, b⟩ := card_low (K := K) n
  refine (Pr_le_of_card ((card_le_card_of_injOn (t := A.image (D * ·)) poly (fun c hc => ?_)
    poly_inj.injOn).trans (card_image_le.trans a))).trans_eq ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    obtain ⟨⟨q, e⟩, h2⟩ := hc
    refine mem_image.2 ⟨q, (b q).2 ((deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun hq => ?_)), e.symm⟩
    rw [e, deg_lt_iff, natDegree_mul hD hq] at h2
    have := h2.resolve_left (mul_ne_zero hD hq)
    omega
  · have := (card_pos' (K := K)).ne'
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    field_simp
    rw [one_div, inv_pow, pow_add (Fintype.card K : ℝ) _ n]
    field_simp

lemma Pr_form {D : K[X]} (hD : D.Monic) {t : ℕ} (h : D.natDegree + t ≤ r) :
    Pr (fun c : (Fin (r + 1) → K) × (Fin (r + 1) → K) => poly c.1 * poly c.2 ≠ 0 →
      D ∣ poly c.1 * poly c.2 ∧ (poly c.1 * poly c.2).natDegree + t ≤ 2 * r) ≤
      (2 / Fintype.card K) ^ (D.natDegree + t) := by
  obtain ⟨Ds, a, b⟩ := monic_divisors hD.ne_zero
  refine le_trans ?_ ((Pr_union (Ds ×ˢ range (t + 1)) (fun x (c : (Fin (r + 1) → K) × (Fin (r + 1) → K)) =>
    (x.1 ∣ poly c.1 ∧ (poly c.1).degree < (r + 1 - x.2 : ℕ)) ∧
      D /ₘ x.1 ∣ poly c.2 ∧ (poly c.2).degree < (r + 1 - (t - x.2) : ℕ))
    (ε := (1 / Fintype.card K) ^ (D.natDegree + t)) fun x hx => ?_).trans ?_)
  · apply Pr_mono
    rintro ⟨p, q⟩ hc
    have hp := poly_degree p
    have hq := poly_degree q
    simp only [mem_product, b, mem_range] at hc ⊢
    by_cases h1 : poly p = 0
    · exact ⟨(D, t), ⟨⟨hD, dvd_rfl⟩, by simp⟩, by simp [h1], by
        simp [show D /ₘ D = 1 by simpa using mul_divByMonic_cancel_left 1 hD], by simpa using hq⟩
    by_cases h2 : poly q = 0
    · exact ⟨(1, 0), ⟨⟨monic_one, one_dvd _⟩, by simp⟩, ⟨one_dvd _, hp⟩, by simp [h2]⟩
    obtain ⟨h3, h4⟩ := hc (mul_ne_zero h1 h2)
    obtain ⟨D₁, D₂, d1, d2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h3
    have h5 : D₁ ≠ 0 := left_ne_zero_of_mul hD.ne_zero
    have h6 := leadingCoeff_ne_zero.2 h5
    have e : D₁ * D₂ = D₁ * C D₁.leadingCoeff⁻¹ * (C D₁.leadingCoeff * D₂) := by
      rw [mul_assoc, ← mul_assoc (C _), ← C_mul, inv_mul_cancel₀ h6, C_1, one_mul]
    rw [natDegree_mul h1 h2] at h4
    simp only [deg_lt_iff, h1, h2, false_or] at hp hq ⊢
    refine ⟨(D₁ * C D₁.leadingCoeff⁻¹, min t (r - (poly p).natDegree)),
      ⟨⟨monic_mul_leadingCoeff_inv h5, _, e⟩, by omega⟩, ⟨?_, by omega⟩, ?_, by omega⟩
    · rwa [mul_comm, C_mul_dvd (inv_ne_zero h6)]
    · rwa [e, mul_divByMonic_cancel_left _ (monic_mul_leadingCoeff_inv h5), C_mul_dvd h6]
  · obtain ⟨⟨h1, q, rfl⟩, h2⟩ : (x.1.Monic ∧ x.1 ∣ D) ∧ x.2 < t + 1 := by simpa [b] using hx
    have hq : q ≠ 0 := right_ne_zero_of_mul hD.ne_zero
    rw [natDegree_mul h1.ne_zero hq] at h ⊢
    rw [mul_divByMonic_cancel_left _ h1, show x.1.natDegree + q.natDegree + t =
      (x.1.natDegree + x.2) + (q.natDegree + (t - x.2)) by omega, pow_add]
    exact (Pr_both (E := fun c => x.1 ∣ poly c ∧ (poly c).degree < (r + 1 - x.2 : ℕ))
      (E' := fun c => q ∣ poly c ∧ (poly c).degree < (r + 1 - (t - x.2) : ℕ))).trans (mul_le_mul
      (Pr_multiple h1.ne_zero (by omega)) (Pr_multiple hq (by omega)) (Pr_nonneg _) (by positivity))
  · rw [div_eq_mul_one_div 2, mul_pow]
    gcongr
    rw [card_product, card_range, pow_add]
    exact_mod_cast Nat.mul_le_mul a Nat.lt_two_pow_self

lemma Pr_subspace (R : Submodule K K[X]) (j : Fin (r + 1) → Fin (2 * r + 1))
    (h : ∀ c : Fin (r + 1) → K, ∑ t, c t • X ^ (j t : ℕ) ∈ R → c = 0) :
    Pr (fun c : (Fin (r + 1) → K) × (Fin (r + 1) → K) => poly c.1 * poly c.2 ∈ R) ≤
      (4 / Fintype.card K) ^ (r + 1) := by
  have hQ := card_pos' (K := K)
  obtain ⟨A, a, b⟩ := card_low (K := K) (2 * r + 1)
  have h1 : #{ψ ∈ A | ψ ∈ R ∧ ψ ≠ 0} ≤ Fintype.card K ^ r := by
    have := (card_le_card_of_injOn (s := {ψ ∈ A | ψ ∈ R ∧ ψ ≠ 0} ×ˢ univ) (t := A)
      (fun x : K[X] × (Fin (r + 1) → K) => x.1 + ∑ t, x.2 t • X ^ (j t : ℕ)) (fun x hx => (b _).2
        (deg_add_lt ((b _).1 (mem_filter.1 (mem_product.1 hx).1).1) (deg_sum_lt _ fun t _ =>
          (degree_smul_le _ _).trans_lt (by rw [degree_X_pow]; exact_mod_cast (j t).2))))
      fun x hx y hy e => by
        have e2 : x.2 = y.2 := sub_eq_zero.1 (h _ (by
          convert R.sub_mem (mem_filter.1 (mem_product.1 hy).1).2.1
            (mem_filter.1 (mem_product.1 hx).1).2.1 using 1
          simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
          linear_combination e))
        exact Prod.ext (by simpa [e2] using e) e2).trans a
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card K ^ (2 * r + 1) = Fintype.card K ^ r * Fintype.card K ^ (r + 1) by ring] at this
    exact Nat.le_of_mul_le_mul_right this (pow_pos Fintype.card_pos _)
  have h0 : Pr (fun c : Fin (r + 1) → K => poly c = 0) ≤ (1 / Fintype.card K) ^ (r + 1) := by
    simpa using Pr_multiple (K := K) (ρ := r + 1) (t := r + 1) one_ne_zero (by simp)
  have h2 := Pr_union (α := (Fin (r + 1) → K) × (Fin (r + 1) → K)) {ψ ∈ A | ψ ∈ R ∧ ψ ≠ 0}
    (fun ψ c => poly c.1 * poly c.2 = ψ) (ε := (Fintype.card K * 4 ^ r : ℕ) /
      Fintype.card ((Fin (r + 1) → K) × (Fin (r + 1) → K))) fun ψ hψ => by
    obtain ⟨m1, -, m2⟩ := mem_filter.1 hψ
    obtain ⟨Ds, d1, d2⟩ := monic_divisors m2
    have hd := natDegree_le_pred ((b _).1 m1)
    refine Pr_le_of_card ((card_le_card_of_injOn (t := (univ ×ˢ Ds).image fun x => C x.1 * x.2)
      (fun c => poly c.1) (fun c hc => ?_) fun c hc c' hc' e => ?_).trans (card_image_le.trans ?_))
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
      have h5 : poly c.1 ≠ 0 := left_ne_zero_of_mul (hc ▸ m2)
      have h6 := leadingCoeff_ne_zero.2 h5
      refine mem_image.2 ⟨((poly c.1).leadingCoeff, poly c.1 * C (poly c.1).leadingCoeff⁻¹),
        mem_product.2 ⟨mem_univ _, (d2 _).2 ⟨monic_mul_leadingCoeff_inv h5, ?_⟩⟩, ?_⟩
      · rw [mul_comm, C_mul_dvd (inv_ne_zero h6)]; exact ⟨_, hc.symm⟩
      · rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ h6, C_1, mul_one]
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc' e
      exact Prod.ext (poly_inj e) (poly_inj (mul_left_cancel₀ (left_ne_zero_of_mul (hc' ▸ m2))
        (by rw [hc', ← e, hc])))
    · rw [card_product, card_univ, show (4 : ℕ) ^ r = 2 ^ (2 * r) from (pow_mul 2 2 r).symm]
      exact Nat.mul_le_mul_left _ (d1.trans (Nat.pow_le_pow_right two_pos hd))
  refine le_trans ?_ (((Pr_or_le _ _).trans (add_le_add ((Pr_or_le _ _).trans (add_le_add
    ((Pr_fst fun c => poly c = 0).trans h0) ((Pr_snd_eq fun c => poly c = 0).trans_le h0))) h2)).trans ?_)
  · apply Pr_mono
    refine fun c hc => or_iff_not_imp_left.2 fun hn => ⟨_, mem_filter.2 ⟨(b _).2 (deg_mul_lt
      (natDegree_le_pred (poly_degree _)) (poly_degree _) (by omega)), hc, fun e => hn (mul_eq_zero.1 e)⟩, rfl⟩
  · have h3 : (#{ψ ∈ A | ψ ∈ R ∧ ψ ≠ 0} : ℝ) ≤ Fintype.card K ^ r := by exact_mod_cast h1
    have h4 : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 (by positivity))).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, div_pow, one_pow, pow_succ]
    push_cast
    field_simp
    linarith

variable {B W₁ W₂ M : Type} (E : Type) [Field B] [Field E] [Algebra B K] [Algebra K E] [Algebra B E]
  [IsScalarTower B K E] [Fintype W₁] [Fintype W₂] [Fintype M] {Dom : Finset B} {s N As k ν : ℕ}
  {S T : Finset Dom} {U₀ : Fin s → M → Dom → K} (U : W₁ × W₂ → M → Dom → B)

/-- the word `∑ a_i b_j U_(ij)` -/
noncomputable def bil (a : W₁ → K) (b : W₂ → K) : M → Dom → E := ∑ i, (a i.1 * b i.2) • lift E U i

variable {E U}
lemma cons_prod (a : W₁ → K) (b : W₂ → K) {p : ℝ}
    (h : Pr (fun c : (Fin ρ → K) × (Fin ρ → K) =>
      pm ((poly c.1 * poly c.2).map (algebraMap K E)) (bil E U a b) ∈ RS N T) ≤ p) :
    Pr (fun χ : Fin s → (W₁ → Fin ρ → K) × (W₂ → Fin ρ → K) => ConsZ E N U₀ U (prodMult χ) T) ≤
      p ^ s := by
  let β : (W₁ → Fin ρ → K) → (W₂ → Fin ρ → K) → M → Dom → E := fun x y =>
    dot (lift E U) fun i => (poly (x i.1) * poly (y i.2)).map (algebraMap K E)
  have one : ∀ v, Pr (fun c : (W₁ → Fin ρ → K) × (W₂ → Fin ρ → K) => v + β c.1 c.2 ∈ RS N T) ≤ p := by
    intro v
    refine le_trans (Pr_prod_mono (E' := fun c : (W₁ → Fin ρ → K) × (Fin ρ → K) =>
      β c.1 (fun j => b j • c.2) ∈ RS N T) fun x => ?_) (le_trans ?_ h)
    · have := Pr_dir (fun (q : Fin ρ → K) j => b j • q) (fun _ _ => _root_.funext fun _ =>
        smul_add _ _ _) (β x) (fun y y' => by
          rw [← map_add]
          exact congrArg (dot (lift E U)) (_root_.funext fun i => by simp [poly_add, mul_add]))
        (RS N T) v
      exact this
    rw [Pr_swap, Pr_swap (α := Fin ρ → K) (β := Fin ρ → K)]
    refine Pr_prod_mono fun q => ?_
    have := Pr_dir (fun (p : Fin ρ → K) i => a i • p) (fun _ _ => _root_.funext fun _ => smul_add _ _ _)
      (fun x => β x fun j => b j • q) (fun x x' => by
        rw [← map_add]
        exact congrArg (dot (lift E U)) (_root_.funext fun i => by simp [poly_add, add_mul]))
      (RS N T) 0
    simp only [zero_add] at this
    refine this.trans_eq (Pr_congr fun p => iff_of_eq (congrArg (· ∈ RS N T) ?_))
    funext c x
    simp only [β, dot, bil, poly_smul, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, pm_apply,
      Pi.smul_apply, Prod.fst_swap, Prod.snd_swap, mul_sum, ev_map, ev_mul, ev_C, map_mul]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul]; ring
  rw [← Fin.prod_const]
  refine le_trans (le_of_eq ?_) (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun a _ =>
    one fun c x => algebraMap K E (U₀ a c x))
  rw [← Pr_pi]
  convert Pr_congr (α := Fin s → (W₁ → Fin ρ → K) × (W₂ → Fin ρ → K)) fun χ => ?_
  exact Iff.rfl

variable [IsAlgClosed E]
lemma common_of_bil (hS : k + 3 * r ≤ #S)
    (h : ∀ (a : W₁ → K) b, ∃ D, Denom k r S (bil E U a b) D) : CommonDenom k r U S := by
  have hK : r + 1 < Fintype.card K := by
    have a := (card_le_univ S).trans (Fintype.card_le_of_injective (fun x : Dom => algebraMap B K x)
      ((algebraMap B K).injective.comp Subtype.val_injective))
    have b : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  rcases isEmpty_or_nonempty W₁ with hW | ⟨⟨i₀⟩⟩
  · exact ⟨1, fun i => isEmptyElim i.1⟩
  obtain ⟨D, hD⟩ := three_points_fin hK hS (Submodule.span K (Set.range fun (j : W₂) (c : W₁ × M) =>
      lift E U (c.1, j) c.2)) fun V hV => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hV
    obtain ⟨D, hD⟩ := three_points_fin hK hS (Submodule.span K (Set.range fun i : W₁ =>
        ∑ j, b j • lift E U (i, j))) fun V hV => by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hV
      simpa only [bil, Fintype.sum_prod_type, smul_sum, smul_smul] using h a b
    choose P hP using fun i => hD _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨D, fun c => P c.1 c.2, (hP i₀).ne, (hP i₀).degD, fun c => (hP c.1).degP c.2,
      fun c x hx => by simpa using (hP c.1).eq c.2 x hx⟩
  refine descend (D := D) fun i => ?_
  obtain ⟨P, hP⟩ := hD _ (Submodule.subset_span ⟨i.2, rfl⟩)
  exact ⟨fun c => P (i.1, c), hP.ne, hP.degD, fun c => hP.degP _, fun c => hP.eq (i.1, c)⟩

theorem product_round (hA : k + 3 * r + 1 ≤ As)
    (Off : Set (Fin s → M → Dom → K)) :
    FirstRound Off (prodMult : (Fin s → (W₁ → Fin (r + 1) → K) × (W₂ → Fin (r + 1) → K)) → _)
      (k + 2 * r) As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S)
      ((4 / Fintype.card K) ^ (s * (r + 1)) * bin #Dom As (k + 2 * r) (r + 1)) := by
  intro U₀ _ U
  let E := AlgebraicClosure K
  refine le_trans ?_ (step_tuples (As := As) (fun (l : ((W₁ → K) × (W₂ → K)) ×
      (Fin (r + 1) → Fin (2 * r + 1))) t => pm (X ^ (l.2 t : ℕ)) (bil E U l.1.1 l.1.2))
    (fun T χ => ConsZ E (k + 2 * r) U₀ U (prodMult (ρ := r + 1) χ) T)
    (fun _ _ _ hT h a => RS_anti hT (h a))
    (by positivity) (by omega) fun T l _ hl => ?_)
  · apply Pr_mono
    intro χ h
    obtain ⟨S, h1, h2, h3⟩ := bad_consZ E h
    refine ⟨S, h1, h2, by_contra fun hc => h3 ⟨common_of_bil (E := E) (K := K) (by omega) fun a b => ?_,
      uniqueFrac (by omega)⟩⟩
    obtain ⟨J, F, ν, a1, a2, a3, a4⟩ := not_full (ρ := r + 1) (ι := Fin (r + 1)) (R := fun _ _ => True)
      (v := fun p : Fin (2 * r + 1) × Unit => pm (X ^ (p.1 : ℕ)) (bil E U a b)) (N := k + 2 * r)
      (S := S) (by simp) fun ⟨f, _, hf⟩ => hc ⟨((a, b), fun t => (f t).1), hf⟩
    have a5 := card_le_univ J
    rw [Fintype.card_fin] at a3 a5
    obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #J by omega)
    have hG : Gn (k + 2 * r) S (2 * r + 1) (fun _ : Unit => bil E U a b) ≤ F := by
      refine sup_le a1 (Submodule.span_le.2 ?_)
      rintro _ ⟨_, p, hp, rfl⟩
      rw [← sum_C_mul_X_pow_eq p, ← sum_fin (fun n a => C a * X ^ n) (by simp) hp]
      simp only [← smul_eq_C_mul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact F.sum_mem fun i _ => F.smul_mem _ (a2 j hj i () trivial)
    obtain ⟨D, d1, d2, d3⟩ := rel_small (ν := ν) (by omega) (by omega)
      ((Submodule.finrank_mono hG).trans a4)
    exact ⟨D, denom_iff.2 ⟨d1, by omega, RS_mono (by omega) (d3 ())⟩⟩
  · rw [mul_comm s, pow_mul]
    let f : K[X] →ₗ[K] M → Dom → E :=
      { toFun := fun p => pm (p.map (algebraMap K E)) (bil E U l.1.1 l.1.2)
        map_add' := fun p q => by simp
        map_smul' := fun c p => by
          rw [Polynomial.map_smul, map_smul, LinearMap.smul_apply, algebraMap_smul]; rfl }
    refine cons_prod l.1.1 l.1.2 (Pr_subspace (((RS (k + 2 * r) T).restrictScalars K).comap f) l.2
      fun c hc => funext fun t => ?_)
    have := hl (fun t => algebraMap K E (c t)) (by
      simp only [Submodule.mem_comap, map_sum, map_smul] at hc
      simpa [f] using hc)
    simpa using congrFun this t

theorem product_counts {δ : ℕ} (hA : k + 3 * r + 1 + δ ≤ As)
    (hU : Shift U₀ U (2 * r) δ) :
    Counts U₀ U (prodMult : (Fin s → (W₁ → Fin (r + 1) → K) × (W₂ → Fin (r + 1) → K)) → _)
      (k + 2 * r) As k r ((4 / Fintype.card K) ^ (s * (r + 1)) * bin #Dom As (k + 2 * r) (r + 1))
      fun ν => (2 / Fintype.card K) ^ (s * ν) * minCount Dom As (k + 2 * r) k ν := by
  have hdeg : ∀ c c' : Fin (r + 1) → K, (poly c * poly c').natDegree ≤ 2 * r := fun c c' =>
    (natDegree_mul_le_of_le (natDegree_le_pred (poly_degree c)) (natDegree_le_pred (poly_degree c'))).trans
      (by omega)
  refine counts_of (t := 2 * r) (fun _ _ => by positivity) (by omega) (fun χ a i => hdeg _ _) hU
    (le_trans ?_ (product_round (by omega) _ U₀ (Set.mem_univ _) U))
  apply Pr_mono
  refine fun χ hn h => hn fun g hg S hS h1 => ⟨(h g hg S hS h1).1, ?_⟩
  clear hn h hS hg g χ
  rintro ν hν ⟨⟨D, hD⟩, h3'⟩
  have h3 : ∀ ν' < ν, ¬ CommonDenom k ν' U S := fun ν' h h' => absurd (h3' h') (not_le.2 h)
  rcases ν with _ | ν
  · simp [Pr_le_one]
  let E := AlgebraicClosure K
  obtain ⟨a, b, hab⟩ : ∃ (a : W₁ → K) (b : W₂ → K), ¬ ∃ D, Denom k ν S (bil E U a b) D := by
    by_contra hc
    push Not at hc
    exact h3 ν (Nat.lt_succ_self _) (common_of_bil (by omega) hc)
  obtain ⟨i₀⟩ : Nonempty (W₁ × W₂) := by
    by_contra hW
    exact h3 ν (Nat.lt_succ_self _) ⟨1, fun i => (hW ⟨i⟩).elim⟩
  obtain ⟨d1, d2, -⟩ := denom_iff.1 (hD i₀)
  have hm := (monic_mul_leadingCoeff_inv d1).map (algebraMap B K)
  have hd : ((D * C D.leadingCoeff⁻¹).map (algebraMap B K)).natDegree = D.natDegree := by
    rw [natDegree_map, natDegree_mul_leadingCoeff_inv _ d1]
  obtain ⟨P, hP⟩ : Denom k (ν + 1) S (bil E U a b) (D.map (algebraMap B E)) := by
    refine denom_iff.2 ⟨map_ne_zero d1, natDegree_map_le.trans d2, ?_⟩
    simp only [bil, map_sum, ← algebraMap_smul E (_ * _ : K), map_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    convert RS_map (Algebra.linearMap B E) (denom_iff.1 (hD i)).2.2 using 1
    funext c x
    simp [lift, ev_map]
  have := Pr_form (r := r) hm (t := ν + 1 - D.natDegree) (by omega)
  rw [hd, Nat.add_sub_cancel' d2] at this
  rw [mul_comm s, pow_mul]
  let Lv : degreeLT E (2 * r + 1) →ₗ[E] M → Dom → E :=
    (LinearMap.applyₗ (bil E U a b) ∘ₗ pm.toLinearMap) ∘ₗ Submodule.subtype _
  let f : degreeLT E (2 * r - ν) →ₗ[E] (RS (k + 2 * r) S).comap Lv := LinearMap.codRestrict _
    (LinearMap.codRestrict _ (LinearMap.mulRight E (D.map (algebraMap B E)) ∘ₗ Submodule.subtype _)
      fun q => mem_degreeLT.2 ((congrArg degree (mul_comm q.1 _)).trans_lt
        (deg_mul_lt hP.degD (mem_degreeLT.1 q.2) (by omega))))
    fun q => by
      have := pm_mem (N' := k + 2 * r) (denom_iff.1 ⟨_, hP⟩).2.2
        (natDegree_le_pred (mem_degreeLT.1 q.2)) (by omega)
      rwa [pm_pm] at this
  have hf := LinearMap.finrank_le_finrank_of_injective (f := f) fun q q' e =>
    Subtype.ext (mul_right_cancel₀ hP.ne (congrArg (·.1.1) e))
  rw [finrank_eq_card_basis (degreeLT.basis E _), Fintype.card_fin] at hf
  refine (many Lv (by rw [finrank_eq_card_basis (degreeLT.basis E _), Fintype.card_fin]; omega)
    (by omega)).trans (card_le_card fun T hT => ?_)
  obtain ⟨t1, t2⟩ := mem_filter.1 hT
  refine mem_filter.2 ⟨t1, (Pr_mono fun _ h => h.consZ E).trans (cons_prod a b (le_trans ?_ this))⟩
  apply Pr_mono
  intro c hc h0
  replace hc : pm ((poly c.1 * poly c.2).map (algebraMap K E)) (bil E U a b) ∈ RS (k + 2 * r) S :=
    (SetLike.ext_iff.1 t2 ⟨_, mem_degreeLT.2 ((deg_lt_iff _ _).2 (Or.inr (Nat.lt_succ_of_le
      (natDegree_map_le.trans (hdeg _ _)))))⟩).1 hc
  obtain ⟨P', hP'⟩ := (denom_iff (k := k) (r := 2 * r)).2
    ⟨map_ne_zero h0, natDegree_map_le.trans (hdeg _ _), hc⟩
  obtain ⟨e1, e2⟩ := hP.dvd' (fun m hm ⟨D', P', h⟩ => hab ⟨D', P', h.mono (by omega)⟩) hP' (by omega)
  rw [natDegree_map, natDegree_map] at e2
  rw [IsScalarTower.algebraMap_eq B K E, ← Polynomial.map_map, map_dvd_map'] at e1
  refine ⟨?_, by omega⟩
  rwa [Polynomial.map_mul, map_C, mul_comm, C_mul_dvd (by simpa using d1)]
end PolyMultLevels
