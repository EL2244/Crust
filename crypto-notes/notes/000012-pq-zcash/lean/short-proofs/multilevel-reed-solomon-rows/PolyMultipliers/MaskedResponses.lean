import PolyMultipliers.ProductMultipliers
/-! Two uniform rows with coprime multipliers hide the response. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B : Type} [Field B] {Dom : Finset B} {k d : ℕ} {z' z'' : B[X]} {T : Finset Dom}

lemma interp (T : Finset Dom) (v : Dom → B) : ∃ P : B[X], P.degree < #T ∧ ∀ x ∈ T, ev P x = v x :=
  ⟨Lagrange.interpolate T Subtype.val v, Lagrange.degree_interpolate_lt _ Subtype.val_injective.injOn,
    fun _ hx => Lagrange.eval_interpolate_at_node _ Subtype.val_injective.injOn hx⟩

lemma mask_onto_aux (hc : IsCoprime z' z'') (h' : z'.degree = d) (h'' : z''.natDegree ≤ d)
    (hT : #T + d ≤ k) {G : B[X]} (hG : G.degree < (k + d : ℕ)) {v' v'' : Dom → B}
    (h : ∀ x ∈ T, ev G x = ev z' x * v' x + ev z'' x * v'' x) :
    ∃ f' f'' : B[X], f'.degree < k ∧ f''.degree < k ∧ z' * f' + z'' * f'' = G ∧
      ∀ x ∈ T, ev f' x = v' x ∧ ev f'' x = v'' x := by
  obtain ⟨a, b, hab⟩ := hc
  have h0 : z' ≠ 0 := fun e => by simp [e] at h'
  have hd := natDegree_eq_of_degree_eq_some h'
  have e1 := EuclideanDomain.div_add_mod (b * G) z'
  have d2 : (b * G % z').degree < d := h' ▸ degree_mod_lt _ h0
  generalize b * G % z' = r at e1 d2
  generalize b * G / z' = q at e1
  have e2 : z' * (a * G + z'' * q) = G - z'' * r := by linear_combination G * hab + z'' * e1
  have d1 : (a * G + z'' * q).degree < k := by
    refine (deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun h1 => ?_)
    have := (deg_lt_iff _ _).1 (deg_sub_lt hG (deg_mul_lt h'' d2 (by omega)))
    rw [← e2, natDegree_mul h0 h1] at this
    have := this.resolve_left (mul_ne_zero h0 h1)
    omega
  generalize a * G + z'' * q = p at e2 d1
  obtain ⟨P, p1, p2⟩ := interp T fun x => ev b x * (v' x - ev p x) - ev a x * (v'' x - ev r x)
  refine ⟨p + z'' * P, r - z' * P, deg_add_lt d1 (deg_mul_lt h'' p1 hT),
    deg_sub_lt (deg_lt_mono d2 (by omega)) (deg_mul_lt hd.le p1 hT), by linear_combination e2,
    fun x hx => ?_⟩
  have a1 := congrArg (ev · x) hab
  have a2 := congrArg (ev · x) e2
  have a3 := h x hx
  simp only [ev_add, ev_sub, ev_mul, ev_one, p2 x hx] at a1 a2 ⊢
  constructor
  · linear_combination (v' x - ev p x) * a1 + ev a x * a2 + ev a x * a3
  · linear_combination (v'' x - ev r x) * a1 + ev b x * a2 + ev b x * a3

theorem mask_onto (hc : IsCoprime z' z'') (hd : max z'.degree z''.degree = d) (hT : #T + d ≤ k)
    {G : B[X]} (hG : G.degree < (k + d : ℕ)) {v' v'' : Dom → B}
    (h : ∀ x ∈ T, ev G x = ev z' x * v' x + ev z'' x * v'' x) :
    ∃ f' f'' : B[X], f'.degree < k ∧ f''.degree < k ∧ z' * f' + z'' * f'' = G ∧
      ∀ x ∈ T, ev f' x = v' x ∧ ev f'' x = v'' x := by
  rcases max_choice z'.degree z''.degree with e | e
  · exact mask_onto_aux hc (e.symm.trans hd)
      (natDegree_le_of_degree_le ((le_max_right _ _).trans_eq hd)) hT hG h
  · obtain ⟨f, f', a, b, c, e⟩ := mask_onto_aux hc.symm (e.symm.trans hd)
      (natDegree_le_of_degree_le ((le_max_left _ _).trans_eq hd)) hT hG (v' := v'') (v'' := v')
      fun x hx => (h x hx).trans (add_comm _ _)
    exact ⟨f', f, b, a, (add_comm _ _).trans c, fun x hx => (e x hx).symm⟩

variable [Fintype B]
theorem mask_law (hc : IsCoprime z' z'') (hd : max z'.degree z''.degree = d) (hT : #T + d ≤ k)
    {g₀ g₁ : B[X]} (h₀ : g₀.degree < (k + d : ℕ)) (h₁ : g₁.degree < (k + d : ℕ))
    (h : ∀ x ∈ T, ev g₀ x = ev g₁ x) (E : B[X] → (T → B × B) → Prop) :
    Pr (fun c : (Fin k → B) × (Fin k → B) => E (g₀ + z' * poly c.1 + z'' * poly c.2)
      fun x => (ev (poly c.1) x.1, ev (poly c.2) x.1)) =
    Pr fun c : (Fin k → B) × (Fin k → B) => E (g₁ + z' * poly c.1 + z'' * poly c.2)
      fun x => (ev (poly c.1) x.1, ev (poly c.2) x.1) := by
  obtain ⟨f', f'', a, b, c, e⟩ := mask_onto hc hd hT (deg_sub_lt h₀ h₁) (v' := 0) (v'' := 0)
    fun x hx => by simp [h x hx]
  have hp : ∀ p : B[X], p.degree < k → poly (fun j : Fin k => p.coeff j) = p := fun p hp =>
    (sum_fin (fun n a => C a * X ^ n) (by simp) hp).trans (sum_C_mul_X_pow_eq _)
  refine Eq.trans ?_ (Pr_equiv (Equiv.addRight ((fun j : Fin k => f'.coeff j),
    fun j : Fin k => f''.coeff j)) _)
  refine Pr_congr fun u => iff_of_eq ?_
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, poly_add, hp _ a, hp _ b, ev_add]
  congr 1
  · linear_combination -c
  · funext x
    simp [e x.1 x.2]

lemma avg_law {R V : Type} [Fintype R] [Fintype V] (pl : R → V) (φ : V → ℝ) :
    (∑ ρ, φ (pl ρ)) / Fintype.card R = ∑ v, φ v * Pr fun ρ => pl ρ = v := by
  simp only [Pr_eq_sum, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  simp

theorem mask_view {R₀ R₁ V : Type} [Fintype R₀] [Fintype R₁] [Fintype V] (hc : IsCoprime z' z'')
    (hd : max z'.degree z''.degree = d) (hT : #T + d ≤ k) {pl₀ : R₀ → V} {pl₁ : R₁ → V}
    (law : ∀ v, Pr (fun ρ => pl₀ ρ = v) = Pr fun ρ => pl₁ ρ = v) {val : V → Dom → B}
    {g₀ : R₀ → B[X]} {g₁ : R₁ → B[X]}
    (h₀ : ∀ ρ, (g₀ ρ).degree < (k + d : ℕ) ∧ ∀ x ∈ T, ev (g₀ ρ) x = val (pl₀ ρ) x)
    (h₁ : ∀ ρ, (g₁ ρ).degree < (k + d : ℕ) ∧ ∀ x ∈ T, ev (g₁ ρ) x = val (pl₁ ρ) x)
    (E : V → B[X] → (T → B × B) → Prop) :
    Pr (fun c : R₀ × (Fin k → B) × (Fin k → B) => E (pl₀ c.1)
      (g₀ c.1 + z' * poly c.2.1 + z'' * poly c.2.2) fun x => (ev (poly c.2.1) x.1, ev (poly c.2.2) x.1)) =
    Pr fun c : R₁ × (Fin k → B) × (Fin k → B) => E (pl₁ c.1)
      (g₁ c.1 + z' * poly c.2.1 + z'' * poly c.2.2) fun x => (ev (poly c.2.1) x.1, ev (poly c.2.2) x.1) := by
  choose γ γ1 γ2 using fun v => interp T (val v)
  have hγ : ∀ v, (γ v).degree < (k + d : ℕ) := fun v => deg_lt_mono (γ1 v) (by omega)
  let φ : V → ℝ := fun v => Pr fun c : (Fin k → B) × (Fin k → B) =>
    E v (γ v + z' * poly c.1 + z'' * poly c.2) fun x => (ev (poly c.1) x.1, ev (poly c.2) x.1)
  rw [Pr_prod, Pr_prod, sum_congr rfl (g := fun ρ => φ (pl₀ ρ)) fun ρ _ =>
      mask_law hc hd hT (h₀ ρ).1 (hγ _) (fun x hx => ((h₀ ρ).2 x hx).trans (γ2 _ x hx).symm) (E _),
    sum_congr rfl (g := fun ρ => φ (pl₁ ρ)) fun ρ _ =>
      mask_law hc hd hT (h₁ ρ).1 (hγ _) (fun x hx => ((h₁ ρ).2 x hx).trans (γ2 _ x hx).symm) (E _),
    avg_law, avg_law]
  simp only [law]

theorem mask_stop (d : ℕ) :
    Pr (fun c : (Fin (d + 1) → B) × (Fin (d + 1) → B) => ¬ (IsCoprime (poly c.1) (poly c.2) ∧
      max (poly c.1).degree (poly c.2).degree = d)) ≤ 2 / Fintype.card B := by
  rcases (Nat.succ_le_of_lt (Fintype.one_lt_card (α := B))).eq_or_lt with e | e
  · exact (Pr_le_one _).trans_eq (by rw [← e]; norm_num)
  have hQ : (3 : ℝ) ≤ Fintype.card B := by exact_mod_cast e
  have both : ∀ (D : B[X]) (t : ℕ), D ≠ 0 → D.natDegree + t ≤ d + 1 →
      Pr (fun c : (Fin (d + 1) → B) × (Fin (d + 1) → B) =>
        (D ∣ poly c.1 ∧ (poly c.1).degree < (d + 1 - t : ℕ)) ∧
          D ∣ poly c.2 ∧ (poly c.2).degree < (d + 1 - t : ℕ)) ≤
        (1 / Fintype.card B) ^ (D.natDegree + t) * (1 / Fintype.card B) ^ (D.natDegree + t) :=
    fun D t h0 h => (Pr_both (E := fun c => D ∣ poly c ∧ (poly c).degree < (d + 1 - t : ℕ))
      (E' := fun c => D ∣ poly c ∧ (poly c).degree < (d + 1 - t : ℕ))).trans
      (mul_le_mul (Pr_multiple h0 h) (Pr_multiple h0 h) (Pr_nonneg _) (by positivity))
  choose A a b using fun j => card_low (K := B) j
  have h2 := (Pr_exists (Ico 1 (d + 1)) fun j (c : (Fin (d + 1) → B) × (Fin (d + 1) → B)) =>
    ∃ q ∈ A j, (X ^ j + q ∣ poly c.1 ∧ (poly c.1).degree < (d + 1 - 0 : ℕ)) ∧
      X ^ j + q ∣ poly c.2 ∧ (poly c.2).degree < (d + 1 - 0 : ℕ)).trans
    ((sum_le_sum (g := fun j => (1 / Fintype.card B : ℝ) ^ j) fun j hj => by
      refine (Pr_union (A j) _ (ε := (1 / Fintype.card B) ^ j * (1 / Fintype.card B) ^ j)
        fun q hq => ?_).trans ?_
      · have hq' := (b j q).1 hq
        have hn : (X ^ j + q : B[X]).natDegree = j := natDegree_eq_of_degree_eq_some (by
          rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
        have := both (X ^ j + q) 0 (monic_X_pow_add hq').ne_zero (by
          have := (mem_Ico.1 hj).2; omega)
        rwa [hn, add_zero] at this
      · have h1 : (#(A j) : ℝ) ≤ Fintype.card B ^ j := by exact_mod_cast a j
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
        rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by linarith), one_pow, one_mul]).trans
      (geom_sum_Ico_le_of_lt_one (by positivity) ((div_lt_one (by linarith)).2 (by linarith))))
  refine le_trans ?_ ((Pr_or_le _ _).trans ((add_le_add (both 1 1 one_ne_zero (by simp)) h2).trans ?_))
  · apply Pr_mono
    rintro ⟨p, q⟩ hn
    have hp := poly_degree p
    have hq := poly_degree q
    refine or_iff_not_imp_left.2 fun h0 => ?_
    simp only [one_dvd, true_and, Nat.add_sub_cancel, ← max_lt_iff, not_lt] at h0 hn ⊢
    have hm : max (poly p).degree (poly q).degree = d := le_antisymm (max_le
      (degree_le_of_natDegree_le (natDegree_le_pred hp))
      (degree_le_of_natDegree_le (natDegree_le_pred hq))) h0
    have hne : ¬ (poly p = 0 ∧ poly q = 0) := fun h => by simp [h.1, h.2] at hm
    by_contra hc
    refine hn ⟨isCoprime_of_irreducible_dvd hne fun D hD d1 d2 => hc ?_, hm⟩
    have h5 := leadingCoeff_ne_zero.2 hD.ne_zero
    have hM := monic_mul_leadingCoeff_inv hD.ne_zero
    have hd := natDegree_mul_leadingCoeff_inv D hD.ne_zero
    have hle : D.natDegree ≤ d := (not_and_or.1 hne).elim
      (fun h => (natDegree_le_of_dvd d1 h).trans (natDegree_le_pred hp))
      fun h => (natDegree_le_of_dvd d2 h).trans (natDegree_le_pred hq)
    refine ⟨D.natDegree, mem_Ico.2 ⟨hD.natDegree_pos, by omega⟩,
      D * C D.leadingCoeff⁻¹ - X ^ D.natDegree, (b _ _).2 ?_, ?_⟩
    · refine (degree_sub_lt_left ?_ hM.ne_zero ?_).trans_eq (by rw [degree_eq_natDegree hM.ne_zero, hd])
      · rw [degree_eq_natDegree hM.ne_zero, hd, degree_X_pow]
      · rw [hM.leadingCoeff, (monic_X_pow _).leadingCoeff]
    · rw [add_sub_cancel, mul_comm D, C_mul_dvd (inv_ne_zero h5), C_mul_dvd (inv_ne_zero h5)]
      exact ⟨⟨d1, hp⟩, d2, hq⟩
  · have h0 : (0 : ℝ) < Fintype.card B - 1 := by linarith
    have h1 : (0 : ℝ) < Fintype.card B := by linarith
    rw [natDegree_one, zero_add, pow_one, one_sub_div h1.ne']
    field_simp
    nlinarith
end PolyMultLevels
