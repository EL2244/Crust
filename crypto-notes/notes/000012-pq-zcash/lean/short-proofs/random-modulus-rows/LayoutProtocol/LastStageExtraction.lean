import LayoutProtocol.LayoutKnowledge
import LayoutProtocol.PointTestDefs
/-! Extraction at the last layer. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

/-- the cost step when m is prime to D* -/
theorem test_coprime {B W Ω Θ : Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Θ]
    {R : Ω → Type} [∀ o, CommRing (R o)] [∀ o, Algebra B (R o)] [∀ o, Finite (R o)]
    (t : ∀ o, R o) (ψ : ∀ o, W → R o) (Dom : Finset B) (U : B → W → B) {k δ As mm g c : ℕ}
    {m : Θ → B[X]} (hm : Mult m δ g c) (hg : 2 ≤ g) (hA : k + δ + mm < As)
    {ε' col : ℝ} (hε : 0 < ε') (h0 : 0 ≤ col)
    (hcol : ∀ N : W → B[X], N ≠ 0 → (∀ i, (N i).natDegree ≤ k + 2 * δ + 2 * mm) →
      Pr (fun o => dot (t o) (ψ o) N = 0) ≤ col) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As mm ε' col) fun o => ∀ η : R o, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (t o) (ψ o) η k (mm + δ) φ) ∧
      ∀ R' : Θ → W → B[X], (∀ θ i, (R' θ i).natDegree ≤ δ) →
      Off (bb #Dom (k + δ) As (mm + 1) / (Fintype.card B : ℝ) ^ (mm + 1) + ε' +
        (c * ((mm + δ) / g) : ℕ) / Fintype.card Θ)
        fun a : Θ × (R o →ₗ[B] B) => ∀ z : B[X], z.degree < (k + δ : ℕ) → ∀ S ⊆ Dom, #S = As →
          (∀ x ∈ S, Agrees (t o) (ψ o) η (m a.1) (R' a.1) a.2 z x (U x)) →
          ∃ φ ∈ φs, φ.1 * z = zOf (t o) (ψ o) η (m a.1) (R' a.1) a.2 φ ∧ #{x ∈ S | ¬ Fitted φ x (U x)} ≤ mm ∧
            (∃ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m a.1) S D) ∧
            ∀ D, Ker (t o) (ψ o) η U (k + δ) (m a.1) S D → ∃ f : B[X], frac U (m a.1) S D = f • φ := by
  refine (naming_chance t ψ Dom U m (fun θ => ⟨(hm.monic θ).ne_zero, (hm.deg θ).le⟩) hA hε h0 hcol).mono le_rfl
    fun o ho η => ?_
  obtain ⟨φs, hN, hlow⟩ := ho η
  refine ⟨φs, hN, fun R' hR => ?_⟩
  have hQ := Q_gt (B := B)
  have hd : ∀ θ, (m θ).natDegree ≤ k + δ := fun θ => (hm.deg θ).le.trans (by omega)
  have b3 : Pr (fun a : Θ × (R o →ₗ[B] B) => ∃ φ ∈ φs, g ≤ (EuclideanDomain.gcd (m a.1) φ.1).natDegree) ≤
      (c * ((mm + δ) / g) : ℕ) / Fintype.card Θ := by
    rcases φs with _ | φ
    · rw [Pr_false (by simp)]; positivity
    refine (Pr_prod_le (Bad := fun θ => g ≤ (EuclideanDomain.gcd (m θ) φ.1).natDegree) zero_le_one le_rfl
      (fun _ _ => Pr_le_one _) fun θ hθ => (Pr_false (by simpa using hθ)).le).trans ?_
    rw [mul_one, add_zero]
    refine Pr_le_of_card ?_
    convert (cls_count hm (hN φ rfl).monic.ne_zero (a := g) (by omega)).trans
      (Nat.mul_le_mul_left c (Nat.div_le_div_right (hN φ rfl).degD))
  refine ⟨_, (Pr_or_le _ _).trans (add_le_add ((Pr_or_le (fun a : Θ × (R o →ₗ[B] B) =>
      ∃ S ⊆ Dom, #S = As ∧ mm + 1 ≤ cost (t o) (ψ o) η U (k + δ) (m a.1) S ∧
        Passes (t o) (ψ o) η U (k + δ) (m a.1) (R' a.1) a.2 S) _).trans (add_le_add
      (Pr_prod_le' (by unfold bb; positivity) fun θ => high_cost_chance (t := t o) (ψ := ψ o) (η := η) (U := U)
        (R' := R' θ) (As := As) (ρ := mm + 1) (hd θ) Dom (by omega)) (hlow R'))) b3),
      fun a ha z hz S s1 s2 s3 => ?_⟩
  have c1 : cost (t o) (ψ o) η U (k + δ) (m a.1) S ≤ mm :=
    not_lt.1 fun h => ha (.inl (.inl ⟨S, s1, s2, h, z, hz, s3⟩))
  have c2 : ∀ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m a.1) S D →
      ∃ φ ∈ φs, ∃ f : B[X], frac U (m a.1) S D = f • φ := fun D d0 d1 => by_contra fun h =>
    ha (.inl (.inr ⟨S, s1, s2, c1, ⟨z, hz, s3⟩, D, d0, d1, fun φ p1 p2 => h ⟨φ, p1, p2⟩⟩))
  obtain ⟨D, d0, d1⟩ := ker_ne (c1.trans_lt (by omega))
  obtain ⟨φ, p1, -⟩ := c2 D d0 d1
  obtain rfl : φs = some φ := p1
  have hφ := hN φ rfl
  have wh : ∀ D, Ker (t o) (ψ o) η U (k + δ) (m a.1) S D → ∃ f : B[X], frac U (m a.1) S D = f • φ := fun D hD => by
    by_cases d0 : D = 0
    · exact ⟨0, by simp [d0, frac, Lagrange.interpolate_apply]; rfl⟩
    · simpa using c2 D d0 hD
  have g0 : (EuclideanDomain.gcd (m a.1) φ.1).natDegree = 0 :=
    Nat.eq_zero_of_dvd_of_lt (dvd_deg hm a.1 _ (EuclideanDomain.gcd_dvd_left _ _))
      (not_le.1 fun h => ha (.inr ⟨φ, rfl, h⟩))
  have c3 := whole_set_cost (k := k) (fun x hx => (s3 x hx).1) (hm.monic a.1) (by rw [hm.deg]) (by omega)
    (fun x _ => no_root hm hg a.1 x) hφ.monic.ne_zero wh
  exact ⟨φ, rfl, (main_step ⟨hφ.monic, le_max_left _ _, fun i => by
      have := (le_sup (f := fun i => (φ.2 i).natDegree - k) (mem_univ i)).trans (le_max_right φ.1.natDegree _)
      omega, hφ.zero, hφ.ne⟩ rfl (hm.monic a.1) (hm.deg a.1) (no_root hm hg a.1) (hR a.1) hz s3 c1 (by omega) wh).1,
    by omega, ⟨D, d0, d1⟩, wh⟩

section
variable {B K : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] {ℓ w : ℕ}
lemma colL {J : ℕ} (N : Fin w → B[X]) (h0 : N ≠ 0) (hN : ∀ i, (N i).natDegree ≤ J) :
    Pr (fun o : Fin ℓ → K × K => dot (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) N = 0) ≤
      ((J + w : ℕ) / Fintype.card K : ℝ) ^ ℓ := by
  have hK := Q_gt (B := K)
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 h0
  have one : Pr (fun a : K × K => ∑ i : Fin w, a.2 ^ (i : ℕ) * aeval a.1 (N i) = 0) ≤
      (J + w : ℕ) / Fintype.card K := by
    refine (Pr_prod_le (Bad := fun ξ => ((N i₀).map (algebraMap B K)).eval ξ = 0) (q := w / Fintype.card K)
      zero_le_one (by positivity) (fun _ _ => Pr_le_one _) fun ξ hξ => ?_).trans ?_
    · refine (Pr_mono fun a h => ?_).trans (Pr_root (P := pol fun i : Fin w => aeval ξ (N i))
        Function.injective_id (fun e => hξ ?_) (natDegree_le_of_degree_le (degree_sum_fin_lt _).le))
      · simp only [pol, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, id]
        exact (sum_congr rfl fun _ _ => mul_comm _ _).trans h
      · have := congrArg (coeff · i₀) e
        rw [eval_map_algebraMap]
        simpa [pol, finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this
    · rw [mul_one, Nat.cast_add, add_div]
      exact add_le_add (Pr_root Function.injective_id (Polynomial.map_ne_zero hi)
        (by rw [natDegree_map]; exact hN i₀)) le_rfl
  refine (Pr_mono (F := fun o : Fin ℓ → K × K => ∀ j, ∑ i : Fin w, (o j).2 ^ (i : ℕ) * aeval (o j).1 (N i) = 0)
    fun o h j => ?_).trans ?_
  · simpa [dot, aeval_pi_apply₂, aeval_fn_apply] using congrFun h j
  · have := Pr_pi (A := fun _ : Fin ℓ => K × K) fun _ a => ∑ i : Fin w, a.2 ^ (i : ℕ) * aeval a.1 (N i) = 0
    rw [prod_const, card_univ, Fintype.card_fin] at this
    convert this.trans_le (pow_le_pow_left₀ (Pr_nonneg _) one _)

noncomputable def piL (τ : K →ₗ[B] B) (γ : Fin ℓ → K) : (Fin ℓ → K) →ₗ[B] B where
  toFun a := τ (∑ j, γ j * a j)
  map_add' a b := by simp [mul_add, sum_add_distrib]
  map_smul' c a := by simp [mul_sum]

lemma piL_bij {τ : K →ₗ[B] B} (hτ : τ ≠ 0) : Function.Bijective (piL (ℓ := ℓ) τ) := by
  have : Module.Finite B K := Module.Finite.of_finite
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun γ γ' e => funext fun j => by_contra fun h => hτ (LinearMap.ext fun a => ?_), ?_⟩
  · have := LinearMap.congr_fun e (Pi.single j (a / (γ j - γ' j)))
    simp only [piL, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      if_true] at this
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.2 h)] at this
    exact this
  · rw [Module.card_eq_pow_finrank (K := B), Module.card_eq_pow_finrank (K := B) (V := (Fin ℓ → K) →ₗ[B] B)]
    exact congrArg _ Subspace.dual_finrank_eq.symm

lemma agrL_iff {τ : K →ₗ[B] B} {o : Fin ℓ → K × K} {v γ : Fin ℓ → K} {m : B[X]} {R' : Fin w → B[X]} {z : B[X]}
    {x : B} {u : Fin w → B} : AgrL τ o v γ m R' z x u ↔
    Agrees (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) v m R' (piL τ γ) z x u := by
  have fr : (∀ j, algebraMap B K x ≠ (o j).1) ↔ Free (fun j => (o j).1) x :=
    ⟨fun h => Pi.isUnit_iff.2 fun j => (sub_ne_zero.2 (h j)).isUnit,
      fun h j => sub_ne_zero.1 (Pi.isUnit_iff.1 h j).ne_zero⟩
  rw [AgrL, Agrees, ← fr]
  refine and_congr_right fun h => Eq.congr_right ?_
  refine congrArg (fun a => _ + _ * τ a) (sum_congr rfl fun j _ => congrArg _ ?_)
  rw [div_eq_iff (sub_ne_zero.2 (h j)), mul_comm]
  simpa using (congrFun (qu_mul (ψ := fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) (η := v) (fr.1 h) u) j).symm
end

theorem last_layer_knowledge {F B K J Θ : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K]
    [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype J] [Fintype Θ] {μ k₀ ℓ w As r δ d : ℕ}
    (y : Layout F B J μ k₀) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K) {τ : K →ₗ[B] B} (hτ : τ ≠ 0)
    (hδ : δ = finrank F K * μ) (hd : d = μ * k₀ - 1 + δ) (hA : d + r < As) {ε nθ : ℝ} (hε : 0 < ε)
    (h0 : 0 < nθ) (Z : Θ ↪ Theta F K) (hθ : nθ ≤ Fintype.card Θ) (Dom : Finset B) (U : B → Fin w → B) :
    Off (epsLong (Fintype.card B) #Dom d As r ε (((d + δ + 2 * r + w : ℕ) / Fintype.card K : ℝ) ^ ℓ))
    fun o : Fin ℓ → K × K => ∀ v : Fin ℓ → K, ∃ φs : Option (Vec B (Fin w)),
    ∀ (ω : Fin w → J → K) (h : K[X]) (Φ : Θ → B[X] →+ K) (R' : Θ → Fin w → B[X]),
      h.degree < k₀ → (∀ ζ i, (R' ζ i).natDegree ≤ δ) →
      (∀ ζ g f, Φ ζ (y.lift g * f) = aeval (Z ζ).1 g * Φ ζ f) →
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, ω i j * aeval (Z ζ).1 (y.cmp f j)) →
    Off (bb #Dom d As (r + 1) / (Fintype.card B : ℝ) ^ (r + 1) + ε + (k₀ + 2 * (finrank F B * (r + δ)) : ℕ) / nθ)
    fun c : Θ × (Fin ℓ → K) => ∀ z : B[X], z.degree < d → Φ c.1 z = h.eval (Z c.1).1 →
      ∀ S ⊆ Dom, #S = As → (∀ x ∈ S, AgrL τ o v c.2 (y.m (Z c.1).1) (R' c.1) z x (U x)) →
      ∃ φ ∈ φs, h = comb ω (y.pp fun i => φ.2 i / φ.1) ∧ #{x ∈ S | ¬ Fitted φ x (U x)} ≤ r ∧
        (∃ D ≠ 0, Ker (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) v U d (y.m (Z c.1).1) S D) ∧
        ∀ D ≠ 0, Ker (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) v U d (y.m (Z c.1).1) S D →
          ∀ i, (frac U (y.m (Z c.1).1) S D).2 i / (frac U (y.m (Z c.1).1) S D).1 = φ.2 i / φ.1 := by
  have hr : finrank F K = finrank F B * finrank B K := (finrank_mul_finrank F B K).symm
  have hm := theta_mult (K := K) y hμ
  rw [← hr, ← hδ] at hm
  replace hm : Mult (fun θ => y.m (Z θ).1) δ (finrank B K) (finrank F K) :=
    ⟨fun θ => hm.monic _, fun θ => hm.deg _, fun θ => hm.fac _, fun θ θ' => hm.cop _ _, fun θ =>
      (card_le_card_of_injOn Z (fun a ha => by simpa using ha) Z.injective.injOn).trans (hm.cls (Z θ))⟩
  have hK := Q_gt (B := K)
  subst hd
  refine (test_coprime (fun (o : Fin ℓ → K × K) j => (o j).1) (fun o (i : Fin w) j => (o j).2 ^ (i : ℕ)) Dom U
    hm hg hA hε (by positivity) fun N h0 hN => colL N h0 fun i => (hN i).trans (by omega)).mono le_rfl
    fun o ho v => ?_
  obtain ⟨φs, hφ, hP⟩ := ho v
  refine ⟨φs, fun ω h Φ R' hh hR p1 p2 => ?_⟩
  obtain ⟨B1, b1, g1⟩ := hP R' hR
  rw [← Pr_equiv ((Equiv.refl _).prodCongr (Equiv.ofBijective _ (piL_bij (ℓ := ℓ) hτ)))] at b1
  have a1 : ((finrank F K * ((r + δ) / finrank B K) : ℕ) : ℝ) / Fintype.card Θ ≤
      (finrank F B * (r + δ) : ℕ) / nθ := by
    refine div_le_div₀ (by positivity) (Nat.cast_le.2 ?_) h0 hθ
    rw [hr, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  rcases φs with _ | φ
  · refine ⟨_, b1.trans (add_le_add le_rfl (a1.trans (by gcongr; omega))), fun c hc z hz _ S s1 s2 s3 => ?_⟩
    obtain ⟨φ, hφ, -⟩ := g1 _ hc z hz S s1 s2 fun x hx => agrL_iff.1 (s3 x hx)
    simp at hφ
  have hφ := hφ φ rfl
  obtain ⟨χ, g, hχ, hc, eχ⟩ := chi y hφ.monic
  set A0 := χ.map (algebraMap F K) * h - comb ω fun i => y.cmp (g * φ.2 i) with hA0
  have b2 : Pr (fun c : Θ × (Fin ℓ → K) => A0 ≠ 0 ∧ A0.eval (Z c.1).1 = 0) ≤
      (k₀ + finrank F B * (r + δ) : ℕ) / nθ := by
    by_cases hv : A0 = 0
    · rw [Pr_false fun _ h => h.1 hv]; positivity
    refine Pr_fib (Equiv.prodComm _ _) (by positivity) fun b => (Pr_mono fun a h => h.2).trans
      ((Pr_root (Subtype.val_injective.comp Z.injective) hv (cmp_bound y hμ hφ.monic hχ eχ hc hφ.degD
        (fun i => (hφ.degP i).trans (by omega)) _ hh)).trans (by gcongr))
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add b1 b2).trans ?_), fun c hc' z hz c4 S s1 s2 s3 => ?_⟩
  · rw [two_mul, ← add_assoc k₀, Nat.cast_add (k₀ + _), add_div]
    linarith
  rw [not_or] at hc'
  obtain ⟨φ', hφ', star, few, k1, k2⟩ := g1 _ hc'.1 z hz S s1 s2 fun x hx => agrL_iff.1 (s3 x hx)
  obtain rfl : φ = φ' := Option.some.inj hφ'
  refine ⟨φ, rfl, true_value y hμ hφ.monic hχ eχ _ _ hh (sub_eq_zero.1 (by_contra fun hn => hc'.2 ⟨hn, ?_⟩)),
    few, k1, fun D d0 d1 i => ?_⟩
  · have e2 : y.lift χ * z = g * (φ.1 * z) := by rw [eχ]; ring
    rw [star, zOf, mul_add, mul_sum] at e2
    simp only [mul_left_comm g] at e2
    have e1 := congrArg (Φ c.1) e2
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Equiv.refl_apply, Layout.m, map_add, map_sum, p1, p2,
      minpoly.aeval, zero_mul, add_zero, c4] at e1
    simp only [hA0, comb, eval_finsetSum, eval_mul, eval_sub, eval_C, eval_map_algebraMap]
    exact sub_eq_zero.2 e1
  · obtain ⟨f, hf⟩ := k2 D d1
    refine div_of_cross (mul_ne_zero d0 (hm.monic c.1).ne_zero) hφ.monic.ne_zero ?_
    have e1 := congrArg Prod.fst hf
    have e2 := congrFun (congrArg Prod.snd hf) i
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Equiv.refl_apply, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [e1, e2]; ring
theorem last_layer_complete {F B K J : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
    [Algebra B K] [Fintype B] [Fintype K] [Fintype J] {μ k₀ ℓ w : ℕ} (y : Layout F B J μ k₀)
    (hk : 1 ≤ μ * k₀) (τ : K →ₗ[B] B) (ω : Fin w → J → K) :
    ∃ (Φ : Theta F K → B[X] →+ K) (R' : Theta F K → Fin w → B[X]),
      (∀ ζ i, (R' ζ i).natDegree ≤ finrank F K * μ) ∧ (∀ ζ g f, Φ ζ (y.lift g * f) = aeval ζ.1 g * Φ ζ f) ∧
      (∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, ω i j * aeval ζ.1 (y.cmp f j)) ∧
      ∀ f : Fin w → B[X], (∀ i, (f i).degree < (μ * k₀ : ℕ)) → ∀ (o : Fin ℓ → K × K) ζ γ, ∃ z : B[X],
        z.degree < (μ * k₀ - 1 + finrank F K * μ : ℕ) ∧ Φ ζ z = (comb ω (y.pp f)).eval ζ.1 ∧
        ∀ x, (∀ j, algebraMap B K x ≠ (o j).1) → AgrL τ o (fun j => ∑ i : Fin w, (o j).2 ^ (i : ℕ) *
          aeval (o j).1 (f i)) γ (y.m ζ.1) (R' ζ) z x fun i => (f i).eval x := by
  have : Module.Finite F K := Module.Finite.of_finite
  have hn : 0 < finrank F K := finrank_pos
  have hμ : 0 < μ := Nat.pos_of_mul_pos_right hk
  have dR : ∀ (ζ : Theta F K) i, (∑ j, y.β j * y.lift (rep F ζ.1 (ω i j))).degree < (finrank F K * μ : ℕ) :=
    fun ζ i => deg_sum_lt _ fun j _ => by
      rw [mul_comm]
      refine deg_mul_lt (d := (finrank F K - 1) * μ) ?_ (y.β_deg j) (by
        rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left μ hn; omega)
      rw [lift_deg]
      refine Nat.mul_le_mul_right _ ?_
      rcases rep_deg (F := F) ζ.1 (ω i j) with h | h
      · rcases (deg_lt_iff _ _).1 h with h | h
        · simp [h]
        · omega
      · simp [h]
  have p2 : ∀ (ζ : Theta F K) i f, aeval ζ.1 (y.rd ((∑ j, y.β j * y.lift (rep F ζ.1 (ω i j))) * f)) =
      ∑ j, ω i j * aeval ζ.1 (y.cmp f j) := fun ζ i f => by
    rw [sum_mul, map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm (y.β j), mul_assoc, rd_lift, map_mul, rep_val, Layout.cmp]
  refine ⟨fun ζ => ((aeval ζ.1).toLinearMap ∘ₗ y.rd).toAddMonoidHom,
    fun ζ i => ∑ j, y.β j * y.lift (rep F ζ.1 (ω i j)), fun ζ i => natDegree_le_of_degree_le (dR ζ i).le,
    fun ζ g f => by simp [rd_lift], p2, fun f hf o ζ γ => ?_⟩
  have hm : (y.m ζ.1).natDegree ≤ finrank F K * μ := by rw [Layout.m, lift_deg, ζ.2]
  have e : (fun j => ∑ i : Fin w, (o j).2 ^ (i : ℕ) * aeval (o j).1 (f i)) =
      dot (fun j => (o j).1) (fun (i : Fin w) j => (o j).2 ^ (i : ℕ)) f := funext fun j => by
    simp [dot, aeval_pi_apply₂, aeval_fn_apply]
  rw [e]
  refine ⟨_, ?_, ?_, fun x hx => agrL_iff.2 ((honest_agrees f hf hm
    (fun i => natDegree_le_of_degree_le (dR ζ i).le) (piL τ γ)).2 x
    (Pi.isUnit_iff.2 fun j => (sub_ne_zero.2 (hx j)).isUnit))⟩
  · refine deg_add_lt (deg_sum_lt _ fun i _ => ?_) (deg_mul_lt hm (Xi_lt (n := μ * k₀ - 1) (nat_lt (by simp))
      (fun i => deg_lt_mono (hf i) (by omega)) _) le_rfl)
    rw [mul_comm]
    refine deg_mul_lt (d := μ * k₀ - 1) ?_ (dR ζ i) (by omega)
    rcases (deg_lt_iff _ _).1 (hf i) with h | h
    · simp [h]
    · exact Nat.le_sub_one_of_lt h
  · have hp : y.pp f = fun i => y.cmp (f i) := funext fun i => funext fun j =>
      y.pr_fix _ (y.cmp_deg j _ _ (hf i))
    show aeval ζ.1 (y.rd _) = _
    simp only [zOf, map_add, map_sum (s := (univ : Finset (Fin w))), p2, Layout.m, rd_lift, map_mul, minpoly.aeval, zero_mul, add_zero, hp, comb,
      eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap]
end ClaimLayer.LayerProofs
