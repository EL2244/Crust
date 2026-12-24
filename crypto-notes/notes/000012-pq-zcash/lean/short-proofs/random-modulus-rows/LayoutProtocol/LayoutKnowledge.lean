import LayoutProtocol.ProjectionSumcheck
import LayoutProtocol.TestTheorem
import LayoutProtocol.SeededCombination
import LayoutProtocol.ModulusForm
import LayoutProtocol.StrataCoverage
import LayoutProtocol.ThetaMultipliers
/-! Column knowledge: assembly. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

lemma sumcheck (n : Inner F K W J I V' dl) (w : W → J → F[X]) :
    Off (dl / Fintype.card K) fun l : V' → K =>
    ∀ P₁ : K[X], Off (n.dg 0 / (Fintype.card K - #(n.D 0) : ℝ)) fun r₁ : {r // r ∉ n.D 0} =>
    ∀ P₂ : K[X], Off (n.dg 1 / (Fintype.card K - #(n.D 1) : ℝ)) fun r₂ : {r // r ∉ n.D 1} =>
    ∀ P₃ : K[X], Off (n.dg 2 / (Fintype.card K - #(n.D 2) : ℝ)) fun r₃ : {r // r ∉ n.D 2} =>
      P₁.natDegree ≤ n.dg 0 → P₂.natDegree ≤ n.dg 1 → P₃.natDegree ≤ n.dg 2 →
      ∑ a ∈ n.D 0, P₁.eval a = ∑ ι, monv (n.lam ι) l * n.y ι → ∑ b ∈ n.D 1, P₂.eval b = P₁.eval r₁.1 →
      ∑ c ∈ n.D 2, P₃.eval c = P₂.eval r₂.1 → P₃.eval r₃.1 = n.Φ w l r₁ r₂ r₃ → n.Wit w := by
  refine ⟨fun l => ¬ n.Wit w ∧ n.c0 w + ∑ ι, monv (n.lam ι) l * (n.lhs ι w - n.y ι) = 0, ?_,
    fun l hl P₁ => ?_⟩
  · by_cases h : n.Wit w
    · rw [Pr_false fun _ h' => h'.1 h]; positivity
    · exact (Pr_mono fun _ h' => h'.2).trans (monos_root n.monos _ (c := fun ι => n.lhs ι w - n.y ι)
        fun e => h fun ι => sub_eq_zero.1 (congrFun e ι))
  refine (round _ (sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 w l b c) P₁).mono le_rfl
    fun r₁ h₁ P₂ => (round _ (sum_poly (n.D 2) fun c => n.deg1 w l r₁ c) P₂).mono le_rfl
    fun r₂ h₂ P₃ => (round _ (n.deg2 w l r₁ r₂) P₃).mono le_rfl fun r₃ h₃ d1 d2 d3 c1 c2 c3 c4 => ?_
  simp only [h₃ d3 c4] at c3
  simp only [h₂ d2 c3.symm] at c2
  simp only [h₁ d1 c2.symm, n.grid] at c1
  by_contra h
  refine hl ⟨h, ?_⟩
  simp only [mul_sub, sum_sub_distrib]
  linear_combination c1

lemma R'_split (y : Layout F B J μ k₀) (𝓘 : Finset W) (iM : W) (γ : W → J → K) (θ : K) (a : 𝓘 → B)
    (P : W → B[X]) : ∑ i, y.R' 𝓘 iM γ θ a i * P i =
      ∑ i, y.R' 𝓘 iM γ θ 0 i * P i + ∑ i : 𝓘, a i • (y.m θ * P i) := by
  have e : ∑ i : 𝓘, a i • (y.m θ * P i) = ∑ i, C (if h : i ∈ 𝓘 then a ⟨i, h⟩ else 0) * (y.m θ * P i) := by
    rw [← sum_subset (subset_univ 𝓘) fun i _ hi => by simp [hi], ← sum_coe_sort 𝓘]
    exact sum_congr rfl fun i _ => by simp [smul_eq_C_mul]
  rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Layout.R', Pi.zero_apply, dite_eq_ite, ite_self, zero_add, map_add]
  ring

lemma sum_divByMonic {β : Type} (T : Finset β) (f : β → B[X]) (q : B[X]) :
    (∑ i ∈ T, f i) /ₘ q = ∑ i ∈ T, f i /ₘ q := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T h ih => rw [sum_insert h, sum_insert h, add_divByMonic, ih]

lemma read_out {β : Type} [Fintype β] {D m z Z : B[X]} (hD : D.Monic) (hm : m.Monic) (a : β → B)
    (P : β → B[X]) (h : D * z = Z + ∑ i, a i • (m * P i)) :
    z /ₘ m = Z /ₘ (D * m) + ∑ i, a i • (P i / D) := by
  have hM := hD.mul hm
  have e : z /ₘ m = (D * z) /ₘ (D * m) := by
    rw [divByMonic_eq_div _ hm, divByMonic_eq_div _ hM]
    exact div_of_cross hm.ne_zero hM.ne_zero (by ring)
  rw [e, h, add_divByMonic, sum_divByMonic]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [smul_divByMonic, divByMonic_eq_div _ hM, div_of_cross hM.ne_zero hD.ne_zero (P' := P i) (by ring)]

/-- the coin of round 6, with (θ, π) last -/
noncomputable def coinA {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (c : Fin s → K) :
    (K × (𝓘 → B)) × (Theta F K × (Rg c →ₗ[B] B)) ≃ Coin6 F B K 𝓘 s where
  toFun a := ((a.2.1, a.1.1, (Equiv.ofBijective _ (pi_bijective hτ c)).symm a.2.2), a.1.2)
  invFun a := ((a.1.2.1, a.2), a.1.1, Equiv.ofBijective _ (pi_bijective hτ c) a.1.2.2)
  left_inv a := by simp only [Equiv.apply_symm_apply]
  right_inv a := by simp only [Equiv.symm_apply_apply]

/-- the coin of round 6, with (ξ, θ) last -/
def coinB (𝓘 : Finset W) : ((Fin s → K) × (𝓘 → B)) × (K × Theta F K) ≃ Coin6 F B K 𝓘 s where
  toFun a := ((a.2.2, a.2.1, a.1.1), a.1.2)
  invFun a := ((a.1.2.2, a.2), a.1.2.1, a.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma many (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t) {fac : ℝ} (h0 : 0 ≤ fac) (h : Near draw fac)
    {G : B → Prop} {c : Prop} {As : ℕ}
    (H : fac * eps7 (Fintype.card (St × Pt)) As t < Pr fun ω => c ∧ Opens pt (draw ω) G) :
    c ∧ As ≤ #{a ∈ univ.map pt | G a} := by
  have h7 : 0 ≤ fac * eps7 (Fintype.card (St × Pt)) As t := by unfold eps7; positivity
  refine ⟨by_contra fun hc => ?_, by_contra fun hc => ?_⟩
  · rw [Pr_false fun _ h => hc h.1] at H
    exact absurd H (not_lt.2 h7)
  · refine absurd H (not_lt.2 ((Pr_mono fun _ h => h.2).trans ((strata_cover pt draw h0 h G).trans ?_)))
    unfold eps7
    gcongr
    omega

theorem modulus_row_knowledge (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
    {As mm e : ℕ} {ε' nθ fac : ℝ} (hε : 0 < ε') (h0 : 0 < nθ) (hθ : nθ ≤ Fintype.card (Theta F K))
    (h1 : 0 ≤ fac) (hd : Near draw fac)
    (h : Sizes (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
      μ k₀ As mm e) :
    Knows x y n τ 𝓘 iM pt draw As (2 * finrank B K - 1) e
      (errs (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
        s dd dl μ k₀ t As mm n.dg (fun i => #(n.D i)) ε' nθ fac) := by
  intro U
  have hδ : finrank F K = finrank F B * finrank B K := (finrank_mul_finrank F B K).symm
  have hq : (Fintype.card K : ℝ) = Fintype.card B ^ finrank B K := by
    exact_mod_cast Module.card_eq_pow_finrank (K := B) (V := K)
  have hQ := Q_gt (B := B)
  have hK := Q_gt (B := K)
  have hΘ : (Fintype.card (Theta F K) : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Fintype.card_subtype_le _
  have hℓ : #(univ.map pt) = Fintype.card (St × Pt) := by rw [card_map, card_univ]
  have hm := theta_mult (K := K) y h.hμ
  have T1 := test_theorem (fun o : Coin1 K V s => AdjoinRoot.root (Mod o.1)) x.ψ (univ.map pt) U
    (k := μ * k₀) (e := e) hm h.hg h.i0 (by have := h.hΔ; unfold Delta at this; omega) hε
    (by unfold colN; positivity) fun N h0 hN => dot_root_le x N h0 hN
  rw [hℓ] at T1
  refine T1.mono le_rfl fun o ho η => ?_
  obtain ⟨φs, hφ, hP⟩ := ho η
  set bρ := bb (Fintype.card (St × Pt)) (μ * k₀ + finrank F B * finrank B K * μ) As (mm + 1) /
    (Fintype.card B : ℝ) ^ (mm + 1) with hb
  have hb0 : 0 ≤ bρ := by rw [hb]; unfold bb; positivity
  have pins : ∀ (r : K × K × K) (ε : ℝ), bρ + ε' + (if φs.isSome then
      (Fintype.card (St × Pt)).choose e / (Fintype.card B : ℝ) ^ e else 1 / (Fintype.card B : ℝ) ^ finrank B K +
        (finrank F B * finrank B K * badCls (μ * k₀ + finrank F B * finrank B K * μ)
          (finrank F B * finrank B K * μ) As mm (finrank B K) : ℕ) / Fintype.card (Theta F K)) ≤ ε → 0 ≤ ε →
      Pr (fun c : Coin6 F B K 𝓘 s => ¬ Pins (AdjoinRoot.root (Mod o.1)) (x.ψ o) η (univ.map pt) U
        (μ * k₀ + finrank F B * finrank B K * μ) As e φs (y.m c.1.1.1)
        (y.R' 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1.1 c.2) (piOf τ o.1 c.1.2.2)) ≤ ε := fun r ε h1 h2 => by
    refine Pr_fib (coinA hτ 𝓘 o.1) h2 fun b => ?_
    refine le_trans (le_of_eq (Pr_congr fun a => ?_)) ((off_iff.1 (hP
      (fun θ => y.R' 𝓘 iM (n.γ r + b.1 • n.γ0 r) θ.1 b.2) fun θ i => hδ ▸ R'_deg y 𝓘 iM _ θ _ i)).trans h1)
    have : piOf τ o.1 ((Equiv.ofBijective _ (pi_bijective hτ o.1)).symm a.2) = a.2 :=
      (Equiv.ofBijective _ (pi_bijective hτ o.1)).apply_symm_apply a.2
    simp only [coinA, Equiv.coe_fn_mk, this]
  have hμ := h.hμ
  have he0 := h.he
  clear T1 ho hP
  rcases φs with _ | φ
  · refine ⟨0, (sumcheck n (y.pp 0)).mono le_rfl fun l h P₁ => (h P₁).mono le_rfl fun r₁ h P₂ =>
      (h P₂).mono le_rfl fun r₂ h P₃ => (h P₃).mono le_rfl fun r₃ _ v v₀ => ⟨0, _, pins (r₁, r₂, r₃) _ ?_ ?_,
        fun c hc z 𝒜 H => ?_⟩⟩
    · simp only [errs, eps6, Option.isSome_none, Bool.false_eq_true, if_false, ← hb, ← hq, add_assoc]
      gcongr
      exact le_max_right _ _
    · simp only [errs, eps6, ← hb]; positivity
    · obtain ⟨ch, hA⟩ := many pt draw h1 hd H
      obtain ⟨φ, hφ, -⟩ := not_not.1 hc z (hδ ▸ ch.dz) (hA.trans (card_le_card fun a ha => by
        simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩))
      simp at hφ
  have hφ := hφ φ rfl
  obtain ⟨χ, g, hχ, hc, eχ⟩ := chi y hφ.monic
  refine ⟨fun i => φ.2 i / φ.1, (sumcheck n (y.pp fun i => φ.2 i / φ.1)).mono le_rfl fun l h P₁ =>
    (h P₁).mono le_rfl fun r₁ h P₂ => (h P₂).mono le_rfl fun r₂ h P₃ => (h P₃).mono le_rfl
    fun r₃ hw v v₀ => ⟨fun c => zOf (AdjoinRoot.root (Mod o.1)) (x.ψ o) η (y.m c.1.1)
      (y.R' 𝓘 iM (n.γ (r₁, r₂, r₃) + c.2.1 • n.γ0 (r₁, r₂, r₃)) c.1.1 0) (piOf τ o.1 c.2.2) φ /ₘ
      (φ.1 * y.m c.1.1), ?_⟩⟩
  set A0 := χ.map (algebraMap F K) * v - comb (n.γ (r₁, r₂, r₃)) fun i => y.cmp (g * φ.2 i) with hA0
  set A1 := χ.map (algebraMap F K) * v₀ - comb (n.γ0 (r₁, r₂, r₃)) fun i => y.cmp (g * φ.2 i) with hA1
  have b2 : Pr (fun c : Coin6 F B K 𝓘 s => (v.degree < k₀ ∧ v₀.degree < k₀) ∧ ¬ (A0 = 0 ∧ A1 = 0) ∧
      (A0 + C c.1.2.1 * A1).eval c.1.1.1 = 0) ≤
      1 / Fintype.card K + (k₀ + finrank F B * (2 * finrank B K - 1) : ℕ) / Fintype.card (Theta F K) := by
    by_cases hv : v.degree < k₀ ∧ v₀.degree < k₀
    · exact Pr_fib (coinB 𝓘) (by positivity) fun b => (Pr_mono fun a h => h.2).trans
        (Pr_pair Subtype.val_injective (cmp_bound y hμ hφ.monic hχ eχ hc hφ.degD hφ.degP _ hv.1)
          (cmp_bound y hμ hφ.monic hχ eχ hc hφ.degD hφ.degP _ hv.2))
    · rw [Pr_false fun _ h => hv h.1]; positivity
  have he : ((Fintype.card (St × Pt)).choose e / (Fintype.card B : ℝ) ^ e) ≤ 2 / Fintype.card K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast he0
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add (pins (r₁, r₂, r₃) (bρ + ε' + 2 / Fintype.card K)
    (by simpa using he) (by positivity)) b2).trans ?_), fun c hc' z 𝒜 H => ?_⟩
  · simp only [errs, eps6, ← hb]
    have a1 : (2 : ℝ) / Fintype.card K ≤ 2 / nθ := by gcongr; exact hθ.trans hΘ
    have a2 : ((k₀ + finrank F B * (2 * finrank B K - 1) : ℕ) : ℝ) / Fintype.card (Theta F K) ≤
      (k₀ + finrank F B * (2 * finrank B K - 1) : ℕ) / nθ := by gcongr
    have a3 : ((k₀ + finrank F B * (2 * finrank B K - 1) + 2 : ℕ) : ℝ) / nθ ≤ (max
        (k₀ + finrank F B * (2 * finrank B K - 1) + 2) (finrank F B * finrank B K *
        badCls (μ * k₀ + finrank F B * finrank B K * μ) (finrank F B * finrank B K * μ) As mm
        (finrank B K)) : ℕ) / nθ := by
      gcongr; exact le_max_left _ _
    rw [Nat.cast_add _ 2, add_div, Nat.cast_ofNat] at a3
    linarith
  obtain ⟨ch, hA⟩ := many pt draw h1 hd H
  rw [not_or, not_not] at hc'
  obtain ⟨φ', hφ', star, few⟩ := hc'.1 z (hδ ▸ ch.dz) (hA.trans (card_le_card fun a ha => by
        simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩))
  obtain rfl : φ = φ' := Option.some.inj hφ'
  have zero : A0 = 0 ∧ A1 = 0 := by
    by_contra hn
    refine hc'.2 ⟨⟨ch.dv, ch.dv0⟩, hn, ?_⟩
    have e1 := rd_R y 𝓘 iM (n.γ (r₁, r₂, r₃) + c.1.2.1 • n.γ0 (r₁, r₂, r₃)) c.1.1 c.2 (fun i => g * φ.2 i)
      (g * piX (piOf τ o.1 c.1.2.2) (Xi (AdjoinRoot.root (Mod o.1)) (x.ψ o) η φ))
    have e2 : y.lift χ * z = g * (φ.1 * z) := by rw [eχ]; ring
    rw [star, zOf, mul_add, mul_sum] at e2
    simp only [mul_left_comm g] at e2
    rw [← e2, rd_lift, map_mul, ch.c4, comb_lin] at e1
    simp only [hA0, hA1, eval_add, eval_mul, eval_sub, eval_C, eval_map_algebraMap] at e1 ⊢
    linear_combination e1
  refine ⟨hw ch.d1 ch.d2 ch.d3 ch.c1 ch.c2 ch.c2' ?_, by convert hA, fun T hT u hu hΔ => ?_, ?_⟩
  · rw [n.last _ l (r₁, r₂, r₃), ← true_value y hμ hφ.monic hχ eχ _ _ ch.dv (sub_eq_zero.1 zero.1),
      ← true_value y hμ hφ.monic hχ eχ _ _ ch.dv0 (sub_eq_zero.1 zero.2)]
    exact ch.c3
  · refine decoder hφ.monic.ne_zero hφ.degD hφ.degP U u T
      (lt_of_le_of_lt (card_le_card fun a ha => ?_) few) (by convert hΔ)
    simp only [mem_filter] at ha ⊢
    exact ⟨hT ha.1, ha.2.1 ▸ hu a ha.1, ha.2.2⟩
  · refine read_out hφ.monic (hm.monic c.1.1) c.2 (fun i => φ.2 i) ?_
    rw [star, zOf, zOf, R'_split]; ring

theorem complete (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (hμ : 1 ≤ μ) (f : W → B[X])
    (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (hw : n.Wit (y.pp f)) (h0 : n.c0 (y.pp f) = 0) :
    ∀ o : Coin1 K V s, ∃ η : Rg o.1, ∀ l, ∃ P₁, ∀ r₁, ∃ P₂, ∀ r₂, ∃ P₃, ∀ r₃, ∃ v v₀,
      ∀ c : Coin6 F B K 𝓘 s, ∃ z, Checks y n l P₁ P₂ P₃ (r₁, r₂, r₃) v v₀ c.1.1.1 c.1.2.1 z ∧
        ∀ a, (Mod o.1).eval (algebraMap B K a) ≠ 0 →
          Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a fun i => (f i).eval a := by
  intro o
  have hp : y.pp f = fun i => y.cmp (f i) := funext fun i => funext fun j =>
    y.pr_fix _ (y.cmp_deg j _ _ (hf i))
  refine ⟨dot (AdjoinRoot.root _) (x.ψ o) f, fun l => ?_⟩
  obtain ⟨P₁, d1, e1⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp f) l b c
  refine ⟨P₁, fun r₁ => ?_⟩
  obtain ⟨P₂, d2, e2⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp f) l r₁ c
  refine ⟨P₂, fun r₂ => ?_⟩
  obtain ⟨P₃, d3, e3⟩ := n.deg2 (y.pp f) l r₁ r₂
  refine ⟨P₃, fun r₃ => ⟨comb (n.γ (r₁, r₂, r₃)) (y.pp f), comb (n.γ0 (r₁, r₂, r₃)) (y.pp f), fun c => ?_⟩⟩
  obtain ⟨a1, a2⟩ := honest_agrees (t := AdjoinRoot.root (Mod o.1)) (ψ := x.ψ o) (m := y.m c.1.1.1)
    (δ := finrank F K * μ) f hf (by rw [Layout.m, lift_deg, c.1.1.2])
    (R'_deg y 𝓘 iM (n.γ (r₁, r₂, r₃) + c.1.2.1 • n.γ0 (r₁, r₂, r₃)) c.1.1 c.2) (piOf τ o.1 c.1.2.2)
  refine ⟨_, ⟨d1, d2, d3, comb_deg _ fun i j => y.pr_deg _, comb_deg _ fun i j => y.pr_deg _, a1, ?_, ?_, ?_,
    ?_, ?_⟩, fun a ha => a2 a ((free_iff _ _).2 ha)⟩
  · simp only [e1, n.grid, h0, zero_add, hw _]
  · simp only [e1, e2]
  · simp only [e2, e3]
  · rw [e3]; exact n.last _ l (r₁, r₂, r₃)
  · rw [zOf, rd_R, comb_lin, hp]
end ClaimLayer.LayerProofs
