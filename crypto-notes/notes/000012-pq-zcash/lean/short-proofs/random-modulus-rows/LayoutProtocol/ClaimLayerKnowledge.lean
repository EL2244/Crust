import LayoutProtocol.LayoutKnowledge
import LayoutProtocol.ClaimLayerDefs
/-! The claim layer and claim_layer_knowledge. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
/-- Johnson's count for sets of size `a` that meet pairwise in at most `j` points -/
lemma johnson {ι α : Type} [DecidableEq α] (G : Finset α) (Ls : Finset ι) (S : ι → Finset α)
    {a j : ℕ} (h0 : Ls.Nonempty) (hG : ∀ i, S i ⊆ G) (ha : ∀ i ∈ Ls, #(S i) = a)
    (hj : ∀ i ∈ Ls, ∀ i' ∈ Ls, i ≠ i' → #(S i ∩ S i') ≤ j) :
    (#Ls : ℤ) * (a ^ 2 - #G * j) ≤ #G * (a - j) := by
  let d : α → ℤ := fun x => ∑ i ∈ Ls, if x ∈ S i then 1 else 0
  have h1 : ∑ x ∈ G, d x = #Ls * a := by
    rw [sum_comm, sum_congr rfl (g := fun _ => (a : ℤ)) fun i hi => by
      simp [inter_eq_right.2 (hG i), ha i hi]]; simp
  have h2 : ∑ x ∈ G, d x ^ 2 ≤ #Ls * (a + (#Ls - 1) * j) := by
    simp only [d, sq, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    have e : ∀ i', ∑ x ∈ G, ((if x ∈ S i then 1 else 0) * if x ∈ S i' then 1 else 0 : ℤ) =
        #(S i ∩ S i') := fun i' => by
      simp only [ite_zero_mul_ite_zero, mul_one, ← mem_inter]
      simp [- mem_inter, inter_eq_right.2 (inter_subset_left.trans (hG i))]
    rw [sum_comm]
    simp only [e]
    rw [← add_sum_erase _ _ hi, inter_self, ha i hi]
    gcongr
    refine (sum_le_card_nsmul _ _ (j : ℤ) fun i' h => ?_).trans_eq ?_
    · exact_mod_cast hj i hi i' (mem_of_mem_erase h) (ne_of_mem_erase h).symm
    · rw [nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (card_pos.2 h0), Nat.cast_one]
  have h3 := sq_sum_le_card_mul_sum_sq (s := G) (f := d)
  rw [h1] at h3
  have hL : (0 : ℤ) < #Ls := by exact_mod_cast card_pos.2 h0
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine le_of_mul_le_mul_left ?_ hL
  nlinarith

variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}

theorem claims (x : First B K W L G V s dd) (y : Layout F B J μ k₀) {τ : K →ₗ[B] B} (hτ : τ ≠ 0)
    (𝓘 : Finset W) (iM : W) (Dom : Finset B) {As mm e : ℕ} {ε' nθ : ℝ} (hε : 0 < ε') (h0 : 0 < nθ)
    (hθ : nθ ≤ Fintype.card (Theta F K))
    (h : Sizes (Fintype.card B) (Fintype.card K) #Dom (finrank F B) (finrank B K) μ k₀ As mm e) :
    Claims x y τ 𝓘 iM Dom As (2 * finrank B K - 1) e
      (epsLong (Fintype.card B) #Dom (μ * k₀ + finrank F B * finrank B K * μ) As mm ε'
        (colN (Fintype.card K) dd s (μ * k₀ + 2 * (finrank F B * finrank B K * μ) + 2 * mm)))
      (eps6 (Fintype.card B) (Fintype.card K) #Dom k₀ μ As mm (finrank F B) (finrank B K) ε' nθ) := by
  intro U
  have hδ : finrank F K = finrank F B * finrank B K := (finrank_mul_finrank F B K).symm
  have hq : (Fintype.card K : ℝ) = Fintype.card B ^ finrank B K := by
    exact_mod_cast Module.card_eq_pow_finrank (K := B) (V := K)
  have hQ := Q_gt (B := B)
  have hK := Q_gt (B := K)
  have hΘ : (Fintype.card (Theta F K) : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Fintype.card_subtype_le _
  have hm := theta_mult (K := K) y h.hμ
  refine (test_theorem (fun o : Coin1 K V s => AdjoinRoot.root (Mod o.1)) x.ψ Dom U
    (k := μ * k₀) (e := e) hm h.hg h.i0 (by have := h.hΔ; unfold Delta at this; omega) hε
    (by unfold colN; positivity) fun N h0 hN => dot_root_le x N h0 hN).mono le_rfl fun o ho η => ?_
  obtain ⟨φs, hφ, hP⟩ := ho η
  refine ⟨φs, hφ, fun γ γ0 v v₀ => ?_⟩
  set bρ := bb #Dom (μ * k₀ + finrank F B * finrank B K * μ) As (mm + 1) /
    (Fintype.card B : ℝ) ^ (mm + 1) with hb
  have hb0 : 0 ≤ bρ := by rw [hb]; unfold bb; positivity
  have pins : ∀ ε : ℝ, bρ + ε' + (if φs.isSome then
      (#Dom).choose e / (Fintype.card B : ℝ) ^ e else 1 / (Fintype.card B : ℝ) ^ finrank B K +
        (finrank F B * finrank B K * badCls (μ * k₀ + finrank F B * finrank B K * μ)
          (finrank F B * finrank B K * μ) As mm (finrank B K) : ℕ) / Fintype.card (Theta F K)) ≤ ε → 0 ≤ ε →
      Pr (fun c : Coin6 F B K 𝓘 s => ¬ Pins (AdjoinRoot.root (Mod o.1)) (x.ψ o) η Dom U
        (μ * k₀ + finrank F B * finrank B K * μ) As e φs (y.m c.1.1.1)
        (y.R' 𝓘 iM (γ + c.1.2.1 • γ0) c.1.1.1 c.2) (piOf τ o.1 c.1.2.2)) ≤ ε := fun ε h1 h2 => by
    refine Pr_fib (coinA hτ 𝓘 o.1) h2 fun b => ?_
    refine le_trans (le_of_eq (Pr_congr fun a => ?_)) ((off_iff.1 (hP
      (fun θ => y.R' 𝓘 iM (γ + b.1 • γ0) θ.1 b.2) fun θ i => hδ ▸ R'_deg y 𝓘 iM _ θ _ i)).trans h1)
    have : piOf τ o.1 ((Equiv.ofBijective _ (pi_bijective hτ o.1)).symm a.2) = a.2 :=
      (Equiv.ofBijective _ (pi_bijective hτ o.1)).apply_symm_apply a.2
    simp only [coinA, Equiv.coe_fn_mk, this]
  have hμ := h.hμ
  have he0 := h.he
  clear ho hP
  rcases φs with _ | φ
  · refine ⟨_, pins _ ?_ ?_, fun c hc z hz hA => ?_⟩
    · simp only [eps6, Option.isSome_none, Bool.false_eq_true, if_false, ← hb, ← hq, add_assoc]
      gcongr
      exact le_max_right _ _
    · simp only [eps6, ← hb]; positivity
    · obtain ⟨φ, hφ, -⟩ := not_not.1 hc z (hδ ▸ hz) hA
      simp at hφ
  have hφ := hφ φ rfl
  obtain ⟨χ, g, hχ, hc, eχ⟩ := chi y hφ.monic
  set A0 := χ.map (algebraMap F K) * v - comb γ fun i => y.cmp (g * φ.2 i) with hA0
  set A1 := χ.map (algebraMap F K) * v₀ - comb γ0 fun i => y.cmp (g * φ.2 i) with hA1
  have b2 : Pr (fun c : Coin6 F B K 𝓘 s => (v.degree < k₀ ∧ v₀.degree < k₀) ∧ ¬ (A0 = 0 ∧ A1 = 0) ∧
      (A0 + C c.1.2.1 * A1).eval c.1.1.1 = 0) ≤
      1 / Fintype.card K + (k₀ + finrank F B * (2 * finrank B K - 1) : ℕ) / Fintype.card (Theta F K) := by
    by_cases hv : v.degree < k₀ ∧ v₀.degree < k₀
    · exact Pr_fib (coinB 𝓘) (by positivity) fun b => (Pr_mono fun a h => h.2).trans
        (Pr_pair Subtype.val_injective (cmp_bound y hμ hφ.monic hχ eχ hc hφ.degD hφ.degP _ hv.1)
          (cmp_bound y hμ hφ.monic hχ eχ hc hφ.degD hφ.degP _ hv.2))
    · rw [Pr_false fun _ h => hv h.1]; positivity
  have he : ((#Dom).choose e / (Fintype.card B : ℝ) ^ e) ≤ 2 / Fintype.card K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast he0
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add (pins (bρ + ε' + 2 / Fintype.card K)
    (by simpa using he) (by positivity)) b2).trans ?_), fun c hc' z hz hA => ?_⟩
  · simp only [eps6, ← hb]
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
  rw [not_or, not_not] at hc'
  obtain ⟨φ', hφ', star, few⟩ := hc'.1 z (hδ ▸ hz) hA
  obtain rfl : φ = φ' := Option.some.inj hφ'
  refine ⟨φ, rfl, star, few, fun dv dv0 c4 => ?_⟩
  have zero : A0 = 0 ∧ A1 = 0 := by
    by_contra hn
    refine hc'.2 ⟨⟨dv, dv0⟩, hn, ?_⟩
    have e1 := rd_R y 𝓘 iM (γ + c.1.2.1 • γ0) c.1.1 c.2 (fun i => g * φ.2 i)
      (g * piX (piOf τ o.1 c.1.2.2) (Xi (AdjoinRoot.root (Mod o.1)) (x.ψ o) η φ))
    have e2 : y.lift χ * z = g * (φ.1 * z) := by rw [eχ]; ring
    rw [star, zOf, mul_add, mul_sum] at e2
    simp only [mul_left_comm g] at e2
    rw [← e2, rd_lift, map_mul, c4, comb_lin] at e1
    simp only [hA0, hA1, eval_add, eval_mul, eval_sub, eval_C, eval_map_algebraMap] at e1 ⊢
    linear_combination e1
  exact ⟨true_value y hμ hφ.monic hχ eχ _ _ dv (sub_eq_zero.1 zero.1),
    true_value y hμ hφ.monic hχ eχ _ _ dv0 (sub_eq_zero.1 zero.2)⟩

/-- w is the polynomial part of a fraction that fits a columns -/
def Listed (Dom : Finset B) (U : B → W → B) (k p a : ℕ) (w : W → B[X]) : Prop :=
  ∃ φ : Vec B W, (φ.1 ≠ 0 ∧ φ.1.natDegree ≤ p ∧ ∀ i, (φ.2 i).natDegree ≤ k + p) ∧
    (w = fun i => φ.2 i / φ.1) ∧ a ≤ #{b ∈ Dom | Fitted φ b (U b)}

lemma list_le {Dom : Finset B} {U : B → W → B} {k p a : ℕ} (hJ : #Dom * (k + 2 * p) < a ^ 2)
    (Ls : Finset (W → B[X])) (h : ∀ w ∈ Ls, Listed Dom U k p a w) : #Ls ≤ listL #Dom a (k + 2 * p) := by
  rcases Ls.eq_empty_or_nonempty with rfl | h0
  · simp
  choose! φ h1 h2 h3 using h
  have : ∀ w, ∃ S ⊆ Dom, w ∈ Ls → #S = a ∧ ∀ b ∈ S, Fitted (φ w) b (U b) := fun w => by
    by_cases hw : w ∈ Ls
    · obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (h3 w hw)
      exact ⟨S, s1.trans (filter_subset _ _), fun _ => ⟨s2, fun b hb => (mem_filter.1 (s1 hb)).2⟩⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hw⟩
  choose S s1 s2 using this
  have := johnson Dom Ls S (j := k + 2 * p) h0 s1 (fun w hw => (s2 w hw).1) fun w hw w' hw' hne => by
    by_contra hc
    refine hne ((h2 w hw).trans (Eq.trans (funext fun i => ?_) (h2 w' hw').symm))
    refine div_of_cross (h1 w hw).1 (h1 w' hw').1 (sub_eq_zero.1 ?_)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S w ∩ S w') (fun b hb => ?_) ?_
    · rw [eval_sub, eval_mul, eval_mul, ← (s2 w hw).2 b (mem_inter.1 hb).1 i,
        ← (s2 w' hw').2 b (mem_inter.1 hb).2 i]; ring
    · refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (not_le.1 hc)
      · exact natDegree_mul_le.trans ((add_le_add (h1 w hw).2.1 ((h1 w' hw').2.2 i)).trans (by omega))
      · exact natDegree_mul_le.trans ((add_le_add (h1 w' hw').2.1 ((h1 w hw).2.2 i)).trans (by omega))
  rw [listL, Nat.le_div_iff_mul_le (by omega)]
  have h4 : ((a : ℤ) - (k + 2 * p : ℕ)) ≤ (a - (k + 2 * p) : ℕ) := by omega
  have h5 := this.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  zify [hJ.le]
  exact_mod_cast h5

theorem claim_layer_knowledge (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    {τ : K →ₗ[B] B} (hτ : τ ≠ 0) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)
    {As mm e : ℕ} {ε' nθ fac : ℝ} (hε : 0 < ε') (h0 : 0 < nθ) (hθ : nθ ≤ Fintype.card (Theta F K))
    (h1 : 0 ≤ fac) (hd : Near draw fac)
    (h : Sizes (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
      μ k₀ As mm e)
    (hJ : Fintype.card (St × Pt) * (μ * k₀ + 2 * (2 * finrank B K - 1)) < (As - (e - 1)) ^ 2) :
    KnowsClaimLayer x y n τ 𝓘 iM pt draw As (2 * finrank B K - 1) e fun i =>
      errs (Fintype.card B) (Fintype.card K) (Fintype.card (St × Pt)) (finrank F B) (finrank B K)
        s dd dl μ k₀ t As mm n.dg (fun i => #(n.D i)) ε' nθ fac i +
      if i = 1 then listL (Fintype.card (St × Pt)) (As - (e - 1)) (μ * k₀ + 2 * (2 * finrank B K - 1)) *
        (dl / Fintype.card K : ℝ) else 0 := by
  intro U
  have hℓ : #(univ.map pt) = Fintype.card (St × Pt) := by rw [card_map, card_univ]
  obtain ⟨B1, b1, g1⟩ := claims x y hτ 𝓘 iM (univ.map pt) hε h0 hθ (hℓ ▸ h) U
  rw [hℓ] at b1 g1
  choose B2 b2 g2 using fun w : W → B[X] => sumcheck n (y.pp w)
  set p := 2 * finrank B K - 1
  have hb : Pr (fun l => ∃ w, Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) w ∧ B2 w l) ≤
      listL (Fintype.card (St × Pt)) (As - (e - 1)) (μ * k₀ + 2 * p) * (dl / Fintype.card K : ℝ) := by
    have : ∀ l, ∃ w, (∃ w, Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) w ∧ B2 w l) →
        Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) w ∧ B2 w l := fun l => by
      by_cases h : ∃ w, Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) w ∧ B2 w l
      · exact ⟨_, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using this
    refine (union_le ((univ.image f).filter (Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)))) B2
      (fun w _ => b2 w) fun l hl => ⟨f l, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (hf l hl).1⟩,
        (hf l hl).2⟩).trans ?_
    rw [sum_const, nsmul_eq_mul, ← hℓ]
    gcongr
    exact list_le (hℓ ▸ hJ) _ fun w hw => (mem_filter.1 hw).2
  refine ⟨fun a => B1 a.1 ∨ ∃ w, Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) w ∧ B2 w a.2, ?_, ?_⟩
  · refine (Pr_prod_le (Bad := B1) zero_le_one (by positivity) (fun _ _ => Pr_le_one _)
      fun o ho => (Pr_mono fun l h => h.resolve_left ho).trans hb).trans ?_
    simp only [errs, if_true, mul_one]
    exact add_le_add b1 le_rfl
  rintro ⟨o, l⟩ hol η
  rw [not_or] at hol
  obtain ⟨φs, hφ, hC⟩ := g1 o hol.1 η
  set φ := φs.getD 0 with hφ0
  simp only [errs, OfNat.ofNat_ne_one, if_false, add_zero]
  refine ⟨fun i => φ.2 i / φ.1, ?_⟩
  -- the three rounds, with the premise that w is listed
  have sc : ∀ P₁ : K[X], Off (n.dg 0 / (Fintype.card K - #(n.D 0) : ℝ)) fun r₁ : {r // r ∉ n.D 0} =>
      ∀ P₂ : K[X], Off (n.dg 1 / (Fintype.card K - #(n.D 1) : ℝ)) fun r₂ : {r // r ∉ n.D 1} =>
      ∀ P₃ : K[X], Off (n.dg 2 / (Fintype.card K - #(n.D 2) : ℝ)) fun r₃ : {r // r ∉ n.D 2} =>
      Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) (fun i => φ.2 i / φ.1) →
      P₁.natDegree ≤ n.dg 0 → P₂.natDegree ≤ n.dg 1 → P₃.natDegree ≤ n.dg 2 →
      ∑ a ∈ n.D 0, P₁.eval a = ∑ ι, monv (n.lam ι) l * n.y ι → ∑ b ∈ n.D 1, P₂.eval b = P₁.eval r₁.1 →
      ∑ c ∈ n.D 2, P₃.eval c = P₂.eval r₂.1 →
      P₃.eval r₃.1 = n.Φ (y.pp fun i => φ.2 i / φ.1) l r₁ r₂ r₃ → n.Wit (y.pp fun i => φ.2 i / φ.1) := by
    by_cases hl : Listed (univ.map pt) U (μ * k₀) p (As - (e - 1)) fun i => φ.2 i / φ.1
    · exact fun P₁ => (g2 _ l (fun h => hol.2 ⟨_, hl, h⟩) P₁).mono le_rfl fun _ h P₂ => (h P₂).mono le_rfl
        fun _ h P₃ => (h P₃).mono le_rfl fun _ h _ => h
    · have z : ∀ i, Pr (fun _ : {r // r ∉ n.D i} => False) ≤ n.dg i / (Fintype.card K - #(n.D i) : ℝ) := fun i => by
        rw [Pr_false fun _ h => h]
        exact div_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast card_le_univ _))
      exact fun _ => ⟨_, z 0, fun _ _ _ => ⟨_, z 1, fun _ _ _ => ⟨_, z 2, fun _ _ h => absurd h hl⟩⟩⟩
  refine fun P₁ => (sc P₁).mono le_rfl fun r₁ h P₂ => (h P₂).mono le_rfl fun r₂ h P₃ => (h P₃).mono le_rfl
    fun r₃ hw v v₀ => ⟨fun c => zOf (AdjoinRoot.root (Mod o.1)) (x.ψ o) η (y.m c.1.1)
      (y.R' 𝓘 iM (n.γ (r₁, r₂, r₃) + c.2.1 • n.γ0 (r₁, r₂, r₃)) c.1.1 0) (piOf τ o.1 c.2.2) φ /ₘ
      (φ.1 * y.m c.1.1), (hC (n.γ (r₁, r₂, r₃)) (n.γ0 (r₁, r₂, r₃)) v v₀).mono le_rfl fun c hc z 𝒜 H => ?_⟩
  obtain ⟨ch, hA⟩ := many pt draw h1 hd H
  have hA' := hA.trans (card_le_card (t := {a ∈ univ.map pt | Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)})
    fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
  obtain ⟨φ', hφ', star, few, tv⟩ := hc z ch.dz hA'
  obtain rfl : φ = φ' := by rw [hφ0, Option.mem_def.1 hφ']; rfl
  have hφ := hφ φ hφ'
  obtain ⟨e1, e2⟩ := tv ch.dv ch.dv0 ch.c4
  refine ⟨hw ⟨φ, ⟨hφ.monic.ne_zero, hφ.degD, hφ.degP⟩, rfl, ?_⟩ ch.d1 ch.d2 ch.d3 ch.c1 ch.c2 ch.c2' ?_,
    by convert hA, fun T hT u hu hΔ => ?_, ?_⟩
  · have := card_le_card (s := {a ∈ univ.map pt | Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a)})
      (t := {a ∈ univ.map pt | Fitted φ a (U a)} ∪
        {a ∈ univ.map pt | Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a) ∧ ¬ Fitted φ a (U a)}) fun a ha => by
      simp only [mem_filter, mem_union] at ha ⊢; tauto
    have h2 := this.trans (card_union_le _ _)
    have h3 : #{a ∈ univ.map pt | Agr x y n τ 𝓘 iM o η (r₁, r₂, r₃) c z a (U a) ∧ ¬ Fitted φ a (U a)} < e := few
    omega
  · rw [n.last _ l (r₁, r₂, r₃), ← e1, ← e2]
    exact ch.c3
  · refine decoder hφ.monic.ne_zero hφ.degD hφ.degP U u T
      (lt_of_le_of_lt (card_le_card fun a ha => ?_) few) (by convert hΔ)
    simp only [mem_filter] at ha ⊢
    exact ⟨hT ha.1, ha.2.1 ▸ hu a ha.1, ha.2.2⟩
  · refine read_out hφ.monic ((theta_mult (K := K) y ‹Sizes ..›.hμ).monic c.1.1) c.2 (fun i => φ.2 i) ?_
    rw [star, zOf, zOf, R'_split]; ring

theorem six_lists : (2 ^ 16 * (8 * 1616 + 30) < (29415 - 33) ^ 2 ∧ listL (2 ^ 16) (29415 - 33) (8 * 1616 + 30) = 76) ∧
    2 ^ 16 * (4 * 1621 + 30) < (20796 - 33) ^ 2 ∧ listL (2 ^ 16) (20796 - 33) (4 * 1621 + 30) = 222 := by decide +kernel
end ClaimLayer.LayerProofs
