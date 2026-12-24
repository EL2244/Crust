import ProjectedQuotients.EndLemma
/-! Short samples and the gap. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg IsGenerator)

section
variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
lemma Exs_mono {f g : Ω → ℝ} (h : ∀ o, f o ≤ g o) : Ex f ≤ Ex g := by
  unfold Ex; gcongr with o; exact h o
lemma Exs_const_le {c : ℝ} (hc : 0 ≤ c) : Ex (fun _ : Ω => c) ≤ c := by
  unfold Ex
  exact div_le_of_le_mul₀ (by positivity) hc (by simp [mul_comm])
lemma Exs_add (f g : Ω → ℝ) : Ex (fun o => f o + g o) = Ex f + Ex g := by
  unfold Ex; rw [sum_add_distrib, add_div]
lemma Prs_eq (p : Ω → Prop) : Pr p = Ex fun o => if p o then 1 else 0 := PolyMultLevels.Pr_eq_sum p
lemma Exs_prod (f : α × β → ℝ) : Ex f = Ex fun a => Ex fun b => f (a, b) := by
  unfold Ex
  rw [Fintype.sum_prod_type, ← sum_div, Fintype.card_prod, div_div, Nat.cast_mul, mul_comm]
lemma Exs_equiv (e : α ≃ β) (f : β → ℝ) : Ex (fun a => f (e a)) = Ex f := by
  unfold Ex; rw [Fintype.card_congr e, e.sum_comp]
lemma Exs_cons {l : ℕ} {O : Fin (l + 1) → Type} [∀ t, Fintype (O t)] (f : (∀ t, O t) → ℝ) :
    Ex f = Ex fun a : O 0 => Ex fun b : ∀ t : Fin l, O t.succ => f (Fin.cons a b) := by
  rw [← Exs_equiv (Fin.consEquiv O), Exs_prod]; rfl
/-- a bad first coin costs its probability -/
lemma Exs_step (bad : α → Prop) (f : α × β → ℝ) {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ o, f o ≤ 1)
    (h : ∀ a, ¬ bad a → Ex (fun b => f (a, b)) ≤ c) : Ex f ≤ Pr bad + c := by
  rw [Exs_prod]
  refine le_trans ?_ (add_le_add le_rfl (Exs_const_le (Ω := α) hc))
  rw [Prs_eq, ← Exs_add]
  refine Exs_mono fun a => ?_
  split_ifs with e
  · exact ((Exs_mono fun b => h1 _).trans (Exs_const_le zero_le_one)).trans (by linarith)
  · simpa using h a e
end

lemma amgm_s {l : ℕ} (z : Fin l → ℝ) (hz : ∀ i, 0 ≤ z i) {c : ℝ} (h : ∑ i, z i ≤ c) : ∏ i, z i ≤ (c / l) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hp
  · simp
  have hq : (0 : ℝ) < l := by exact_mod_cast hp
  have key := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (l : ℝ)⁻¹) z
    (fun _ _ => by positivity) (by simp [mul_inv_cancel₀ hq.ne']) (fun i _ => hz i)
  have h2 : (∏ i, z i ^ (l : ℝ)⁻¹) ^ l = ∏ i, z i := by
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (hz i) hp.ne'
  rw [← h2]
  apply pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _)
  rw [← mul_sum] at key
  refine key.trans ?_
  rw [div_eq_inv_mul]; gcongr

lemma prod_Ecl {l : ℕ} (a r : Fin l → ℕ) (ha : ∀ t, 0 < a t) {db : ℕ} (hr : ∑ t, r t ≤ db) {c : ℝ}
    (hc : 0 ≤ c) : ∏ t, ((r t : ℝ) / a t + c) ≤ Ecl a db c := by
  rw [prod_congr rfl (g := fun t => (r t + c * a t) / a t) fun t _ => by
    have := ha t; field_simp, prod_div_distrib]
  refine div_le_div_of_nonneg_right (amgm_s _ (fun _ => by positivity) ?_) (by positivity)
  rw [sum_add_distrib, ← mul_sum]
  gcongr; exact_mod_cast hr

variable {B K W : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W]

lemma gen_deg {ξ : K} (h : IsGenerator B ξ) : (minpoly B ξ).natDegree = finrank B K :=
  have : Module.Finite B K := Module.Finite.of_finite
  (Field.primitive_element_iff_minpoly_natDegree_eq B ξ).1 h
lemma minp_ne (ξ : K) : minpoly B ξ ≠ 0 :=
  have : Module.Finite B K := Module.Finite.of_finite
  minpoly.ne_zero_of_finite B ξ
lemma minp_root {ξ ζ : K} (h : aeval ζ (minpoly B ξ) = 0) : minpoly B ξ = minpoly B ζ :=
  have : Module.Finite B K := Module.Finite.of_finite
  minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (.of_finite B _)) h (minpoly.monic (.of_finite B _))

lemma co_smul {l : ℕ} (ξ : Fin l → K) (f : B[X]) (u : AEval B (Fin l → K) ξ) (t : Fin l) :
    (AEval.of B (Fin l → K) ξ).symm (f • u) t = aeval (ξ t) f * (AEval.of B (Fin l → K) ξ).symm u t := by
  rw [AEval.of_symm_smul, ← aeval_pi_apply₂]; rfl
lemma co_zero {l : ℕ} {ξ : Fin l → K} {u : AEval B (Fin l → K) ξ} :
    u = 0 ↔ ∀ t, (AEval.of B (Fin l → K) ξ).symm u t = 0 := by
  rw [← (AEval.of B (Fin l → K) ξ).symm.map_eq_zero_iff, funext_iff]; rfl

lemma gap_pi {l c : ℕ} {ξ : Fin l → K} (h : ∀ t, c ≤ (minpoly B (ξ t)).natDegree) :
    Gap B (AEval B (Fin l → K) ξ) c :=
  gap_iff.2 fun G hG hd u hu => co_zero.2 fun t => by
    have := co_zero.1 hu t
    rw [co_smul] at this
    exact (mul_eq_zero.1 this).resolve_left fun z =>
      absurd ((h t).trans (natDegree_le_of_dvd (minpoly.dvd B _ z) hG)) (by omega)

lemma Prs_sub (A : Finset K) (p : K → Prop) : Pr (fun ξ : A => p ξ.1) = (#{a ∈ A | p a} : ℝ) / #A := by
  rw [Pr_cast, SampledLists.Pr_sub]; push_cast; congr
lemma Prs_root (A : Finset K) {f : K[X]} (f0 : f ≠ 0) {a : ℕ} (ha : f.natDegree ≤ a) :
    Pr (fun ξ : A => f.eval ξ.1 = 0) ≤ a / #A := by
  rw [Prs_sub A fun ξ => f.eval ξ = 0]
  gcongr
  exact le_trans (by convert SampledLists.roots_le A f0) ha

/-- `z t` bounds the chance that `ξ_t` is a root of `P`, of `g`, or conjugate to an earlier one -/
def Hist (P : K[X]) : (l : ℕ) → (Fin l → Finset K) → (Fin l → ℝ) → B[X] → Prop
  | 0, _, _, _ => True
  | l + 1, A, z, g => Pr (fun ξ : A 0 => P.eval ξ.1 = 0 ∨ aeval ξ.1 g = 0) ≤ z 0 ∧
      ∀ ξ ∈ A 0, Hist P l (fun t => A t.succ) (fun t => z t.succ) (g * minpoly B ξ)

theorem mom_ind {c : ℕ} (u : K → K → K) (P : K[X]) {δ ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) (hδ : 0 ≤ δ)
    (hu : ∀ ξ, P.eval ξ ≠ 0 → Pr (fun α => u ξ α = 0) ≤ δ) :
    ∀ (l : ℕ) (A : Fin l → Finset K) (z : Fin l → ℝ) (g : B[X]),
      (∀ t, ∀ ξ ∈ A t, c ≤ (minpoly B ξ).natDegree) → (∀ t, 0 ≤ z t) → Hist P l A z g →
      ∀ m : (∀ t, A t × K) → ℕ, (∀ o, ∃ G : B[X], G ≠ 0 ∧ G.natDegree ≤ m o ∧
        ∀ t, aeval (o t).1.1 (G * g) * u (o t).1.1 (o t).2 = 0) →
      Ex (fun o => ω ^ m o) ≤ ∏ t, (z t + (δ + ω ^ c)) := by
  intro l
  induction l with
  | zero =>
    intro A z g _ _ _ m _
    rw [Fin.prod_univ_zero]
    exact (Exs_mono fun o => pow_le_one₀ h0 h1).trans (Exs_const_le zero_le_one)
  | succ l ih =>
    intro A z g hA hz hH m hm
    have E0 : 0 ≤ ∏ t : Fin l, (z t.succ + (δ + ω ^ c)) := prod_nonneg fun t _ => by have := hz t.succ; positivity
    rw [Exs_cons, Fin.prod_univ_succ, mul_comm]
    refine (Exs_mono (g := fun o : A 0 × K => (∏ t : Fin l, (z t.succ + (δ + ω ^ c))) *
      if aeval o.1.1 g * u o.1.1 o.2 = 0 then 1 else ω ^ c) fun o => ?_).trans ?_
    · have ih' := ih (fun t => A t.succ) (fun t => z t.succ) (g * minpoly B o.1.1) (fun t => hA t.succ)
        (fun t => hz t.succ) (hH.2 _ o.1.2)
      split_ifs with e
      · rw [mul_one]
        refine ih' (fun o' => m (Fin.cons o o')) fun o' => ?_
        obtain ⟨G, g1, g2, g3⟩ := hm (Fin.cons o o')
        refine ⟨G, g1, g2, fun t => ?_⟩
        have := g3 t.succ
        simp only [Fin.cons_succ, map_mul] at this ⊢
        linear_combination aeval (o' t).1.1 (minpoly B o.1.1) * this
      · have key : ∀ o' : ∀ t : Fin l, A t.succ × K, ∃ G : B[X], G ≠ 0 ∧ G.natDegree + c ≤ m (Fin.cons o o') ∧
            ∀ t, aeval (o' t).1.1 (G * (g * minpoly B o.1.1)) * u (o' t).1.1 (o' t).2 = 0 := fun o' => by
          obtain ⟨G, g1, g2, g3⟩ := hm (Fin.cons o o')
          have := g3 0
          simp only [Fin.cons_zero, map_mul, mul_assoc] at this
          obtain ⟨G', rfl⟩ := minpoly.dvd B _ ((mul_eq_zero.1 this).resolve_right e)
          have G0 := right_ne_zero_of_mul g1
          rw [natDegree_mul (minp_ne _) G0] at g2
          have := hA 0 _ o.1.2
          refine ⟨G', G0, by omega, fun t => ?_⟩
          have := g3 t.succ
          simp only [Fin.cons_succ, map_mul] at this ⊢
          linear_combination this
        have := ih' (fun o' => m (Fin.cons o o') - c) fun o' => by
          obtain ⟨G, g1, g2, g3⟩ := key o'
          exact ⟨G, g1, by omega, g3⟩
        rw [mul_comm]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
        rw [← Exs_mul]
        congr 1; funext o'
        obtain ⟨G, -, g2, -⟩ := key o'
        rw [← pow_add]; congr 1; omega
    · rw [Exs_mul]
      refine mul_le_mul_of_nonneg_left ((Exs_step (fun ξ : A 0 => P.eval ξ.1 = 0 ∨ aeval ξ.1 g = 0) _
        (by positivity) (fun o => ?_) fun ξ hξ => ?_).trans (add_le_add hH.1 le_rfl)) E0
      · split_ifs
        exacts [le_rfl, pow_le_one₀ h0 h1]
      · rw [not_or] at hξ
        refine le_trans ?_ (add_le_add (hu ξ hξ.1) (Exs_const_le (Ω := K) (by positivity)))
        rw [Prs_eq, ← Exs_add]
        refine Exs_mono fun a => ?_
        have : 0 ≤ ω ^ c := by positivity
        by_cases e : u ξ a = 0 <;> simp [e, hξ.2, this]

lemma hist_cl (P : K[X]) : ∀ (l : ℕ) (A : Fin l → Finset K) (g : B[X]),
    (∀ t t', t ≠ t' → ∀ ξ ∈ A t, ∀ ξ' ∈ A t', minpoly B ξ ≠ minpoly B ξ') →
    (∀ t, ∀ ξ ∈ A t, aeval ξ g ≠ 0) → Hist P l A (fun t => (#{a ∈ A t | P.eval a = 0} : ℕ) / #(A t)) g
  | 0, _, _, _, _ => trivial
  | l + 1, A, g, h1, h2 => ⟨(Pr_mono fun ξ h => h.resolve_right (h2 0 _ ξ.2)).trans
      (le_of_eq (by convert Prs_sub (A 0) fun a => P.eval a = 0)),
    fun ξ hξ => hist_cl P l _ _ (fun t t' e => h1 _ _ fun z => e (Fin.succ_injective _ z)) fun t ζ hζ => by
      rw [map_mul]
      exact mul_ne_zero (h2 _ _ hζ) fun z => h1 0 t.succ (Fin.succ_ne_zero t).symm _ hξ _ hζ (minp_root z)⟩

lemma hist_one {P : K[X]} (hP : P ≠ 0) {db c : ℕ} (hd : P.natDegree ≤ db) (hK : finrank B K = c) {a : ℕ} :
    ∀ (l : ℕ) (A : Fin l → Finset K) (g : B[X]) (h : ℕ), (∀ t, #(A t) = a) → g ≠ 0 → g.natDegree ≤ c * h →
    Hist P l A (fun t => ((db + c * (h + t) : ℕ) : ℝ) / a) g
  | 0, _, _, _, _, _, _ => trivial
  | l + 1, A, g, h, h1, h2, h3 => by
    have : Module.Finite B K := Module.Finite.of_finite
    refine ⟨(Pr_mono fun ξ e => ?_).trans ((Prs_root (A 0) (f := P * g.map (algebraMap B K))
      (mul_ne_zero hP (by simpa)) (natDegree_mul_le.trans (add_le_add hd (natDegree_map_le.trans h3)))).trans
        (le_of_eq (by simp [h1]))), fun ξ hξ => ?_⟩
    · simpa [eval_map_algebraMap] using e
    · convert hist_one hP hd hK l (fun t => A t.succ) (g * minpoly B ξ) (h + 1) (fun t => h1 _)
        (mul_ne_zero h2 (minp_ne _)) (natDegree_mul_le.trans (by
          have := minpoly.natDegree_le (A := B) ξ
          rw [mul_add]; omega)) using 4
      simp only [Fin.val_succ]; ring

/-- `ψ` of short samples, from the raw data -/
noncomputable def rawPsi (B : Type) [Field B] [Algebra B K] (e : W → ℕ) (be : W → K) {l : ℕ}
    (A : Fin l → Finset K) (o : ∀ t, A t × K) (i : W) : AEval B (Fin l → K) fun t => (o t).1.1 :=
  AEval.of B (Fin l → K) _ fun t => be i * (o t).2 ^ e i

variable {w : ℕ} {e : W → ℕ} {be : W → K}
lemma co_sum {l : ℕ} (A : Fin l → Finset K) (o : ∀ t, A t × K) (b : W → B[X]) (t : Fin l) :
    (AEval.of B (Fin l → K) _).symm (∑ i, b i • rawPsi B e be A o i) t =
      ∑ i, (o t).2 ^ e i * be i * aeval (o t).1.1 (b i) := by
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [co_smul, rawPsi, LinearEquiv.symm_apply_apply]; ring

theorem col_raw (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent B fun i : {i // e i = t} => be i.1)
    {c l db : ℕ} {A : Fin l → Finset K} (hA : ∀ t, ∀ ξ ∈ A t, c ≤ (minpoly B ξ).natDegree) {ω E : ℝ}
    (h0 : 0 ≤ ω) (h1 : ω ≤ 1) (hE : 0 ≤ E)
    (h : ∀ P : K[X], P ≠ 0 → P.natDegree ≤ db → ∃ z : Fin l → ℝ, (∀ t, 0 ≤ z t) ∧ Hist P l A z (1 : B[X]) ∧
      ∏ t, (z t + ((w - 1 : ℕ) / Fintype.card K + ω ^ c)) ≤ E) : Col B (rawPsi B e be A) db ω E := by
  refine ⟨hE, fun b b0 hd => ?_⟩
  obtain ⟨t, ht⟩ := SampledLists.pk_ne' he hb b0
  obtain ⟨z, z0, z1, z2⟩ := h _ ht (SampledLists.pk_deg _ _ hd t)
  refine (mom_ind (fun ξ α => ∑ i, α ^ e i * be i * aeval ξ (b i)) _ h0 h1 (by positivity) (fun ξ hξ => ?_)
    l A z 1 hA z0 z1 _ fun o => ?_).trans z2
  · have := SampledLists.Pr_pow (c := fun t => (SampledLists.pk (fun i => ((⟨e i, he i⟩ : Fin w), i)) be b t).eval ξ)
      fun z => hξ (congrFun z t)
    simp only [← SampledLists.pk_eval] at this
    rw [Pr_cast]; exact ((Rat.cast_le (K := ℝ)).2 this).trans (le_of_eq (by push_cast; rfl))
  · obtain ⟨G, g1, g2, g3, -⟩ := ord_spec (B := B) (∑ i, b i • rawPsi B e be A o i)
    refine ⟨G, g1.ne_zero, g3.le, fun t => ?_⟩
    have := co_zero.1 g2 t
    rwa [co_smul, co_sum, ← mul_one G] at this

theorem col_cl (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent B fun i : {i // e i = t} => be i.1)
    {c l db : ℕ} {A : Fin l → Finset K} (hA : ∀ t, ∀ ξ ∈ A t, c ≤ (minpoly B ξ).natDegree)
    (hX : ∀ t t', t ≠ t' → ∀ ξ ∈ A t, ∀ ξ' ∈ A t', minpoly B ξ ≠ minpoly B ξ') {ω E : ℝ}
    (h0 : 0 ≤ ω) (h1 : ω ≤ 1) (h : ∀ r : Fin l → ℕ, ∑ t, r t ≤ db →
      ∏ t, ((r t : ℝ) / #(A t) + ((w - 1 : ℕ) / Fintype.card K + ω ^ c)) ≤ E) :
    Col B (rawPsi B e be A) db ω E :=
  col_raw he hb hA h0 h1 (le_trans (prod_nonneg fun _ _ => by positivity) (h 0 (by simp))) fun P P0 hP =>
    ⟨_, fun _ => by positivity, hist_cl P l A 1 hX (by simp), h _ (le_trans (by
      convert SampledLists.roots_sum A (fun t t' z => disjoint_left.2 fun ξ a b => hX t t' z ξ a ξ b rfl) P0) hP)⟩

theorem col_one (he : ∀ i, e i < w) (hb : ∀ t, LinearIndependent B fun i : {i // e i = t} => be i.1)
    {c l db a : ℕ} (hK : finrank B K = c) {A : Fin l → Finset K}
    (hA : ∀ t, ∀ ξ ∈ A t, c ≤ (minpoly B ξ).natDegree) (ha : ∀ t, #(A t) = a) {ω : ℝ}
    (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    Col B (rawPsi B e be A) db ω (Eone l c a db ((w - 1 : ℕ) / Fintype.card K + ω ^ c)) :=
  col_raw he hb hA h0 h1 (prod_nonneg fun _ _ => by positivity) fun P P0 hP =>
    ⟨_, fun _ => by positivity, hist_one P0 hP hK l A 1 0 ha one_ne_zero (by simp), le_of_eq (by
      rw [Eone, prod_range]; simp)⟩

variable {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w')
lemma Short.deg (l) (ξ) (h : ξ ∈ 𝒮.A l) : finrank B K ≤ (minpoly B ξ).natDegree := (gen_deg (𝒮.gen l ξ h)).ge

theorem Short.gap (o : 𝒮.Coins) : Gap B (𝒮.Mod o) (finrank B K) := gap_pi fun l => 𝒮.deg l _ (o l).1.2

theorem Short.col_classes (h : 𝒮.Classes) (db : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    Col B 𝒮.psi db ω (Ecl (fun l => #(𝒮.A l)) db ((w' - 1 : ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  col_cl 𝒮.lt 𝒮.ind 𝒮.deg h h0 h1 fun r hr => prod_Ecl _ r (fun l => card_pos.2 (𝒮.ne l)) hr (by positivity)

theorem Short.col_one {a : ℕ} (h : ∀ l, #(𝒮.A l) = a) (db : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    Col B 𝒮.psi db ω (Eone ℓ (finrank B K) a db ((w' - 1 : ℕ) / Fintype.card K + ω ^ finrank B K)) :=
  ProjQuotientTest.col_one 𝒮.lt 𝒮.ind rfl 𝒮.deg h h0 h1
end ProjQuotientTest
