import PolyMultipliers.OracleProofDefinitions
import PolyMultipliers.ListProperty
/-! Packed rows: a claim that weighs the halves of each symbol apart. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I W A O Ch : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W] [Fintype A]
  [Fintype Ch] {Dom : Finset B} {As μ : ℕ}

lemma rat_cross {p q p' q' : B[X]} (hq : q ≠ 0) (hq' : q' ≠ 0) :
    rat p / rat q = rat p' / rat q' ↔ p * q' = p' * q := by
  rw [div_eq_div_iff (rat_ne hq) (rat_ne hq'), ← rat_inj.eq_iff]; simp only [rat, map_mul]

section
variable {τ : B →+* B} {lam lam' : A → B} {E E' : B[X]} {P P' : W → B[X]}

lemma halves_congr (hE : E ≠ 0) (hE' : E' ≠ 0) (h : ∀ i, rat (P i) / rat E = rat (P' i) / rat E') :
    halves τ lam lam' E P = halves τ lam lam' E' P' := _root_.funext fun j => by
  have := congrArg (Polynomial.map τ) ((rat_cross hE hE').1 (h j.1))
  rw [Polynomial.map_mul, Polynomial.map_mul, ← rat_cross (map_ne_zero hE) (map_ne_zero hE')] at this
  rw [halves, halves, h, this]

lemma halves_eq (hE : E ≠ 0) (j : W × A) : halves τ lam lam' E P j =
    rat (C (lam j.2) * (E.map τ * P j.1) + C (lam' j.2) * (E * (P j.1).map τ)) / rat (E * E.map τ) := by
  have a := rat_ne hE
  have b := rat_ne (map_ne_zero (f := τ) hE)
  simp only [halves, rat, map_add, map_mul] at a b ⊢
  field_simp

lemma halves_deg {n d : ℕ} (hE : E.natDegree ≤ d) (hP : ∀ i, (P i).degree < n) (j : W × A) :
    (C (lam j.2) * (E.map τ * P j.1) + C (lam' j.2) * (E * (P j.1).map τ)).degree < (n + d : ℕ) :=
  deg_add_lt (deg_mul_lt (natDegree_C _).le (deg_mul_lt (natDegree_map_le.trans hE) (hP _) le_rfl) le_rfl)
    (deg_mul_lt (natDegree_C _).le (deg_mul_lt hE (by rw [degree_map]; exact hP _) le_rfl) le_rfl)

lemma Frac.halves {k n : ℕ} {S : Finset Dom} {U : W → Dom → B} {V : W × A → Dom → B}
    (h : Frac k n S U E P) (hD : ∀ x : Dom, τ x = x)
    (hV : ∀ j x, V j x = lam j.2 * U j.1 x + lam' j.2 * τ (U j.1 x)) :
    Frac k (n + n) S V (E * E.map τ)
      fun j => C (lam j.2) * (E.map τ * P j.1) + C (lam' j.2) * (E * (P j.1).map τ) := by
  have e : ∀ (p : B[X]) (x : Dom), ev (p.map τ) x = τ (ev p x) := fun p x => by
    simp only [ev, Algebra.algebraMap_self, RingHom.id_apply]
    conv_lhs => rw [← hD x]
    exact eval_map_apply _ _
  refine ⟨mul_ne_zero h.ne (map_ne_zero h.ne), natDegree_mul_le_of_le h.degD
    (natDegree_map_le.trans h.degD), fun j => add_assoc k n n ▸ halves_deg h.degD h.degP j,
    fun j x hx => ?_⟩
  simp only [ev_add, ev_mul, ev_C, e, hV, ← h.eq _ x hx, map_mul]
  ring

lemma Split.Height.halves {σ : Split B B I μ} {H r' : ℕ} (hσ : σ.sg.map τ = σ.sg) (hE : E ≠ 0)
    (h : σ.Height H r' fun i => rat (P i) / rat E) : σ.Height H (2 * r') (halves τ lam lam' E P) := by
  obtain ⟨Δ, Q, h0, h1, h2⟩ := h
  have hs := σ.aeval_ne h0
  have hd : (aeval σ.sg Δ).natDegree ≤ μ * r' := by
    rw [natDegree_aeval, σ.deg, mul_comm]; exact Nat.mul_le_mul_left _ h1
  refine ⟨Δ * Δ.map τ, _, mul_ne_zero h0 (map_ne_zero h0), (natDegree_mul_le_of_le h1
    (natDegree_map_le.trans h1)).trans (two_mul _).ge, fun j => ⟨deg_lt_mono
      (halves_deg (τ := τ) (lam := lam) (lam' := lam') hd (fun i => (h2 i).1) j) (le_of_eq (by ring)), ?_⟩⟩
  rw [halves_congr hE hs fun i => (h2 i).2, halves_eq hs, map_mul (aeval σ.sg)]
  simp only [← comp_eq_aeval, map_comp, hσ]
end

theorem halves_dual {τ : B →+* B} {t : B} (h : τ t ≠ t) : ∃ lam lam' : Fin 2 → B,
    ∀ a b, lam a * ![1, t] b + lam' a * τ (![1, t] b) = if a = b then 1 else 0 := by
  have := sub_ne_zero.2 h.symm
  refine ⟨![-τ t / (t - τ t), 1 / (t - τ t)], ![t / (t - τ t), -1 / (t - τ t)], fun a b => ?_⟩
  fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

theorem packed_list [FiniteDimensional B F] (σ : Split B B I μ) {H t d ℒ : ℕ} {εz : ℝ≥0}
    {τ : B →+* B} (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {θ lam lam' : A → B}
    (hθ : ∀ a b, lam a * θ b + lam' a * τ (θ b) = if a = b then 1 else 0)
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t)
    (hA : μ * H + finrank B F * μ + t + 2 * (finrank B F * μ + d) ≤ As)
    (hℒ : pack Dom As (μ * H + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => z χ)
      (μ * H + finrank B F * μ + t) As (CommonDenom (μ * H + finrank B F * μ) d) εz)
    {Z : Finset F} {Mu : O → F → W × A → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ j, (Mu o ζ j).natDegree ≤ finrank B F * μ + t)
    (Sol : Solver (μ * H + finrank B F * μ) d Dom W Unit) :
    let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
    let ψ := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) j =>
      Mu p.out p.ζ j + m p.ζ * (C (θ j.2) * z p.late j.1)
    let S := fun p G => passing univ (fun j x => (p.past j x).1) (ψ p) G
    let row := fun (p : Hand (W × A → Dom → {b // τ b = b}) O F Ch) i (_ : Unit) x =>
      ev (m p.ζ) x * ∑ a, θ a * (p.past (i, a) x).1
    ∃ Λ, ListProperty σ H ℒ (2 * (finrank B F + d)) (.send _ .done) Λ 0 Z εz
      (fun p (G : B[X]) => G.degree < (μ * H + finrank B F * μ + t : ℕ) ∧ As ≤ #(S p G))
      (fun _ G => G) ψ fun p G => halves τ lam lam' (m p.ζ * Sol.D (row p) (S p G))
        fun i => Sol.P (row p) (S p G) (i, ()) := by
  intro m ψ S row
  let Ls : (W × A → Dom → {b // τ b = b}) → Set (W × A → RatFunc B) := fun V => {φ |
    ∃ (T : Finset Dom) (ζ : F) (D : B[X]) (P : W → B[X]), As ≤ #T ∧ Frac (μ * H + finrank B F * μ) d T
      (fun i x => ev (m ζ) x * ∑ a, θ a * (V (i, a) x).1) D P ∧ φ = halves τ lam lam' (m ζ * D) P}
  have hl : ∀ V, (Ls V).encard ≤ ℒ := fun V => by
    choose! T ζ D P hT using fun φ (h : φ ∈ Ls V) => h
    refine (encard_le_pack T (by omega) (fun φ h => (hT φ h).1) fun φ h φ' h' hc => ?_).trans
      (Nat.cast_le.2 hℒ)
    have a := ((hT φ h).2.1.unmask (mask_ne σ _) (mask_deg σ _)).subset (inter_subset_left (s₂ := T φ'))
    have b := ((hT φ' h').2.1.unmask (mask_ne σ _) (mask_deg σ _)).subset (inter_subset_right (s₁ := T φ))
    exact (hT φ h).2.2.trans ((halves_congr a.ne b.ne (a.fracs_eq b hc)).trans (hT φ' h').2.2.symm)
  have hf := fun V => Set.finite_of_encard_le_coe (hl V)
  refine ⟨fun V => (hf V).toFinset, fun V => ⟨?_, fun φ hφ => ?_, fun o h =>
    Proto.rbr_coin_of_forall fun ζ => ?_⟩⟩
  · have := hl V
    rwa [(hf V).encard_eq_coe_toFinset_card, Nat.cast_le] at this
  · obtain ⟨T, ζ, D, P, -, b, rfl⟩ := (hf V).mem_toFinset.1 hφ
    refine Split.Height.halves hσ (mul_ne_zero (mask_ne σ ζ) b.ne) ?_
    obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) b.ne b.degD
    rw [finrank_self, one_mul] at h1 h2
    have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
    refine ⟨minpoly B ζ * N, fun i => D' * P i, mul_ne_zero (minpoly.ne_zero_of_finite B ζ) hN.ne_zero,
      natDegree_mul_le_of_le (minpoly.natDegree_le _) h1, fun i => ⟨?_, ?_⟩⟩
    · dsimp only
      rw [← σ.asm_cmp (D' * P i), ← add_assoc]
      exact σ.asm_deg (h2 (H + finrank B F) _ (by rw [mul_add, mul_comm μ (finrank B F)]; exact b.degP i))
    · have := rat_ne hD'
      rw [map_mul, ← e, ← mul_assoc, mul_comm _ D']
      simp only [rat, map_mul _ D'] at this ⊢
      rw [mul_div_mul_left _ _ this]
  refine ⟨_, hC (fun _ _ x => ∑ j, ev (Mu o ζ j) x * (V j x).1) (Set.mem_univ _)
    (fun i _ x => ev (m ζ) x * ∑ a, θ a * (V (i, a) x).1), fun χ hχ G ⟨hG, hS⟩ => ?_⟩
  have hF' := Sol.spec _ _ (not_not.1 hχ (fun _ _ => G) (fun _ _ => hG) _ (fun x hx => by
    refine mem_agree.2 fun _ _ => (mem_filter.1 hx).2.trans ?_
    simp only [ψ, ev_add, ev_mul, ev_C, add_mul, sum_add_distrib, Algebra.algebraMap_self,
      RingHom.id_apply, mul_sum]
    rw [Fintype.sum_prod_type (f := fun j : W × A => ev (m ζ) x * (θ j.2 * ev (z χ j.1) x) * (V j x).1)]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)) hS)
  dsimp only [row] at hS hF' ⊢
  generalize Sol.D _ _ = D₀ at hF' ⊢
  generalize Sol.P _ _ = P₀ at hF' ⊢
  have hF : Frac (μ * H + finrank B F * μ) d _
      (fun i x => ev (m ζ) x * ∑ a, θ a * (V (i, a) x).1) D₀ fun i => P₀ (i, ()) :=
    ⟨hF'.ne, hF'.degD, fun i => hF'.degP (i, ()), fun i => hF'.eq (i, ())⟩
  refine ⟨(hf V).mem_toFinset.2 ⟨_, ζ.1, _, _, hS, hF, rfl⟩, by_contra fun hn => ?_⟩
  have h1 := hF.unmask (mask_ne σ _) (mask_deg σ _)
  have h2 := h1.halves (V := fun j x => (V j x).1) (lam := lam) (lam' := lam') hD fun j x => by
    simp only [map_sum, map_mul, (V _ x).2, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, hθ]
    simp
  simp only [halves_eq h1.ne] at hn
  have := passing_lt h2 (fun j => natDegree_add_le_of_degree_le (hM o ζ ζ.2 j) (natDegree_mul_le_of_le
    (mask_deg σ ζ.1) ((natDegree_C_mul_le _ _).trans (hz χ j.1)))) (add_assoc (μ * H) _ t ▸ hG) hn
  simp only [S, passing, ψ, m, filter_filter, and_self] at this hS
  omega

theorem list_no_parameters {d₀ ω A₀ : ℕ} (hd : 0 < d₀) (hn : 0 < #Dom) (hω : 0 < ω) {ϑ : ℝ}
    (hϑ : ϑ = (ω + 1 / 2) * √(#Dom / d₀)) (h₁ : d₀ + 1 ≤ A₀) (h₂ : ϑ * d₀ / ω ≤ A₀) (V : Dom → F) :
    {g : degreeLT F (d₀ + 1) | A₀ ≤ #{x | ev g.1 x = V x}}.encard ≤ (⌈ϑ⌉₊ - 1 : ℕ) := by
  refine (encard_le_pack (κ := d₀ + 1) (fun g : degreeLT F (d₀ + 1) => {x | ev g.1 x = V x}) h₁ (fun _ h => h)
    fun g _ g' _ hc => Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev (deg_lt_mono (deg_sub_lt
      (mem_degreeLT.1 g.2) (mem_degreeLT.1 g'.2)) hc) fun x hx => ?_))).trans
    (Nat.cast_le.2 (Nat.le_sub_one_of_lt ((Nat.lt_ceil (a := ϑ)).2 ?_)))
  · simp only [mem_inter, mem_filter, mem_univ, true_and] at hx
    rw [ev_sub, hx.1, hx.2, sub_self]
  have d0 : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have n0 : (0 : ℝ) < #Dom := by exact_mod_cast hn
  have w0 : (0 : ℝ) < ω := by exact_mod_cast hω
  have a0 : (0 : ℝ) < A₀ := by exact_mod_cast (Nat.succ_pos _).trans_le h₁
  obtain ⟨s, hs⟩ : ∃ s, s = √((#Dom : ℝ) / d₀) := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
  have e : (#Dom : ℝ) = s * (s * d₀) := by
    rw [← mul_assoc, hs, Real.mul_self_sqrt (by positivity)]; field_simp
  rw [← hs] at hϑ
  rw [div_le_iff₀ w0, hϑ, mul_assoc] at h₂
  obtain ⟨u, hu⟩ : ∃ u, u = s * d₀ := ⟨_, rfl⟩
  have u0 : 0 < u := hu ▸ mul_pos s0 d0
  have e2 : (#Dom : ℝ) * d₀ = u ^ 2 := by rw [e, hu]; ring
  rw [← hu] at e h₂
  obtain ⟨c, c0, hc⟩ : ∃ c, 0 ≤ c ∧ (A₀ : ℝ) * ω = (ω + 1 / 2) * u + c := ⟨_, sub_nonneg.2 h₂, by ring⟩
  have key : u * A₀ ≤ (ω + 1 / 2) * (A₀ ^ 2 - u ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos w0 2)
    have : (ω : ℝ) ^ 2 * ((ω + 1 / 2) * (A₀ ^ 2 - u ^ 2)) - ω ^ 2 * (u * A₀) =
        (ω + 1 / 2) * (u ^ 2 / 4 + c ^ 2) + u * c * (2 * ω ^ 2 + ω + 1 / 2) := by
      have h : (ω : ℝ) ^ 2 * ((ω + 1 / 2) * (A₀ ^ 2 - u ^ 2)) - ω ^ 2 * (u * A₀) =
        (ω + 1 / 2) * ((A₀ * ω) ^ 2 - ω ^ 2 * u ^ 2) - ω * u * (A₀ * ω) := by ring
      rw [h, hc]; ring
    exact sub_nonneg.1 (this ▸ by positivity)
  have den : (0 : ℝ) < A₀ ^ 2 - u ^ 2 :=
    pos_of_mul_pos_left ((mul_pos u0 a0).trans_le (key.trans_eq (mul_comm _ _))) (by positivity)
  have := pack_le (Dom := Dom) (j := 0) (Nat.succ_pos d₀) h₁ (by simpa [e2] using den)
  refine this.trans_lt ?_
  simp only [Nat.choose_zero_right, div_one, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_succ, add_sub_cancel_right, e2, zero_add]
  rw [div_lt_iff₀ den, hϑ, e]
  nlinarith [mul_le_mul_of_nonneg_left key s0.le, mul_pos (mul_pos s0 u0) d0]

theorem seeds_denominator {K M : Type} (Ω : Type) [Field K] [Field Ω] [Algebra B K] [Algebra K Ω]
    [Algebra B Ω] [IsScalarTower B K Ω] [Infinite Ω] [Fintype M] {ρ₀ k r : ℕ} {Xb : Fin ρ₀ → K[X]}
    (hX : LinearIndependent K Xb) (hd : ∀ j, (Xb j).natDegree ≤ r) {U : W → M → Dom → B}
    {S : Finset Dom} (hS : k + 3 * r ≤ #S) (h : ∀ i : Fin ρ₀ → W, ∃ c : Fin ρ₀ → Ω, c ≠ 0 ∧
      Fits (k + r) S fun m x => ∑ j, c j * (algebraMap K Ω (ev (Xb j) x) * algebraMap B Ω (U (i j) m x))) :
    CommonDenom k r U S := by
  obtain ⟨J, G, ν, h1, h2, h3, h4⟩ := not_full (ρ := ρ₀) (ι := Fin ρ₀) (R := Eq) (v := word Ω Xb U)
    (N := k + r) (S := S) (by simp) fun ⟨f, ⟨g, hg, hR⟩, hf⟩ => by
      let e := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
      obtain ⟨c, c0, hc⟩ := h fun j => (f (e.symm j)).2
      refine c0 (_root_.funext fun j => ?_)
      have := hf (fun t => c (e t)) (by
        show Fits _ _ _
        convert hc using 1
        funext m x
        conv_rhs => rw [← e.sum_comp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, word, pm_apply, ev_map, lift,
          e.symm_apply_apply, ← hR]
        rfl)
      simpa using congrFun this (e.symm j)
  rw [Fintype.card_fin] at h3
  refine stepCommon_large (E := Ω) hS fun a => ?_
  obtain ⟨c, c1, j, hj, c2⟩ : ∃ c : Fin ρ₀ → Ω, ∑ j ∈ J, c j • pm ((Xb j).map (algebraMap K Ω))
      (∑ i, a i • lift Ω U i) ∈ RS (k + r) S ∧ ∃ j ∈ J, c j ≠ 0 := by
    by_contra hn
    have := rank_of_indep (fun j => pm ((Xb j).map (algebraMap K Ω)) (∑ i, a i • lift Ω U i))
      (RS (k + r) S) J (fun c hc j hj => by_contra fun h0 => hn ⟨c, hc, j, hj, h0⟩) G h1 fun j hj => by
        simp only [map_sum, map_smul]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h2 j hj j i rfl)
    omega
  refine ⟨∑ j ∈ J, c j • (Xb j).map (algebraMap K Ω), denom_iff.2 ⟨fun e => c2
    (linearIndependent_iff'.1 (map_indep (E := Ω) hX) J c e j hj), natDegree_sum_le_of_forall_le _ _
      fun j _ => (natDegree_smul_le _ _).trans (natDegree_map_le.trans (hd j)), ?_⟩⟩
  rw [map_sum, LinearMap.sum_apply]
  convert c1 using 2 with j
  rw [map_smul, LinearMap.smul_apply]
  congr 2
  funext m x
  simp [lift]
end PolyMultLevels
