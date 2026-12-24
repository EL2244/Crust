import ProjectedQuotients.WholeSetCounts
/-! Bad projections: the four kinds. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg)
open PinProtocolCounts (cross)

lemma markov {Ω : Type} [Fintype Ω] {f : Ω → ℝ} (hf : ∀ o, 0 ≤ f o) {c : ℝ} (hc : 0 < c) :
    Pr (fun o => c ≤ f o) ≤ Ex f / c := by
  rw [PolyMultLevels.Pr_eq_sum, Ex, div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_div]
  refine sum_le_sum fun o _ => ?_
  split_ifs with h
  · exact (one_le_div hc).2 h
  · exact div_nonneg (hf o) hc.le
lemma Ex_sum {Ω τ : Type} [Fintype Ω] (Ts : Finset τ) (f : τ → Ω → ℝ) :
    Ex (fun o => ∑ t ∈ Ts, f t o) = ∑ t ∈ Ts, Ex (f t) := by
  simp only [Ex]; rw [sum_comm, sum_div]
lemma Ex_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) : Ex (fun o => c * f o) = c * Ex f := by
  simp only [Ex]; rw [← mul_sum, mul_div_assoc]
lemma Ex_card {Ω τ : Type} [Fintype Ω] (Ts : Finset τ) (ev : τ → Ω → Prop) :
    Ex (fun o => (#{t ∈ Ts | ev t o} : ℝ)) = ∑ t ∈ Ts, Pr (ev t) := by
  simp only [card_filter, Nat.cast_sum, Ex_sum, PolyMultLevels.Pr_eq_sum]
  simp [Ex]
lemma Pr_union {Ω τ : Type} [Fintype Ω] (Ts : Finset τ) (ev : τ → Ω → Prop) :
    Pr (fun o => ∃ t ∈ Ts, ev t o) ≤ ∑ t ∈ Ts, Pr (ev t) := by
  simpa using Pr_count Ts ev one_pos fun a ⟨t, h1, h2⟩ => card_pos.2 ⟨t, mem_filter.2 ⟨h1, h2⟩⟩

variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r : ℕ} {x : ι → B}
  {U : ι → W → B}

lemma tail {u : ℕ} (hn : Fintype.card ι ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    ∑ T ∈ ({T | u ≤ #T} : Finset (Finset ι)), q ^ #T ≤ Real.exp (n * q) * n ^ u / u.factorial * q ^ u := by
  rw [sum_filter, ← powerset_univ, sum_powerset_apply_card fun m => if u ≤ m then q ^ m else 0]
  simp only [smul_ite, smul_zero]
  rw [← sum_filter, show {m ∈ range (#(univ : Finset ι) + 1) | u ≤ m} = Ico u (#(univ : Finset ι) + 1) by
    ext m; simp [and_comm], sum_Ico_eq_sum_range]
  calc _ ≤ ∑ l ∈ range (#(univ : Finset ι) + 1 - u), (n * q) ^ l / l.factorial * (n ^ u / u.factorial * q ^ u) := by
        refine sum_le_sum fun l _ => ?_
        have h1 : ((#(univ : Finset ι)).choose (u + l) : ℝ) ≤ n ^ (u + l) / (u.factorial * l.factorial : ℕ) := by
          refine (Nat.choose_le_pow_div _ _).trans ?_
          gcongr
          · exact hn
          · exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add u l)
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
        push_cast
        field_simp
        ring
    _ ≤ _ := by
        rw [← sum_mul, mul_div_assoc, mul_assoc]
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _

section
variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O : Finset W} {ψ : W → M} {v : M}

lemma Pr_kills_le {S : Finset ι} {ν : ℕ} (h : ν ≤ cost d x U O ψ v S) :
    Pr (fun γ : M × (O → B) →ₗ[B] Fin s → B => ∀ a ∈ IS d x U O ψ v S, γ a = 0) ≤
      1 / (Fintype.card B : ℝ) ^ (s * ν) := by
  have := Q_gt (B := B)
  rw [Pr_kills]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ this.le (Nat.mul_le_mul_left _ h))

/-- `S` is whole with fraction `φ` -/
def Wh (d : ℕ) (x : ι → B) (U : ι → W → B) (O : Finset W) (ψ : W → M) (v : M) (As : ℕ) (φ : Vec B W)
    (S : Finset ι) : Prop :=
  Tr x S ∧ #S = As ∧ NS d x U O ψ v S ≠ ⊥ ∧ ∀ χ ∈ NS d x U O ψ v S, ∃ f : B[X], χ = f • φ

lemma Pr_whole (hM : Gap B M 2) (hn : Fintype.card ι ≤ n) (hA : d ≤ As) {φ : Vec B W} (hφ : IsFrac φ) (u : ℕ) :
    Pr (fun γ : M × (O → B) →ₗ[B] Fin s → B => ∃ S, Wh d x U O ψ v As φ S ∧ u ≤ #{p ∈ S | ¬ Fits x U φ p} ∧
      ∀ a ∈ IS d x U O ψ v S, γ a = 0) ≤
      wt (Fintype.card B) n s (nrm d φ) u / Fintype.card B ^ (s * ord B (defect ψ v φ)) := by
  have hQ := Q_gt (B := B)
  refine (Pr_mono fun γ ⟨S, h1, h2, h3⟩ => ?_).trans ((Pr_union ({T | u ≤ #T} : Finset (Finset ι))
    fun T (γ : M × (O → B) →ₗ[B] Fin s → B) => ∃ S, Wh d x U O ψ v As φ S ∧ {p ∈ S | ¬ Fits x U φ p} = T ∧
      ∀ a ∈ IS d x U O ψ v S, γ a = 0).trans ?_)
  swap
  · exact ⟨_, by simpa using h2, S, h1, rfl, h3⟩
  calc _ ≤ ∑ T ∈ ({T | u ≤ #T} : Finset (Finset ι)), (1 / (Fintype.card B : ℝ) ^ s) ^ #T *
          (1 / Fintype.card B ^ (s * (nrm d φ + ord B (defect ψ v φ)))) := by
        refine sum_le_sum fun T _ => ?_
        by_cases h : ∃ S, Wh d x U O ψ v As φ S ∧ {p ∈ S | ¬ Fits x U φ p} = T
        · obtain ⟨S₀, ⟨a1, a2, a3, a4⟩, rfl⟩ := h
          refine (Pr_mono fun γ ⟨S, ⟨b1, b2, b3, b4⟩, b5, b6⟩ a ha => b6 a (whole_image hM b1 (by omega) hφ b3 b4
            a1 (by omega) (fun p hp hf => filter_subset _ _ (b5 ▸ mem_filter.2 ⟨hp, hf⟩)) ha)).trans
            ((Pr_kills_le (whole_cost hM a1 (by omega) hφ a3 a4).1).trans (le_of_eq ?_))
          ring
        · rw [Pr_false fun γ ⟨S, h1, h2, _⟩ => h ⟨S, h1, h2⟩]
          positivity
    _ ≤ _ := by
        rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (tail hn (by positivity)) (by positivity)).trans (le_of_eq ?_)
        rw [wt, w0, mul_one_div]
        ring_nf

lemma Pr_high (hM : Gap B M 2) (hn : Fintype.card ι ≤ n) {ρ : ℕ} (hA : d + ρ ≤ As) :
    Pr (fun γ : M × (O → B) →ₗ[B] Fin s → B => ∃ S, Tr x S ∧ #S = As ∧ ρ ≤ cost d x U O ψ v S ∧
      ∀ a ∈ IS d x U O ψ v S, γ a = 0) ≤ bb n d As ρ / Fintype.card B ^ (s * ρ) := by
  have hQ := Q_gt (B := B)
  refine (Pr_count {T ∈ powersetCard (d + ρ) (univ : Finset ι) | ρ ≤ cost d x U O ψ v T}
    (fun T γ => ∀ a ∈ IS d x U O ψ v T, γ a = 0) (Nat.choose_pos (by omega : d ≤ As - ρ))
    fun γ ⟨S, h1, h2, h3, h4⟩ => ?_).trans ?_
  swap
  · subst h2
    refine (cost_count hM h1 h3 hA).trans (card_le_card fun T hT => ?_)
    simp only [mem_filter, mem_powersetCard] at hT ⊢
    exact ⟨⟨⟨subset_univ _, hT.1.2⟩, hT.2.2⟩, fun a ha => h4 a (IS_mono hM h1 hT.1.1 hT.2.1 ha)⟩
  · rw [bb, div_right_comm]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_le (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul, mul_one_div]
    gcongr
    exact (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
end

variable {R R' : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
  [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
  {O : Finset W} {ψ : W → R} {v : R} {ψ' : W → R'} {v' : R'}

omit [Fintype B] [Finite R] [Finite R'] in
lemma defect_pair (φ : Vec B W) :
    defect (fun i => (ψ i, ψ' i)) (v, v') φ = (defect ψ v φ, defect ψ' v' φ) :=
  Prod.ext (by simp [defect_apply, Prod.fst_sum]) (by simp [defect_apply, Prod.snd_sum])

/-- `𝒮_ν` -/
noncomputable def spSet (d : ℕ) (x : ι → B) (U : ι → W → B) (ψ : W → R) (j ν : ℕ) : Finset (Finset ι) :=
  {T ∈ {T ∈ powersetCard (d + j) univ | Tr x T} | ∃ v : R,
    finrank B (VS d x U T) ≤ finrank B (kerOn ψ v (VS d x U T)) + ν ∧ Rank2 (kerOn ψ v (VS d x U T))}

lemma Pr_split (hM : Gap B (R × R') 2) {ν j : ℕ} (h1 : ν + 2 ≤ j) (h2 : d + j ≤ As) :
    Pr (fun γ : (R × R') × (O → B) →ₗ[B] Fin s → B => ∃ S, Tr x S ∧ #S = As ∧
      cost d x U O (fun i => (ψ i, ψ' i)) (v, v') S = ν ∧ Rank2 (NS d x U O (fun i => (ψ i, ψ' i)) (v, v') S) ∧
      ∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, γ a = 0) ≤
      1 / (Fintype.card B ^ (s * ν) * (As - ν - 2).choose (As - d - j)) * #(spSet d x U ψ j ν) := by
  have hQ := Q_gt (B := B)
  refine (Pr_count {T ∈ spSet d x U ψ j ν | ν ≤ cost d x U O (fun i => (ψ i, ψ' i)) (v, v') T}
    (fun T γ => ∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') T, γ a = 0)
    (Nat.choose_pos (by omega : As - d - j ≤ As - ν - 2)) fun γ ⟨S, a1, a2, a3, a4, a5⟩ => ?_).trans ?_
  swap
  · subst a2
    refine (split_count hM a1 a3 a4 h1 h2).trans (card_le_card fun T hT => ?_)
    simp only [spSet, mem_filter, mem_powersetCard] at hT ⊢
    obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ := hT
    have hT := PinProtocolCounts.Tr.mono a1 t1
    have le : NS d x U O (fun i => (ψ i, ψ' i)) (v, v') T ≤ kerOn ψ v (VS d x U T) := fun φ h =>
      ⟨NS_le h, congrArg Prod.fst ((defect_pair φ).symm.trans (mem_NS.1 h).2.1)⟩
    refine ⟨⟨⟨⟨⟨subset_univ _, t2⟩, hT⟩, v, ?_, ?_⟩, t4.ge⟩, fun a ha => a5 a (IS_mono hM a1 t1 t3 ha)⟩
    · have := VS_fin (U := U) hT t3
      have : FiniteDimensional B (kerOn ψ v (VS d x U T)) := Submodule.finiteDimensional_of_le inf_le_left
      have := Submodule.finrank_mono le
      have := cost_add (U := U) (O := O) (ψ := fun i => (ψ i, ψ' i)) (v := (v, v')) hM hT t3
      rw [VS_rank hT t3]
      omega
    · obtain ⟨a, ha, b, hb, e⟩ := t5
      exact ⟨a, le ha, b, le hb, e⟩
  · rw [← div_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_le (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul, mul_comm]
    gcongr
    exact filter_subset _ _

omit [Fintype B] in
lemma miss_le {S : Finset ι} (hS : Tr x S) (φ : Vec B W) : miss x U #S φ ≤ #{p ∈ S | ¬ Fits x U φ p} := by
  have hc : #{p ∈ S | Fits x U φ p} + #{p ∈ S | ¬ Fits x U φ p} = #S := card_filter_add_card_filter_not _
  have h1 := card_image_of_injOn (f := x) (PinProtocolCounts.Tr.mono hS (filter_subset (fun p => Fits x U φ p) S))
  have h2 := card_le_card (image_subset_image (f := x)
    (filter_subset_filter (fun p => Fits x U φ p) (subset_univ S)))
  unfold miss
  omega

/-- the candidates -/
noncomputable def cands (d : ℕ) (x : ι → B) (U : ι → W → B) (As r : ℕ) : Finset (Vec B W) :=
  {φ ∈ (PinProtocolCounts.fin_nrm (F := B) (R := W) d r).toFinset | Cand d x U As r φ}
lemma mem_cands {φ : Vec B W} : φ ∈ cands d x U As r ↔ Cand d x U As r φ := by
  rw [cands, mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨le_of_add_le_left h.2, h⟩⟩

/-- Every `A`-set is of high cost, split, or whole with a candidate. -/
lemma kinds (hM : Gap B (R × R') 2) (hA : d + 1 + r ≤ As) {S : Finset ι} (hS : Tr x S) (hc : #S = As) :
    r + 1 ≤ cost d x U O (fun i => (ψ i, ψ' i)) (v, v') S ∨
    (cost d x U O (fun i => (ψ i, ψ' i)) (v, v') S ∈ costs d As r ∧
      Rank2 (NS d x U O (fun i => (ψ i, ψ' i)) (v, v') S)) ∨
    ∃ φ ∈ cands d x U As r, ord B (defect ψ v φ) ≤ r ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r ∧
      Wh d x U O (fun i => (ψ i, ψ' i)) (v, v') As φ S := by
  subst hc
  refine (le_or_gt _ _).imp_right fun h => ?_
  have hd : d ≤ #S := by omega
  have := VS_fin (U := U) hS hd
  have : FiniteDimensional B (NS d x U O (fun i => (ψ i, ψ' i)) (v, v') S) :=
    Submodule.finiteDimensional_of_le NS_le
  have h1 := cost_add (U := U) (O := O) (ψ := fun i => (ψ i, ψ' i)) (v := (v, v')) hM hS hd
  refine (em _).imp (fun h2 => ⟨?_, h2⟩) fun h2 => ?_
  · have := h2.two_le
    exact mem_filter.2 ⟨mem_range.2 h, by omega⟩
  · have h0 : NS d x U O (fun i => (ψ i, ψ' i)) (v, v') S ≠ ⊥ := fun e => by
      rw [e, finrank_bot] at h1; omega
    obtain ⟨φ, f1, f2⟩ := whole_frac hS hd NS_le h0 h2
    have h3 := (whole_cost hM hS hd f1 h0 f2).1
    have h4 := miss_le (U := U) hS φ
    have h5 := ord_map_le (LinearMap.fst B[X] R R') (defect (fun i => (ψ i, ψ' i)) (v, v') φ)
    rw [defect_pair] at h3 h5
    exact ⟨φ, mem_cands.2 ⟨f1, by omega⟩, h5.trans (by omega), by omega, hS, rfl, h0, f2⟩
end ProjQuotientTest
