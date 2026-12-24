import ProjectedQuotients.MaskDefinitions
import ProjectedQuotients.CertifiedRowConclusion
import ProjectedQuotients.CompiledKnowledge
/-! Other mask coefficients: the argument of `general_sample_names`, with affine events. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg IsGenerator Proto LastRound)
open PinProtocolCounts (cross)
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r c : ℕ} {x : ι → B}
  {U : ι → W → B}
section
variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O : Finset W} {ψ : W → M} {v : M} {γO : (O → B) →ₗ[B] Fin s → B} {S : Finset ι}

lemma Pr_kills_leM {ν : ℕ} (h : ν ≤ cost d x U ∅ ψ v S) :
    Pr (fun γ : M →ₗ[B] Fin s → B => ∀ a ∈ IS d x U O ψ v S, γ.coprod γO a = 0) ≤
      1 / (Fintype.card B : ℝ) ^ (s * ν) := by
  have := Q_gt (B := B)
  have : Module.Finite B M := .of_finite
  by_cases e : ∃ γ : M →ₗ[B] Fin s → B, ∀ a ∈ IS d x U O ψ v S, γ.coprod γO a = 0
  swap
  · rw [Pr_false fun γ h => e ⟨γ, h⟩]; positivity
  obtain ⟨γ₀, h0⟩ := e
  let V := (IS d x U O ψ v S).map (LinearMap.fst B _ _)
  have le : IS d x U ∅ ψ v S ≤ V.map (LinearMap.inl B _ _) := by
    rintro _ ⟨φ, h, rfl⟩
    exact ⟨_, ⟨_, ⟨φ, h, rfl⟩, rfl⟩, Prod.ext rfl (Subsingleton.elim _ _)⟩
  have k : ν ≤ finrank B V := h.trans ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _))
  refine (Pr_mono fun γ h => ?_).trans ((PolyMultLevels.Pr_equiv (Equiv.subRight γ₀) fun γ => ∀ a ∈ V, γ a = 0).trans_le
    ((Pr_kills V s).trans_le (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by assumption : (1 : ℝ) < _).le (Nat.mul_le_mul_left _ k)))))
  rintro _ ⟨a, ha, rfl⟩
  exact sub_eq_zero.2 (add_right_cancel ((h a ha).trans (h0 a ha).symm))

theorem whole_imageM (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} (hφ : IsFrac φ)
    (h0 : NS d x U ∅ ψ v S ≠ ⊥) (h : ∀ χ ∈ NS d x U ∅ ψ v S, ∃ f : B[X], χ = f • φ)
    {S' : Finset ι} (hS' : Tr x S') (hd' : d ≤ #S') (hT : ∀ p ∈ S', ¬ Fits x U φ p → p ∈ S) :
    IS d x U O ψ v S' ≤ IS d x U O ψ v S := by
  obtain ⟨h1, h2⟩ := whole_cost hM hS hd hφ h0 h
  have hc : #{p ∈ S | Fits x U φ p} + #{p ∈ S | ¬ Fits x U φ p} = #S := card_filter_add_card_filter_not _
  rw [IS_eq hM hS hd, IS_eq hM hS' hd']
  refine PinProtocolCounts.extend fun y hy => ?_
  obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
  obtain ⟨μ, m1, m2, m3⟩ := canon (d := d) (O := O) (ψ := ψ) (v := v) (S := {p ∈ S | Fits x U φ p}) hM
    (PinProtocolCounts.Tr.mono hS (filter_subset _ _)) hφ (fun p hp => (mem_filter.1 hp).2) (by omega)
    (by_contra fun e => y2 (hT y y1 e)) fun e => y2 (mem_filter.1 e).1
  refine ⟨μ, PinProtocolCounts.dual_mono (insert_subset_insert _ (filter_subset _ _)) m1, m2, ?_⟩
  rw [Fintype.linearCombination_apply, m3]
  exact zero_mem _

lemma Pr_wholeM (hM : Gap B M 2) (hn : Fintype.card ι ≤ n) (hA : d ≤ As) {φ : Vec B W} (hφ : IsFrac φ) (u : ℕ) :
    Pr (fun γ : M →ₗ[B] Fin s → B => ∃ S, Wh d x U ∅ ψ v As φ S ∧ u ≤ #{p ∈ S | ¬ Fits x U φ p} ∧
      ∀ a ∈ IS d x U O ψ v S, γ.coprod γO a = 0) ≤
      wt (Fintype.card B) n s (nrm d φ) u / Fintype.card B ^ (s * ord B (defect ψ v φ)) := by
  have hQ := Q_gt (B := B)
  refine (Pr_mono fun γ ⟨S, h1, h2, h3⟩ => ?_).trans ((Pr_union ({T | u ≤ #T} : Finset (Finset ι))
    fun T (γ : M →ₗ[B] Fin s → B) => ∃ S, Wh d x U ∅ ψ v As φ S ∧ {p ∈ S | ¬ Fits x U φ p} = T ∧
      ∀ a ∈ IS d x U O ψ v S, γ.coprod γO a = 0).trans ?_)
  swap
  · exact ⟨_, by simpa using h2, S, h1, rfl, h3⟩
  calc _ ≤ ∑ T ∈ ({T | u ≤ #T} : Finset (Finset ι)), (1 / (Fintype.card B : ℝ) ^ s) ^ #T *
          (1 / Fintype.card B ^ (s * (nrm d φ + ord B (defect ψ v φ)))) := by
        refine sum_le_sum fun T _ => ?_
        by_cases h : ∃ S, Wh d x U ∅ ψ v As φ S ∧ {p ∈ S | ¬ Fits x U φ p} = T
        · obtain ⟨S₀, ⟨a1, a2, a3, a4⟩, rfl⟩ := h
          refine (Pr_mono fun γ ⟨S, ⟨b1, b2, b3, b4⟩, b5, b6⟩ a ha => b6 a (whole_imageM hM b1 (by omega) hφ b3 b4
            a1 (by omega) (fun p hp hf => filter_subset _ _ (b5 ▸ mem_filter.2 ⟨hp, hf⟩)) ha)).trans
            ((Pr_kills_leM (whole_cost hM a1 (by omega) hφ a3 a4).1).trans (le_of_eq ?_))
          ring
        · rw [Pr_false fun γ ⟨S, h1, h2, _⟩ => h ⟨S, h1, h2⟩]
          positivity
    _ ≤ _ := by
        rw [← sum_mul]
        refine (mul_le_mul_of_nonneg_right (tail hn (by positivity)) (by positivity)).trans (le_of_eq ?_)
        rw [wt, w0, mul_one_div]
        ring_nf

lemma Pr_highM (hM : Gap B M 2) (hn : Fintype.card ι ≤ n) {ρ : ℕ} (hA : d + ρ ≤ As) :
    Pr (fun γ : M →ₗ[B] Fin s → B => ∃ S, Tr x S ∧ #S = As ∧ ρ ≤ cost d x U ∅ ψ v S ∧
      ∀ a ∈ IS d x U O ψ v S, γ.coprod γO a = 0) ≤ bb n d As ρ / Fintype.card B ^ (s * ρ) := by
  have hQ := Q_gt (B := B)
  refine (Pr_count {T ∈ powersetCard (d + ρ) (univ : Finset ι) | ρ ≤ cost d x U ∅ ψ v T}
    (fun T γ => ∀ a ∈ IS d x U O ψ v T, γ.coprod γO a = 0) (Nat.choose_pos (by omega : d ≤ As - ρ))
    fun γ ⟨S, h1, h2, h3, h4⟩ => ?_).trans ?_
  swap
  · subst h2
    refine (cost_count hM h1 h3 hA).trans (card_le_card fun T hT => ?_)
    simp only [mem_filter, mem_powersetCard] at hT ⊢
    exact ⟨⟨⟨subset_univ _, hT.1.2⟩, hT.2.2⟩, fun a ha => h4 a (IS_mono hM h1 hT.1.1 hT.2.1 ha)⟩
  · rw [bb, div_right_comm]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_leM (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul, mul_one_div]
    gcongr
    exact (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
end

section
variable {R R' : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
  [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R']
  {O : Finset W} {ψ : W → R} {v : R} {ψ' : W → R'} {v' : R'} {γO : (O → B) →ₗ[B] Fin s → B}
lemma Pr_splitM (hM : Gap B (R × R') 2) {ν j : ℕ} (h1 : ν + 2 ≤ j) (h2 : d + j ≤ As) :
    Pr (fun γ : R × R' →ₗ[B] Fin s → B => ∃ S, Tr x S ∧ #S = As ∧
      cost d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') S = ν ∧ Rank2 (NS d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') S) ∧
      ∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, γ.coprod γO a = 0) ≤
      1 / (Fintype.card B ^ (s * ν) * (As - ν - 2).choose (As - d - j)) * #(spSet d x U ψ j ν) := by
  have hQ := Q_gt (B := B)
  refine (Pr_count {T ∈ spSet d x U ψ j ν | ν ≤ cost d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') T}
    (fun T γ => ∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') T, γ.coprod γO a = 0)
    (Nat.choose_pos (by omega : As - d - j ≤ As - ν - 2)) fun γ ⟨S, a1, a2, a3, a4, a5⟩ => ?_).trans ?_
  swap
  · subst a2
    refine (split_count hM a1 a3 a4 h1 h2).trans (card_le_card fun T hT => ?_)
    simp only [spSet, mem_filter, mem_powersetCard] at hT ⊢
    obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ := hT
    have hT := PinProtocolCounts.Tr.mono a1 t1
    have le : NS d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') T ≤ kerOn ψ v (VS d x U T) := fun φ h =>
      ⟨NS_le h, congrArg Prod.fst ((defect_pair φ).symm.trans (mem_NS.1 h).2.1)⟩
    refine ⟨⟨⟨⟨⟨subset_univ _, t2⟩, hT⟩, v, ?_, ?_⟩, t4.ge⟩, fun a ha => a5 a (IS_mono hM a1 t1 t3 ha)⟩
    · have := VS_fin (U := U) hT t3
      have : FiniteDimensional B (kerOn ψ v (VS d x U T)) := Submodule.finiteDimensional_of_le inf_le_left
      have := Submodule.finrank_mono le
      have := cost_add (U := U) (O := ∅) (ψ := fun i => (ψ i, ψ' i)) (v := (v, v')) hM hT t3
      rw [VS_rank hT t3]
      omega
    · obtain ⟨a, ha, b, hb, e⟩ := t5
      exact ⟨a, le ha, b, le hb, e⟩
  · rw [← div_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ _ fun T hT =>
      Pr_kills_leM (mem_filter.1 hT).2).trans ?_) (by positivity)
    rw [nsmul_eq_mul, mul_comm]
    gcongr
    exact filter_subset _ _

end
section
variable {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
theorem projectionM {ε' ε'' cap ω : ℝ} {j : ℕ → ℕ} (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc : 2 ≤ c)
    (hR : Gap B R c) (h1 : 0 < ε') (h3 : ε' ≤ cap) (o0 : 0 ≤ ω) (o1 : ω ≤ 1)
    (hω : r < c ∨ (n ≤ Fintype.card B ^ s ∧ cap ≤ w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s ≤ cap * (ω * Fintype.card B ^ s) ^ c))
    (hj : ∀ ν ∈ costs d As r, ν + 2 ≤ j ν ∧ d + j ν ≤ As) (ψ : W → R)
    (p1 : pairSum d x U n s As r cap ω ψ < ε' ^ 2) (p2 : splitSum d x U s As r j ψ < ε'') (v : R) :
    ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
      ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' 2 → ∀ (ψ' : W → R') (v' : R') (O : Finset W) (γO : (O → B) →ₗ[B] Fin s → B),
      Pr (fun γ : R × R' →ₗ[B] Fin s → B => ∃ S, Tr x S ∧ #S = As ∧
        (∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, γ.coprod γO a = 0) ∧
        ¬ ∃ φ ∈ φs, nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r ∧
          Wh d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') As φ S) ≤
        bb n d As (r + 1) / Fintype.card B ^ (s * (r + 1)) + ε' + ε'' := by
  have hQ := Q_gt (B := B)
  have w1 : ∀ φ, 0 ≤ wh d x U n s As cap φ := fun φ => le_min (h1.le.trans h3) (wt_nonneg ..)
  obtain ⟨φs, a1, a2⟩ := heaviest (cands d x U As r) (fun φ => wh d x U n s As cap φ * ω ^ ord B (defect ψ v φ))
    (fun φ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) h1 (lt_of_le_of_lt (sum_le_sum fun φ _ => sum_le_sum
      fun φ' _ => by
        rw [mul_mul_mul_comm, ← pow_add, cross_defect ψ v]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one o0 o1 (ord_comb_le ..))
          (mul_nonneg (w1 φ) (w1 φ'))) p1)
  refine ⟨φs, fun φ h => mem_cands.1 (a1 φ h), fun R' _ _ _ _ _ hR' ψ' v' O γO => ?_⟩
  have hM : Gap B (R × R') 2 := (hR.mono hc).prod hR'
  have k1 := Pr_highM (x := x) (U := U) (s := s) (O := O) (γO := γO) (ψ := fun i => (ψ i, ψ' i)) (v := (v, v')) hM hn
    (show d + (r + 1) ≤ As by omega)
  have k2 := ((Pr_union _ _).trans (sum_le_sum fun ν hν => Pr_splitM (x := x) (U := U) (s := s) (O := O) (γO := γO)
    (ψ := ψ) (v := v) (ψ' := ψ') (v' := v') hM (hj ν hν).1 (hj ν hν).2)).trans p2.le
  have k3 := ((Pr_union {φ ∈ cands d x U As r | φ ∉ φs}
    fun φ (γ : R × R' →ₗ[B] Fin s → B) => ord B (defect ψ v φ) ≤ r ∧
      ∃ S, Wh d x U ∅ (fun i => (ψ i, ψ' i)) (v, v') As φ S ∧ miss x U As φ ≤ #{p ∈ S | ¬ Fits x U φ p} ∧
      ∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, γ.coprod γO a = 0).trans
      (sum_le_sum fun φ hφ => ?_)).trans a2.le
  · refine (Pr_mono ?_).trans ((Pr_or_le _ _).trans (add_le_add ((Pr_or_le _ _).trans (add_le_add k1 k3)) k2))
    rintro γ ⟨S, s1, s2, s3, s4⟩
    rcases kinds (U := U) (O := ∅) (ψ := ψ) (v := v) (ψ' := ψ') (v' := v') hM hA s1 s2 with
      h | h | ⟨φ, f1, f2, f3, f4⟩
    · exact .inl (.inl ⟨S, s1, s2, h, s3⟩)
    · exact .inr ⟨_, h.1, S, s1, s2, rfl, h.2, s3⟩
    · exact .inl (.inr ⟨φ, mem_filter.2 ⟨f1, fun h => s4 ⟨φ, h, f3, f4⟩⟩, f2, S, f4, s2 ▸ miss_le s1 φ, s3⟩)
  by_cases hr : ord B (defect ψ v φ) ≤ r
  swap
  · rw [Pr_false fun γ h => hr h.1]
    exact mul_nonneg (w1 φ) (pow_nonneg o0 _)
  refine (Pr_mono fun γ h => h.2).trans ((Pr_wholeM hM hn (by omega) (mem_cands.1 (mem_filter.1 hφ).1).1 _).trans ?_)
  have h5 := ord_map_le (LinearMap.fst B[X] R R') (defect (fun i => (ψ i, ψ' i)) (v, v') φ)
  have lt := (single_le_sum (fun φ _ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) hφ).trans_lt a2
  rw [defect_pair] at h5 ⊢
  have w2 := wt_nonneg (Fintype.card B) n s (nrm d φ) (miss x U As φ)
  refine (div_le_div_of_nonneg_left w2 (by positivity)
    (pow_le_pow_right₀ hQ.le (Nat.mul_le_mul_left s h5))).trans ?_
  show _ / _ ^ (s * ord B (defect ψ v φ)) ≤ _
  by_cases h0 : defect ψ v φ = 0
  · rw [ord_eq_zero.2 h0] at lt ⊢
    simp only [mul_zero, pow_zero, div_one, mul_one, wh] at lt ⊢
    exact le_min (((min_lt_iff.1 lt).resolve_left (not_lt.2 h3)).le.trans h3) le_rfl
  · have hm := hR.le_ord h0
    obtain ⟨b1, b2, b3⟩ := hω.resolve_left (by omega)
    have c0 := h1.trans_le h3
    have y1 : 1 ≤ ω * Fintype.card B ^ s := (one_le_pow_iff_of_nonneg (by positivity) (by omega : c ≠ 0)).1
      (le_of_mul_le_mul_left (by rw [mul_one]; exact b2.trans b3) c0)
    rw [div_le_iff₀ (by positivity), mul_assoc, pow_mul, ← mul_pow, wh, min_mul_of_nonneg _ _ (by positivity)]
    exact le_min (((wt_le_w0 Fintype.card_pos b1 _ _).trans b3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 hm) c0.le)) (le_mul_of_one_le_right w2 (one_le_pow₀ y1))
end

section
variable {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
  [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}

theorem general_sample_names_masked {r₀ c' : ℕ} {ε' ε'' cap ω : ℝ} {col sp : ℕ → ℝ} {j : ℕ → ℕ} (O : Finset W)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc : 2 ≤ c) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) c)
    (h1 : 0 < ε') (h2 : 0 < ε'') (h3 : ε' ≤ cap) (o0 : 0 ≤ ω) (o1 : ω ≤ 1)
    (hω : r < c ∨ (n ≤ Fintype.card B ^ s ∧ cap ≤ w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s ≤ cap * (ω * Fintype.card B ^ s) ^ c))
    (hcol : ∀ t ∈ types r, ∀ t' ∈ types r, Col B ψ (d + t.1 + t'.1) ω (col (d + t.1 + t'.1)))
    (hsp : ∀ ν ∈ costs d As r, ν + 2 ≤ j ν ∧ d + j ν ≤ As ∧ Sp d x U ψ (j ν) ν (sp ν)) :
    NamesM d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := by
  have hQ := Q_gt (B := B)
  refine (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_).trans
    (bad_samples hn hA h1 h2 h3 o0 hcol fun ν h => (hsp ν h).2.2)
  rw [not_or, not_le, not_le] at ho
  obtain ⟨φs, a1, a2⟩ := projectionM hn hA hc (hgap o) h1 h3 o0 o1 hω
    (fun ν h => ⟨(hsp ν h).1, (hsp ν h).2.1⟩) (ψ o) ho.1 ho.2 v
  refine ⟨φs, a1, fun R' _ _ _ _ _ hR' ψ' v' γO => ?_⟩
  have hM : Gap B (R o × R') 2 := ((hgap o).mono hc).prod (hR'.mono hc')
  have k4 : Pr (fun γ : R o × R' →ₗ[B] Fin s → B => ∃ φ ∈ φs,
      ¬ (nrm d φ ≤ r₀ ∧ defect ψ' v' φ = 0) ∧ ∃ S, Wh d x U ∅ (fun i => (ψ o i, ψ' i)) (v, v') As φ S ∧
        0 ≤ #{p ∈ S | ¬ Fits x U φ p} ∧ ∀ a ∈ IS d x U O (fun i => (ψ o i, ψ' i)) (v, v') S, γ.coprod γO a = 0) ≤
      w0 (Fintype.card B) n s / Fintype.card B ^ (s * min (r₀ + 1) c') := by
    have h0 : 0 < w0 (Fintype.card B) n s := Real.exp_pos _
    by_cases h : ∃ φ ∈ φs, ¬ (nrm d φ ≤ r₀ ∧ defect ψ' v' φ = 0)
    swap
    · rw [Pr_false fun γ ⟨φ, b1, b2, _⟩ => h ⟨φ, b1, b2⟩]; positivity
    obtain ⟨φ, rfl, b2⟩ := h
    refine (Pr_mono ?_).trans ((Pr_wholeM (x := x) (U := U) (O := O) (γO := γO) (ψ := fun i => (ψ o i, ψ' i)) (v := (v, v'))
      hM hn (show d ≤ As by omega) (a1 φ rfl).1 0).trans ?_)
    · rintro γ ⟨φ', ⟨⟩, -, b⟩; exact b
    have h5 := ord_map_le (LinearMap.snd B[X] (R o) R') (defect (fun i => (ψ o i, ψ' i)) (v, v') φ)
    have h6 : min (r₀ + 1) c' ≤ nrm d φ + ord B (defect (fun i => (ψ o i, ψ' i)) (v, v') φ) := by
      by_cases e : defect ψ' v' φ = 0
      · have : ¬ nrm d φ ≤ r₀ := fun h => b2 ⟨h, e⟩
        omega
      · have := (hR'.le_ord e).trans (by rw [defect_pair] at h5 ⊢; exact h5 :
          ord B (defect ψ' v' φ) ≤ ord B (defect (fun i => (ψ o i, ψ' i)) (v, v') φ))
        omega
    simp only [wt, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, add_zero, div_div, ← pow_add,
      ← mul_add]
    exact div_le_div_of_nonneg_left h0.le (by positivity) (pow_le_pow_right₀ hQ.le (Nat.mul_le_mul_left s h6))
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g S s1 s2 s3 => ?_).trans
    ((Pr_or_le _ _).trans (add_le_add (a2 R' (hR'.mono hc') ψ' v' O γO) k4))
  have s4 := (agrees_iff hM s1 (by omega) _).1 ⟨g, s3⟩
  obtain ⟨φ, f1, f2, f3⟩ := not_not.1 fun h => hγ (.inl ⟨S, s1, s2, s4, h⟩)
  obtain ⟨f4, f5⟩ := not_not.1 fun h => hγ (.inr ⟨φ, f1, h, S, f3, Nat.zero_le _, s4⟩)
  exact ⟨φ, f1, ⟨f4, f2⟩, f5, f3.2.2⟩

end
variable {K : Type} [Field K] [Algebra B K] [Fintype K]
lemma NamesM.mono {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
    [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
    {r₀ c' : ℕ} {O : Finset W} {a b a' b' : ℝ} (h : NamesM d x U ψ s As r r₀ c' O a b) (ha : a ≤ a')
    (hb : b ≤ b') : NamesM d x U ψ s As r r₀ c' O a' b' :=
  ((Pr_mono fun o => mt fun h v => (h v).imp fun φs h =>
    ⟨h.1, fun R' _ _ _ _ _ g ψ' v' γO => (h.2 R' g ψ' v' γO).trans hb⟩).trans h).trans ha

/-- **One long sample**, with masks and repeated abscissas -/
theorem long_sample_names_masked {Ψ : Type} [Fintype Ψ] {𝒜 : Finset K} {ψ : Ψ → W → K} {δ ε' ε'' : ℝ} {r₀ c' : ℕ} (O : Finset W)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (he : max r 1 < finrank B K)
    (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (h0 : 0 ≤ δ)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) (h1 : 0 < ε') (h2 : 0 < ε'') :
    NamesM (R := fun o : 𝒜 × Ψ => AEval B K o.1.1) d x U (fun o i => AEval.of B K _ (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #𝒜 δ) (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := by
  have hQ := Q_gt (B := B)
  have hg : ∀ o : 𝒜 × Ψ, Gap B (AEval B K o.1.1) (finrank B K) := fun o => gap_field (h𝒜 _ o.1.2)
  refine (general_sample_names_masked (cap := ε') (ω := 0) (col := fun _ => (d + 2 * r : ℕ) / #𝒜 + δ) (j := fun ν => ν + 2)
    (sp := fun ν => sp1 (Fintype.card B) ν (0 + δ)) O hn hA (by omega) hc' hg h1 h2 le_rfl le_rfl zero_le_one
    (.inl (by omega)) (fun t ht t' ht' => col_long h0 (by positivity) hδ fun f hf hd => Pr_root 𝒜 hf ?_)
    fun ν hν => ⟨le_rfl, (mem_filter.1 hν).2, sp_one (fun o => (hg o).mono (by omega))
      (col_long h0 le_rfl hδ fun f hf hd => (Pr_false fun ξ e => ?_).le) ν⟩).mono (le_of_eq ?_) le_rfl
  · have := (mem_filter.1 ht).2
    have := (mem_filter.1 ht').2
    omega
  · have := gen_root (h𝒜 _ ξ.2) hf e
    have := mem_range.1 (mem_filter.1 hν).1
    omega
  · unfold epsLongG epsLong
    congr 1
    · rw [sq (∑ t ∈ _, _), sum_mul_sum]
      simp only [sum_div, sum_mul]
    · rw [mul_sum]
      refine sum_congr rfl fun ν hν => ?_
      have := (mem_filter.1 hν).2
      simp only [sp1]
      rw [bb, ← Nat.choose_symm (by omega : d ≤ As - (ν + 2)), show As - (ν + 2) - d = As - d - (ν + 2) by omega,
        Nat.sub_sub]
      ring

/-- `long_sample` with `ξ` uniform in all of `K` -/
theorem long_sample_field_masked {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K} {δ ε' ε'' : ℝ} {d n s As r r₀ c' : ℕ} (O : Finset W)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (he : max r 1 < finrank B K) (h0 : 0 ≤ δ)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) (h1 : 0 < ε') (h2 : 0 < ε'') :
    NamesM (R := fun o : K × Ψ => AEval B K o.1) d x U (fun o i => AEval.of B K o.1 (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #{ξ : K | IsGenerator B ξ} δ +
        2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := by
  refine (Pr_restrict {ξ : K | IsGenerator B ξ} _).trans (add_le_add
    (long_sample_names_masked O hn hA hc' he (fun ξ h => (mem_filter.1 h).2) h0 hδ h1 h2) ?_)
  rw [compl_filter, Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  gcongr
  exact_mod_cast nongen_card

namespace Row
variable {ρ : Row} (h : ρ.Holds) (hQ : Fintype.card B = ρ.Q) (hn : Fintype.card ι ≤ ρ.n) (O : Finset W)
include h hQ hn

theorem longM {c₀ : ℕ} (hl : ρ.law = .long c₀) (hK : finrank B K = ρ.c) {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K}
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ c₀ / Fintype.card K) :
    NamesM (R := fun o : K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  obtain ⟨f, h1, h2, -⟩ := h
  rw [hl] at h1
  have := f.hc
  have := h1.1
  have g := gen_card (B := B) (K := K)
  refine (long_sample_field_masked O hn f.hA f.hc' (by omega) (by positivity) hδ f.h1 f.h2).mono ?_ (hQ ▸ h2)
  rw [Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  rw [hQ, hK] at g ⊢
  exact h1.2 _ g

theorem generalM {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
    [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
    (hg : ∀ o, Gap B (R o) ρ.c) {col sp : ℕ → ℝ} (hc : ∀ db, Col B ψ db ρ.ω (col db))
    (hs : ∀ ν, Sp ρ.d x U ψ (ρ.j ν) ν (sp ν)) (h1 : ρ.epsG1 col sp ≤ dy ρ.t₁) :
    NamesM ρ.d x U ψ ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  obtain ⟨f, -, h2, -⟩ := h
  have c0 := f.h1.trans_le f.h3
  have := f.hc
  refine (general_sample_names_masked O hn f.hA f.hc f.hc' hg f.h1 f.h2 f.h3 (omega_nonneg c0) f.hω (Or.inr ?_) (fun _ _ _ _ => hc _)
    fun ν hν => ⟨(f.hj ν hν).1, (f.hj ν hν).2, hs ν⟩).mono (hQ ▸ h1) (hQ ▸ h2)
  rw [hQ]
  exact ⟨f.hn, f.h4, (omega_spec (Nat.two_pow_pos _) (by omega) c0).ge⟩
end Row

variable {Ω Out St Wit Or Qs : Type} [Fintype Ω] [Fintype Qs] {Dom : Finset B}
  {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)] [∀ o, Module B[X] (R o)]
  [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)]
  {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)] [∀ o, Module B[X] (R' o)]
  [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)]
  {r₀ c' : ℕ} {O : Finset W} {ψ : ∀ o, W → R o} {E : Ends W R'} {π : ∀ o, R o → St → Proto Out} {ε₁ εγ εq : ℝ≥0}
  {Rd : Vec B W → Option Wit} {Rel : St → Wit → Prop} {pts : Qs → Set Dom}

theorem compiled_knowledge_masked {x : Or → ι → B} {U : Or → ι → W → B} (γO : Out → (O → B) →ₗ[B] Fin s → B)
    (h1 : ∀ a, NamesM d (x a) (U a) ψ s As r r₀ c' O ε₁ εγ) (hgap : ∀ o', Gap B (R' o') c')
    (hπ : ∀ o v st, SoundFF d r₀ E Rd (Rel st) (π o v st)) (hq : LastRound pts (As - 1) εq) :
    ((commitM d s O x U ψ E γO π ε₁ εγ).bind (points As Rd εq pts)).Knowledge Rel ∧
      (commitM d s O x U ψ E γO π ε₁ εγ).RBR fun p => p.Columns As Rd Rel εq pts := by
  suffices k : (commitM d s O x U ψ E γO π ε₁ εγ).RBR fun p => ∃ φs, p.Named As φs Rd Rel from
    ⟨(Proto.rbr_bind _ _).2 (k.mono fun _ ⟨_, h⟩ => (h.last hq).mono fun _ h2 h3 => h2.1 ▸ (h2.2 h3).2),
      k.mono fun _ ⟨_, h⟩ => h.columns hq⟩
  refine fun a => ⟨_, h1 a, fun o ho m => ?_⟩
  obtain ⟨φs, hc, hφ⟩ := not_not.1 ho m.1
  rw [Proto.rbr_bind]
  have key : (π o m.1 m.2).RBR fun o' => ∀ φ ∈ φs, nrm d φ ≤ r₀ → E.ok o' →
      defect (E.ψ o') (E.v o') φ = 0 → ∃ w ∈ Rd φ, Rel m.2 w := by
    by_cases h : ∃ φ ∈ φs, nrm d φ ≤ r₀ ∧ ¬ ∃ w ∈ Rd φ, Rel m.2 w
    · obtain ⟨φ, h2, h3, h4⟩ := h
      refine (hπ o m.1 m.2 φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl : φ = φ' := Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ, h2, h3, h4⟩) _
  refine key.mono fun o' ho' => ⟨_, hφ (R' o') (hgap o') (E.ψ o') (E.v o') (γO o'), fun γ hγ g =>
    ⟨φs, fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ, h4, h8, h9, h5, h6⟩ := not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ, h4, (hc φ h4).1, ho' φ h4 h8.1 hok h9, h5, h6⟩
end ProjQuotientTest
