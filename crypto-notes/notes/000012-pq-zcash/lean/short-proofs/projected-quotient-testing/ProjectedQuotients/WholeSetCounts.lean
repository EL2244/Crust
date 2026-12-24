import ProjectedQuotients.DualityDeletion
/-! The count of candidates, whole sets, and the count of good sets inside a split set. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex)
open PinProtocolCounts (dual pg cross)
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d : ℕ} {x : ι → B} {U : ι → W → B}
  {S T : Finset ι}

/-- the count of candidates -/
theorem cand_count {n As i u : ℕ} (hn : Fintype.card ι ≤ n) (h : d + 1 + i + u ≤ As) (P : Finset (Vec B W))
    (hP : ∀ φ ∈ P, IsFrac φ ∧ nrm d φ ≤ i ∧ miss x U As φ ≤ u) :
    (#P : ℝ) ≤ LL (Fintype.card B) n d As i u := by
  refine le_csInf ⟨_, i + 1, ⟨by omega, by omega⟩, rfl⟩ ?_
  rintro _ ⟨j, ⟨h1, h2⟩, rfl⟩
  have := SampledLists.class_card3 x U (κ := d) (a := As) (σ := i) (u := u) (m := j) h1 (by omega) (by omega) P
    fun φ h => ⟨isFrac_iff.1 (hP φ h).1, (hP φ h).2.1, (miss_eq As φ).symm.trans_le (hP φ h).2.2⟩
  have h3 : ((#P : ℚ) : ℝ) ≤ (SampledLists.LaFitted (Fintype.card B) (Fintype.card ι) d As i u j : ℚ) := by exact_mod_cast this
  unfold SampledLists.LaFitted at h3
  push_cast at h3
  refine h3.trans ?_
  have hQ : (1 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.one_lt_card
  have h4 : (0 : ℝ) ≤ ((Fintype.card B : ℝ) ^ (2 * i + 2 - j) - 1) / (Fintype.card B - 1) :=
    div_nonneg (sub_nonneg.2 (one_le_pow₀ hQ.le)) (by linarith)
  rw [Lj, mul_comm]
  gcongr

omit [Fintype B] in
lemma nrm_smul_lt {φ : Vec B W} (h0 : φ.1 ≠ 0) {f : B[X]} (hf : f ≠ 0) {j : ℕ} (h : f • φ ∈ Lev d x U S j) :
    f.natDegree + nrm d φ < j := by
  have h1 : (f * φ.1).natDegree < j := ((PolyMultLevels.deg_lt_iff _ _).1 h.1).resolve_left (mul_ne_zero hf h0)
  rw [natDegree_mul hf h0] at h1
  have : PinProtocolCounts.nrm d φ ≤ j - 1 - f.natDegree := PinProtocolCounts.nrm_le.2 ⟨by omega, fun i => by
    by_cases hi : φ.2 i = 0
    · simp [hi]
    · have h2 : (f * φ.2 i).natDegree < d + j :=
        ((PolyMultLevels.deg_lt_iff _ _).1 (h.2.1 i)).resolve_left (mul_ne_zero hf hi)
      rw [natDegree_mul hf hi] at h2
      omega⟩
  rw [nrm_eq]; omega

omit [Fintype B] in
lemma smul_mem_Lev {φ : Vec B W} {f : B[X]} {j : ℕ} (h : f.natDegree + nrm d φ < j)
    (hS : ∀ p ∈ S, Fits x U φ p) : f • φ ∈ Lev d x U S j := by
  obtain ⟨h1, h2⟩ := (PinProtocolCounts.nrm_le (κ := d) (π := φ)).1 le_rfl
  rw [← nrm_eq] at h1 h2
  refine ⟨(PolyMultLevels.deg_lt_iff _ _).2 (.inr (natDegree_mul_le.trans_lt (by omega))), fun i =>
    (PolyMultLevels.deg_lt_iff _ _).2 (.inr (natDegree_mul_le.trans_lt (by have := h2 i; omega))), fun p hp i => ?_⟩
  simp [mul_assoc, hS p hp i]

variable {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
  {O : Finset W} {ψ : W → M} {v : M}

/-- a nonzero space of rank 1 consists of multiples of one fraction -/
theorem whole_frac (hS : Tr x S) (hd : d ≤ #S) {𝒦 : Submodule B (Vec B W)} (h : 𝒦 ≤ VS d x U S)
    (h0 : 𝒦 ≠ ⊥) (h1 : ¬ Rank2 𝒦) : ∃ φ, IsFrac φ ∧ ∀ χ ∈ 𝒦, ∃ f : B[X], χ = f • φ := by
  obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).1 h0
  have a1 : a.1 ≠ 0 := fun e => a0 (Lev_det hS (by omega) (h ha) e)
  obtain ⟨g, φ, h3, h4, h5⟩ := PinProtocolCounts.reduce a a1
  have g0 : g ≠ 0 := by rintro rfl; simp [h4] at a1
  refine ⟨φ, isFrac_iff.2 h3, fun χ hχ => ?_⟩
  have e : cross a χ = 0 := by
    by_contra e; exact h1 ⟨a, ha, χ, hχ, indep_of_cross e⟩
  have e' : ∀ i, φ.2 i * χ.1 - χ.2 i * φ.1 = 0 := fun i => by
    have : a.2 i * χ.1 - χ.2 i * a.1 = 0 := congrFun e i
    rw [h4, h5] at this
    exact (mul_eq_zero.1 (show g * _ = 0 by linear_combination this)).resolve_left g0
  obtain ⟨f, hf⟩ := PinProtocolCounts.red_dvd (π' := χ) h3 (funext e')
  refine ⟨f, Prod.ext (by simp [hf, mul_comm]) (funext fun i => mul_left_cancel₀ h3.1.ne_zero ?_)⟩
  have := e' i
  rw [hf] at this
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

lemma whole_dvd (hM : Gap B M 2) (hS : Tr x S) {φ : Vec B W} {G f : B[X]}
    (hG : ∀ f : B[X], f • defect ψ v φ = 0 → G ∣ f) (h : f • φ ∈ NS d x U O ψ v S) :
    ∃ k, f = k * (Z x {p ∈ S | ¬ Fits x U φ p} * G) := by
  obtain ⟨h1, h2, -⟩ := mem_NS.1 h
  obtain ⟨f₁, rfl⟩ : Z x {p ∈ S | ¬ Fits x U φ p} ∣ f :=
    PinProtocolCounts.Z_dvd (PinProtocolCounts.Tr.mono hS (filter_subset _ _)) fun p hp => by
      obtain ⟨hp, hn⟩ := mem_filter.1 hp
      by_contra e
      refine hn fun i => mul_left_cancel₀ e ?_
      simpa [mul_assoc] using h1.2.2 p hp i
  rw [map_smul, mul_smul] at h2
  obtain ⟨k, rfl⟩ := hG _ (hM.Z x _ _ h2)
  exact ⟨k, by ring⟩

/-- whole sets: the cost -/
theorem whole_cost (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} (hφ : IsFrac φ)
    (h0 : NS d x U O ψ v S ≠ ⊥) (h : ∀ χ ∈ NS d x U O ψ v S, ∃ f : B[X], χ = f • φ) :
    nrm d φ + #{p ∈ S | ¬ Fits x U φ p} + ord B (defect ψ v φ) ≤ cost d x U O ψ v S ∧
      cost d x U O ψ v S < #S - d := by
  obtain ⟨G, g1, g2, g3, g4⟩ := ord_spec (B := B) (defect ψ v φ)
  set H := Z x {p ∈ S | ¬ Fits x U φ p} * G
  have hH : H.Monic := PinProtocolCounts.Z_monic.mul g1
  have dH : H.natDegree = #{p ∈ S | ¬ Fits x U φ p} + ord B (defect ψ v φ) := by
    rw [← g3, ← PinProtocolCounts.Z_deg (x := x)]; exact PinProtocolCounts.Z_monic.natDegree_mul g1
  have key : ∀ χ ∈ NS d x U O ψ v S, χ ≠ 0 → ∃ k : B[X], χ = k • H • φ ∧
      k.natDegree + H.natDegree + nrm d φ < #S - d := fun χ hχ c0 => by
    obtain ⟨f, rfl⟩ := h χ hχ
    obtain ⟨k, rfl⟩ := whole_dvd hM hS g4 hχ
    have k0 : k ≠ 0 := by rintro rfl; simp at c0
    have := nrm_smul_lt hφ.1.ne_zero (mul_ne_zero k0 hH.ne_zero) (NS_le hχ)
    rw [natDegree_mul k0 hH.ne_zero] at this
    exact ⟨k, mul_smul _ _ _, this⟩
  obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨-, -, k1⟩ := key a ha a0
  have le : NS d x U O ψ v S ≤ (degreeLT B (#S - d - H.natDegree - nrm d φ)).map
      ((LinearMap.toSpanSingleton B[X] _ (H • φ)).restrictScalars B) := fun χ hχ => by
    by_cases c0 : χ = 0
    · exact c0 ▸ zero_mem _
    · obtain ⟨k, e, hk⟩ := key χ hχ c0
      exact ⟨k, mem_degreeLT.2 ((PolyMultLevels.deg_lt_iff _ _).2 (.inr (by omega))), e.symm⟩
  have : FiniteDimensional B (degreeLT B (#S - d - H.natDegree - nrm d φ)) :=
    (degreeLTEquiv B _).symm.finiteDimensional
  have h2 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  rw [(degreeLTEquiv B _).finrank_eq, finrank_fin_fun] at h2
  have h3 := cost_add (U := U) (O := O) (ψ := ψ) (v := v) hM hS hd
  have := VS_fin (U := U) hS hd
  have : FiniteDimensional B (NS d x U O ψ v S) := Submodule.finiteDimensional_of_le NS_le
  have h4 : finrank B (NS d x U O ψ v S) ≠ 0 := fun e => h0 (Submodule.finrank_eq_zero.1 e)
  omega

lemma canon (hM : Gap B M 2) (hS : Tr x S) {φ : Vec B W} (hφ : IsFrac φ) (hA : ∀ p ∈ S, Fits x U φ p)
    (hc : d + nrm d φ + ord B (defect ψ v φ) < #S) {y : ι} (hy : Fits x U φ y) (hy' : y ∉ S) :
    ∃ μ ∈ dual x d (insert y S), μ y = 1 ∧ ∑ p, μ p • word x U O ψ v p = 0 := by
  have hD : φ.1.eval (x y) ≠ 0 := (isFrac_iff.1 hφ).ne (v := U) (PinProtocolCounts.mem_Ag.2 hy)
  by_cases hx : ∃ p ∈ S, x p = x y
  · obtain ⟨p, hp, e⟩ := hx
    have hU : U p = U y := funext fun i => mul_left_cancel₀ hD (by rw [hy i, ← e, hA p hp i])
    have ne : y ≠ p := fun h => hy' (h ▸ hp)
    refine ⟨Pi.single y 1 - Pi.single p 1, ⟨fun q hq => ?_, fun t _ => ?_⟩, by simp [ne], ?_⟩
    · have : q ≠ p := fun h => hq (h ▸ mem_insert_of_mem hp)
      have : q ≠ y := fun h => hq (h ▸ mem_insert_self _ _)
      simp [*]
    · simp [sub_mul, Pi.single_apply, e]
    · simp [sub_smul, Pi.single_apply, ite_smul, word, e, hU]
  · obtain ⟨G, g1, g2, g3, g4⟩ := ord_spec (B := B) (defect ψ v φ)
    have hT : Tr x (insert y S) := by
      rw [Tr, coe_insert, Set.injOn_insert (by simpa using hy')]
      exact ⟨hS, fun ⟨p, hp, e⟩ => hx ⟨p, hp, e⟩⟩
    have ci := card_insert_of_notMem hy'
    have hF : ∀ p ∈ insert y S, Fits x U φ p := by simpa [hy] using hA
    have hL : G • φ ∈ Lev d x U (insert y S) (#S - d) := smul_mem_Lev (by omega) hF
    have hN : G • φ ∈ NS d x U O ψ v (insert y S) :=
      mem_NS.2 ⟨smul_mem_Lev (by omega) hF, by rw [map_smul, g2], fun i _ =>
        PolyMultLevels.deg_lt_mono (hL.2.1 i) (by omega)⟩
    obtain ⟨l, l1, l2, l3⟩ := (mem_NS_pg hM hT (by omega)).1 hN
    have hG : G.eval (x y) ≠ 0 := fun e => by
      obtain ⟨G', rfl⟩ := dvd_iff_isRoot.2 e
      have G0 : G' ≠ 0 := right_ne_zero_of_mul g1.ne_zero
      have := natDegree_le_of_dvd (g4 G' (hM.lin (x y) _ (by rw [← mul_smul, g2]))) G0
      rw [natDegree_mul (X_sub_C_ne_zero _) G0, natDegree_X_sub_C] at this
      omega
    have hl : l y ≠ 0 := fun e => by
      have h1 := PinProtocolCounts.P_eval (x := x) (mem_insert_self y S) l
      have h2 : G * φ.1 = PinProtocolCounts.P x (insert y S) l := congrArg Prod.fst l3
      rw [← h2, e, zero_mul, eval_mul] at h1
      exact mul_ne_zero hG hD h1
    refine ⟨(l y)⁻¹ • l, Submodule.smul_mem _ _ l1, by simp [hl], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, l2, smul_zero]

/-- whole sets: the image depends on `(φ, T)` only -/
theorem whole_image (hM : Gap B M 2) (hS : Tr x S) (hd : d ≤ #S) {φ : Vec B W} (hφ : IsFrac φ)
    (h0 : NS d x U O ψ v S ≠ ⊥) (h : ∀ χ ∈ NS d x U O ψ v S, ∃ f : B[X], χ = f • φ)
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

omit [Fintype B] in
lemma cross_smul (f g : B[X]) (a b : Vec B W) : cross (f • a) (g • b) = (f * g) • cross a b := by
  funext i; simp [cross]; ring

lemma rank2_up (hM : Gap B M 2) (hS : Tr x S) (h : T ⊆ S) (hd : d ≤ #T) (r : Rank2 (NS d x U O ψ v T)) :
    Rank2 (NS d x U O ψ v S) := by
  obtain ⟨a, ha, b, hb, e⟩ := (rank2_iff (PinProtocolCounts.Tr.mono hS h) (by omega) NS_le).1 r
  refine ⟨_, NS_up hM hS h hd ha, _, NS_up hM hS h hd hb, indep_of_cross ?_⟩
  rw [cross_smul]
  exact smul_ne_zero (mul_ne_zero PinProtocolCounts.Z_monic.ne_zero PinProtocolCounts.Z_monic.ne_zero) e

/-- two more points keep rank 2 -/
lemma rank2_small (hM : Gap B M 2) (hS : Tr x S) (h : T ⊆ S) {ν : ℕ} (hT : #T = d + ν)
    (c1 : cost d x U O ψ v T = ν) (c2 : cost d x U O ψ v S = ν) (r : Rank2 (NS d x U O ψ v S)) :
    ∃ y ∈ S, ∃ y' ∈ S, Rank2 (NS d x U O ψ v (insert y (insert y' T))) := by
  have : Module.Finite B (M × (O → B)) := Module.Finite.of_finite
  have hTr := PinProtocolCounts.Tr.mono hS h
  have hd : d ≤ #S := le_trans (by omega) (card_le_card h)
  have eI : IS d x U O ψ v T = IS d x U O ψ v S :=
    Submodule.eq_of_le_of_finrank_eq (IS_mono hM hS h (by omega)) (c1.trans c2.symm)
  rw [IS_eq hM hS hd, IS_eq hM hTr (by omega)] at eI
  have ex : ∀ y ∈ S \ T, ∃ μ ∈ dual x d (insert y T), μ y = 1 ∧ ∑ p, μ p • word x U O ψ v p = 0 := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
    obtain ⟨μ, m1, m2⟩ := PinProtocolCounts.ex_dual (κ := d) hTr (by omega) y2
    obtain ⟨l, l1, l2⟩ : Fintype.linearCombination B (word x U O ψ v) μ ∈ PinProtocolCounts.I x d (word x U O ψ v) T := by
      rw [eI]; exact ⟨μ, PinProtocolCounts.dual_mono (insert_subset y1 h) m1, rfl⟩
    refine ⟨μ - l, sub_mem m1 (PinProtocolCounts.dual_mono (subset_insert _ _) l1), by simp [m2, l1.1 y y2], ?_⟩
    rw [← Fintype.linearCombination_apply, map_sub, l2, sub_self]
  choose! μ m1 m2 m3 using ex
  have sp : ∀ a ∈ NS d x U O ψ v S, ∃ l : ι → B, a = ∑ y ∈ S \ T, C (l y) • pg x U S (μ y) := fun a ha => by
    obtain ⟨l, l1, l2, rfl⟩ := (mem_NS_pg hM hS hd).1 ha
    have e := PinProtocolCounts.ker_zero (W := word x U O ψ v) hTr hT.le
      (by rw [← IS_eq hM hTr (by omega)]; exact c1.ge) (PinProtocolCounts.decomp μ (fun y hy => ⟨m1 y hy, m2 y hy⟩) l1) (by
        rw [map_sub, map_sum, Fintype.linearCombination_apply, l2, zero_sub, neg_eq_zero]
        exact sum_eq_zero fun y hy => by rw [map_smul, Fintype.linearCombination_apply, m3 y hy, smul_zero])
    refine ⟨l, ?_⟩
    conv_lhs => rw [sub_eq_zero.1 e]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [PinProtocolCounts.pg_eq, map_sum, map_smul, Prod.fst_sum, Prod.smul_fst, smul_eq_C_mul, smul_eq_mul]
    · have : (fun s => (∑ y ∈ S \ T, l y • μ y) s * U s i) = ∑ y ∈ S \ T, l y • fun s => μ y s * U s i := by
        funext s; simp [sum_mul, mul_assoc]
      refine (congrArg (PinProtocolCounts.P x S) this).trans ?_
      simp only [PinProtocolCounts.pg_eq, map_sum, map_smul, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd,
        Pi.smul_apply, smul_eq_C_mul, smul_eq_mul]
  by_contra hc
  push Not at hc
  have z : ∀ y ∈ S \ T, ∀ y' ∈ S \ T, cross (pg x U S (μ y)) (pg x U S (μ y')) = 0 := fun y hy y' hy' => by
    have s1 : insert y (insert y' T) ⊆ S :=
      insert_subset (mem_sdiff.1 hy).1 (insert_subset (mem_sdiff.1 hy').1 h)
    have d1 := PinProtocolCounts.dual_mono (insert_subset_insert y (subset_insert y' T)) (m1 y hy)
    have d2 := PinProtocolCounts.dual_mono (subset_insert y _) (m1 y' hy')
    have hd1 : d ≤ #(insert y (insert y' T)) :=
      le_trans (by omega) (card_le_card ((subset_insert _ _).trans (subset_insert _ _)))
    rw [pg_sub s1 d1.1, pg_sub s1 d2.1, cross_smul]
    by_contra e
    exact hc y (mem_sdiff.1 hy).1 y' (mem_sdiff.1 hy').1
      ⟨_, (mem_NS_pg hM (PinProtocolCounts.Tr.mono hS s1) hd1).2 ⟨_, d1, m3 y hy, rfl⟩,
        _, (mem_NS_pg hM (PinProtocolCounts.Tr.mono hS s1) hd1).2 ⟨_, d2, m3 y' hy', rfl⟩,
        indep_of_cross (right_ne_zero_of_smul e)⟩
  obtain ⟨a, ha, b, hb, e⟩ := (rank2_iff hS (by omega) NS_le).1 r
  obtain ⟨l, rfl⟩ := sp a ha
  obtain ⟨l', rfl⟩ := sp b hb
  refine e (funext fun i => ?_)
  simp only [cross, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  rw [mul_comm (∑ y ∈ S \ T, C (l' y) * _), sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_eq_zero fun y hy => ?_
  rw [← sum_sub_distrib]
  refine sum_eq_zero fun y' hy' => ?_
  have := congrFun (z y hy y' hy') i
  simp only [cross, Pi.zero_apply] at this
  linear_combination C (l y) * C (l' y') * this

/-- a split set of cost `ν` holds many good sets -/
theorem split_count (hM : Gap B M 2) (hS : Tr x S) {ν j : ℕ} (c : cost d x U O ψ v S = ν)
    (r : Rank2 (NS d x U O ψ v S)) (h1 : ν + 2 ≤ j) (h2 : d + j ≤ #S) :
    (#S - ν - 2).choose (#S - d - j) ≤ #{T ∈ powersetCard (d + j) S |
      d ≤ #T ∧ cost d x U O ψ v T = ν ∧ Rank2 (NS d x U O ψ v T)} := by
  have up : ∀ T T', T ⊆ T' → T' ⊆ S → d ≤ #T → cost d x U O ψ v T = ν → cost d x U O ψ v T' = ν :=
    fun T T' a b e f => le_antisymm (c ▸ cost_mono hM hS b (e.trans (card_le_card a)))
      (f ▸ cost_mono hM (PinProtocolCounts.Tr.mono hS b) a e)
  convert deletion (d := d) (fun T => d ≤ #T ∧ cost d x U O ψ v T = ν ∧ Rank2 (NS d x U O ψ v T))
    ⟨by omega, c, r⟩ (fun T T' a b g => ⟨g.1.trans (card_le_card a), up T T' a b g.1 g.2.1,
      rank2_up hM (PinProtocolCounts.Tr.mono hS b) a g.1 g.2.2⟩) (fun E hE g S₀ s1 s2 => ?_) h1 h2
  obtain ⟨T, t1, t2, t3, t4⟩ := cost_base hM (PinProtocolCounts.Tr.mono hS hE) s1 s2 g.2.1.ge
  obtain ⟨y, hy, y', hy', r'⟩ := rank2_small hM (PinProtocolCounts.Tr.mono hS hE) t1 t3 t4 g.2.1 g.2.2
  have s3 : T ⊆ insert y (insert y' T) := (subset_insert _ _).trans (subset_insert _ _)
  have s4 := insert_subset hy (insert_subset hy' t1)
  refine ⟨_, s4, t2.trans s3, ?_, le_trans (by omega) (card_le_card s3),
    up T _ s3 (s4.trans hE) (by omega) t4, r'⟩
  have := card_insert_le y (insert y' T)
  have := card_insert_le y' T
  omega

/-- a set of cost at least `ρ` holds many sets of size `d + ρ` and cost `ρ` -/
theorem cost_count (hM : Gap B M 2) (hS : Tr x S) {ρ : ℕ} (c : ρ ≤ cost d x U O ψ v S) (h2 : d + ρ ≤ #S) :
    (#S - ρ).choose d ≤ #{T ∈ powersetCard (d + ρ) S | d ≤ #T ∧ ρ ≤ cost d x U O ψ v T} := by
  rw [← Nat.choose_symm (by omega), show #S - ρ - d = #S - d - ρ by omega]
  convert deletion (d := d) (fun T => d ≤ #T ∧ ρ ≤ cost d x U O ψ v T) ⟨by omega, c⟩
    (fun T T' a b g => ⟨g.1.trans (card_le_card a), g.2.trans (cost_mono hM (PinProtocolCounts.Tr.mono hS b) a g.1)⟩)
    (fun E hE g S₀ s1 s2 => ?_) le_rfl h2
  obtain ⟨T, t1, t2, t3, t4⟩ := cost_base hM (PinProtocolCounts.Tr.mono hS hE) s1 s2 g.2
  exact ⟨T, t1, t2, t3.le, by omega, t4.ge⟩

omit [Fintype B] in
lemma Rank2.two_le {𝒦 : Submodule B (Vec B W)} [FiniteDimensional B 𝒦] (h : Rank2 𝒦) : 2 ≤ finrank B 𝒦 := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  have : LinearIndependent B ![(⟨a, ha⟩ : 𝒦), ⟨b, hb⟩] := by
    rw [LinearIndependent.pair_iff] at e ⊢
    intro s t h
    have := e (C s) (C t) (by
      rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul]; exact congrArg Subtype.val h)
    simpa using this
  simpa using this.fintype_card_le_finrank
end ProjQuotientTest
