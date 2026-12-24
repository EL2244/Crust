import ProjectedQuotients.ClassSpreadBound
/-! The step at a thick part, and the bound `spFine` for short samples. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg IsGenerator)
open SampledLists (dl KK Kev Kth Kp NF rp GoThick EvThick EndThick Sat)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d : ℕ} {x : ι → B} {U : ι → W → B} {T : Finset ι} {j : ℕ} {N : Submodule B[X] (Vec B W)}

lemma least_level (hT : Tr x T) (hc : #T = d + j) :
    ∃ i, ht d j (LvN d x U T N j) = j - i ∧ i ≤ j ∧ LvN d x U T N i = ⊥ := by
  have hi : sInf (nrm d '' {φ | φ ∈ LvN d x U T N j ∧ φ ≠ 0}) ≤ j := by
    rcases Set.eq_empty_or_nonempty (nrm d '' {φ | φ ∈ LvN d x U T N j ∧ φ ≠ 0}) with h | h
    · simp [h]
    · obtain ⟨φ, ⟨p1, p2⟩, p3⟩ := Nat.sInf_mem h
      exact p3 ▸ (nrm_lt hT (by omega) (Lv_le p1) p2).le
  refine ⟨_, rfl, hi, (Submodule.eq_bot_iff _).2 fun φ h => by_contra fun z => ?_⟩
  exact absurd (nrm_lt hT (by omega) (Lv_le h) z) (not_lt.2 (Nat.sInf_le ⟨φ, ⟨LvN_mono hi h, z⟩, rfl⟩))

/-- a subspace of rank 1 has dimension at most the height -/
theorem rank1_le_ht (hT : Tr x T) (hc : #T = d + j) {𝒦 : Submodule B (Vec B W)} (hK : 𝒦 ≤ Part d x U T N)
    (h : ¬ Rank2 𝒦) : finrank B 𝒦 ≤ ht d j (Part d x U T N) := by
  rw [Part_eq hc] at *
  by_cases z : 𝒦 = ⊥
  · rw [z, finrank_bot]; exact Nat.zero_le _
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨i, i1, i2, i3⟩ := least_level (U := U) (N := N) hT hc
  let Ca : Submodule B[X] (Vec B W) :=
    { carrier := {b | PinProtocolCounts.cross a b = 0}
      zero_mem' := by funext i; simp [PinProtocolCounts.cross]
      add_mem' := fun {b b'} hb hb' => (map_add (SampledLists.crL a) b b').trans (by
        show PinProtocolCounts.cross a b + PinProtocolCounts.cross a b' = 0
        rw [show PinProtocolCounts.cross a b = 0 from hb, show PinProtocolCounts.cross a b' = 0 from hb', add_zero])
      smul_mem' := fun c b hb => funext fun i => by
        have : a.2 i * b.1 - b.2 i * a.1 = 0 := congrFun hb i
        show a.2 i * (c * b.1) - c * b.2 i * a.1 = 0
        linear_combination c * this }
  have := SampledLists.dl_rank1 (v := U) (N := N ⊓ Ca) hT (le_bot_iff.1 ((SampledLists.Lv_mono le_rfl inf_le_left).trans i3.le)) hc.ge
    fun r => by
      obtain ⟨b, hb, e⟩ := SampledLists.ex_cross r fun y => a0 (Lev_det hT hc.ge (Lv_le (hK ha)) y)
      exact e hb.2.2
  have fin := SampledLists.Lv_fin (v := U) (N := N ⊓ Ca) hT hc.ge
  exact i1 ▸ le_trans (Submodule.finrank_mono (t := SampledLists.Lv x U d T (N ⊓ Ca) j) fun b hb =>
    ⟨(hK hb).1, (hK hb).2, by_contra fun y => h ⟨a, ha, b, hb, indep_of_cross y⟩⟩) this

lemma Thick.go (hT : Tr x T) (hc : #T = d + j) {κ : ℕ} (h : Thick d x U κ T N) : GoThick x U d T j κ N := by
  obtain ⟨N', h1, h2⟩ := h
  have e : Part d x U T N' = Part d x U T (N' ⊓ N) :=
    le_antisymm (fun a ha => ⟨ha.1, ha.2, (h1 ha).2⟩) fun a ha => ⟨ha.1, ha.2.1⟩
  rw [e, hc, Nat.add_sub_cancel_left] at h2
  have r : Rank2 (Part d x U T (N' ⊓ N)) := by_contra fun z => by
    have := rank1_le_ht hT hc le_rfl z
    omega
  rw [Part_eq hc] at h2 r
  obtain ⟨i, i1, i2, i3⟩ := least_level (U := U) (N := N' ⊓ N) hT hc
  obtain ⟨a, b, a1, a2, a3, a4, a5, a6⟩ := SampledLists.heights hT hc.ge ((rank2_iff hT hc.ge Lv_le).1 r)
  have : i ≤ a := by_contra fun z => a4 (le_bot_iff.1 (i3 ▸ LvN_mono (by omega)))
  refine ⟨_, inf_le_right, a, b, a1, a2, a3, a5, a6, ?_⟩
  rw [LvN_rank] at h2
  omega

lemma nuo_eq (hT : Tr x T) (hc : #T = d + j) (a : W → ℕ) (lam : W → K) (ξ α : K) :
    nuo a lam ξ α (Part d x U T N) = rp x U d T j N ξ fun i => α ^ a i * lam i := by
  have fin : FiniteDimensional B (LvN d x U T (N ⊓ Kp B W ξ) j) := SampledLists.Lv_fin hT hc.ge
  have r := SampledLists.rank_null (Ups a lam ξ α) (LvN d x U T (N ⊓ Kp B W ξ) j)
  have e1 : (LvN d x U T N j).map (Ups a lam ξ α) ⊓ LinearMap.ker (LinearMap.fst B K K) =
      (LvN d x U T (N ⊓ Kp B W ξ) j).map (Ups a lam ξ α) := le_antisymm
    (by rintro _ ⟨⟨φ, h, rfl⟩, k⟩; exact ⟨φ, ⟨h.1, h.2, SampledLists.mem_Kp.2 k⟩, rfl⟩)
    (by rintro _ ⟨φ, h, rfl⟩; exact ⟨⟨φ, ⟨h.1, h.2.1⟩, rfl⟩, SampledLists.mem_Kp.1 h.2.2⟩)
  have e2 : LvN d x U T (N ⊓ Kp B W ξ) j ⊓ LinearMap.ker (Ups a lam ξ α) =
      LvN d x U T (NF N ξ fun i => α ^ a i * lam i) j := le_antisymm
    (fun φ h => ⟨h.1.1, h.1.2, SampledLists.mem_Kth.2 (by
      rw [PinProtocolCounts.Fit, zero_mul]; exact congrArg Prod.snd (LinearMap.mem_ker.1 h.2))⟩)
    fun φ h => ⟨⟨h.1, h.2.1⟩, Prod.ext (SampledLists.mem_Kp.1 h.2.1.2) (by
      have := SampledLists.mem_Kth.1 h.2.2
      rwa [PinProtocolCounts.Fit, zero_mul] at this)⟩
  rw [e2] at r
  rw [nuo, Part_eq hc, e1]
  exact Nat.eq_sub_of_add_eq r

lemma CutAt.sat {E : Finset K} (h : CutAt E N) {ξ : K} (hξ : ∀ ζ ∈ E, minpoly B ζ ≠ minpoly B ξ) :
    Sat N ξ := fun φ hφ => by
  have : Module.Finite B K := Module.Finite.of_finite
  obtain ⟨a, b, e⟩ : IsCoprime (minpoly B ξ) (∏ ζ ∈ E, minpoly B ζ) :=
    (minpoly.irreducible (.of_finite B _)).coprime_iff_not_dvd.2 fun z => by
      have := minpoly.dvd_iff.1 z
      rw [map_prod, prod_eq_zero_iff] at this
      obtain ⟨ζ, z1, z2⟩ := this
      exact hξ ζ z1 (minp_root z2)
  rw [← one_smul B[X] φ, ← e, add_smul, mul_smul, mul_smul]
  exact N.add_mem (N.smul_mem _ hφ) (N.smul_mem _ (h φ))

theorem bvec_all {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
    (ψ : W → M) (v : M) (hT : Tr x T) (hc : #T = d + j) {φ₁ φ₂ : Vec B W} (h₁ : φ₁ ∈ VS d x U T)
    (h₂ : φ₂ ∈ VS d x U T) (h : LinearIndependent B[X] ![φ₁, φ₂]) :
    (∀ i, Z x T * bvec x T φ₁ φ₂ i = φ₁.1 * φ₂.2 i - φ₂.1 * φ₁.2 i) ∧ bvec x T φ₁ φ₂ ≠ 0 ∧
      2 ≤ j ∧ (∀ i, (bvec x T φ₁ φ₂ i).natDegree ≤ j - 2) ∧
      Z x T • ∑ i, bvec x T φ₁ φ₂ i • ψ i = φ₁.1 • defect ψ v φ₂ - φ₂.1 • defect ψ v φ₁ := by
  have fin := VS_fin (U := U) hT (show d ≤ #T by omega)
  have r := VS_rank (U := U) hT (show d ≤ #T by omega)
  have l : LinearIndependent B ![(⟨φ₁, h₁⟩ : VS d x U T), ⟨φ₂, h₂⟩] := by
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t e
    have := h (C s) (C t) (by
      rw [C_eq_algebraMap, C_eq_algebraMap, algebraMap_smul, algebraMap_smul]; exact congrArg Subtype.val e)
    simpa using this
  have := l.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [VS_eq hc] at h₁ h₂
  exact ⟨Z_bvec hT h₁ h₂, bvec_ne hT h₁ h₂ (cross_of_indep (Lev_det hT hc.ge h₁) h), by omega, bvec_deg hc h₁ h₂,
    bvec_defect ψ v hT h₁ h₂⟩

theorem fixed_list' (hT : Tr x T) (hc : #T = d + j) {𝒲 : Submodule B (Vec B W)} (hW : 𝒲 ≤ VS d x U T)
    {φ₁ : Vec B W} (h₁ : φ₁ ∈ 𝒲) (h0 : φ₁ ≠ 0) (ν : ℕ) : ∃ L : Finset (W → B[X]),
    (#L : ℝ) ≤ Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ J ≤ 𝒲, Rank2 J → finrank B 𝒲 ≤ finrank B J + ν →
      ∃ φ₂ ∈ J, LinearIndependent B[X] ![φ₁, φ₂] ∧ bvec x T φ₁ φ₂ ∈ L := by
  obtain ⟨L, l1, l2⟩ := fixed_list hT hc (hW.trans (VS_eq hc).le) h₁ h0 ν
  refine ⟨L, l1, fun J a b c => ?_⟩
  obtain ⟨φ, p1, p2, p3⟩ := l2 J a b c
  exact ⟨φ, p1, indep_of_cross p2, p3⟩

theorem Short.defect_eq {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w') (o : 𝒮.Coins) (v : Fin ℓ → K) (φ : Vec B W) :
    defect (𝒮.psi o) (AEval.of B _ _ v) φ = AEval.of B _ _ fun l =>
      ∑ i, (o l).2 ^ 𝒮.a i * 𝒮.lam i * aeval (o l).1.1 (φ.2 i) - aeval (o l).1.1 φ.1 * v l := by
  rw [← LinearEquiv.symm_apply_eq]
  funext l
  rw [defect_apply, map_sub, Pi.sub_apply, co_smul, LinearEquiv.symm_apply_apply]
  exact congrArg (· - _) (co_sum 𝒮.A o φ.2 l)

lemma cut_at (a : W → ℕ) (lam : W → K) (E : Finset (K × K)) (L : K × K → Submodule K (K × K)) :
    CutAt (E.image Prod.fst) (cut (B := B) a lam E L) := fun φ p hp => by
  have : aeval p.1 (∏ ζ ∈ E.image Prod.fst, minpoly B ζ) = 0 := by
    rw [map_prod]; exact prod_eq_zero (mem_image_of_mem _ hp) (minpoly.aeval B _)
  convert (L p).zero_mem using 1
  simp [Ups, this, -map_prod]

variable {ℓ w' : ℕ} (𝒮 : Short B K W ℓ w') (h2 : 2 ≤ finrank B K) (hw : 0 < w')
include h2 hw
theorem step_unpacked (hT : Tr x T) (hc : #T = d + j) (hu : 𝒮.Unpacked)
    (h : Thick d x U (2 * finrank B K - 2) T N) {E : Finset K} (hE : CutAt E N) {ξ : K} (hξ : IsGenerator B ξ)
    (hf : ∀ ζ ∈ E, minpoly B ζ ≠ minpoly B ξ) :
    Ex (fun α : K => (1 / Fintype.card B : ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T N)) ≤ w' / Fintype.card K := by
  simp only [nuo_eq hT hc]
  exact mean_thick hT hc hw 𝒮.lt (SampledLists.thick_unpacked hT hc.ge hu
    (fun i => LinearIndependent.ne_zero (⟨i, rfl⟩ : {i' // 𝒮.a i' = 𝒮.a i}) (𝒮.ind (𝒮.a i))) h2
    (gen_deg hξ).ge (hE.sat hf) (h.go hT hc))

theorem step_packed (hT : Tr x T) (hc : #T = d + j)
    (h : Thick d x U (2 * finrank B K ^ 2 - 2 * finrank B K) T N) : ∃ Bad : Finset K, #Bad ≤ j ∧
    ∀ ξ ∉ Bad, IsGenerator B ξ → Ex (fun α : K =>
      (1 / Fintype.card B : ℝ) ^ nuo 𝒮.a 𝒮.lam ξ α (Part d x U T N)) ≤ w' / Fintype.card K := by
  obtain ⟨f, f1, f2, f3⟩ := SampledLists.thick_packed 𝒮.ind hT hc.ge rfl h2 (kappa_pk h2).1 (h.go hT hc)
  refine ⟨f.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' f).trans f2), fun ξ h1 hξ => ?_⟩
  simp only [nuo_eq hT hc]
  exact mean_thick hT hc hw 𝒮.lt (f3 ξ (dp_gen (gen_deg hξ).ge) fun z => h1 (by simp [f1, z]))

theorem spFine_classes_unpacked (hcl : 𝒮.Classes) (hu : 𝒮.Unpacked) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν
      (Ecl (fun l => #(𝒮.A l)) (j - 2) (w' / Fintype.card K))) :=
  sp_of_ch h2 (by omega) 𝒮.deg (by unfold Ecl; positivity) (fun T hT hc =>
    ch_cl hT hc h2 𝒮.ind hw 𝒮.lt (good_un hT hc h2 𝒮.ind hu 0) _ _ _ _
      (fun t ξ h => ⟨𝒮.deg t ξ h, fun _ _ => trivial⟩) hcl fun r r' a b =>
      prod_Ecl _ r (fun l => card_pos.2 (𝒮.ne l))
        ((sum_le_sum fun t _ => by have := b t; omega).trans a) (by positivity)) ν

theorem spFine_classes_packed (hcl : 𝒮.Classes) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Epk (fun l => #(𝒮.A l)) j (w' / Fintype.card K))) :=
  sp_of_ch h2 (kappa_pk h2).2 𝒮.deg (prod_nonneg fun _ _ => by positivity) (fun T hT hc =>
    ch_cl hT hc h2 𝒮.ind hw 𝒮.lt (good_pk hT hc h2 𝒮.ind) _ _ _ _
      (fun t ξ h => ⟨𝒮.deg t ξ h, fun _ _ => trivial⟩) hcl fun r r' a b => by
        dsimp only
        gcongr with t
        have := single_le_sum (f := r') (fun _ _ => Nat.zero_le _) (mem_univ t)
        have := b t
        omega) ν

lemma spFine_one {a θ : ℕ} (ha : ∀ l, #(𝒮.A l) = a) (hθ : finrank B K ≤ θ)
    (hg : ∀ T, Tr x T → #T = d + j → Good d x U T j 𝒮.a 𝒮.lam θ j) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ θ j ν (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) :=
  sp_of_ch h2 hθ 𝒮.deg (prod_nonneg fun _ _ => by positivity) (fun T hT hc => by
    simpa only [zero_add] using ch_one hT hc h2 𝒮.ind hw 𝒮.lt (hg T hT hc) (Nat.sub_le _ _) ℓ 𝒮.A ⊤ 1 0 ha
      𝒮.deg one_ne_zero (by simp) fun _ _ _ _ => trivial) ν

theorem spFine_one_unpacked {a : ℕ} (ha : ∀ l, #(𝒮.A l) = a) (hu : 𝒮.Unpacked) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K - 2) j ν (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) :=
  spFine_one 𝒮 h2 hw ha (by omega) (fun _ hT hc => good_un hT hc h2 𝒮.ind hu j) ν

theorem spFine_one_packed {a : ℕ} (ha : ∀ l, #(𝒮.A l) = a) (ν : ℕ) : Sp d x U 𝒮.psi j ν
    (spFine (Fintype.card B) ℓ (2 * finrank B K ^ 2 - 2 * finrank B K) j ν
      (Eone ℓ (finrank B K) a j (w' / Fintype.card K))) :=
  spFine_one 𝒮 h2 hw ha (kappa_pk h2).2 (fun _ hT hc => good_pk hT hc h2 𝒮.ind) ν
end ProjQuotientTest
