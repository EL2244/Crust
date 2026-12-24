import ProjectedQuotients.StaggeredTestDefinitions
import ProjectedQuotients.ClosedFormBound
import Support.Planes
/-! A nonzero minor, and the bad samples for pairs of planes and for high triples. -/
open Polynomial Finset Module
open scoped Classical
namespace SampledLists
open PinProtocolCounts
variable {F R K : Type} [Field F] [Fintype F] [Fintype R] [Field K] [Algebra F K]
lemma det_li {a b c : PG F R} {i k} {ξ : K} (d : aeval ξ (det3 a b c i k) ≠ 0) :
    LinearIndependent K fun t => evx F R ξ (![c, b, a] t) :=
  Fintype.linearIndependent_iff.2 fun s e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrFun (congrArg Prod.snd e) i
    have e3 := congrFun (congrArg Prod.snd e) k
    simp [Fin.sum_univ_three, evx] at e1 e2 e3
    simp only [det3, cross, map_add, map_sub, map_mul] at d
    intro t
    refine (mul_eq_zero.1 ?_).resolve_right d
    fin_cases t
    · show s 0 * _ = 0
      linear_combination (aeval ξ (a.2 i) * aeval ξ (b.2 k) - aeval ξ (a.2 k) * aeval ξ (b.2 i)) * e1 +
        (aeval ξ (a.2 k) * aeval ξ b.1 - aeval ξ (b.2 k) * aeval ξ a.1) * e2 -
        (aeval ξ (a.2 i) * aeval ξ b.1 - aeval ξ (b.2 i) * aeval ξ a.1) * e3
    · show s 1 * _ = 0
      linear_combination (aeval ξ (c.2 i) * aeval ξ (a.2 k) - aeval ξ (c.2 k) * aeval ξ (a.2 i)) * e1 +
        (aeval ξ (c.2 k) * aeval ξ a.1 - aeval ξ (a.2 k) * aeval ξ c.1) * e2 -
        (aeval ξ (c.2 i) * aeval ξ a.1 - aeval ξ (a.2 i) * aeval ξ c.1) * e3
    · show s 2 * _ = 0
      linear_combination (aeval ξ (b.2 i) * aeval ξ (c.2 k) - aeval ξ (b.2 k) * aeval ξ (c.2 i)) * e1 +
        (aeval ξ (b.2 k) * aeval ξ c.1 - aeval ξ (c.2 k) * aeval ξ b.1) * e2 -
        (aeval ξ (b.2 i) * aeval ξ c.1 - aeval ξ (c.2 i) * aeval ξ b.1) * e3

end SampledLists
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open SampledLists (evx satX satu det3)
open PinProtocolCounts (Fit cross)

lemma nest {α : Type} (H : Finset α) {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (P : α → Prop)
    [DecidablePred P] {e m : ℝ} (hm : 0 ≤ m) (h1 : e ≤ ∑ a ∈ H with P a, f a) (h2 : ∀ a ∈ H, P a → m ≤ g a) :
    e * m ≤ ∑ a ∈ H, f a * g a :=
  calc e * m ≤ (∑ a ∈ H with P a, f a) * m := by gcongr
    _ ≤ ∑ a ∈ H with P a, f a * g a := by
      rw [sum_mul]
      exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h2 a (mem_filter.1 ha).1 (mem_filter.1 ha).2) (hf a)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => mul_nonneg (hf a) (hg a)

lemma ind_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by split_ifs <;> norm_num
lemma Ex_ind {Ω : Type} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    Ex (fun o => if p o then 1 else 0) = Pr p := by rw [PolyMultLevels.Pr_eq_sum, Ex]; congr!

lemma pack_count {α ι : Type} [Fintype ι] (F : Finset α) (S : α → Finset ι) {m j : ℕ} (hm : ∀ a ∈ F, m ≤ #(S a))
    (h : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(S a ∩ S b) < j) : #F * m.choose j ≤ (Fintype.card ι).choose j := by
  have := card_le_card (show F.biUnion (fun a => powersetCard j (S a)) ⊆ powersetCard j univ from
    biUnion_subset.2 fun a _ => powersetCard_mono (subset_univ _))
  rw [card_biUnion fun a ha b hb e => disjoint_left.2 fun T h1 h2 => by
    have := card_le_card (subset_inter (mem_powersetCard.1 h1).1 (mem_powersetCard.1 h2).1)
    have := h a ha b hb e
    have := (mem_powersetCard.1 h1).2
    omega, card_powersetCard, card_univ] at this
  refine le_trans ?_ this
  rw [← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun a ha => by rw [card_powersetCard]; exact Nat.choose_le_choose _ (hm a ha)

variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n As r : ℕ} {x : ι → B} {U : ι → W → B} {𝒜 : Finset K}

lemma dfit {ξ v : K} {ψ : W → K} {φ : Vec B W} :
    defect (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) φ = 0 ↔ Fit ξ ψ v φ := by
  rw [defect_alg, LinearEquiv.map_eq_zero_iff, sub_eq_zero, Fit]
  simp only [mul_comm]

lemma card_K : (Fintype.card K : ℝ) = Fintype.card B ^ finrank B K := by
  have : Module.Finite B K := Module.Finite.of_finite
  exact_mod_cast Module.card_eq_pow_finrank

lemma Pr_fit {m : ℕ} {y : Fin (m + 1) → K × (W → K)} (h : LinearIndependent K y) :
    Pr (fun ψ : W → K => ∃ v, ∀ t, ∑ i, ψ i * (y t).2 i = v * (y t).1) ≤ 1 / (Fintype.card K : ℝ) ^ m := by
  let L : K × (W → K) →ₗ[K] Fin (m + 1) → K :=
    { toFun := fun p t => ∑ i, p.2 i * (y t).2 i - p.1 * (y t).1
      map_add' := fun a b => by funext t; simp [add_mul, sum_add_distrib]; ring
      map_smul' := fun c a => by funext t; simp [mul_sub, mul_sum, mul_assoc] }
  have onto : LinearMap.range L = ⊤ := by
    by_contra z
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 z)
    have k : ∀ p, ∑ t, L p t • f (fun j => if t = j then 1 else 0) = 0 := fun p =>
      (LinearMap.pi_apply_eq_sum_univ f (L p)).symm.trans (hf ⟨p, rfl⟩)
    have := Fintype.linearIndependent_iff.1 h (fun t => f fun j => if t = j then 1 else 0) (Prod.ext
      (by simpa [L, Prod.fst_sum, mul_comm] using k (-1, 0)) (funext fun i => by
        simpa [L, Prod.snd_sum, mul_comm, Pi.single_apply] using k (0, Pi.single i 1)))
    exact f0 (LinearMap.ext fun u => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [this])
  have r1 := LinearMap.finrank_range_add_finrank_ker L
  rw [onto, finrank_top, finrank_fin_fun, finrank_prod, finrank_self] at r1
  have r2 := Submodule.finrank_map_le (LinearMap.snd K K (W → K)) (LinearMap.ker L)
  have q := Q_gt (B := K)
  refine (Pr_mono (F := fun ψ => ψ ∈ (LinearMap.ker L).map (LinearMap.snd K K (W → K)))
    fun ψ ⟨v, hv⟩ => ⟨(v, ψ), funext fun t => sub_eq_zero.2 (hv t), rfl⟩).trans ?_
  rw [Pr_cast, SampledLists.Pr_subm]
  push_cast
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q.le (by omega))

lemma p3_nonneg (Q d r e a : ℕ) : 0 ≤ p3 Q d r e a := by unfold p3; positivity

/-- from a nonzero minor through `D` -/
theorem three_det {a b c : Vec B W} {f : B[X]} (f0 : f ≠ 0) (hf : f.natDegree ≤ 2 * d + 3 * (r + 1))
    (h : ∀ ξ : K, aeval ξ f ≠ 0 → LinearIndependent K ![evx B W ξ a, evx B W ξ b] → ∃ y : Fin 3 → K × (W → K),
      LinearIndependent K y ∧ ∀ ψ v, Fit ξ ψ v a → Fit ξ ψ v b → Fit ξ ψ v c →
        ∃ v', ∀ t, ∑ i, ψ i * (y t).2 i = v' * (y t).1) :
    Pr (fun o : 𝒜 × (W → K) => LinearIndependent K ![evx B W o.1.1 a, evx B W o.1.1 b] ∧
      ∃ v, Fit o.1.1 o.2 v a ∧ Fit o.1.1 o.2 v b ∧ Fit o.1.1 o.2 v c) ≤
      p3 (Fintype.card B) d r (finrank B K) #𝒜 := by
  refine (PolyMultLevels.Pr_prod_le (Bad := fun ξ : 𝒜 => aeval ξ.1 f = 0) (p := 1 / (Fintype.card K : ℝ) ^ 1)
    (q := 1 / (Fintype.card K : ℝ) ^ 2) (by positivity) (by positivity) (fun ξ _ => ?_) fun ξ z => ?_).trans ?_
  · by_cases i : LinearIndependent K ![evx B W ξ.1 a, evx B W ξ.1 b]
    · exact (Pr_mono fun ψ ⟨_, v, h1, h2, _⟩ => ⟨v, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩).trans (Pr_fit i)
    · rw [Pr_false fun _ h => i h.1]; positivity
  · by_cases i : LinearIndependent K ![evx B W ξ.1 a, evx B W ξ.1 b]
    · obtain ⟨y, y1, y2⟩ := h ξ z i
      exact (Pr_mono fun ψ ⟨_, v, h1, h2, h3⟩ => y2 ψ v h1 h2 h3).trans (Pr_fit y1)
    · rw [Pr_false fun _ h => i h.1]; positivity
  · have := Pr_root 𝒜 f0 hf
    rw [p3, ← card_K, add_div, pow_one, div_div 1, ← sq, mul_one_div]
    gcongr

lemma det_data {a b c : Vec B W} (ha : nrm d a ≤ r + 1) (hb : nrm d b ≤ r + 1) (hc : nrm d c ≤ r + 1)
    (a0 : a.1 ≠ 0) (ab : cross a b ≠ 0) (h : c ∉ satu (Submodule.span B[X] {a, b})) : ∃ f : B[X], f ≠ 0 ∧
    f.natDegree ≤ 2 * d + 3 * (r + 1) ∧ ∀ ξ : K, aeval ξ f ≠ 0 → ∃ y : Fin 3 → K × (W → K),
      LinearIndependent K y ∧ ∀ ψ v, Fit ξ ψ v a → Fit ξ ψ v b → Fit ξ ψ v c →
        ∃ v', ∀ t, ∑ i, ψ i * (y t).2 i = v' * (y t).1 := by
  obtain ⟨i, k, z⟩ := SampledLists.det3_ne a0 ab h
  have := SampledLists.det3_deg (κ := d) (SampledLists.Lw_nrm a) (SampledLists.Lw_nrm b) (SampledLists.Lw_nrm c) z
  rw [nrm_eq] at ha hb hc
  refine ⟨_, z, by omega, fun ξ e => ⟨_, SampledLists.det_li e, fun ψ v h1 h2 h3 => ⟨v, fun t => ?_⟩⟩⟩
  fin_cases t
  exacts [h3, h2, h1]

theorem three {a b c : Vec B W} (ha : nrm d a ≤ r + 1) (hb : nrm d b ≤ r + 1) (hc : nrm d c ≤ r + 1)
    (a0 : a.1 ≠ 0) (ab : cross a b ≠ 0) (h : c ∉ satu (Submodule.span B[X] {a, b})) :
    Pr (fun o : 𝒜 × (W → K) => LinearIndependent K ![evx B W o.1.1 a, evx B W o.1.1 b] ∧
      ∃ v, Fit o.1.1 o.2 v a ∧ Fit o.1.1 o.2 v b ∧ Fit o.1.1 o.2 v c) ≤
      p3 (Fintype.card B) d r (finrank B K) #𝒜 := by
  obtain ⟨f, f0, f1, f2⟩ := det_data (K := K) ha hb hc a0 ab h
  exact three_det f0 f1 fun ξ z _ => f2 ξ z

lemma ind_at {ξ : K} {a b : Vec B W} {i : W} (h : aeval ξ (cross a b i) ≠ 0) :
    LinearIndependent K ![evx B W ξ a, evx B W ξ b] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e1 : s * aeval ξ a.1 + t * aeval ξ b.1 = 0 := congrArg Prod.fst e
  have e2 : s * aeval ξ (a.2 i) + t * aeval ξ (b.2 i) = 0 := congrFun (congrArg Prod.snd e) i
  simp only [cross, map_sub, map_mul] at h
  exact ⟨(mul_eq_zero.1 (by linear_combination aeval ξ b.1 * e2 - aeval ξ (b.2 i) * e1)).resolve_right h,
    (mul_eq_zero.1 (by linear_combination aeval ξ (a.2 i) * e1 - aeval ξ a.1 * e2)).resolve_right h⟩

/-- `∂` kills the plane of two vectors that are independent at `ξ` -/
lemma sat_kill {ξ v : K} {ψ : W → K} {a b c : Vec B W} (h : LinearIndependent K ![evx B W ξ a, evx B W ξ b])
    (ha : Fit ξ ψ v a) (hb : Fit ξ ψ v b) (hc : c ∈ satu (Submodule.span B[X] {a, b})) : Fit ξ ψ v c := by
  have : Module.Finite B K := Module.Finite.of_finite
  obtain ⟨f, f0, hf⟩ := hc
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  by_cases z : aeval ξ f = 0
  · obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 hf
    have := congrArg (evx B W ξ) e
    rw [map_add, SampledLists.evx_smul, SampledLists.evx_smul, SampledLists.evx_smul, z, zero_smul] at this
    obtain ⟨s0, t0⟩ := LinearIndependent.pair_iff.1 h _ _ this
    obtain ⟨f, rfl⟩ := minpoly.dvd B ξ z
    obtain ⟨s, rfl⟩ := minpoly.dvd B ξ s0
    obtain ⟨t, rfl⟩ := minpoly.dvd B ξ t0
    have m0 := left_ne_zero_of_mul f0
    have := minpoly.natDegree_pos (A := B) (x := ξ) (.of_finite B _)
    rw [natDegree_mul m0 (right_ne_zero_of_mul f0)] at hn
    rw [mul_smul, mul_smul, mul_smul, ← smul_add] at e
    exact ih _ (by omega) f (right_ne_zero_of_mul f0)
      (Submodule.mem_span_pair.2 ⟨s, t, smul_right_injective _ m0 e⟩) rfl
  · have : Fit ξ ψ v (f • c) := SampledLists.pair_le (P := SampledLists.Kth B ξ ψ v) ha hb hf
    simp only [Fit, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, Prod.smul_fst,
      mul_left_comm _ (aeval ξ f), ← mul_sum] at this
    exact mul_left_cancel₀ z this

lemma Z_at {ξ : K} (hξ : IsGenerator B ξ) (he : 1 < finrank B K) (S : Finset ι) : aeval ξ (Z x S) ≠ 0 := by
  rw [Z, map_prod]
  exact prod_ne_zero_iff.2 fun p _ z => absurd (gen_root hξ (X_sub_C_ne_zero _) z) (by simpa using he)

lemma cong_pts {ξ : K} (hξ : IsGenerator B ξ) (he : 1 < finrank B K) {S : Finset ι} (hS : Tr x S) {f : B[X]}
    (f0 : f ≠ 0) (h1 : aeval ξ f = 0) (h2 : ∀ p ∈ S, f.eval (x p) = 0) : #S + finrank B K ≤ f.natDegree := by
  obtain ⟨g, rfl⟩ := PinProtocolCounts.Z_dvd hS h2
  rw [map_mul] at h1
  have := gen_root hξ (right_ne_zero_of_mul f0) ((mul_eq_zero.1 h1).resolve_left (Z_at hξ he S))
  rw [natDegree_mul (left_ne_zero_of_mul f0) (right_ne_zero_of_mul f0), PinProtocolCounts.Z_deg]
  omega

lemma sat_pair {a b φ φ' : Vec B W} (h : φ ∈ satX (Submodule.span B[X] {a, b}))
    (h' : φ' ∈ satX (Submodule.span B[X] {a, b})) (e : cross φ φ' ≠ 0) :
    satX (Submodule.span B[X] {a, b}) ≤ satX (Submodule.span B[X] {φ, φ'}) :=
  SampledLists.satX_le (SampledLists.sat_swap (LinearIndependent.pair_iff.1 (indep_of_cross e)) h h')

lemma ws_nonneg (Q n s : ℕ) (t : ℕ × ℕ) : 0 ≤ ws Q n s t := by unfold ws; positivity

/-- a high congruence class weighs at most `𝖢` -/
lemma class_le (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (he : max r 1 < finrank B K) {ξ : K}
    (hξ : IsGenerator B ξ) (low : Finset (ℕ × ℕ)) {a : Vec B W} (ha : a ∈ cands d x U As r)
    (F : Finset (Vec B W)) (hF : ∀ b ∈ F, b ∈ cands d x U As r ∧ (nrm d b, miss x U As b) ∉ low ∧
      ∀ i, aeval ξ (cross a b i) = 0) :
    ∑ b ∈ F, ws (Fintype.card B) n 2 (nrm d b, miss x U As b) ≤ CC (Fintype.card B) n d As r (finrank B K) low := by
  rw [max_lt_iff] at he
  have a0 : aeval ξ a.1 ≠ 0 := fun z => by
    have := gen_root hξ (mem_cands.1 ha).1.1.ne_zero z
    have := (mem_cands.1 ha).2
    have : a.1.natDegree ≤ nrm d a := le_max_left _ _
    omega
  have tr : ∀ b : Vec B W, ∃ S, Tr x S ∧ (∀ p ∈ S, Fits x U b p) ∧ As - miss x U As b ≤ #S := fun b => by
    obtain ⟨T, h1, h2, h3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x)
      (({p | Fits x U b p} : Finset ι) : Set ι) (({p | Fits x U b p} : Finset ι).image x)
      (by rw [coe_image]; exact Set.surjOn_image _ _)
    refine ⟨T, h2, fun p hp => (mem_filter.1 (h1 hp)).2, ?_⟩
    rw [miss, ← h3, card_image_of_injOn h2]; omega
  choose S s1 s2 s3 using tr
  rw [← sum_fiberwise_of_maps_to (t := types r \ low) (g := fun b => (nrm d b, miss x U As b)) fun b hb => by
    have := (mem_cands.1 (hF b hb).1).2
    exact mem_sdiff.2 ⟨by simp only [types, mem_filter, mem_product, mem_range]; omega, (hF b hb).2.1⟩]
  refine sum_le_sum fun t ht => ?_
  have t1 : t.1 + t.2 ≤ r := (mem_filter.1 (mem_sdiff.1 ht).1).2
  rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ws_nonneg _ _ _ _)
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
  have := pack_count {b ∈ F | (nrm d b, miss x U As b) = t} S (m := As - t.2) (j := d + 1 + 2 * t.1 - finrank B K)
    (fun b hb => by rw [← (mem_filter.1 hb).2]; exact s3 b) fun b hb c hc ne => by
      obtain ⟨b1, b2⟩ := mem_filter.1 hb
      obtain ⟨c1, c2⟩ := mem_filter.1 hc
      obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z => ne (PinProtocolCounts.red_eq (isFrac_iff.1 (mem_cands.1 (hF b b1).1).1)
        (isFrac_iff.1 (mem_cands.1 (hF c c1).1).1) z)
      have := PinProtocolCounts.cross_deg (κ := d) (N := t.1) (congrArg Prod.fst b2).le (congrArg Prod.fst c2).le i
      have := cong_pts hξ he.2 (S := S b ∩ S c) (PinProtocolCounts.Tr.mono (s1 b) inter_subset_left) hi (by
        have e1 := (hF b b1).2.2 i
        have e2 := (hF c c1).2.2 i
        simp only [cross, map_sub, map_mul] at e1 e2 ⊢
        refine mul_left_cancel₀ a0 ?_
        linear_combination aeval ξ b.1 * e2 - aeval ξ c.1 * e1) fun p hp => by
        simp only [cross, eval_sub, eval_mul, ← s2 b p (mem_inter.1 hp).1 i, ← s2 c p (mem_inter.1 hp).2 i]; ring
      omega
  exact_mod_cast this.trans (Nat.choose_le_choose _ hn)

/-- the high candidates with ∂ = 0 lie in one plane, but for weight es + C -/
theorem highs (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (he : max r 1 < finrank B K)
    (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (low : Finset (ℕ × ℕ)) {es : ℝ} (hes : 0 < es) :
    Pr (fun o : 𝒜 × (W → K) => ¬ ∀ v : K, ∃ P₁ : Submodule B[X] (Vec B W),
      (∀ φ ∈ P₁, ∀ φ' ∈ P₁, PinProtocolCounts.cross φ φ' ≠ 0 → P₁ ≤ SampledLists.satX (Submodule.span B[X] {φ, φ'})) ∧
      ∑ φ ∈ cands d x U As r with (nrm d φ, miss x U As φ) ∉ low ∧
          defect (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) φ = 0 ∧ φ ∉ P₁,
        ws (Fintype.card B) n 2 (nrm d φ, miss x U As φ) ≤ es + CC (Fintype.card B) n d As r (finrank B K) low) ≤
      term3 (Fintype.card B) n d As r (finrank B K) low #𝒜 es := by
  obtain ⟨f, hf⟩ : ∃ f : Vec B W → ℝ, ∀ φ, f φ = ws (Fintype.card B) n 2 (nrm d φ, miss x U As φ) :=
    ⟨_, fun _ => rfl⟩
  have f0 : ∀ φ, 0 ≤ f φ := fun φ => hf φ ▸ ws_nonneg _ _ _ _
  obtain ⟨H, hH⟩ : ∃ H, H = {φ ∈ cands d x U As r | (nrm d φ, miss x U As φ) ∉ low} := ⟨_, rfl⟩
  have mH : ∀ {φ}, φ ∈ H → φ ∈ cands d x U As r ∧ (nrm d φ, miss x U As φ) ∉ low := fun h => mem_filter.1 (hH ▸ h)
  let ev : Vec B W → Vec B W → Vec B W → 𝒜 × (W → K) → Prop := fun a b c o =>
    (cross a b ≠ 0 ∧ c ∉ satu (Submodule.span B[X] {a, b})) ∧
      LinearIndependent K ![evx B W o.1.1 a, evx B W o.1.1 b] ∧
      ∃ v, Fit o.1.1 o.2 v a ∧ Fit o.1.1 o.2 v b ∧ Fit o.1.1 o.2 v c
  have g3 : ∀ a b o, 0 ≤ ∑ c ∈ H, f c * if ev a b c o then 1 else 0 := fun a b o =>
    sum_nonneg fun c _ => mul_nonneg (f0 c) (ind_nonneg _)
  have g2 : ∀ a o, 0 ≤ ∑ b ∈ H, f b * ∑ c ∈ H, f c * if ev a b c o then 1 else 0 := fun a o =>
    sum_nonneg fun b _ => mul_nonneg (f0 b) (g3 a b o)
  have C0 : 0 ≤ CC (Fintype.card B) n d As r (finrank B K) low :=
    sum_nonneg fun t _ => mul_nonneg (ws_nonneg _ _ _ _) (by positivity)
  refine (Pr_mono fun o ho => ?_).trans ((markov (f := fun o => ∑ a ∈ H, f a * ∑ b ∈ H, f b *
    ∑ c ∈ H, f c * if ev a b c o then 1 else 0) (fun o => sum_nonneg fun a _ => mul_nonneg (f0 a) (g2 a o))
    (c := es * (es * (es * 1))) (by positivity)).trans ?_)
  · obtain ⟨v, hv⟩ := not_forall.1 ho
    have big : ∀ P₁ : Submodule B[X] (Vec B W),
        (∀ φ ∈ P₁, ∀ φ' ∈ P₁, cross φ φ' ≠ 0 → P₁ ≤ satX (Submodule.span B[X] {φ, φ'})) →
        es + CC (Fintype.card B) n d As r (finrank B K) low ≤ ∑ φ ∈ H with Fit o.1.1 o.2 v φ ∧ φ ∉ P₁, f φ :=
      fun P₁ h => by
        have := not_le.1 fun z => hv ⟨P₁, h, z⟩
        simp only [dfit, ← hf] at this
        rw [hH, filter_filter]
        convert this.le
    have b0 := big ⊥ fun _ _ _ _ _ => bot_le
    refine nest H f0 (fun a => g2 a o) _ (by positivity) (le_trans (by linarith) b0) fun a ha pa => ?_
    refine nest H f0 (fun b => g3 a b o) (fun b => (Fit o.1.1 o.2 v b ∧ b ∉ (⊥ : Submodule B[X] _)) ∧
      ¬ ∀ i, aeval o.1.1 (cross a b i) = 0) (by positivity) ?_ fun b hb pb => ?_
    · have c1 := class_le hn hA he (h𝒜 _ o.1.2) low (mH ha).1
        {b ∈ {φ ∈ H | Fit o.1.1 o.2 v φ ∧ φ ∉ (⊥ : Submodule B[X] _)} | ∀ i, aeval o.1.1 (cross a b i) = 0}
        fun b hb => ⟨(mH (mem_filter.1 (mem_filter.1 hb).1).1).1, (mH (mem_filter.1 (mem_filter.1 hb).1).1).2,
          (mem_filter.1 hb).2⟩
      simp only [← hf] at c1
      rw [← sum_filter_add_sum_filter_not _ fun b => ∀ i, aeval o.1.1 (cross a b i) = 0] at b0
      rw [← filter_filter]
      linarith
    · obtain ⟨i, hi⟩ := not_forall.1 pb.2
      refine nest H f0 (fun c => ind_nonneg _) _ zero_le_one (le_trans (by linarith)
        (big (satX (Submodule.span B[X] {a, b})) fun φ h φ' h' e => sat_pair h h' e)) fun c hc pc => ?_
      rw [ite_eq_left ⟨⟨fun z => hi (by rw [z]; simp), pc.2⟩, ind_at hi, v, pa.1, pb.1.1, pc.1⟩]
  · have p0 := p3_nonneg (Fintype.card B) d r (finrank B K) #𝒜
    have nr : ∀ a ∈ H, nrm d a ≤ r + 1 := fun a h => by have := (mem_cands.1 (mH h).1).2; omega
    have pe : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, Pr (ev a b c) ≤ p3 (Fintype.card B) d r (finrank B K) #𝒜 :=
      fun a ha b hb c hc => by
        by_cases z : cross a b ≠ 0 ∧ c ∉ satu (Submodule.span B[X] {a, b})
        · exact (Pr_mono fun _ h => h.2).trans
            (three (nr a ha) (nr b hb) (nr c hc) (mem_cands.1 (mH ha).1).1.1.ne_zero z.1 z.2)
        · rw [Pr_false fun _ h => z h.1]; exact p0
    have tot : ∑ a ∈ H, f a ≤ ∑ t ∈ types r \ low, LL (Fintype.card B) n d As t.1 t.2 * ws (Fintype.card B) n 2 t := by
      have := sum_types (x := x) (U := U) hn hA (fun t => if t ∉ low then ws (Fintype.card B) n 2 t else 0)
        fun t _ => by split_ifs; exacts [le_rfl, ws_nonneg _ _ _ _]
      simp only [mul_ite, mul_zero, ← sum_filter, ← hf] at this
      rw [hH, sdiff_eq_filter]
      convert this
    have t0 : 0 ≤ ∑ a ∈ H, f a := sum_nonneg fun a _ => f0 a
    simp only [Ex_sum, Ex_mul]
    rw [term3, div_mul_eq_mul_div, show es * (es * (es * 1)) = es ^ 3 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ a ∈ H, f a * ∑ b ∈ H, f b * ∑ c ∈ H, f c * Ex (fun o => if ev a b c o then 1 else 0)
        ≤ ∑ a ∈ H, f a * ∑ b ∈ H, f b * ∑ c ∈ H, f c * p3 (Fintype.card B) d r (finrank B K) #𝒜 :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
            (sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ((Ex_ind _).le.trans (pe a ha b hb c hc)) (f0 c)) (f0 b)) (f0 a)
      _ = p3 (Fintype.card B) d r (finrank B K) #𝒜 * (∑ a ∈ H, f a) ^ 3 := by simp only [← sum_mul]; ring
      _ ≤ _ := by gcongr
end ProjQuotientTest
