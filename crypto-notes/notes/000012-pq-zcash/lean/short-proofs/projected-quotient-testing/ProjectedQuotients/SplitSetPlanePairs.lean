import ProjectedQuotients.PlanePairsAndTriples
/-! Pairs of split sets with different planes. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false)
open SampledLists (evx satX satu det3)
open PinProtocolCounts (Fit cross)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n As r : ℕ} {x : ι → B} {U : ι → W → B} {𝒜 : Finset K}

lemma meet_lift {V : Type} [AddCommGroup V] [Module B V] (𝒲 : Submodule B V) [FiniteDimensional B 𝒲] (ν : ℕ)
    (E : Submodule B V) : ∃ L : Finset V, (#L : ℝ) ≤ Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ 𝒦 ≤ 𝒲, finrank B 𝒲 ≤ finrank B 𝒦 + ν → ¬ 𝒦 ≤ E → ∃ b ∈ L, b ∈ 𝒲 ∧ b ∉ E ∧ ∃ k ∈ 𝒦, b - k ∈ E := by
  obtain ⟨L, l1, l2⟩ := meet E.mkQ 𝒲 ν
  refine ⟨L.image (Function.invFunOn E.mkQ 𝒲), le_trans (by exact_mod_cast card_image_le) l1,
    fun 𝒦 k1 k2 k3 => ?_⟩
  obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 k3
  obtain ⟨k, b1, b2, b3⟩ := l2 𝒦 k1 k2 ⟨a, a1, by simpa using a2⟩
  have e := Function.invFunOn_apply_eq (f := E.mkQ) (s := 𝒲) (k1 b1)
  exact ⟨_, mem_image_of_mem _ b3, Function.invFunOn_apply_mem (k1 b1),
    fun z => b2 (e.symm.trans (by simpa using z)), k, b1, (Submodule.Quotient.eq E).1 e⟩

variable (d x U) in
/-- a set of cost `ν` whose space `𝒩` has rank at least 2 -/
def RankTwoItem (ξ : K) (ψ : W → K) (v : K) (ν : ℕ) (T : Finset ι) : Prop := Tr x T ∧
  cost d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) T = ν ∧
  Rank2 (NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) T)
variable (d x U) in
/-- its plane -/
noncomputable def planeOf (ξ : K) (ψ : W → K) (v : K) (T : Finset ι) : Submodule B[X] (Vec B W) :=
  satX (Submodule.span B[X] (NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) T : Set (Vec B W)))

lemma pair_planes (he : max r 1 < finrank B K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) {ν ν' : ℕ} (h1 : ν ≤ r)
    (h2 : ν' ≤ r) {T T' : Finset ι} (c1 : #T = d + (ν + 2)) (c2 : #T' = d + (ν' + 2)) :
    Pr (fun o : 𝒜 × (W → K) => ∃ v, RankTwoItem d x U o.1.1 o.2 v ν T ∧ RankTwoItem d x U o.1.1 o.2 v ν' T' ∧
      planeOf d x U o.1.1 o.2 v T ≠ planeOf d x U o.1.1 o.2 v T') ≤
    (Fintype.card B / (Fintype.card B - 1)) ^ 3 * p3 (Fintype.card B) d r (finrank B K) #𝒜 *
      Fintype.card B ^ (2 * ν + ν') := by
  have q := Q_gt (B := B)
  have q' : (0 : ℝ) < Fintype.card B - 1 := by linarith
  have p0 := p3_nonneg (Fintype.card B) d r (finrank B K) #𝒜
  by_cases tr : Tr x T ∧ Tr x T'
  swap
  · rw [Pr_false fun _ ⟨_, a, b, _⟩ => tr ⟨a.1, b.1⟩]; positivity
  obtain ⟨hT, hT'⟩ := tr
  rw [max_lt_iff] at he
  have f1 := VS_fin (d := d) (U := U) hT (by omega)
  have f2 := VS_fin (d := d) (U := U) hT' (by omega)
  choose L l1 l2 using meet_lift (VS d x U T) ν
  choose L' l1' l2' using meet_lift (VS d x U T') ν'
  let ev : Vec B W → Vec B W → Vec B W → 𝒜 × (W → K) → Prop := fun a b c o =>
    ((nrm d a ≤ r + 1 ∧ nrm d b ≤ r + 1 ∧ nrm d c ≤ r + 1) ∧ a.1 ≠ 0 ∧ cross a b ≠ 0 ∧
      c ∉ satu (Submodule.span B[X] {a, b})) ∧ LinearIndependent K ![evx B W o.1.1 a, evx B W o.1.1 b] ∧
      ∃ v, Fit o.1.1 o.2 v a ∧ Fit o.1.1 o.2 v b ∧ Fit o.1.1 o.2 v c
  have pe : ∀ a b c, Pr (ev a b c) ≤ p3 (Fintype.card B) d r (finrank B K) #𝒜 := fun a b c => by
    by_cases z : (nrm d a ≤ r + 1 ∧ nrm d b ≤ r + 1 ∧ nrm d c ≤ r + 1) ∧ a.1 ≠ 0 ∧ cross a b ≠ 0 ∧
      c ∉ satu (Submodule.span B[X] {a, b})
    · exact (Pr_mono fun _ h => h.2).trans (three z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2)
    · rw [Pr_false fun _ h => z h.1]; exact p0
  have u3 := fun a b => union_le' (L' (satu (Submodule.span B[X] {a, b}))) (ev a b) p0 (l1' _)
    (fun c _ => pe a b c) fun _ h => h
  have u2 := fun a => union_le' (L (Submodule.span B {a})) _ (by positivity) (l1 _) (fun b _ => u3 a b) fun _ h => h
  refine (union_le' (L ⊥) _ (by positivity) (l1 _) (fun a _ => u2 a) ?_).trans (le_of_eq (by field_simp; ring))
  rintro o ⟨v, ⟨-, k1, k2⟩, ⟨-, k1', k2'⟩, ne⟩
  have hξ := h𝒜 _ o.1.2
  have gap : Gap B (AEval B K o.1.1) 2 := (gap_field hξ).mono he.2
  have r1 := cost_add (d := d) (U := U) (O := ∅) (ψ := fun i => AEval.of B K o.1.1 (o.2 i))
    (v := AEval.of B K o.1.1 v) gap hT (by omega)
  have r2 := cost_add (d := d) (U := U) (O := ∅) (ψ := fun i => AEval.of B K o.1.1 (o.2 i))
    (v := AEval.of B K o.1.1 v) gap hT' (by omega)
  have r3 := VS_rank (d := d) (U := U) hT (by omega)
  have r4 := VS_rank (d := d) (U := U) hT' (by omega)
  have fit : ∀ {S a}, a ∈ NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) S →
      Fit o.1.1 o.2 v a := fun h => dfit.1 (mem_NS.1 h).2.1
  have fJ := @fit T
  have fJ' := @fit T'
  have le1 : NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T ≤ VS d x U T := NS_le
  have le2 : NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T' ≤ VS d x U T' := NS_le
  unfold planeOf at ne
  clear fit
  generalize NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T = J at *
  generalize NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K o.1.1 v) T' = J' at *
  have := Submodule.finiteDimensional_of_le le1
  obtain ⟨a, a1, a2, a3, a', a4, a5⟩ := l2 ⊥ J le1 (by omega) fun z => k2.ne_bot (le_bot_iff.1 z)
  obtain rfl : a = a' := sub_eq_zero.1 a5
  have a0 : a ≠ 0 := a3
  have s1 := finrank_span_singleton (K := B) a0
  obtain ⟨b, b1, b2, b3, k, b4, b5⟩ := l2 (Submodule.span B {a}) J le1 (by omega) fun z => by
    have := Submodule.finrank_mono z
    omega
  have aJ : Submodule.span B {a} ≤ J := (Submodule.span_singleton_le_iff_mem _ _).2 a4
  have bJ : b ∈ J := by simpa using J.add_mem (aJ b5) b4
  have eJ : Submodule.span B {a} ⊔ Submodule.span B {b} = J :=
    Submodule.eq_of_le_of_finrank_le (sup_le aJ ((Submodule.span_singleton_le_iff_mem _ _).2 bJ)) (by
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (le_sup_left : Submodule.span B {a} ≤ Submodule.span B {a} ⊔ Submodule.span B {b})
        fun z => b3 (z.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
      omega)
  have inJ : ∀ E : Submodule B (Vec B W), a ∈ E → b ∈ E → J ≤ E := fun E p1 p2 => eJ.ge.trans
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 p1) ((Submodule.span_singleton_le_iff_mem _ _).2 p2))
  rw [VS_eq c1] at a2 b2
  have aD : a.1 ≠ 0 := fun z => a0 (Lev_det hT c1.ge a2 z)
  have ab : cross a b ≠ 0 := fun z => by
    obtain ⟨c, hc, e⟩ := SampledLists.ex_cross ((rank2_iff hT c1.ge (le1.trans (VS_eq c1).le)).1 k2) aD
    exact e (inJ (LinearMap.ker (SampledLists.crL a)) (funext fun i => sub_self _) z hc)
  have ind : LinearIndependent K ![evx B W o.1.1 a, evx B W o.1.1 b] := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (bvec_ne hT a2 b2 ab)
    refine ind_at (i := i) fun z => ?_
    have e := congrArg (aeval o.1.1) (Z_bvec hT a2 b2 i)
    simp only [cross, map_sub, map_mul] at z e
    have := gen_root hξ hi ((mul_eq_zero.1 (e.trans (by linear_combination -z))).resolve_left (Z_at hξ he.2 T))
    have := bvec_deg c1 a2 b2 i
    omega
  obtain ⟨c, c3, c4, c5, k', c6, c7⟩ := l2' (satu (Submodule.span B[X] {a, b})) J' le2 (by omega) fun z => ne (by
    obtain ⟨p, hp, p', hp', e⟩ := (rank2_iff hT' c2.ge (le2.trans (VS_eq c2).le)).1 k2'
    refine le_antisymm ((SampledLists.satX_le (Submodule.span_le.2 (inJ (satu _) (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX SampledLists.sp2)))).trans
      ((sat_pair (z hp) (z hp') e).trans (SampledLists.satX_le ((SampledLists.pair_le (Submodule.subset_span hp)
        (Submodule.subset_span hp')).trans SampledLists.le_satX)))) ((SampledLists.satX_le (Submodule.span_le.2 z)).trans
      (SampledLists.satX_le ((SampledLists.pair_le (Submodule.subset_span a4) (Submodule.subset_span bJ)).trans SampledLists.le_satX))))
  rw [VS_eq c2] at c4
  rw [Lev_eq] at a2 b2 c4
  refine ⟨a, a1, b, b1, c, c3, ⟨⟨(SampledLists.Vs_nrm a2).trans (by omega), (SampledLists.Vs_nrm b2).trans (by omega),
    (SampledLists.Vs_nrm c4).trans (by omega)⟩, aD, ab, c5⟩, ind, v, fJ a4, fJ bJ, ?_⟩
  have := (SampledLists.Kth B o.1.1 o.2 v).add_mem (sat_kill ind (fJ a4) (fJ bJ) c7) (fJ' c6)
  rwa [sub_add_cancel] at this

lemma sym_sum (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) {q : ℝ} (hq : 0 < q) :
    ∑ a ∈ s, ∑ b ∈ s, g a * g b / q ^ max a b ≤ 2 * ∑ b ∈ s, ∑ a ∈ s with a ≤ b, g a * g b / q ^ b := by
  simp only [sum_filter]
  rw [two_mul]
  nth_rewrite 1 [sum_comm (f := fun b a => if a ≤ b then g a * g b / q ^ b else 0)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have := hg a
  have := hg b
  rcases le_total a b with h | h
  · rw [max_eq_right h, ite_eq_left h]
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  · rw [max_eq_left h, ite_eq_left h, mul_comm (g b)]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)

/-- items `RankTwoItem` from `ρ₁` on have one plane, but for weight `es` -/
theorem planes (hn : Fintype.card ι ≤ n) (he : max r 1 < finrank B K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (ρ₁ : ℕ)
    {es : ℝ} (hes : 0 < es) :
    Pr (fun o : 𝒜 × (W → K) => ¬ ∀ v : K, ∃ P₀ : Submodule B[X] (Vec B W),
      ∑ ν ∈ costs d As r with ρ₁ ≤ ν, 1 / ((Fintype.card B : ℝ) ^ (2 * ν) * (As - ν - 2).choose d) *
        #{T ∈ powersetCard (d + (ν + 2)) (univ : Finset ι) | Tr x T ∧
          cost d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) T = ν ∧
          Rank2 (NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) T) ∧
          SampledLists.satX (Submodule.span B[X]
            (NS d x U ∅ (fun i => AEval.of B K o.1.1 (o.2 i)) (AEval.of B K _ v) T : Set (Vec B W))) ≠ P₀} ≤ es) ≤
      term2 (Fintype.card B) n d As r (finrank B K) #𝒜 ρ₁ es := by
  have q := Q_gt (B := B)
  have q' : (0 : ℝ) < Fintype.card B - 1 := by linarith
  have p0 := p3_nonneg (Fintype.card B) d r (finrank B K) #𝒜
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ ν, f ν = 1 / ((Fintype.card B : ℝ) ^ (2 * ν) * (As - ν - 2).choose d) :=
    ⟨_, fun _ => rfl⟩
  have f0 : ∀ ν, 0 ≤ f ν := fun ν => by rw [hf]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = {ν ∈ costs d As r | ρ₁ ≤ ν} := ⟨_, rfl⟩
  have ms : ∀ {ν}, ν ∈ s → ν ≤ r ∧ ρ₁ ≤ ν := fun h => by
    simp only [hs, costs, mem_filter, mem_range] at h; omega
  obtain ⟨H, hH⟩ : ∃ H, H = s.sigma fun ν => powersetCard (d + (ν + 2)) (univ : Finset ι) := ⟨_, rfl⟩
  let ev : (Σ _ : ℕ, Finset ι) → (Σ _ : ℕ, Finset ι) → 𝒜 × (W → K) → Prop := fun a b o =>
    ∃ v, RankTwoItem d x U o.1.1 o.2 v a.1 a.2 ∧ RankTwoItem d x U o.1.1 o.2 v b.1 b.2 ∧
      planeOf d x U o.1.1 o.2 v a.2 ≠ planeOf d x U o.1.1 o.2 v b.2
  have g2 : ∀ a o, 0 ≤ ∑ b ∈ H, f b.1 * if ev a b o then 1 else 0 := fun a o =>
    sum_nonneg fun c _ => mul_nonneg (f0 _) (ind_nonneg _)
  refine (Pr_mono fun o ho => ?_).trans ((markov (f := fun o => ∑ a ∈ H, f a.1 * ∑ b ∈ H, f b.1 *
    if ev a b o then 1 else 0) (fun o => sum_nonneg fun a _ => mul_nonneg (f0 _) (g2 a o))
    (c := es * (es * 1)) (by positivity)).trans ?_)
  · obtain ⟨v, hv⟩ := not_forall.1 ho
    have big : ∀ P₀, es ≤ ∑ a ∈ H with RankTwoItem d x U o.1.1 o.2 v a.1 a.2 ∧ planeOf d x U o.1.1 o.2 v a.2 ≠ P₀,
        f a.1 := fun P₀ => by
      refine (not_le.1 fun z => hv ⟨P₀, z⟩).le.trans (le_of_eq ?_)
      rw [← hs, sum_filter, hH, sum_sigma]
      refine sum_congr rfl fun ν _ => ?_
      dsimp only
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hf]
      congr 3
      ext T
      simp only [mem_filter, RankTwoItem, planeOf, and_assoc]
    refine nest H (fun a => f0 _) (fun a => g2 a o) _ (by positivity) (big ⊥) fun a ha pa => ?_
    refine nest H (fun a => f0 _) (fun b => ind_nonneg _) _ zero_le_one (big (planeOf d x U o.1.1 o.2 v a.2)) fun b hb pb => ?_
    rw [ite_eq_left ⟨v, pa.1, pb.1, pb.2.symm⟩]
  · obtain ⟨c3, h3⟩ : ∃ c3 : ℝ, c3 = (Fintype.card B / (Fintype.card B - 1)) ^ 3 *
      p3 (Fintype.card B) d r (finrank B K) #𝒜 := ⟨_, rfl⟩
    have c0 : 0 ≤ c3 := by rw [h3]; positivity
    have pe : ∀ a ∈ H, ∀ b ∈ H, Pr (ev a b) ≤ c3 * (Fintype.card B ^ (2 * a.1) * Fintype.card B ^ (2 * b.1) /
        Fintype.card B ^ max a.1 b.1) := fun a ha b hb => by
      rw [hH, mem_sigma, mem_powersetCard] at ha hb
      rw [← pow_add, ← pow_sub₀ _ (by positivity) (by omega) |>.trans (div_eq_mul_inv _ _).symm, h3]
      rcases le_total a.1 b.1 with h | h
      · rw [show 2 * a.1 + 2 * b.1 - max a.1 b.1 = 2 * a.1 + b.1 by omega]
        exact pair_planes he h𝒜 (ms ha.1).1 (ms hb.1).1 ha.2.2 hb.2.2
      · rw [show 2 * a.1 + 2 * b.1 - max a.1 b.1 = 2 * b.1 + a.1 by omega]
        exact (Pr_mono fun o ⟨v, p1, p2, p3⟩ => ⟨v, p2, p1, p3.symm⟩).trans
          (pair_planes he h𝒜 (ms hb.1).1 (ms ha.1).1 hb.2.2 ha.2.2)
    have b0 : ∀ ν, 0 ≤ bb n d As (ν + 2) := fun ν => by unfold bb; positivity
    have key : ∀ ν, ((Fintype.card ι).choose (d + (ν + 2)) : ℝ) * f ν * Fintype.card B ^ (2 * ν) ≤
        bb n d As (ν + 2) := fun ν => by
      have : ((Fintype.card ι).choose (d + (ν + 2)) : ℝ) ≤ n.choose (d + (ν + 2)) := by
        exact_mod_cast Nat.choose_le_choose _ hn
      rw [hf, bb, Nat.sub_sub, mul_assoc, one_div, mul_inv, mul_right_comm, inv_mul_cancel₀ (by positivity),
        one_mul, div_eq_mul_inv]
      gcongr
    simp only [Ex_sum, Ex_mul]
    rw [term2, div_mul_eq_mul_div, show es * (es * 1) = es ^ 2 by ring, mul_assoc 2, ← h3]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ a ∈ H, f a.1 * ∑ b ∈ H, f b.1 * Ex (fun o => if ev a b o then 1 else 0)
        ≤ ∑ a ∈ H, f a.1 * ∑ b ∈ H, f b.1 * (c3 * (Fintype.card B ^ (2 * a.1) * Fintype.card B ^ (2 * b.1) /
          Fintype.card B ^ max a.1 b.1)) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_left ((Ex_ind _).le.trans (pe a ha b hb)) (f0 _)) (f0 _)
      _ = c3 * ∑ a ∈ s, ∑ b ∈ s, ((Fintype.card ι).choose (d + (a + 2)) * f a * Fintype.card B ^ (2 * a)) *
          ((Fintype.card ι).choose (d + (b + 2)) * f b * Fintype.card B ^ (2 * b)) / Fintype.card B ^ max a b := by
        simp only [hH, sum_sigma, sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ ≤ c3 * ∑ a ∈ s, ∑ b ∈ s, bb n d As (a + 2) * bb n d As (b + 2) / Fintype.card B ^ max a b := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) c0
        have := f0 b
        exact div_le_div_of_nonneg_right (mul_le_mul (key a) (key b) (by positivity) (b0 a)) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((sym_sum s _ b0 (by positivity)).trans ?_) c0
        have t0 : ∀ a b, 0 ≤ bb n d As (a + 2) * bb n d As (b + 2) / (Fintype.card B : ℝ) ^ b := fun a b =>
          div_nonneg (mul_nonneg (b0 a) (b0 b)) (by positivity)
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun b _ => sum_le_sum_of_subset_of_nonneg
          (fun a ha => mem_Icc.2 ⟨(ms (mem_filter.1 ha).1).2, (mem_filter.1 ha).2⟩) fun a _ _ => t0 a b).trans
          (sum_le_sum_of_subset_of_nonneg (hs ▸ filter_subset _ _) fun b _ _ => sum_nonneg fun a _ => t0 a b))
          zero_le_two
end ProjQuotientTest
