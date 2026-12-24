import ProjectedQuotients.BadProjectionKinds
/-! `general_sample_names`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg)
open PinProtocolCounts (cross)

/-- the first heaviest: the others weigh little -/
lemma heaviest {α : Type} [DecidableEq α] (C : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {e : ℝ} (he : 0 < e)
    (h : ∑ a ∈ C, ∑ b ∈ C.erase a, f a * f b < e ^ 2) :
    ∃ o : Option α, (∀ a ∈ o, a ∈ C) ∧ ∑ a ∈ C with a ∉ o, f a < e := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact ⟨none, by simp, by simpa⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image C f hC
  refine ⟨some m, by simp [hm], ?_⟩
  have e1 : {a ∈ C | a ∉ some m} = C.erase m := by ext a; simp [and_comm, eq_comm]
  rw [e1]
  refine lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_le_of_lt ?_ h)
  rw [sq, sum_mul]
  refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset m C)
    fun a _ _ => sum_nonneg fun b _ => mul_nonneg (hf a) (hf b))
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hf a)
  have h1 := add_sum_erase C f hm
  have h2 := add_sum_erase C f (mem_of_mem_erase ha)
  linarith [hmax a (mem_of_mem_erase ha)]

variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι] {d n s As r c : ℕ} {x : ι → B}
  {U : ι → W → B}

lemma wt_nonneg (Q n s i u : ℕ) : 0 ≤ wt Q n s i u := by unfold wt w0; positivity
lemma wt_le_w0 {Q : ℕ} (hQ : 0 < Q) (h : n ≤ Q ^ s) (i u : ℕ) : wt Q n s i u ≤ w0 Q n s := by
  have h0 : 0 < w0 Q n s := Real.exp_pos _
  rw [wt, div_div, mul_div_assoc]
  refine mul_le_of_le_one_right h0.le (div_le_one_of_le₀ ?_ (by positivity))
  have : n ^ u ≤ u.factorial * Q ^ (s * (i + u)) :=
    ((Nat.pow_le_pow_left h u).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right hQ (by nlinarith))).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact_mod_cast this

/-- the capped weight of a fraction -/
noncomputable def wh (d : ℕ) (x : ι → B) (U : ι → W → B) (n s As : ℕ) (cap : ℝ) (φ : Vec B W) : ℝ :=
  min cap (wt (Fintype.card B) n s (nrm d φ) (miss x U As φ))

lemma sum_types (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (F : ℕ × ℕ → ℝ) (hF : ∀ t ∈ types r, 0 ≤ F t) :
    ∑ φ ∈ cands d x U As r, F (nrm d φ, miss x U As φ) ≤
      ∑ t ∈ types r, LL (Fintype.card B) n d As t.1 t.2 * F t := by
  rw [← sum_fiberwise_of_maps_to (g := fun φ => (nrm d φ, miss x U As φ)) (t := types r) fun φ h => by
    have := (mem_cands.1 h).2
    simp only [types, mem_filter, mem_product, mem_range]; omega]
  refine sum_le_sum fun t ht => ?_
  rw [sum_congr rfl (g := fun _ => F t) fun φ h => by rw [(mem_filter.1 h).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (cand_count (x := x) (U := U) hn ?_ _ fun φ h => ?_) (hF t ht)
  · have := (mem_filter.1 ht).2; omega
  · obtain ⟨h1, rfl⟩ := mem_filter.1 h
    exact ⟨(mem_cands.1 h1).1, le_rfl, le_rfl⟩

lemma LL_nonneg {i u : ℕ} (h : d + 1 + i + u ≤ As) : 0 ≤ LL (Fintype.card B) n d As i u := by
  simpa using cand_count (B := B) (W := Unit) (ι := Empty) (x := Empty.elim) (U := Empty.elim) (n := n)
    (by simp) h ∅ (by simp)

section
variable {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]

/-- the weighted sum over ordered pairs of candidates -/
noncomputable def pairSum (d : ℕ) (x : ι → B) (U : ι → W → B) (n s As r : ℕ) (cap ω : ℝ) (ψ : W → R) : ℝ :=
  ∑ φ ∈ cands d x U As r, ∑ φ' ∈ (cands d x U As r).erase φ,
    wh d x U n s As cap φ * wh d x U n s As cap φ' * ω ^ ord B (∑ i, cross φ φ' i • ψ i)

/-- the weighted count of the sets in `𝒮_ν` -/
noncomputable def splitSum (d : ℕ) (x : ι → B) (U : ι → W → B) (s As r : ℕ) (j : ℕ → ℕ) (ψ : W → R) : ℝ :=
  ∑ ν ∈ costs d As r, 1 / (Fintype.card B ^ (s * ν) * (As - ν - 2).choose (As - d - j ν)) *
    #(spSet d x U ψ (j ν) ν)

omit [Fintype B] [Finite R] in
lemma cross_defect (ψ : W → R) (v : R) (φ φ' : Vec B W) :
    ∑ i, cross φ φ' i • ψ i = φ'.1 • defect ψ v φ + (-φ.1) • defect ψ v φ' := by
  rw [neg_smul]
  simp only [defect_apply, cross, sub_smul, sum_sub_distrib, smul_sub, smul_sum, smul_smul,
    mul_comm (φ.2 _), mul_comm (φ'.2 _)]
  rw [mul_comm φ'.1 φ.1]
  abel

theorem projection {ε' ε'' cap ω : ℝ} {j : ℕ → ℕ} (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc : 2 ≤ c)
    (hR : Gap B R c) (h1 : 0 < ε') (h3 : ε' ≤ cap) (o0 : 0 ≤ ω) (o1 : ω ≤ 1)
    (hω : r < c ∨ (n ≤ Fintype.card B ^ s ∧ cap ≤ w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s ≤ cap * (ω * Fintype.card B ^ s) ^ c))
    (hj : ∀ ν ∈ costs d As r, ν + 2 ≤ j ν ∧ d + j ν ≤ As) (ψ : W → R)
    (p1 : pairSum d x U n s As r cap ω ψ < ε' ^ 2) (p2 : splitSum d x U s As r j ψ < ε'') (v : R) :
    ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
      ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' 2 → ∀ (ψ' : W → R') (v' : R') (O : Finset W),
      Pr (fun γ : (R × R') × (O → B) →ₗ[B] Fin s → B => ∃ S, Tr x S ∧ #S = As ∧
        (∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, γ a = 0) ∧
        ¬ ∃ φ ∈ φs, nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r ∧
          Wh d x U O (fun i => (ψ i, ψ' i)) (v, v') As φ S) ≤
        bb n d As (r + 1) / Fintype.card B ^ (s * (r + 1)) + ε' + ε'' := by
  have hQ := Q_gt (B := B)
  have w1 : ∀ φ, 0 ≤ wh d x U n s As cap φ := fun φ => le_min (h1.le.trans h3) (wt_nonneg ..)
  obtain ⟨φs, a1, a2⟩ := heaviest (cands d x U As r) (fun φ => wh d x U n s As cap φ * ω ^ ord B (defect ψ v φ))
    (fun φ => mul_nonneg (w1 φ) (pow_nonneg o0 _)) h1 (lt_of_le_of_lt (sum_le_sum fun φ _ => sum_le_sum
      fun φ' _ => by
        rw [mul_mul_mul_comm, ← pow_add, cross_defect ψ v]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one o0 o1 (ord_comb_le ..))
          (mul_nonneg (w1 φ) (w1 φ'))) p1)
  refine ⟨φs, fun φ h => mem_cands.1 (a1 φ h), fun R' _ _ _ _ _ hR' ψ' v' O => ?_⟩
  have hM : Gap B (R × R') 2 := (hR.mono hc).prod hR'
  have k1 := Pr_high (x := x) (U := U) (s := s) (O := O) (ψ := fun i => (ψ i, ψ' i)) (v := (v, v')) hM hn
    (show d + (r + 1) ≤ As by omega)
  have k2 := ((Pr_union _ _).trans (sum_le_sum fun ν hν => Pr_split (x := x) (U := U) (s := s) (O := O)
    (ψ := ψ) (v := v) (ψ' := ψ') (v' := v') hM (hj ν hν).1 (hj ν hν).2)).trans p2.le
  have k3 := ((Pr_union {φ ∈ cands d x U As r | φ ∉ φs}
    fun φ (γ : (R × R') × (O → B) →ₗ[B] Fin s → B) => ord B (defect ψ v φ) ≤ r ∧
      ∃ S, Wh d x U O (fun i => (ψ i, ψ' i)) (v, v') As φ S ∧ miss x U As φ ≤ #{p ∈ S | ¬ Fits x U φ p} ∧
      ∀ a ∈ IS d x U O (fun i => (ψ i, ψ' i)) (v, v') S, γ a = 0).trans
      (sum_le_sum fun φ hφ => ?_)).trans a2.le
  · refine (Pr_mono ?_).trans ((Pr_or_le _ _).trans (add_le_add ((Pr_or_le _ _).trans (add_le_add k1 k3)) k2))
    rintro γ ⟨S, s1, s2, s3, s4⟩
    rcases kinds (U := U) (O := O) (ψ := ψ) (v := v) (ψ' := ψ') (v' := v') hM hA s1 s2 with
      h | h | ⟨φ, f1, f2, f3, f4⟩
    · exact .inl (.inl ⟨S, s1, s2, h, s3⟩)
    · exact .inr ⟨_, h.1, S, s1, s2, rfl, h.2, s3⟩
    · exact .inl (.inr ⟨φ, mem_filter.2 ⟨f1, fun h => s4 ⟨φ, h, f3, f4⟩⟩, f2, S, f4, s2 ▸ miss_le s1 φ, s3⟩)
  by_cases hr : ord B (defect ψ v φ) ≤ r
  swap
  · rw [Pr_false fun γ h => hr h.1]
    exact mul_nonneg (w1 φ) (pow_nonneg o0 _)
  refine (Pr_mono fun γ h => h.2).trans ((Pr_whole hM hn (by omega) (mem_cands.1 (mem_filter.1 hφ).1).1 _).trans ?_)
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

variable {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
  [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}

/-- bad samples -/
theorem bad_samples {ε' ε'' cap ω : ℝ} {col sp : ℕ → ℝ} {j : ℕ → ℕ} (hn : Fintype.card ι ≤ n)
    (hA : d + 1 + r ≤ As) (h1 : 0 < ε') (h2 : 0 < ε'') (h3 : ε' ≤ cap) (o0 : 0 ≤ ω)
    (hcol : ∀ t ∈ types r, ∀ t' ∈ types r, Col B ψ (d + t.1 + t'.1) ω (col (d + t.1 + t'.1)))
    (hsp : ∀ ν ∈ costs d As r, Sp d x U ψ (j ν) ν (sp ν)) :
    Pr (fun o => ε' ^ 2 ≤ pairSum d x U n s As r cap ω (ψ o) ∨ ε'' ≤ splitSum d x U s As r j (ψ o)) ≤
      epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp := by
  have hQ := Q_gt (B := B)
  have w0 : ∀ t : ℕ × ℕ, 0 ≤ min cap (wt (Fintype.card B) n s t.1 t.2) :=
    fun t => le_min (h1.le.trans h3) (wt_nonneg ..)
  have w1 : ∀ φ, 0 ≤ wh d x U n s As cap φ := fun φ => w0 (_, _)
  have ty : ∀ φ ∈ cands d x U As r, (nrm d φ, miss x U As φ) ∈ types r := fun φ h => by
    have := (mem_cands.1 h).2
    simp only [types, mem_filter, mem_product, mem_range]; omega
  refine (Pr_or_le _ _).trans (add_le_add ((markov (fun o => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (w1 _) (w1 _)) (pow_nonneg o0 _)) (by positivity)).trans ?_)
    ((markov (fun o => sum_nonneg fun _ _ => by positivity) h2).trans ?_))
  · simp only [pairSum, Ex_sum, Ex_mul, div_mul_eq_mul_div, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans (sum_le_sum fun φ hφ => ?_) ((sum_types (x := x) (U := U) hn hA (fun t =>
      min cap (wt (Fintype.card B) n s t.1 t.2) * ∑ t' ∈ types r, LL (Fintype.card B) n d As t'.1 t'.2 *
        (min cap (wt (Fintype.card B) n s t'.1 t'.2) * col (d + t.1 + t'.1))) fun t ht =>
      mul_nonneg (w0 t) (sum_nonneg fun t' ht' => mul_nonneg (LL_nonneg (by
        have := (mem_filter.1 ht').2; omega)) (mul_nonneg (w0 t') (hcol t ht t' ht').1))).trans (le_of_eq ?_))
    · simp only [mul_assoc, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_types (x := x) (U := U) hn hA (fun t' =>
        min cap (wt (Fintype.card B) n s t'.1 t'.2) * col (d + nrm d φ + t'.1))
        fun t' ht' => mul_nonneg (w0 t') (hcol _ (ty φ hφ) t' ht').1)) (w1 φ)
      refine (sum_le_sum fun φ' hφ' => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset φ _)
        fun φ' h _ => mul_nonneg (w1 φ') (hcol _ (ty φ hφ) _ (ty φ' h)).1)
      obtain ⟨ne, hφ'⟩ := mem_erase.1 hφ'
      refine mul_le_mul_of_nonneg_left ((hcol _ (ty φ hφ) _ (ty φ' hφ')).2 _ (fun e => ne (PinProtocolCounts.red_eq
        (isFrac_iff.1 (mem_cands.1 hφ).1) (isFrac_iff.1 (mem_cands.1 hφ').1) e).symm) fun i => ?_) (w1 φ')
      obtain ⟨a1, a2⟩ := (PinProtocolCounts.nrm_le (κ := d) (π := φ)).1 le_rfl
      obtain ⟨b1, b2⟩ := (PinProtocolCounts.nrm_le (κ := d) (π := φ')).1 le_rfl
      have := a2 i
      have := b2 i
      simp only [← nrm_eq] at *
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
        (natDegree_mul_le.trans (by omega)))
    · simp only [Lw, mul_sum]
      exact sum_congr rfl fun t _ => sum_congr rfl fun t' _ => by ring
  · simp only [splitSum, Ex_sum, Ex_mul, sum_div]
    refine sum_le_sum fun ν hν => ?_
    have : Ex (fun o => (#(spSet d x U (ψ o) (j ν) ν) : ℝ)) ≤ n.choose (d + j ν) * sp ν := by
      refine le_trans (le_of_eq ?_) ((Ex_card {T ∈ powersetCard (d + j ν) univ | Tr x T} _).trans_le
        ((sum_le_card_nsmul _ _ _ fun T hT => (hsp ν hν).2 T (mem_filter.1 hT).2
          (mem_powersetCard.1 (mem_filter.1 hT).1).2).trans ?_))
      · rfl
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hsp ν hν).1
        exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) h2.le).trans (le_of_eq ?_)
    ring

theorem general_sample_names {r₀ c' : ℕ} {ε' ε'' cap ω : ℝ} {col sp : ℕ → ℝ} {j : ℕ → ℕ} (O : Finset W)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc : 2 ≤ c) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) c)
    (h1 : 0 < ε') (h2 : 0 < ε'') (h3 : ε' ≤ cap) (o0 : 0 ≤ ω) (o1 : ω ≤ 1)
    (hω : r < c ∨ (n ≤ Fintype.card B ^ s ∧ cap ≤ w0 (Fintype.card B) n s ∧
      w0 (Fintype.card B) n s ≤ cap * (ω * Fintype.card B ^ s) ^ c))
    (hcol : ∀ t ∈ types r, ∀ t' ∈ types r, Col B ψ (d + t.1 + t'.1) ω (col (d + t.1 + t'.1)))
    (hsp : ∀ ν ∈ costs d As r, ν + 2 ≤ j ν ∧ d + j ν ≤ As ∧ Sp d x U ψ (j ν) ν (sp ν)) :
    Names d x U ψ s As r r₀ c' O (epsLongG (Fintype.card B) n d s As r ε' ε'' cap col j sp)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := by
  have hQ := Q_gt (B := B)
  refine (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_).trans
    (bad_samples hn hA h1 h2 h3 o0 hcol fun ν h => (hsp ν h).2.2)
  rw [not_or, not_le, not_le] at ho
  obtain ⟨φs, a1, a2⟩ := projection hn hA hc (hgap o) h1 h3 o0 o1 hω
    (fun ν h => ⟨(hsp ν h).1, (hsp ν h).2.1⟩) (ψ o) ho.1 ho.2 v
  refine ⟨φs, a1, fun R' _ _ _ _ _ hR' ψ' v' => ?_⟩
  have hM : Gap B (R o × R') 2 := ((hgap o).mono hc).prod (hR'.mono hc')
  have k4 : Pr (fun γ : (R o × R') × (O → B) →ₗ[B] Fin s → B => ∃ φ ∈ φs,
      ¬ (nrm d φ ≤ r₀ ∧ defect ψ' v' φ = 0) ∧ ∃ S, Wh d x U O (fun i => (ψ o i, ψ' i)) (v, v') As φ S ∧
        0 ≤ #{p ∈ S | ¬ Fits x U φ p} ∧ ∀ a ∈ IS d x U O (fun i => (ψ o i, ψ' i)) (v, v') S, γ a = 0) ≤
      w0 (Fintype.card B) n s / Fintype.card B ^ (s * min (r₀ + 1) c') := by
    have h0 : 0 < w0 (Fintype.card B) n s := Real.exp_pos _
    by_cases h : ∃ φ ∈ φs, ¬ (nrm d φ ≤ r₀ ∧ defect ψ' v' φ = 0)
    swap
    · rw [Pr_false fun γ ⟨φ, b1, b2, _⟩ => h ⟨φ, b1, b2⟩]; positivity
    obtain ⟨φ, rfl, b2⟩ := h
    refine (Pr_mono ?_).trans ((Pr_whole (x := x) (U := U) (O := O) (ψ := fun i => (ψ o i, ψ' i)) (v := (v, v'))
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
    ((Pr_or_le _ _).trans (add_le_add (a2 R' (hR'.mono hc') ψ' v' O) k4))
  have s4 := (agrees_iff hM s1 (by omega) γ).1 ⟨g, s3⟩
  obtain ⟨φ, f1, f2, f3⟩ := not_not.1 fun h => hγ (.inl ⟨S, s1, s2, s4, h⟩)
  obtain ⟨f4, f5⟩ := not_not.1 fun h => hγ (.inr ⟨φ, f1, h, S, f3, Nat.zero_le _, s4⟩)
  exact ⟨φ, f1, ⟨f4, f2⟩, f5, f3.2.2⟩

lemma pow_fact_mono {n a : ℕ} : ∀ b, a ≤ b → b ≤ n → (n ^ a / a.factorial : ℝ) ≤ n ^ b / b.factorial := fun b h => by
  induction h with
  | refl => exact fun _ => le_rfl
  | @step b _ ih =>
    refine fun h => (ih (by omega)).trans ?_
    have : ((b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ, pow_succ, Nat.cast_mul, mul_assoc]
    gcongr

/-- adding `𝗐(0, r₀+1)` to `ε_γ` gives `i + |T| ≤ r₀` -/
theorem Names.fit {r₀ c' : ℕ} {O : Finset W} {a b : ℝ} (h : Names d x U ψ s As r r₀ c' O a b)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (hgap : ∀ o, Gap B (R o) 2) :
    NamesFit d x U ψ s As r r₀ r₀ c' O a (b + wt (Fintype.card B) n s 0 (r₀ + 1)) := by
  have hQ := Q_gt (B := B)
  refine (Pr_mono fun o => mt fun h v => (h v).imp fun φs h => ⟨h.1, fun R' _ _ _ _ _ g ψ' v' => ?_⟩).trans h
  have hM : Gap B (R o × R') 2 := (hgap o).prod (g.mono hc')
  have k : Pr (fun γ : (R o × R') × (O → B) →ₗ[B] Fin s → B => ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ r₀ + 1 ≤ n) ∧
      ∃ S, Wh d x U O (fun i => (ψ o i, ψ' i)) (v, v') As φ S ∧ r₀ + 1 - nrm d φ ≤ #{p ∈ S | ¬ Fits x U φ p} ∧
        ∀ a ∈ IS d x U O (fun i => (ψ o i, ψ' i)) (v, v') S, γ a = 0) ≤ wt (Fintype.card B) n s 0 (r₀ + 1) := by
    by_cases h' : ∃ φ ∈ φs, nrm d φ ≤ r₀ ∧ r₀ + 1 ≤ n
    swap
    · rw [Pr_false fun γ ⟨φ, b1, b2, _⟩ => h' ⟨φ, b1, b2⟩]; exact wt_nonneg ..
    obtain ⟨φ, rfl, b2, b3⟩ := h'
    refine (Pr_mono ?_).trans ((Pr_whole (x := x) (U := U) (O := O) (ψ := fun i => (ψ o i, ψ' i)) (v := (v, v'))
      hM hn (show d ≤ As by omega) (h.1 φ rfl).1 (r₀ + 1 - nrm d φ)).trans ?_)
    · rintro γ ⟨φ', ⟨⟩, -, b⟩; exact b
    refine (div_le_self (wt_nonneg ..) (one_le_pow₀ hQ.le)).trans ?_
    have h0 : 0 < w0 (Fintype.card B) n s := Real.exp_pos _
    rw [wt, wt, show nrm d φ + (r₀ + 1 - nrm d φ) = 0 + (r₀ + 1) by omega]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pow_fact_mono _ (by omega) b3) h0.le
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g' S s1 s2 s3 => ?_).trans
    ((Pr_or_le _ _).trans (add_le_add (h.2 R' g ψ' v') k))
  obtain ⟨φ, f1, ⟨f2, f3⟩, f4, f5⟩ := not_not.1 (not_or.1 hγ).1 g' S s1 s2 s3
  have := (card_le_univ S).trans hn
  exact ⟨φ, f1, ⟨f2, not_lt.1 fun h' => hγ (.inr ⟨φ, f1, ⟨f2, by omega⟩, S, ⟨s1, s2, f5⟩, by omega,
    (agrees_iff hM s1 (by omega) γ).1 ⟨g', s3⟩⟩)⟩, f4, f5⟩
end ProjQuotientTest
