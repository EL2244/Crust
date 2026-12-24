import Support.TransversalLevelDefs
import Support.SeededPinTheorem

/-! The end lemma. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F ι R J K : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K]

lemma rank_null {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (f : V →ₗ[F] V') (U : Submodule F V) [FiniteDimensional F U] :
    finrank F (U.map f) + finrank F (U ⊓ LinearMap.ker f : Submodule F V) = finrank F U := by
  have e := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, show LinearMap.ker (f ∘ₗ U.subtype) =
    (U ⊓ LinearMap.ker f).comap U.subtype from Submodule.ext fun a => by simp,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at e
  exact e

noncomputable def crL (a : PG F R) : PG F R →ₗ[F] (R → F[X]) where
  toFun := cross a
  map_add' b c := by funext i; simp [cross]; ring
  map_smul' c b := by funext i; simp [cross, smul_sub]

noncomputable def thL (F : Type) [Field F] [Algebra F K] (ξ : J → K) (φ : J → R → K) (y : J → K) :
    PG F R →ₗ[F] (J → K) where
  toFun π j := Dl (ξ j) (φ j) (y j) π
  map_add' b c := by funext j; simp [Dl, mul_add, sum_add_distrib]; ring
  map_smul' c b := by funext j; simp [Dl, smul_sub, smul_sum]

lemma thL_zero {ξ : J → K} {φ : J → R → K} {y : J → K} {π : PG F R} {j} :
    thL F ξ φ y π j = 0 ↔ Fit (ξ j) (φ j) (y j) π := sub_eq_zero

lemma ex_cross {U : Submodule F (PG F R)} (h : Rk2 U) {a : PG F R} (ha : a.1 ≠ 0) :
    ∃ b ∈ U, cross a b ≠ 0 := by
  obtain ⟨b, hb, c, hc, e⟩ := h
  by_contra! hn
  refine e (funext fun i => mul_left_cancel₀ ha ?_)
  have h1 := congrFun (hn b hb) i
  have h2 := congrFun (hn c hc) i
  simp only [cross, Pi.zero_apply] at *
  linear_combination b.1 * h2 - c.1 * h1

lemma sep_unit {ξ : J → K} {D : ℕ} (h : Sep F ξ D) (hD : 2 ≤ D) (j) (c : F) :
    IsUnit (algebraMap F K c - ξ j) := by
  classical
  refine Ne.isUnit fun e => ?_
  have := h (X - C c) (X_sub_C_ne_zero c)
  rw [natDegree_X_sub_C] at this
  have := (Nat.mul_le_mul hD (card_pos.2 ⟨j, by simp [← sub_eq_zero.1 e]⟩)).trans this
  omega

lemma sep_surj [FiniteDimensional F K] {ξ : J → K} {D : ℕ} (h : Sep F ξ D) (hK : finrank F K = D)
    (u : J → K) : ∃ f : F[X], ∀ j, aeval (ξ j) f = u j := by
  let L : degreeLT F (D * Fintype.card J) →ₗ[F] (J → K) :=
    LinearMap.pi fun j => (aeval (ξ j)).toLinearMap ∘ₗ (degreeLT F _).subtype
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f e => by
    by_contra h0
    have h0 : f.1 ≠ 0 := fun z => h0 (Subtype.ext z)
    have h1 := h f.1 h0
    have e' : ∀ j, aeval (ξ j) f.1 = 0 := congrFun e
    simp only [e', filter_true, card_univ] at h1
    have := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 f.2)
    omega
  have := (degreeLTEquiv F (D * Fintype.card J)).symm.finiteDimensional
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(degreeLTEquiv F _).finrank_eq, finrank_pi_fintype F (M := fun _ : J => K)]
    simp [hK, mul_comm])).1 inj u
  exact ⟨f.1, congrFun hf⟩

lemma ideal_rank [FiniteDimensional F K] {ξ : J → K} {D : ℕ} (h : Sep F ξ D) (hK : finrank F K = D)
    (I : Submodule F (J → K)) (hI : ∀ a ∈ I, ξ * a ∈ I) :
    ∃ J0 : Finset J, D * J0.card ≤ finrank F I ∧ ∀ a ∈ I, ∀ j ∉ J0, a j = 0 := by
  classical
  have st : ∀ f : F[X], ∀ a ∈ I, (fun j => aeval (ξ j) f) * a ∈ I := fun f a ha => by
    induction f using Polynomial.induction_on with
    | C c => convert I.smul_mem c ha using 1; funext j; simp [Algebra.smul_def]
    | add p q hp hq => convert I.add_mem hp hq using 1; funext j; simp [add_mul]
    | monomial n c ih => convert hI _ ih using 1; funext j; simp; ring
  let J0 := univ.filter fun j => ∃ a ∈ I, a j ≠ 0
  refine ⟨J0, ?_, fun a ha j hj => by_contra fun e => hj (mem_filter.2 ⟨mem_univ _, a, ha, e⟩)⟩
  have : I.map (LinearMap.funLeft F K (Subtype.val : J0 → J)) = ⊤ := by
    refine top_unique fun u _ => ⟨∑ j : J0, Pi.single j.1 (u j), I.sum_mem fun j _ => ?_, ?_⟩
    · obtain ⟨a, ha, e⟩ := (mem_filter.1 j.2).2
      obtain ⟨f, hf⟩ := sep_surj h hK (Pi.single j.1 (u j / a j))
      convert st f a ha using 1
      funext i
      by_cases hi : i = j.1
      · subst hi; simp [hf, e]
      · simp [hf, hi]
    · funext j
      simp only [LinearMap.funLeft_apply, Finset.sum_apply, Pi.single_apply, Subtype.val_inj]
      simp
  have h1 := Submodule.finrank_map_le (LinearMap.funLeft F K (Subtype.val : J0 → J)) I
  rw [this, finrank_top, finrank_pi_fintype F (M := fun _ : J0 => K)] at h1
  simpa [hK, mul_comm] using h1

section Fs
variable [Fintype F] {V : Type} [AddCommGroup V] [Module F V]
noncomputable def fs (U : Submodule F V) [FiniteDimensional F U] : Finset V :=
  (@Set.toFinite _ (U : Set V) (Module.finite_of_finite F (M := U))).toFinset
lemma mem_fs {U : Submodule F V} [FiniteDimensional F U] {a} : a ∈ fs U ↔ a ∈ U := by simp [fs]
lemma card_fs (U : Submodule F V) [FiniteDimensional F U] :
    (fs U).card = Fintype.card F ^ finrank F U := by
  rw [fs, ← Set.ncard_eq_toFinset_card _ _, ← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank]
  rfl

open Classical in
lemma off_count {V' : Type} [AddCommGroup V'] [Module F V'] (f : V →ₗ[F] V') (U : Submodule F V)
    [FiniteDimensional F U] (h : ∃ b ∈ U, f b ≠ 0) :
    (1 - 1 / Fintype.card F : ℚ) * Fintype.card F ^ finrank F U ≤ ((fs U).filter fun b => f b ≠ 0).card := by
  obtain ⟨b, hb, e⟩ := h
  have lt : finrank F (U ⊓ LinearMap.ker f : Submodule F V) < finrank F U :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun z => e (z.ge hb).2)
  have c := card_filter_add_card_filter_not (s := fs U) fun b => f b = 0
  rw [show (fs U).filter (fun b => f b = 0) = fs (U ⊓ LinearMap.ker f) by ext; simp [mem_fs],
    card_fs, card_fs] at c
  have q : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have c' : (Fintype.card F : ℚ) ^ finrank F (U ⊓ LinearMap.ker f : Submodule F V) +
    ((fs U).filter fun b => f b ≠ 0).card = Fintype.card F ^ finrank F U := by exact_mod_cast c
  have := pow_le_pow_right₀ q (Nat.succ_le_of_lt lt)
  rw [pow_succ, ← le_div_iff₀ (by positivity)] at this
  rw [sub_mul, one_div_mul_eq_div]
  linarith
end Fs

variable {x : ι → F} {v : ι → R → F} {κ m : ℕ} {T : Finset ι}

lemma cross_beta (hT : Tr x T) {j} {a b : PG F R} (ha : a ∈ Vs x v κ T j) (hb : b ∈ Vs x v κ T j) (i) :
    cross a b i = Z x T * beta x T a b i := by
  obtain ⟨c, hc⟩ : Z x T ∣ cross a b i := Z_dvd hT fun u hu => by
    simp only [cross, eval_sub, eval_mul, ← ha.2.2 u hu, ← hb.2.2 u hu]
    ring
  rw [beta, hc, mul_divByMonic_cancel_left _ Z_monic]

lemma Vs_nrm {j} {a : PG F R} (ha : a ∈ Vs x v κ T j) : nrm κ a ≤ j - 1 :=
  nrm_le.2 ⟨natDegree_le_iff_coeff_eq_zero.2 fun n h => ha.1 n (by omega),
    fun i => natDegree_le_iff_coeff_eq_zero.2 fun n h => ha.2.1 i n (by omega)⟩

lemma beta_deg [Fintype F] (hc : T.card = κ + m) {a b : PG F R} (ha : a ∈ Vs x v κ T m)
    (hb : b ∈ Vs x v κ T m) (i) : (beta x T a b i).natDegree ≤ m - 2 := by
  have := cross_deg (Vs_nrm ha) (Vs_nrm hb) i
  rw [beta, natDegree_divByMonic _ Z_monic, Z_deg]; omega

lemma miss_le (hT : Tr x T) {ξ : J → K} {φ : J → R → K} {y : J → K} {D : ℕ} (h : Sep F ξ D) (hD : 2 ≤ D)
    {a b : PG F R} (ha : a ∈ Vs x v κ T m) (hb : b ∈ Vs x v κ T m) (J0 : Finset J)
    (h1 : ∀ j ∉ J0, Fit (ξ j) (φ j) (y j) a) (h2 : ∀ j ∉ J0, Fit (ξ j) (φ j) (y j) b) :
    miss ξ φ (beta x T a b) ≤ J0.card := by
  refine card_le_card fun j hj => by_contra fun e => UniformProbability.mf hj ?_
  refine (Z_unit (x := x) (S := T) (sep_unit h hD j)).mul_right_eq_zero.1 ?_
  rw [← fit_col (h1 j e) (h2 j e), mul_sum]
  exact sum_congr rfl fun i _ => by rw [cross_beta hT ha hb, map_mul]; ring

lemma Lv_mono' (N : Submodule F[X] (PG F R)) {i j} (h : i ≤ j) : Lv x v κ T N i ≤ Lv x v κ T N j :=
  inf_le_inf_right _ (Vs_mono h)

lemma Lv_KK (N : Submodule F[X] (PG F R)) (ξ : J → K) (φ : J → R → K) (y : J → K) (j) :
    Lv x v κ T (KK N ξ φ y) j = Lv x v κ T N j ⊓ LinearMap.ker (thL F ξ φ y) := by
  ext a
  simp only [Lv, Submodule.mem_inf, Submodule.restrictScalars_mem, mem_KK, LinearMap.mem_ker,
    funext_iff, Pi.zero_apply, thL_zero, and_assoc]

/-- **The end lemma.** -/
theorem pin_end_lemma [Fintype F] [Fintype K] (hT : Tr x T) (hc : T.card = κ + m) (N : Submodule F[X] (PG F R))
    (e : ℕ) {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K) {D : ℕ} (hK : finrank F K = D)
    (hD : 2 ≤ D) (hS : ∀ ω, Sep F (ξ ω) D) {E : ℚ} (hE0 : 0 ≤ E)
    (hE : ∀ b : R → F[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ m - 2) →
      Ex (fun ω => (1 / Fintype.card K : ℚ) ^ miss (ξ ω) (φ ω) b) ≤ E) :
    Pr (fun ω => EndEv x v κ T m N e (ξ ω) (φ ω)) ≤ (1 + (m + 1).choose 2) *
      ((Fintype.card F : ℚ) / (Fintype.card F - 1)) ^ 2 * Fintype.card F ^ e * E := by
  classical
  have : FiniteDimensional F K := Module.Finite.of_finite
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have cK : (Fintype.card K : ℚ) = Fintype.card F ^ D := by
    rw [Module.card_eq_pow_finrank (K := F), hK]; simp
  rw [cK] at hE
  set q : ℚ := (Fintype.card F : ℚ) with hq
  have t0 : 0 < 1 - 1 / q := sub_pos.2 ((div_lt_one (by linarith)).2 q1)
  have t1 : 1 - 1 / q ≤ 1 := sub_le_self _ (by positivity)
  have fV := (Vs_top (v := v) hT hc.ge).1
  have fd : ∀ N j, FiniteDimensional F (Lv x v κ T N j) := fun N j =>
    have : Finite (Lv x v κ T N j) := ((fin_nrm κ (j - 1)).subset fun a h => Vs_nrm h.1).to_subtype
    Module.Finite.of_finite
  let g : PG F R → PG F R → Ω → ℚ := fun a b ω =>
    if cross a b ≠ 0 then (1 / q ^ D) ^ miss (ξ ω) (φ ω) (beta x T a b) else 0
  have g0 : ∀ a b ω, 0 ≤ g a b ω := fun a b ω => by simp only [g]; split_ifs <;> positivity
  set c : ℚ := (1 - 1 / q) ^ 2 / q ^ e with hcc
  have c0 : 0 < c := by positivity
  let ev : Finset (PG F R) → Finset (PG F R) → Ω → Prop := fun A B ω =>
    c * (A.card * B.card) ≤ ∑ a ∈ A, ∑ b ∈ B, g a b ω
  have mk : ∀ A B : Finset (PG F R), A.Nonempty → B.Nonempty → (∀ a ∈ A, a ∈ Vs x v κ T m) →
      (∀ a ∈ B, a ∈ Vs x v κ T m) → Pr (ev A B) ≤ E / c := fun A B hA hB a1 b1 => by
    have := card_pos.2 hA
    have := card_pos.2 hB
    refine (markovE _ (fun ω => sum_nonneg fun _ _ => sum_nonneg fun _ _ => g0 _ _ _)
      (by positivity)).trans ?_
    rw [mul_comm, ← div_div]
    refine div_le_div_of_nonneg_right ?_ c0.le
    rw [div_le_iff₀ (by positivity), Ex_sum]
    refine (sum_le_card_nsmul _ _ (B.card * E) fun a ha => ?_).trans (le_of_eq (by simp; ring))
    rw [Ex_sum]
    refine (sum_le_card_nsmul _ _ E fun b hb => ?_).trans (by simp)
    by_cases h : cross a b = 0
    · exact (Ex_mono fun ω => by simpa [g, h] using hE0).trans (Ex_const_le hE0)
    · refine le_trans (Ex_mono fun ω => by simp only [g]; rw [ite_eq_left h]) (hE _ (fun z => h ?_)
        (beta_deg hc (a1 a ha) (b1 b hb)))
      funext i; rw [cross_beta hT (a1 a ha) (b1 b hb), z]; simp
  -- inner count
  have inner : ∀ ω (y : J → K) (J0 : Finset J) (a : PG F R) (U W : Submodule F (PG F R)) [FiniteDimensional F U]
      [FiniteDimensional F W], a ∈ Vs x v κ T m → a ≠ 0 → U ≤ W → W ≤ Vs x v κ T m → Rk2 U →
      (∀ j ∉ J0, Fit (ξ ω j) (φ ω j) (y j) a) → (∀ b ∈ U, ∀ j ∉ J0, Fit (ξ ω j) (φ ω j) (y j) b) →
      (1 - 1 / q) * q ^ finrank F U * (1 / q ^ D) ^ J0.card ≤ ∑ b ∈ fs W, g a b ω := by
    intro ω y J0 a U W _ _ ha a0 hU hW r h1 h2
    refine (mul_le_mul_of_nonneg_right (off_count (crL a) U (ex_cross r fun z =>
      a0 (Vs_det hT hc.ge ha z))) (by positivity)).trans ?_
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun b => g a b ω) _ fun b hb => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => g0 _ _ _)
    · simp only [mem_filter, mem_fs] at hb
      simp only [g]
      rw [ite_eq_left (show cross a b ≠ 0 from hb.2)]
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ q1.le))
        (miss_le hT (hS ω) hD ha (hW (hU hb.1)) J0 h1 (h2 b hb.1))
    · simp only [mem_filter, mem_fs] at hb ⊢
      exact hU hb.1
  obtain ⟨e1, e11, e12⟩ : ∃ e1 ∈ Vs x v κ T m, ∀ j ≤ m, Lv x v κ T N j ≠ ⊥ →
      e1 ∈ Lv x v κ T N j ∧ e1 ≠ 0 := by
    by_cases h : ∃ j, j ≤ m ∧ Lv x v κ T N j ≠ ⊥
    · obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).1 (Nat.find_spec h).2
      exact ⟨a, Vs_mono (Nat.find_spec h).1 ha.1, fun j h1 h2 =>
        ⟨Lv_mono' N (Nat.find_min' h ⟨h1, h2⟩) ha, a0⟩⟩
    · exact ⟨0, zero_mem _, fun j h1 h2 => absurd ⟨j, h1, h2⟩ h⟩
  have ne : ∀ j, (fs (Lv x v κ T N j)).Nonempty := fun j => ⟨0, mem_fs.2 (zero_mem _)⟩
  have sb : ∀ j ≤ m, ∀ a ∈ fs (Lv x v κ T N j), a ∈ Vs x v κ T m := fun j h a ha =>
    Vs_mono h (mem_fs.1 ha).1
  have pA := mk {e1} _ (singleton_nonempty _) (ne m) (by simpa using e11) (sb m le_rfl)
  have pB := union ((range m).sigma fun b => range (b + 1))
    (fun j => ev (fs (Lv x v κ T N (j.2 + 1))) (fs (Lv x v κ T N (j.1 + 1)))) (fun _ => E / c)
    (fun j hj => by
      simp only [mem_sigma, mem_range] at hj
      exact mk _ _ (ne _) (ne _) (sb _ (by omega)) (sb _ (by omega))) _ fun _ h => h
  refine le_trans (Pr_mono ?_) ((Pr_or pA pB).trans (le_of_eq ?_))
  swap
  · have : ∀ n : ℕ, ∑ b ∈ range n, (b + 1) = (n + 1).choose 2 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) 1]; simp [add_comm]
    rw [sum_const, card_sigma]
    simp only [card_range, this, nsmul_eq_mul, hcc]
    have : q - 1 ≠ 0 := by linarith
    field_simp
  rintro ω ⟨y, j1, j2, h12, h2m, n1, r2, d1, d2⟩
  set th := thL F (ξ ω) (φ ω) y
  have rn : ∀ j, finrank F ((Lv x v κ T N j).map th) + dl x v κ T (KK N (ξ ω) (φ ω) y) j =
      dl x v κ T N j := fun j => by
    unfold dl; rw [Lv_KK]; exact rank_null _ _
  have kl : ∀ j, Lv x v κ T (KK N (ξ ω) (φ ω) y) j ≤ Lv x v κ T N j := fun j => by
    rw [Lv_KK]; exact inf_le_left
  have kf : ∀ j, ∀ b ∈ Lv x v κ T (KK N (ξ ω) (φ ω) y) j, ∀ i, Fit (ξ ω i) (φ ω i) (y i) b :=
    fun j b hb => (mem_KK.1 hb.2).2
  by_cases hA : ∃ j, j1 ≤ j ∧ j < m ∧ (Lv x v κ T N (j + 1)).map th ≤ (Lv x v κ T N j).map th
  · left
    obtain ⟨j, a1, a2, a3⟩ := hA
    obtain ⟨J0, b1, b2⟩ := ideal_rank (hS ω) hK ((Lv x v κ T N j).map th) (by
      rintro _ ⟨a, ha, rfl⟩
      refine a3 ⟨sh (j + 1 - j) a, ⟨sh_mem ha.1 j.le_succ, N.smul_mem (X ^ (j + 1 - j)) ha.2⟩, ?_⟩
      funext i
      simp [th, thL, Dl, sh, mul_sub, mul_sum, mul_left_comm])
    obtain ⟨c1, c2⟩ := e12 j a2.le fun z => n1 (eq_bot_iff.2 ((kl j1).trans ((Lv_mono' N a1).trans z.le)))
    let U := Lv x v κ T N m ⊓ ((Lv x v κ T N j).map th).comap th
    have kU : Lv x v κ T (KK N (ξ ω) (φ ω) y) m ≤ U := fun b hb => ⟨kl m hb, by
      rw [Lv_KK] at hb
      show th b ∈ (Lv x v κ T N j).map th
      rw [hb.2]; exact zero_mem _⟩
    have i1 := inner ω y J0 e1 U (Lv x v κ T N m) e11 c2 inf_le_left inf_le_left
      (by obtain ⟨a, ha, b, hb, z⟩ := r2
          exact ⟨a, kU (Lv_mono' _ h2m ha), b, kU (Lv_mono' _ h2m hb), z⟩)
      (fun i hi => thL_zero.1 (b2 _ ⟨e1, c1, rfl⟩ i hi)) fun b hb i hi => thL_zero.1 (b2 _ hb.2 i hi)
    have u1 := rank_null th U
    have u2 : finrank F ((Lv x v κ T N j).map th) ≤ finrank F (U.map th) :=
      Submodule.finrank_mono (Submodule.map_mono fun b hb => ⟨Lv_mono' N a2.le hb, ⟨b, hb, rfl⟩⟩)
    have u3 : dl x v κ T (KK N (ξ ω) (φ ω) y) m ≤ finrank F (U ⊓ LinearMap.ker th : Submodule F _) :=
      Submodule.finrank_mono (le_inf kU (by rw [Lv_KK]; exact inf_le_right))
    simp only [ev, sum_singleton, card_singleton, card_fs]
    refine le_trans ?_ i1
    push_cast
    rw [one_div_pow, ← pow_mul, mul_one_div, one_mul, hcc, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_assoc, ← hq, ← pow_add, ← pow_add]
    exact mul_le_mul (by nlinarith) (pow_le_pow_right₀ q1.le (by unfold dl at *; omega))
      (by positivity) t0.le
  right
  have gr : ∀ k j, j1 ≤ j → j + k ≤ m → finrank F ((Lv x v κ T N j).map th) + k ≤
      finrank F ((Lv x v κ T N (j + k)).map th) := fun k j h => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h'
      have h3 := ih (by omega)
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
        (Submodule.map_mono (f := th) (Lv_mono' N (j + k).le_succ)) fun z => hA ⟨j + k, by omega, by omega, z⟩)
      exact Nat.succ_le_of_lt (h3.trans_lt this)
  have g1 := gr (m - j1) j1 le_rfl (by omega)
  have g2 := gr (m - j2) j2 h12 (by omega)
  rw [show j1 + (m - j1) = m by omega] at g1
  rw [show j2 + (m - j2) = m by omega] at g2
  obtain ⟨a, ha, a0⟩ := (Submodule.ne_bot_iff _).1 n1
  rcases j1 with _ | j1
  · exact absurd (Vs_det hT (by omega) ha.1 (Polynomial.ext fun n => ha.1.1 n n.zero_le)) a0
  rcases j2 with _ | j2
  · omega
  refine ⟨⟨j2, j1⟩, by simp only [mem_sigma, mem_range]; omega, ?_⟩
  have o := off_count LinearMap.id _ ⟨a, ha, a0⟩
  have s := card_nsmul_le_sum ((fs (Lv x v κ T (KK N (ξ ω) (φ ω) y) (j1 + 1))).filter (· ≠ 0))
    (fun a => ∑ b ∈ fs (Lv x v κ T N (j2 + 1)), g a b ω) _ fun a ha => by
      obtain ⟨h1, h2⟩ := mem_filter.1 ha
      have h1 := mem_fs.1 h1
      exact inner ω y ∅ a _ _ (Vs_mono (by omega) h1.1) h2 (kl _) (inf_le_left.trans (Vs_mono h2m)) r2
        (fun i _ => kf _ a h1 i) fun b hb i _ => kf _ b hb i
  refine le_trans ?_ (s.trans (sum_le_sum_of_subset_of_nonneg (fun b hb =>
    mem_fs.2 (kl _ (mem_fs.1 (mem_filter.1 hb).1))) fun _ _ _ => sum_nonneg fun _ _ => g0 _ _ _))
  rw [nsmul_eq_mul, card_empty, pow_zero, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by convert o) (by positivity))
  simp only [card_fs]
  push_cast
  rw [mul_mul_mul_comm, ← sq, hcc, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, ← hq,
    ← pow_add, ← pow_add, ← pow_add]
  have := rn m; have := rn (j1 + 1); have := rn (j2 + 1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le (by unfold dl at *; omega)) (by positivity)
end SampledLists
