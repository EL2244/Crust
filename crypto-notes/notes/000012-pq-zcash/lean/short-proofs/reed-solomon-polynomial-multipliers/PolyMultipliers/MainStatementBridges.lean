import PolyMultipliers.GeneratorBounds
import PolyMultipliers.CurveAgreement
/-! Small bridges from auxiliary lemmas to the main statements. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B K E : Type} [Field B] [Field K] [Field E] [Algebra B K] [Algebra B E] {Dom : Finset B}
  {M W Γ : Type} [Fintype W] [Fintype Γ] {e k r : ℕ} {S : Finset Dom}

lemma splitting_basis (𝒳 : Γ → Submodule K K[X]) (h : iSupIndep 𝒳) (hs : ⨆ γ, 𝒳 γ = degreeLT K e) :
    ∃ (Xb : Fin e → K[X]) (cls : Fin e → Γ), IsBasis Xb ∧
      ∀ γ, grp Xb cls γ = 𝒳 γ ∧ #{j | cls j = γ} = finrank K (𝒳 γ) := by
  have hle : ∀ γ, 𝒳 γ ≤ degreeLT K e := fun γ => hs ▸ le_iSup 𝒳 γ
  have := Module.Finite.of_basis (degreeLT.basis K e)
  have := fun γ => Submodule.finiteDimensional_of_le (hle γ)
  obtain ⟨v, hl, hv⟩ : ∃ v : ∀ γ, Fin (finrank K (𝒳 γ)) → K[X], (∀ γ, LinearIndependent K (v γ)) ∧
      ∀ γ, span K (Set.range (v γ)) = 𝒳 γ :=
    ⟨fun γ => (𝒳 γ).subtype ∘ Module.finBasis K (𝒳 γ), fun γ =>
      (Module.finBasis K (𝒳 γ)).linearIndependent.map' _ (ker_subtype _), fun γ => by
        rw [Set.range_comp, ← map_span, Basis.span_eq, Submodule.map_top, range_subtype]⟩
  have li : LinearIndependent K fun p : Σ γ, Fin (finrank K (𝒳 γ)) => v p.1 p.2 :=
    linearIndependent_iUnion_finite hl fun γ t _ ht => by
      simp only [hv]
      exact h.disjoint_biSup ht
  have hc := finrank_span_eq_card li
  rw [Set.range_sigma_eq_iUnion_range, span_iUnion, iSup_congr hv, hs,
    finrank_eq_card_basis (degreeLT.basis K e)] at hc
  have ε := Fintype.equivOfCardEq hc
  refine ⟨fun j => v (ε j).1 (ε j).2, fun j => (ε j).1, ⟨li.comp ε ε.injective, fun j =>
    mem_degreeLT.1 (hle _ ((hv _).le (subset_span ⟨_, rfl⟩)))⟩, fun γ => ⟨?_, ?_⟩⟩
  · refine Eq.trans (congrArg (span K) (Set.ext fun p => ⟨?_, ?_⟩)) (hv γ)
    · rintro ⟨j, rfl, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨j, hj⟩ := ε.surjective ⟨γ, x⟩
      exact ⟨j, congrArg Sigma.fst hj, congrArg (fun p : Σ γ, Fin _ => v p.1 p.2) hj⟩
  · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr
      ((ε.subtypeEquiv (q := fun p => p.1 = γ) fun _ => Iff.rfl).trans (Equiv.sigmaSubtype γ)),
      Nat.card_fin]

lemma many_indep {d ν : ℕ} {u : Fin ν → M → Dom → E} (hS : d + ν ≤ #S)
    (h : ∀ c : Fin ν → E, Fits d S (∑ t, c t • u t) → c = 0) : (#S - ν).choose d ≤
      #{T ∈ powersetCard (d + ν) S | ∀ c : Fin ν → E, Fits d T (∑ t, c t • u t) → c = 0} :=
  (many (Fintype.linearCombination E u) (by simp) hS).trans (card_le_card fun T hT => by
    simp only [mem_filter] at hT ⊢
    exact ⟨hT.1, fun c hc => h c (hT.2.le hc)⟩)

lemma rado_defect {V ι : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
    (A : ι → Set V) {θ : ℕ} (h : ∀ J : Finset ι, #J ≤ finrank K (span K (⋃ j ∈ J, A j)) + θ) :
    ∃ J : Finset ι, Fintype.card ι ≤ #J + θ ∧ ∃ u : ι → V, (∀ j ∈ J, u j ∈ A j) ∧
      LinearIndepOn K u J := by
  obtain ⟨J, -, h1, u, h2, h3⟩ := rado A univ (⊥ : Submodule K V) θ fun J _ => by
    rw [finrank_bot, zero_add, bot_sup_eq, ← span_iUnion₂]; exact h J
  exact ⟨J, h1, u, h2, linearIndepOn_finset_iff.2 h3⟩

lemma bound_unscaled {s κ : ℕ} {Al : Finset K} [Nonempty Al] (w : ℕ) :
    SpreadBound B (fun (α : Fin s → Al) a (i : Fin w) => C ((α a : K) ^ ((i : ℕ) + 1)))
      (fun _ : Fin 1 => 1) id κ 1 ((w / #Al) ^ s) := by
  have : Hit (fun (α : Al) (p : (Fin 1 × Fin 1) × Fin w) => (α : K) ^ ((p.2 : ℕ) + 1)) (1 * 1)
      (w / #Al) := fun π hπ v => by
    have : Unique (Fin 1 × Fin 1) := Unique.mk' _
    refine (Pr_mono fun α h => ?_).trans (hit_unscaled w (π.submatrix (Equiv.refl _)
      (Equiv.uniqueProd _ _).symm) ((Matrix.rank_submatrix _ _ _).trans hπ) v)
    rw [Matrix.submatrix_mulVec_equiv]; exact h
  refine bound_pi (z := fun (α : Al) (i : Fin w) => C ((α : K) ^ ((i : ℕ) + 1)))
    ((bound_hit (by positivity) this).of_equiv (Equiv.refl _) (fun α => ?_) le_rfl)
  funext a i; simp [mult]

section Growth
lemma link_le {V : Type} [AddCommGroup V] [Module K V] {A N F : Submodule K V}
    [FiniteDimensional K A] [FiniteDimensional K F] (f : V →ₗ[K] V) (hA : A.map f ≤ F) (hN : N ≤ F) :
    finrank K N + finrank K A ≤ finrank K F + finrank K (A ⊓ N.comap f : Submodule K V) := by
  have h1 := fr_map A (N.mkQ ∘ₗ f)
  have h2 := fr_map F N.mkQ
  have h3 := finrank_mono (Submodule.map_mono (f := N.mkQ) hA)
  rw [LinearMap.ker_comp, ker_mkQ, Submodule.map_comp] at h1
  rw [ker_mkQ, inf_eq_right.2 hN] at h2
  omega

lemma growth_aux (t : ℕ) : ∀ (n c : ℕ) (A : Submodule K K[X]), A ≤ degreeLT K n → A ≠ ⊥ →
    n ≤ finrank K A + c → c ≤ t → ∃ D : K[X], D ≠ 0 ∧ D.natDegree ≤ c ∧
      ∀ p : K[X], p.degree < (n + t - c : ℕ) → D * p ∈ A * degreeLT K (t + 1) := by
  have fin := fun n => Module.Finite.of_basis (degreeLT.basis K n)
  have hX : ∀ {i n : ℕ}, i < n → (X ^ i : K[X]) ∈ degreeLT K n := fun h =>
    mem_degreeLT.2 (by rw [degree_X_pow]; exact_mod_cast h)
  induction t using Nat.strong_induction_on with | _ t ih => ?_
  intro n c A hA h0 hc ht
  have := Submodule.finiteDimensional_of_le hA
  let m : ℕ → K[X] →ₗ[K] K[X] := fun i => LinearMap.mulLeft K (X ^ i)
  have h1 : A ⊔ A.map (m 1) ≤ degreeLT K (n + 1) := _root_.sup_le (hA.trans (degreeLT_mono n.le_succ))
    (map_le_iff_le_comap.2 fun p hp => mem_degreeLT.2
      (deg_mul_lt (natDegree_X_pow 1).le (mem_degreeLT.1 (hA hp)) le_rfl))
  by_cases h2 : finrank K A + 2 ≤ finrank K (A ⊔ A.map (m 1) : Submodule K K[X])
  · have h3 := finrank_mono h1
    rw [finrank_eq_card_basis (degreeLT.basis K _), Fintype.card_fin] at h3
    obtain ⟨D, d1, d2, d3⟩ := ih (t - 1) (by omega) (n + 1) (c - 1) _ h1
      (ne_bot_of_le_ne_bot h0 le_sup_left) (by omega) (by omega)
    refine ⟨D, d1, by omega, fun p hp => Submodule.mul_le.2 (fun a ha q hq => ?_)
      (d3 p (deg_lt_mono hp (by omega)))⟩
    obtain ⟨a, ha', _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
    rw [add_mul, LinearMap.mulLeft_apply, mul_comm _ b, mul_assoc]
    exact add_mem (Submodule.mul_mem_mul ha' (degreeLT_mono (show t - 1 + 1 ≤ t + 1 by omega) hq))
      (Submodule.mul_mem_mul hb (mem_degreeLT.2
      (deg_mul_lt (natDegree_X_pow 1).le (mem_degreeLT.1 hq) (by omega))))
  have h3 := link_le (m 1) (le_sup_right (a := A) (b := A.map (m 1))) le_sup_left
  have h4 : ∀ i, ∃ B ≤ A, finrank K A ≤ finrank K B + i ∧ ∀ p ∈ B, ∀ a ≤ i, X ^ a * p ∈ A := fun i => by
    induction i with
    | zero => exact ⟨A, le_rfl, le_rfl, fun p hp a ha => by simpa [Nat.le_zero.1 ha] using hp⟩
    | succ i ih =>
      obtain ⟨B, b1, b2, b3⟩ := ih
      have := Submodule.finiteDimensional_of_le b1
      have := link_le (A := B) (m i) (map_le_iff_le_comap.2 fun p hp => b3 p hp i le_rfl)
        (inf_le_left (b := A.comap (m 1)))
      refine ⟨_, inf_le_left.trans b1, le_of_add_le_add_left (a := finrank K A) (le_trans (by omega)
        ((Nat.add_le_add_right this (i + 1)).trans_eq (add_assoc _ _ _))), fun p hp a ha => ?_⟩
      rcases ha.eq_or_lt with rfl | ha
      · simpa [m, pow_succ', mul_assoc] using hp.2.2
      · exact b3 p hp.1 a (Nat.lt_succ_iff.1 ha)
  have hd := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 h0)
  obtain ⟨B, b1, b2, b3⟩ := h4 (finrank K A - 1)
  obtain ⟨D, hD, d0⟩ := exists_mem_ne_zero_of_ne_bot (p := B) fun e => by
    rw [e, finrank_bot] at b2; omega
  refine ⟨D, d0, ?_, fun p hp => ?_⟩
  · have := ((deg_lt_iff _ _).1 (mem_degreeLT.1 (hA (b3 D hD _ le_rfl)))).resolve_left (by simp [d0])
    rw [natDegree_X_pow_mul _ d0] at this
    omega
  · rw [as_sum_support_C_mul_X_pow p, mul_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj : j < n + t - c := by exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt hp
    rw [mul_left_comm, ← smul_eq_C_mul, ← Nat.add_sub_cancel' (min_le_left j (finrank K A - 1)),
      pow_add, ← mul_assoc, mul_comm D]
    exact smul_mem _ _ (Submodule.mul_mem_mul (b3 D hD _ (min_le_right _ _)) (hX (by omega)))

lemma growth {ρ l : ℕ} {A : Submodule K K[X]} (hA : A ≤ degreeLT K ρ) (h : ρ - l < finrank K A) :
    ∃ D : K[X], D ≠ 0 ∧ D.degree < l ∧ ∀ p : K[X], p.degree < ρ → D * p ∈ A * degreeLT K l := by
  have := Module.Finite.of_basis (degreeLT.basis K ρ)
  have h1 := finrank_mono hA
  rw [finrank_eq_card_basis (degreeLT.basis K _), Fintype.card_fin] at h1
  obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
  obtain ⟨D, d1, d2, d3⟩ := growth_aux t ρ t A hA (fun e => by rw [e, finrank_bot] at h; omega)
    (by omega) le_rfl
  exact ⟨D, d1, (deg_lt_iff _ _).2 (Or.inr (by omega)), by simpa using d3⟩
end Growth

section Basic
variable (E) [Algebra K E] [IsScalarTower B K E] [Infinite E] [Fintype K] {As : ℕ}
  {Xb : Fin (r + 1) → K[X]}
lemma basic_of [Nonempty W] {Ch Ch' Γ : Type} [Fintype Ch] [Fintype Ch'] (hk : 1 ≤ k) (hX : IsBasis Xb)
    {cls : Fin (r + 1) → Γ} {c : Ch' → Fin 1 × Fin (r + 1) → W → K} {η : ℝ}
    (hp : SpreadBound B (fun χ => mult Xb (c χ)) Xb cls 1 (r + 1) (η ^ (1 * (r + 1))))
    (hA : k + 2 * r + 1 ≤ As) (U₀ : Dom → K) (U : W → Dom → B) {hyp : Prop}
    (h : hyp → Nested Xb cls ∨ k + 3 * r ≤ As) (ε : Ch ≃ Ch') :
    Pr (fun χ => ¬ Basic E k r As U₀ U (mult Xb (c (ε χ)) 0) hyp) ≤
      η ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) / (As - (r + 1)).choose (k + r) := by
  have := main_case' (U₀ := fun _ (_ : Unit) => U₀) (U := fun i _ => U i) E hk hX hp hA
  rw [one_mul, bin, show k + r + (r + 1) = k + 2 * r + 1 by omega, ← mul_div_assoc] at this
  refine le_trans (Pr_le_equiv ε fun χ => mt fun q g hg S hS hg' => ?_) this
  obtain ⟨q1, q2⟩ := q (fun _ _ => g) (fun _ _ => hg) S (fun x hx => by
    simpa [agree] using hg' x hx) hS
  refine ⟨fun l => let ⟨D, P, h⟩ := q1 l; ⟨D, P (), h.ne, h.degD, h.degP (), h.eq ()⟩, fun hy => ?_⟩
  obtain ⟨D, hD⟩ := (q2 ((h hy).imp_right (·.trans hS))).1
  choose P hP using hD
  obtain ⟨i⟩ := ‹Nonempty W›
  have : Frac k r S U D fun i => P i () :=
    ⟨(hP i).ne, (hP i).degD, fun i => (hP i).degP (), fun i => (hP i).eq ()⟩
  exact ⟨D, _, this, fun D' P' h' => this.cross h' (by omega)⟩

lemma basic_powers {w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As)
    (U₀ : Dom → K) (U : Fin w → Dom → B) :
    Pr (fun χ : Fin (r + 1) → K × K => ¬ Basic E k r As U₀ U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) (IsLagrange Xb ∨ k + 3 * r ≤ As)) ≤
      (w / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have := basic_of E hk hX (bound_powers (B := B) (s := 1) (ι := fun x : K => x) (fun _ _ => id) hw)
    hA U₀ U (Or.imp_left fun h : IsLagrange Xb => h.coprime.nested hX)
    ((Equiv.uniqueProd _ (Fin 1)).symm.arrowCongr (Equiv.refl _))
  exact this

lemma basic_uniform [Nonempty W] (hk : 1 ≤ k) (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As)
    (U₀ : Dom → K) (U : W → Dom → B) :
    Pr (fun c : W → Fin (r + 1) → K => ¬ Basic E k r As U₀ U (fun i => ∑ j, C (c i j) * Xb j) True) ≤
      (1 / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := by
  have := basic_of E (Ch := W → Fin (r + 1) → K) hk hX (bound_uniform (B := B) (s := 1) univ_nonempty)
    hA U₀ U (fun _ : True => .inl ((coprime_one hX).nested hX))
    ⟨fun c p => ⟨c p.2 p.1.2, mem_univ _⟩, fun y i j => y ((0, j), i), fun _ => rfl,
      fun y => by funext ⟨⟨a, j⟩, i⟩; rw [Subsingleton.elim a 0]⟩
  exact this
end Basic

section Candidates
lemma maclaurin {ι : Type} (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Finset ι) : ∀ j,
    ∑ T ∈ powersetCard j s, ∏ i ∈ T, x i ≤ ((∑ i ∈ s, x i) / #s) ^ j * (#s).choose j := by
  induction s using Finset.induction_on with
  | empty =>
    rintro (_ | j)
    · simp
    · rw [powersetCard_eq_empty.2 (by simp)]; simp
  | insert a s ha ih =>
    rintro (_ | j)
    · simp
    have hm : 0 ≤ (∑ i ∈ s, x i) / #s := div_nonneg (sum_nonneg fun i _ => hx i) (by positivity)
    have hs : ∑ i ∈ s, x i = (∑ i ∈ s, x i) / #s * #s := by
      rcases s.eq_empty_or_nonempty with rfl | h
      · simp
      · rw [div_mul_cancel₀ _ (by exact_mod_cast h.card_pos.ne')]
    rw [powersetCard_succ_insert ha, sum_union (Finset.disjoint_left.2 fun T h h' => by
      obtain ⟨T', -, rfl⟩ := mem_image.1 h'
      exact ha ((mem_powersetCard.1 h).1 (mem_insert_self _ _))), sum_image fun T h T' h' e => by
        rw [← erase_insert fun q => ha ((mem_powersetCard.1 h).1 q), e,
          erase_insert fun q => ha ((mem_powersetCard.1 h').1 q)],
      sum_congr (s₁ := powersetCard j s) rfl fun T h =>
        prod_insert fun q => ha ((mem_powersetCard.1 h).1 q), ← mul_sum, sum_insert ha, hs,
      card_insert_of_notMem ha]
    generalize (∑ i ∈ s, x i) / #s = m at *
    have hn : (0 : ℝ) < #s + 1 := by positivity
    have := hx a
    have h1 := pow_add_mul_le_add_pow (b := (x a - m) / (#s + 1)) hm (by
      rw [add_div' _ _ _ hn.ne']; exact div_nonneg (by nlinarith [mul_nonneg hm (#s).cast_nonneg]) hn.le)
      (j + 1)
    have h2 : ((#s + 1).choose (j + 1) : ℝ) * (j + 1) = (#s + 1) * (#s).choose j := by
      exact_mod_cast (Nat.add_one_mul_choose_eq _ _).symm
    have h3 : ((#s + 1).choose (j + 1) : ℝ) = (#s).choose j + (#s).choose (j + 1) := by
      exact_mod_cast Nat.choose_succ_succ _ _
    refine (add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) this)).trans (le_of_eq_of_le ?_
      ((mul_le_mul_of_nonneg_right h1 ((#s + 1).choose (j + 1)).cast_nonneg).trans_eq ?_))
    · have hy := div_mul_cancel₀ (x a - m) hn.ne'
      generalize (x a - m) / (#s + 1) = y at hy
      rw [Nat.add_sub_cancel, Nat.succ_eq_add_one, Nat.cast_succ]
      linear_combination -m ^ (j + 1) * h3 - m ^ j * y * h2 - m ^ j * (#s).choose j * hy
    · push_cast
      congr 2
      field_simp
      ring

variable {Col : Type} (cand : Dom → Finset Col)
lemma choices_le (j : ℕ) : (choices cand j : ℝ) ≤ ((∑ x, #(cand x) : ℕ) / #Dom) ^ j * (#Dom).choose j ∧
    choices cand j ≤ (∑ x, #(cand x)).choose j := by
  refine ⟨by simpa [choices] using maclaurin (fun x => (#(cand x) : ℝ)) (fun _ => by positivity) univ j, ?_⟩
  simp only [choices, ← card_pi]
  rw [← card_sigma, ← card_sigma, ← card_powersetCard]
  refine card_le_card_of_injOn (fun q => q.1.attach.image fun x => ⟨x.1, q.2 x.1 x.2⟩)
    (fun q hq => ?_) ?_
  · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, Finset.mem_pi] at hq ⊢
    exact ⟨image_subset_iff.2 fun x _ => mem_sigma.2 ⟨mem_univ _, hq.2 _ _⟩, by
      rw [card_image_of_injective _ fun _ _ e => Subtype.ext (congrArg Sigma.fst e), card_attach, hq.1.2]⟩
  · rintro ⟨T, τ⟩ - ⟨T', τ'⟩ - e
    obtain rfl : T = T' := by
      simpa [image_image, Function.comp_def, attach_image_val] using congrArg (image Sigma.fst) e
    congr
    funext x hx
    obtain ⟨⟨y, hy⟩, -, h⟩ := mem_image.1 (e.le (mem_image_of_mem _ (mem_attach _ ⟨x, hx⟩)))
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact (eq_of_heq h).symm

/-- admissible choices that differ on Δ have the same fraction, changing one point at a time -/
lemma hybrid [Nonempty W] {row : Col → W → M → B} {ok : Dom → Col → Prop}
    (h : ∀ σ : Dom → Col, (∀ x ∈ S, ok x (σ x)) → CommonDenom k r (fun i c x => row (σ x) i c) S ∧
      ∀ y, UniqueFrac k r (fun i c x => row (σ x) i c) (S.erase y))
    {σ σ' : Dom → Col} (hσ : ∀ x ∈ S, ok x (σ x)) (hσ' : ∀ x ∈ S, ok x (σ' x)) {D : B[X]}
    {P : W → M → B[X]} (hP : ∀ i, Frac k r S (fun c x => row (σ x) i c) D (P i)) (y : Dom)
    (Δ : Finset Dom) : ∀ D' (P' : W → M → B[X]),
      (∀ i, Frac k r S (fun c x => row (if x ∈ Δ then σ' x else σ x) i c) D' (P' i)) →
      ∀ i c, D * P' i c = D' * P i c := by
  have res : ∀ {V V' : M → Dom → B} {D P} y, Frac k r S V D P → (∀ c, ∀ x ≠ y, V c x = V' c x) →
      Frac k r (S.erase y) V' D P := fun y f e => ⟨f.ne, f.degD, f.degP, fun c x hx =>
    e c x (ne_of_mem_erase hx) ▸ f.eq c x (mem_of_mem_erase hx)⟩
  induction Δ using Finset.induction_on with
  | empty =>
    exact fun D' P' h' => (h σ hσ).2 y _ _ _ _ (fun i => res y (hP i) fun _ _ _ => rfl)
      fun i => res y (h' i) fun _ _ _ => by simp
  | insert a Δ _ ih =>
    intro D' P' h' i c
    obtain ⟨⟨D₁, h1⟩, h2⟩ := h (fun x => if x ∈ Δ then σ' x else σ x) fun x hx => by
      split_ifs
      exacts [hσ' x hx, hσ x hx]
    choose P₁ h1 using h1
    have := h2 a _ _ _ _ (fun i => res a (h1 i) fun _ _ _ => rfl)
      (fun i => res a (h' i) fun _ x hx => by simp [hx]) i c
    exact mul_left_cancel₀ (h1 i).ne (by linear_combination D * this + D' * ih _ _ h1 i c)

lemma candidates [Fintype M] [Nonempty W] [Nonempty M] {Ch : Type} [Fintype Ch] {s κ As : ℕ}
    {Xb : Fin e → K[X]} {cls : Fin e → Γ} (off : Col → Fin s → M → K) (row : Col → W → M → B)
    {cnt : ℕ → ℝ} (hcnt : ∀ j, choices cand j ≤ cnt j) (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ)
    (hX : IsBasis Xb) {z : Ch → Fin s → W → K[X]} (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → off = 0 ∧ IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j'))
    (hb : IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ As) :
    Pr (fun χ => ¬ ∀ g : Fin s → M → K[X], (∀ a c, (g a c).degree < (k + e - 1 : ℕ)) →
      ∀ S : Finset Dom, As ≤ #S → ∃ φ : W → M → RatFunc B, ∀ σ : Dom → Col, (∀ x ∈ S, σ x ∈ cand x) →
        S ⊆ agree (fun a c x => off (σ x) a c) (fun i c x => row (σ x) i c) (z χ) g →
        CommonDenom k r (fun i c x => row (σ x) i c) S ∧ ∀ D (P : W → M → B[X]),
          (∀ i, Frac k r S (fun c x => row (σ x) i c) D (P i)) →
          ∀ i c, φ i c = algebraMap _ _ (P i c) / algebraMap _ _ D) ≤ eps1c cnt As k e r p := by
  refine le_trans (Pr_mono fun χ => not_imp_comm.1 fun q g hg S hS => ?_)
    (test_bound_candidates (AlgebraicClosure K) cand off row hcnt hk he hκ hX cls hz p hp hr hA fun h =>
      ⟨(short h).1, (short h).2.1.nested hX, (short h).2.2.elim
        (Nat.succ_le_succ Fintype.card_pos).trans And.left, (short h).2.2.imp_right And.right⟩)
  let ok : Dom → Col → Prop := fun x a => a ∈ cand x ∧
    x ∈ agree (fun b c _ => off a b c) (fun i c _ => row a i c) (z χ) g
  have hok : ∀ σ : Dom → Col, ∀ x, x ∈ agree (fun a c x => off (σ x) a c) (fun i c x => row (σ x) i c)
      (z χ) g ↔ x ∈ agree (fun b c _ => off (σ x) b c) (fun i c _ => row (σ x) i c) (z χ) g :=
    fun σ x => by simp [agree]
  have h : ∀ σ : Dom → Col, (∀ x ∈ S, ok x (σ x)) → _ ∧ ∀ y, UniqueFrac k r _ (S.erase y) :=
    fun σ hσ => ((not_not.1 (not_exists.1 q σ) g hg S (fun x hx => (hok σ x).2 (hσ x hx).2) hS
      fun x hx => (hσ x hx).1).2 (hb.imp (·.nested hX) (·.trans hS))).imp_right fun u y =>
        u _ (erase_subset _ _) (by have := pred_card_le_card_erase (s := S) (a := y); omega)
  by_cases hex : ∃ σ₀ : Dom → Col, ∀ x ∈ S, ok x (σ₀ x)
  swap
  · exact ⟨0, fun σ a b => absurd ⟨σ, fun x hx => ⟨a x hx, (hok σ x).1 (b hx)⟩⟩ hex⟩
  obtain ⟨σ₀, h₀⟩ := hex
  obtain ⟨D₀, h1⟩ := (h σ₀ h₀).1
  choose P₀ h1 using h1
  obtain ⟨y, -⟩ : S.Nonempty := card_pos.1 (by omega)
  refine ⟨fun i c => algebraMap _ _ (P₀ i c) / algebraMap _ _ D₀, fun σ a b => ?_⟩
  have hσ : ∀ x ∈ S, ok x (σ x) := fun x hx => ⟨a x hx, (hok σ x).1 (b hx)⟩
  refine ⟨(h σ hσ).1, fun D P hP i c => ?_⟩
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (h1 i).ne) (RatFunc.algebraMap_ne_zero (hP i).ne),
    ← map_mul, ← map_mul, mul_comm, ← hybrid h h₀ hσ h1 y univ D P (by simpa using hP) i c, mul_comm]
end Candidates

variable [Fintype M] {U : W → M → Dom → B}
lemma spread_bound_coprime (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    [Infinite Ω] [Nonempty W] [Nonempty M] {Ch : Type} [Fintype Ch] {s κ As : ℕ} {Xb : Fin e → K[X]}
    {cls : Fin e → Γ} (hk : 1 ≤ k) (he : 1 ≤ e) (hκ : 1 ≤ κ) (hX : IsBasis Xb)
    {z : Ch → Fin s → W → K[X]} (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℕ → ℝ}
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls κ ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B)
    (short : e ≤ r → U₀ = 0 ∧ IsCoprimeSplitting Xb cls ∧
      (Fintype.card M + 1 ≤ κ ∨ 2 ≤ κ ∧ ∀ j j', cls j = cls j')) :
    Pr (fun χ => ¬ ForAllResponses (k + e - 1) As U₀ U (z χ) fun S => EachDenom Ω k r U S ∧
      (IsCoprimeSplitting Xb cls ∨ k + 3 * r ≤ #S → CommonDenom k r U S ∧ UniqueFrac k r U S))
      ≤ epsLong #Dom As k e r p := by
  refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) (test_bound Ω (U₀ := U₀) (U := U) hk he hκ
    hX cls hz p hp hr hA fun h => ⟨(short h).1, (short h).2.1.nested hX, (short h).2.2.elim
      (Nat.succ_le_succ Fintype.card_pos).trans And.left, (short h).2.2.imp_right And.right⟩)
  exact (q g hg S hS hA).imp_right fun q h => q (h.imp_left (·.nested hX))

/-- any `k` points interpolate -/
lemma k_points_interpolate (h : #S = k) : CommonDenom k 0 U S ∧ UniqueFrac k 0 U S :=
  ⟨⟨1, fun _ => denom_iff.2 ⟨one_ne_zero, natDegree_one.le, RS_small h.le _⟩⟩, uniqueFrac h.ge⟩

omit [Fintype M] in
/-- a row with values in a smaller field has its fraction over that field -/
lemma fraction_over_subfield {V : M → Dom → B} {D : E[X]} {P : M → E[X]} (hS : k + 2 * r ≤ #S)
    (h : Frac k r S (fun c x => algebraMap B E (V c x)) D P) : ∃ D' P', Frac k r S V D' P' ∧
      ∀ c, D * (P' c).map (algebraMap B E) = D'.map (algebraMap B E) * P c := by
  obtain ⟨D', h'⟩ := descend (U := fun _ : Unit => V) fun _ => ⟨P, h⟩
  obtain ⟨P', h'⟩ := h' ()
  exact ⟨D', P', h', h.cross (P' := fun c => (P' c).map (algebraMap B E)) ⟨map_ne_zero h'.ne,
    natDegree_map_le.trans h'.degD, fun c => by rw [degree_map]; exact h'.degP c,
    fun c x hx => by rw [ev_map, ev_map, ← h'.eq c x hx, map_mul]⟩ (by omega)⟩
end PolyMultLevels
