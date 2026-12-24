import Mathlib
/-! Counting points along chains of primes: a dimension count in place of Bezout's theorem. -/
open Finset Module MvPolynomial
open scoped Classical
namespace SeedParamCount
variable {Ω σ : Type} [Field Ω] [Fintype σ]

/-- At least `m` polynomials of degree at most `s` are independent modulo `I`. -/
def Has (I : Ideal (MvPolynomial σ Ω)) (s : ℕ) (m : ℝ) : Prop :=
  ∃ U : Submodule Ω (MvPolynomial σ Ω), U ≤ restrictTotalDegree σ Ω s ∧ (∀ u ∈ U, u ∈ I → u = 0) ∧
    m ≤ finrank Ω U

lemma has_zero (I : Ideal (MvPolynomial σ Ω)) (s : ℕ) {m : ℝ} (h : m ≤ 0) : Has I s m :=
  ⟨⊥, bot_le, fun u hu _ => by simpa using hu, h.trans (Nat.cast_nonneg _)⟩

lemma Has.mono {I : Ideal (MvPolynomial σ Ω)} {s s' : ℕ} {m m' : ℝ} (h : Has I s m) (hs : s ≤ s')
    (hm : m' ≤ m) : Has I s' m' := by
  obtain ⟨U, h1, h2, h3⟩ := h
  exact ⟨U, fun u hu => (mem_restrictTotalDegree _ _ _).2
    (((mem_restrictTotalDegree _ _ _).1 (h1 hu)).trans hs), h2, hm.trans h3⟩

lemma Has.add {I J K : Ideal (MvPolynomial σ Ω)} {s t : ℕ} {a b : ℝ} {h : MvPolynomial σ Ω}
    (h0 : h ≠ 0) (hd : h.totalDegree ≤ t) (hJ : h ∈ J) (hIJ : I ≤ J) (hK : ∀ u, h * u ∈ I → u ∈ K)
    (ha : Has K s a) (hb : Has J (s + t) b) : Has I (s + t) (a + b) := by
  obtain ⟨U, u1, u2, u3⟩ := ha
  obtain ⟨V, v1, v2, v3⟩ := hb
  have : Module.Finite Ω U := Submodule.finiteDimensional_of_le u1
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le v1
  let L : MvPolynomial σ Ω →ₗ[Ω] MvPolynomial σ Ω := LinearMap.mulLeft Ω h
  have hL : Function.Injective L := mul_right_injective₀ h0
  refine ⟨U.map L ⊔ V, sup_le ?_ v1, fun w hw hI => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans ?_)
    have := (mem_restrictTotalDegree _ _ _).1 (u1 hu)
    omega
  · obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    have hv0 : v = 0 := v2 v hv ((J.add_mem_iff_right (J.mul_mem_right u hJ)).1 (hIJ hI))
    subst hv0
    rw [u2 u hu (hK u (by simpa [L] using hI))]
    simp
  · have e := Submodule.finrank_sup_add_finrank_inf_eq (U.map L) V
    have z : U.map L ⊓ V = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨u, hu, rfl⟩, hv⟩
      exact v2 _ hv (J.mul_mem_right u hJ)
    rw [z, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective L hL U).finrank_eq] at e
    rw [e]; push_cast; linarith

/-- The count of `Has` grows at least as `N * C(s, j)`. -/
def Big (j : ℕ) (I : Ideal (MvPolynomial σ Ω)) (N : ℝ) : Prop :=
  ∃ s₀, ∀ s, Has I (s + s₀) (N * s.choose j)

lemma Big.mono {j : ℕ} {I : Ideal (MvPolynomial σ Ω)} {N N' : ℝ} (h : Big j I N) (hN : N' ≤ N) :
    Big j I N' :=
  let ⟨s₀, h⟩ := h
  ⟨s₀, fun s => (h s).mono le_rfl (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _))⟩

lemma big_zero (j : ℕ) (I : Ideal (MvPolynomial σ Ω)) {N : ℝ} (h : N ≤ 0) : Big j I N :=
  ⟨0, fun _ => has_zero _ _ (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))⟩

lemma choose_step (u j : ℕ) : ∀ d, (u + d).choose (j + 1) ≤ u.choose (j + 1) + d * (u + d).choose j
  | 0 => by simp
  | d + 1 => by
    have h1 := choose_step u j d
    have h2 : (u + d).choose j ≤ (u + d + 1).choose j := Nat.choose_le_choose _ (by omega)
    rw [← add_assoc, Nat.choose_succ_succ' (u + d) j]
    nlinarith

lemma Big.step {j δ : ℕ} {p J : Ideal (MvPolynomial σ Ω)} (hp : p.IsPrime) {f : MvPolynomial σ Ω}
    (hf : f ∉ p) (hJ : f ∈ J) (hpJ : p ≤ J) (hd : f.totalDegree ≤ δ) (hδ : 0 < δ) {N : ℝ}
    (hN : 0 ≤ N) (h : Big j J N) : Big (j + 1) p (N / δ) := by
  obtain ⟨s₀, h⟩ := h
  refine ⟨s₀ + δ, fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have a : Has p (s + s₀) (N / δ * (s - δ).choose (j + 1)) := by
      by_cases hs : δ ≤ s
      · exact (ih (s - δ) (by omega)).mono (by omega) le_rfl
      · exact has_zero _ _ (by simp [show s - δ = 0 by omega])
    have := Has.add (I := p) (h := f) (fun e => hf (e ▸ p.zero_mem)) hd hJ hpJ
      (fun u hu => (hp.mem_or_mem hu).resolve_left hf) a ((h s).mono (by omega) le_rfl)
    refine this.mono (by omega) ?_
    have c := choose_step (s - δ) j (s - (s - δ))
    rw [show s - δ + (s - (s - δ)) = s by omega] at c
    have c' : s.choose (j + 1) ≤ (s - δ).choose (j + 1) + δ * s.choose j :=
      c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have d0 : (0 : ℝ) < δ := by exact_mod_cast hδ
    have c'' : (s.choose (j + 1) : ℝ) ≤ (s - δ).choose (j + 1) + δ * s.choose j := by exact_mod_cast c'
    calc N / δ * s.choose (j + 1) ≤ N / δ * ((s - δ).choose (j + 1) + δ * s.choose j) :=
          mul_le_mul_of_nonneg_left c'' (by positivity)
      _ = _ := by field_simp

lemma big_inf {j : ℕ} (N : PrimeSpectrum (MvPolynomial σ Ω) → ℝ) (C : Finset (PrimeSpectrum (MvPolynomial σ Ω))) :
    (∀ c ∈ C, Big j c.asIdeal (N c)) → Big j (C.inf (·.asIdeal)) (∑ c ∈ C, N c) := by
  induction C using Finset.strongInduction with
  | H C ih =>
    intro h
    obtain rfl | hne := C.eq_empty_or_nonempty
    · exact big_zero _ _ (by simp)
    obtain ⟨c, hc, hmin⟩ := C.exists_minimal hne
    have hn : ¬ (C.erase c).inf (·.asIdeal) ≤ c.asIdeal := fun hle => by
      obtain ⟨c', hc', hl⟩ := (c.isPrime.inf_le').1 hle
      exact (mem_erase.1 hc').1 (le_antisymm hl (hmin (mem_erase.1 hc').2 hl))
    obtain ⟨g, g1, g2⟩ := SetLike.not_le_iff_exists.1 hn
    obtain ⟨s₁, h1⟩ := h c hc
    obtain ⟨s₂, h2⟩ := ih _ (erase_ssubset hc) fun c' hc' => h c' (mem_of_mem_erase hc')
    refine ⟨s₁ + s₂ + g.totalDegree, fun s => ?_⟩
    have := Has.add (I := C.inf (·.asIdeal)) (s := s + s₁ + s₂) (h := g) (fun e => g2 (e ▸ c.asIdeal.zero_mem)) le_rfl g1
      (inf_mono (erase_subset _ _))
      (fun u hu => (c.isPrime.mem_or_mem ((Finset.inf_le hc : C.inf (·.asIdeal) ≤ c.asIdeal) hu)).resolve_left g2)
      ((h1 s).mono (by omega) le_rfl) ((h2 s).mono (by omega) le_rfl)
    refine this.mono (by omega) (le_of_eq ?_)
    rw [← add_sum_erase _ _ hc, add_mul]

/-- A chain of `j` strict inclusions of primes from `p` up to `m`. -/
def Ch {R : Type} [CommRing R] : ℕ → PrimeSpectrum R → PrimeSpectrum R → Prop
  | 0, p, m => p = m
  | j + 1, p, m => ∃ q, p < q ∧ Ch j q m

lemma Ch.le {R : Type} [CommRing R] : ∀ {j : ℕ} {p m : PrimeSpectrum R}, Ch j p m → p ≤ m
  | 0, _, _, h => le_of_eq h
  | _ + 1, _, _, ⟨_, h, h'⟩ => h.le.trans (Ch.le h')

lemma Ch.lt {R : Type} [CommRing R] {j : ℕ} {p m : PrimeSpectrum R} (h : Ch (j + 1) p m) : p < m :=
  let ⟨_, h, h'⟩ := h
  h.trans_le h'.le

/-- Krull's principal ideal theorem: the first step of a chain can be made to hold `f`. -/
lemma Ch.exchange {R : Type} [CommRing R] [IsNoetherianRing R] {f : R} {m : PrimeSpectrum R}
    (hf : f ∈ m.asIdeal) : ∀ {j : ℕ} {p : PrimeSpectrum R}, Ch (j + 1) p m →
      ∃ c, p < c ∧ f ∈ c.asIdeal ∧ Ch j c m
  | 0, _, ⟨q, h, h'⟩ => ⟨q, h, (show q = m from h') ▸ hf, h'⟩
  | _ + 1, _, ⟨_, h, h'⟩ => by
    obtain ⟨c', a, b, d⟩ := Ch.exchange hf h'
    obtain ⟨c, x, y, z⟩ := PrimeSpectrum.exist_mem_one_of_mem_two h a b
    exact ⟨c, y, x, c', z, d⟩

/-- The ideal of a point. -/
noncomputable def pt (P : σ → Ω) : PrimeSpectrum (MvPolynomial σ Ω) :=
  ⟨RingHom.ker (eval P), RingHom.ker_isPrime _⟩

lemma mem_pt {P : σ → Ω} {f : MvPolynomial σ Ω} : f ∈ (pt P).asIdeal ↔ eval P f = 0 := Iff.rfl

lemma pt_inj {P P' : σ → Ω} (h : pt P = pt P') : P = P' := by
  funext t
  have : X t - C (P' t) ∈ (pt P').asIdeal := by simp [mem_pt]
  rw [← h, mem_pt] at this
  simpa [sub_eq_zero] using this

lemma coord {p : PrimeSpectrum (MvPolynomial σ Ω)} {P : σ → Ω} (h : p < pt P) :
    ∃ t, X t - C (P t) ∉ p.asIdeal := by
  by_contra! hn
  have key : ∀ f : MvPolynomial σ Ω, f - C (eval P f) ∈ p.asIdeal := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => convert p.asIdeal.add_mem hf hg using 1; simp; ring
    | mul_X f t hf =>
      convert p.asIdeal.add_mem (p.asIdeal.mul_mem_left f (hn t)) (p.asIdeal.mul_mem_right (C (P t)) hf) using 1
      simp; ring
  exact h.not_ge fun f hf => by simpa [mem_pt.1 hf] using key f

lemma deg_coord (t : σ) (y : Ω) : (X t - C y : MvPolynomial σ Ω).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)

variable {ι : Type} {P : ι → σ → Ω}

lemma descend {j δ : ℕ} {p : PrimeSpectrum (MvPolynomial σ Ω)} {Q : Finset ι}
    (hch : ∀ i ∈ Q, Ch (j + 1) p (pt (P i))) {f : MvPolynomial σ Ω} (hf : f ∉ p.asIdeal)
    (hd : f.totalDegree ≤ δ) (hδ : 0 < δ) (hz : ∀ i ∈ Q, eval (P i) f = 0) {c : ℝ} (hc : 0 ≤ c)
    (ih : ∀ q, ∀ Q' ⊆ Q, (∀ i ∈ Q', Ch j q (pt (P i))) → Big j q.asIdeal (#Q' / c)) :
    Big (j + 1) p.asIdeal (#Q / c / δ) := by
  choose! q q1 q2 q3 using fun i hi => (hch i hi).exchange (mem_pt.2 (hz i hi))
  have := big_inf (j := j) (fun a => (#{i ∈ Q | q i = a} : ℝ) / c) (Q.image q) fun a _ =>
    ih a _ (filter_subset _ _) fun i hi => (mem_filter.1 hi).2 ▸ q3 i (mem_filter.1 hi).1
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_image] at this
  refine this.step p.isPrime hf ?_ (Finset.le_inf fun a ha => ?_) hd hδ (by positivity)
  · refine (Ideal.span_singleton_le_iff_mem _).1 (Finset.le_inf fun a ha => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact (Ideal.span_singleton_le_iff_mem _).2 (q2 i hi)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact (q1 i hi).le

lemma big_one (p : PrimeSpectrum (MvPolynomial σ Ω)) : Big 0 p.asIdeal 1 :=
  ⟨0, fun s => ⟨Ω ∙ 1, (Submodule.span_singleton_le_iff_mem _ _).2
    ((mem_restrictTotalDegree _ _ _).2 (by simp)), fun u hu hp => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      by_contra h
      have ha : a ≠ 0 := fun e => h (by simp [e])
      refine p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      convert p.asIdeal.mul_mem_left (C a⁻¹) hp
      rw [smul_eq_C_mul, mul_one, ← C_mul, inv_mul_cancel₀ ha, C_1],
    by simp [finrank_span_singleton]⟩⟩

lemma single (y : σ → Ω) : ∀ (j : ℕ) (p : PrimeSpectrum (MvPolynomial σ Ω)), Ch j p (pt y) →
    Big j p.asIdeal 1
  | 0, p, _ => big_one p
  | j + 1, p, h => by
    obtain ⟨t, ht⟩ := coord h.lt
    obtain ⟨c, a, b, d⟩ := h.exchange (f := X t - C (y t)) (by simp [mem_pt])
    simpa using (single y j c d).step p.isPrime ht b a.le (deg_coord _ _) one_pos zero_le_one

/-- **Tree lemma.** -/
lemma tree (Ps : Finset ι) (hP : Set.InjOn P Ps) (c : ℕ → ℝ) (hc : ∀ j, 1 ≤ c j)
    (cut : ∀ j (p : Ideal (MvPolynomial σ Ω)), ∀ Q ⊆ Ps, (∀ i ∈ Q, ∀ f ∈ p, eval (P i) f = 0) →
      #Q ≤ c (j + 1) ∨ ∃ f ∉ p, ∃ δ : ℕ, 0 < δ ∧ f.totalDegree ≤ δ ∧
        #Q * (c j * δ) ≤ c (j + 1) * #{i ∈ Q | eval (P i) f = 0}) :
    ∀ j q, ∀ Q ⊆ Ps, (∀ i ∈ Q, Ch j q (pt (P i))) → Big j q.asIdeal (#Q / c j)
  | 0, q, Q, hQ, h => (big_one q).mono (by
      have : #Q ≤ 1 := card_le_one.2 fun a ha b hb =>
        hP (hQ ha) (hQ hb) (pt_inj ((show q = _ from h a ha).symm.trans (h b hb)))
      rw [div_le_one (by linarith [hc 0])]
      exact le_trans (by exact_mod_cast this) (hc 0))
  | j + 1, q, Q, hQ, h => by
    have c0 : ∀ j, 0 < c j := fun j => by linarith [hc j]
    obtain h1 | ⟨f, f1, δ, f2, f3, f4⟩ := cut j q.asIdeal Q hQ fun i hi f hf => mem_pt.1 ((h i hi).le hf)
    · obtain rfl | ⟨i, hi⟩ := Q.eq_empty_or_nonempty
      · exact big_zero _ _ (by simp)
      · exact (single _ _ _ (h i hi)).mono ((div_le_one (c0 _)).2 h1)
    · refine (descend (Q := {i ∈ Q | eval (P i) f = 0}) (fun i hi => h i (mem_filter.1 hi).1) f1 f3 f2
        (fun i hi => (mem_filter.1 hi).2) (c0 j).le fun q' Q' hQ' =>
          tree Ps hP c hc cut j q' Q' (hQ'.trans ((filter_subset _ _).trans hQ))).mono ?_
      have d0 : (0 : ℝ) < δ := by exact_mod_cast f2
      rw [div_div, div_le_div_iff₀ (c0 _) (mul_pos (c0 _) d0)]
      linarith

lemma finrank_deg (D : ℕ) :
    finrank Ω (restrictTotalDegree σ Ω D) = (D + Fintype.card σ).choose (Fintype.card σ) := by
  have e : {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ D} ≃ finsuppAntidiag (univ : Finset (Option σ)) D :=
    { toFun := fun m => ⟨Finsupp.optionElim (D - m.1.sum fun _ e => e) m.1, by
        have hm : m.1.sum (fun _ e => e) ≤ D := m.2
        rw [Finsupp.sum_fintype _ _ (by simp)] at hm ⊢
        simp only [mem_finsuppAntidiag, subset_univ, and_true, Fintype.sum_option,
          Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]
        omega⟩
      invFun := fun m => ⟨m.1.some, by
        have hm := (mem_finsuppAntidiag.1 m.2).1
        show Finsupp.sum _ _ ≤ D
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Fintype.sum_option, Finsupp.some_apply] at hm ⊢
        omega⟩
      left_inv := fun m => by simp
      right_inv := fun m => by
        have hm := (mem_finsuppAntidiag.1 m.2).1
        refine Subtype.ext (Finsupp.ext fun o => ?_)
        cases o with
        | none =>
          simp only [Finsupp.optionElim_apply_none]
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Fintype.sum_option, Finsupp.some_apply] at hm ⊢
          omega
        | some t => simp }
  rw [restrictTotalDegree, finrank_eq_nat_card_basis (basisRestrictSupport Ω _), Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option,
    show Fintype.card σ + 1 + D - 1 = D + Fintype.card σ by omega, Nat.choose_symm_add]

lemma top {I : Ideal (MvPolynomial σ Ω)} {N : ℝ} (h : Big (Fintype.card σ) I N) : N ≤ 1 := by
  obtain ⟨s₀, h⟩ := h
  set ν := Fintype.card σ
  obtain hN | hN := le_total N 0
  · linarith
  have key : ∀ u : ℕ, N ≤ (1 + ((s₀ + 2 * ν : ℕ) : ℝ) * (1 / (u + 1))) ^ ν := fun u => by
    obtain ⟨U, u1, -, u3⟩ := h (u + ν)
    have a := Submodule.finrank_mono u1
    rw [finrank_deg] at a
    have b : (((u + ν + 1 - ν : ℕ) : ℝ) ^ ν) / ν.factorial ≤ (u + ν).choose ν := Nat.pow_le_choose ν _
    have c : ((u + ν + s₀ + ν).choose ν : ℝ) ≤ ((u + ν + s₀ + ν : ℕ) : ℝ) ^ ν / ν.factorial :=
      Nat.choose_le_pow_div ν _
    rw [show u + ν + 1 - ν = u + 1 by omega] at b
    have f0 : (0 : ℝ) < ν.factorial := by positivity
    have d : N * (((u + 1 : ℕ) : ℝ) ^ ν / ν.factorial) ≤ ((u + ν + s₀ + ν : ℕ) : ℝ) ^ ν / ν.factorial :=
      (mul_le_mul_of_nonneg_left b hN).trans (u3.trans ((Nat.cast_le.2 a).trans c))
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right f0, ← le_div_iff₀ (by positivity), ← div_pow] at d
    refine d.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    field_simp
    linarith
  have lim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((s₀ + 2 * ν : ℕ) : ℝ)).const_add 1 |>.pow ν
  simpa using ge_of_tendsto' lim key

/-- The prime that fixes the coordinates in `T`. -/
noncomputable def fixp (y : σ → Ω) (T : Finset σ) : PrimeSpectrum (MvPolynomial σ Ω) :=
  ⟨RingHom.ker (aeval (R := Ω) fun t => if t ∈ T then (C (y t) : MvPolynomial σ Ω) else X t),
    RingHom.ker_isPrime _⟩

lemma fix_chain (y : σ → Ω) : ∀ (j : ℕ) (T : Finset σ), #T + j = Fintype.card σ → Ch j (fixp y T) (pt y)
  | 0, T, h => by
    obtain rfl : T = univ := (card_eq_iff_eq_univ T).1 h
    refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
    have : (aeval (R := Ω) fun t => if t ∈ univ then (C (y t) : MvPolynomial σ Ω) else X t) f =
        C (eval y f) := by
      induction f using MvPolynomial.induction_on <;> simp_all
    simp only [fixp, RingHom.mem_ker, mem_pt, this, C_eq_zero]
  | j + 1, T, h => by
    obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := univ) (by rw [card_univ]; omega)
    refine ⟨fixp y (insert t T), lt_of_le_not_ge (fun f hf => ?_) fun hle => ?_,
      fix_chain y j _ (by rw [card_insert_of_notMem ht]; omega)⟩
    · have : (aeval (R := Ω) fun u => if u ∈ insert t T then (C (y u) : MvPolynomial σ Ω) else X u) =
          (aeval fun u => if u ∈ insert t T then (C (y u) : MvPolynomial σ Ω) else X u).comp
            (aeval fun u => if u ∈ T then (C (y u) : MvPolynomial σ Ω) else X u) := by
        refine algHom_ext fun u => ?_
        by_cases hu : u ∈ T <;> simp [hu]
      show aeval _ f = 0
      rw [this, AlgHom.comp_apply, RingHom.mem_ker.1 hf, map_zero]
    · have a : X t - C (y t) ∈ (fixp y (insert t T)).asIdeal := by simp [fixp]
      have b := congrArg (eval (Function.update y t (y t + 1))) (show aeval _ _ = 0 from hle a)
      simp [ht] at b

/-- Points on a hypersurface of degree at most `m`, under the hypotheses of the tree lemma. -/
theorem count {κ m : ℕ} (hκ : Fintype.card σ = κ + 1) (Ps : Finset ι) (hP : Set.InjOn P Ps) (c : ℕ → ℝ)
    (hc : ∀ j, 1 ≤ c j)
    (cut : ∀ j (p : Ideal (MvPolynomial σ Ω)), ∀ Q ⊆ Ps, (∀ i ∈ Q, ∀ f ∈ p, eval (P i) f = 0) →
      #Q ≤ c (j + 1) ∨ ∃ f ∉ p, ∃ δ : ℕ, 0 < δ ∧ f.totalDegree ≤ δ ∧
        #Q * (c j * δ) ≤ c (j + 1) * #{i ∈ Q | eval (P i) f = 0})
    {E : MvPolynomial σ Ω} (hE : E ≠ 0) (hm : 0 < m) (hd : E.totalDegree ≤ m)
    (hz : ∀ i ∈ Ps, eval (P i) E = 0) : #Ps ≤ m * c κ := by
  have c0 : 0 < c κ := by linarith [hc κ]
  have e : ∀ y : σ → Ω, fixp y ∅ = ⟨⊥, Ideal.isPrime_bot⟩ := fun y =>
    PrimeSpectrum.ext (Ideal.ext fun f => by simp [fixp])
  have := descend (P := P) (j := κ) (p := ⟨⊥, Ideal.isPrime_bot⟩) (Q := Ps)
    (fun i _ => e (P i) ▸ fix_chain _ _ _ (by simp [hκ])) (f := E) (by simpa using hE) hd hm hz c0.le
    (tree Ps hP c hc cut κ)
  have := top (hκ ▸ this)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rwa [div_div, div_le_one (by positivity), mul_comm] at this

end SeedParamCount
