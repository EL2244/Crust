import ParamCounts.HenselLifting
/-! Lifting, second half: the polynomials of a piece. -/
open Finset Polynomial
open scoped Classical
namespace SeedParamCount
variable {K τ D ι : Type} [Field K] [Fintype D]

/-- F(x₀ + T, y + Z). -/
noncomputable def sh (x₀ y : K) (F : K[X][X]) : K[X][X] :=
  taylor (C y) (F.map (taylorAlgHom x₀ : K[X] →ₐ[K] K[X]).toRingHom)

lemma sh_zero (x₀ y : K) (F : K[X][X]) :
    ((sh x₀ y F).coeff 0).coeff 0 = (F.map (evalRingHom x₀)).eval y := by
  rw [sh, taylor_coeff_zero]
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, coeff_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.map_monomial, eval_monomial, ← C_pow, coeff_mul_C]
    simp

lemma sh_mul (x₀ y : K) (g : K[X]) (V : K[X][X]) (μ : ℕ) :
    sh x₀ y ((X - C g) ^ μ * V) = (X - C (taylor x₀ g - C y)) ^ μ * sh x₀ y V := by
  simp only [sh, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, taylor_mul,
    taylor_pow, map_sub, taylor_X, taylor_C]
  congr 2
  simp
  ring

lemma pol_some {σ : Type} {P : σ → Option τ → K} (q : MvPolynomial τ K) :
    Pol P q.totalDegree fun p => MvPolynomial.eval (fun t => P p (some t)) q :=
  ⟨MvPolynomial.rename some q, MvPolynomial.totalDegree_rename_le _ _, fun p => by
    rw [MvPolynomial.eval_rename]; rfl⟩

lemma pol_none {σ : Type} {P : σ → Option τ → K} : Pol P 1 fun p => P p none :=
  ⟨MvPolynomial.X none, by simp, fun p => by simp⟩

lemma sh_deg {d₁ : ℕ} {E : (MvPolynomial τ K)[X][X]} (hE1 : E.natDegree ≤ d₁) (x₀ y : K) (a : τ → K) :
    (sh x₀ y (spec a E)).natDegree ≤ d₁ := by
  rw [sh, natDegree_taylor]
  exact natDegree_map_le.trans (natDegree_map_le.trans hE1)

lemma pol_sh {σ : Type} (P : σ → Option τ → K) {d₁ d₂ : ℕ} {E : (MvPolynomial τ K)[X][X]}
    (hE1 : E.natDegree ≤ d₁) (hE2 : ∀ j ≤ d₁, ∀ u, ((E.coeff j).coeff u).totalDegree + j ≤ d₂)
    (x₀ : K) (v u : ℕ) :
    Pol P d₂ fun p => ((sh x₀ (P p none) (spec (fun t => P p (some t)) E)).coeff v).coeff u := by
  refine (Pol.sum (range (d₁ + 1)) (f := fun j p => ∑ i ∈ range ((E.coeff j).natDegree + 1),
    MvPolynomial.eval (fun t => P p (some t)) ((E.coeff j).coeff i) * P p none ^ (j - v) *
      (x₀ ^ (i - u) * i.choose u * j.choose v)) fun j hj => Pol.sum _ fun i _ => ?_).mono le_rfl fun p => ?_
  · have := hE2 j (Nat.le_of_lt_succ (mem_range.1 hj)) i
    exact (((pol_some _).mul (pol_none.pow (j - v))).smul _).mono (by omega) fun _ => rfl
  · rw [sh, spec, taylor_sum _ (Nat.lt_succ_of_le (natDegree_map_le.trans (natDegree_map_le.trans hE1))),
      finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [← C_pow, ← C_eq_natCast, ← C_mul, coeff_mul_C, coeff_map, coeff_map]
    change (taylor x₀ ((E.coeff j).map _)).coeff u * _ = _
    rw [taylor_sum _ (Nat.lt_succ_of_le natDegree_map_le), sum_mul]
    exact sum_congr rfl fun i _ => by rw [coeff_map]; ring

lemma split_char (K : Type) [Field K] {μ : ℕ} (hμ : 0 < μ) :
    ∃ q e m, ExpChar K q ∧ μ = q ^ e * (m + 1) ∧ ((m + 1 : ℕ) : K) ≠ 0 := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  rcases hq with _ | hp
  · exact ⟨1, 0, μ - 1, inferInstance, by simp; omega, Nat.cast_ne_zero.2 (by omega)⟩
  · obtain ⟨e, m, h1, h2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hμ.ne' q hp.ne_one
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
      have : m ≠ 0 := by rintro rfl; simp at h1
      omega⟩
    exact ⟨q, e, m, .prime hp, h2, fun h => h1 ((CharP.cast_eq_zero_iff K q _).1 h)⟩

theorem lift [Infinite K] {x : D → K} {W : D → MvPolynomial τ K} {d₃ N d₁ d₂ μ : ℕ} (h3 : 1 ≤ d₃)
    (hW : ∀ u, (W u).totalDegree ≤ d₃) (hN : 1 ≤ N) (h12 : d₁ * d₃ ≤ d₂)
    {E : (MvPolynomial τ K)[X][X]} (hE1 : E.natDegree ≤ d₁)
    (hE2 : ∀ j ≤ d₁, ∀ u, ((E.coeff j).coeff u).totalDegree + j ≤ d₂) (Ps : Finset ι) (hne : Ps.Nonempty)
    {a : ι → τ → K} {g : ι → K[X]} (hg : ∀ i ∈ Ps, (g i).degree < N) (hμ : 0 < μ)
    (h0 : ∀ i ∈ Ps, spec (a i) E ≠ 0) (hm : ∀ i ∈ Ps, rootMultiplicity (g i) (spec (a i) E) = μ) :
    ∃ (y : ι → K) (E₀ : MvPolynomial (Option τ) K) (F : D → MvPolynomial (Option τ) K),
      E₀ ≠ 0 ∧ E₀.totalDegree ≤ d₂ ∧ (∀ u, (F u).totalDegree ≤ 2 * N * d₂) ∧
      (∀ i ∈ Ps, MvPolynomial.eval (fun o => o.elim (y i) (a i)) E₀ = 0) ∧
      ∀ i ∈ Ps, ∀ u, MvPolynomial.eval (fun o => o.elim (y i) (a i)) (F u) = 0 ↔
        u ∈ agr x W (a i) (g i) := by
  have hV : ∀ i ∈ Ps, ∃ V, spec (a i) E = (X - C (g i)) ^ μ * V ∧ V.eval (g i) ≠ 0 := fun i hi => by
    obtain ⟨V, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (h0 i hi) (g i)
    exact ⟨V, hm i hi ▸ h1, fun h => h2 (dvd_iff_isRoot.2 h)⟩
  choose! V V1 V2 using hV
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (∏ i ∈ Ps, (V i).eval (g i)).eval x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact prod_ne_zero_iff.2 V2 (Polynomial.funext fun r => by simpa using h r)
  rw [eval_prod, prod_ne_zero_iff] at hx₀
  let y : ι → K := fun i => (g i).eval x₀
  have V3 : ∀ i ∈ Ps, ((V i).map (evalRingHom x₀)).eval (y i) ≠ 0 := fun i hi => by
    rw [eval_map]
    exact (eval₂_at_apply (evalRingHom x₀) (g i)).trans_ne (hx₀ i hi)
  obtain ⟨q, e, m, hq, rfl, hm0⟩ := split_char K hμ
  obtain ⟨i₀, hi₀⟩ := hne
  have q0 : q ^ e ≠ 0 := left_ne_zero_of_mul hμ.ne'
  have hϖ : q ^ e * d₃ ≤ d₂ := by
    have := natDegree_le_of_dvd ⟨_, V1 i₀ hi₀⟩ (h0 i₀ hi₀)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at this
    exact (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ m.succ_pos).trans
      (this.trans (natDegree_map_le.trans hE1)))).trans h12
  obtain ⟨E₀, e1, e2⟩ := pol_sh id hE1 hE2 x₀ 0 0
  have e3 : ∀ i ∈ Ps, ∀ z, MvPolynomial.eval (fun o : Option τ => o.elim z (a i)) E₀ =
      ((X - C (y i)) ^ (q ^ e * (m + 1)) * (V i).map (evalRingHom x₀)).eval z := fun i hi z => by
    have := e2 fun o : Option τ => o.elim z (a i)
    simp only [sh_zero] at this
    refine this.symm.trans ?_
    change ((spec (a i) E).map _).eval z = _
    rw [V1 i hi]
    simp [y]
  let P : Ps → Option τ → K := fun i o => o.elim (y i) (a i)
  let h : Ps → K[X] := fun i => taylor x₀ (g i) - C (y i)
  let h' : Ps → K[X] := fun i => (h i).map (iterateFrobenius K q e)
  have hh : ∀ i, h i ^ q ^ e = expand K (q ^ e) (h' i) := fun i => by
    rw [← map_expand, map_iterateFrobenius_expand]
  have h'0 : ∀ i, (h' i).coeff 0 = 0 := fun i => by simp [h', h, y]
  let G : Ps → K[X][X] := fun i => sh x₀ (y i) (spec (a i) E)
  have sm := fun i : Ps => simple (G := G i) (V := sh x₀ (y i) (V i)) (h := h i) (h' := h' i) (μ := m)
    (d := d₁ + 2) q0 (by rw [sub_pow_expChar_pow, ← C_pow, hh])
    (by simp only [G]; rw [V1 i i.2, sh_mul]) ((sh_deg hE1 _ _ _).trans_lt (by omega)) (h'0 i)
  let c : Ps → ℕ → K[X] := fun i j => contract (q ^ e) ((hasseDeriv m (contract (q ^ e) (G i))).coeff j)
  have hc : ∀ j u, Pol P d₂ fun i => (c i j).coeff u := fun j u =>
    ((pol_sh P hE1 hE2 x₀ ((j + m) * q ^ e) (u * q ^ e)).smul ((j + m).choose m)).mono le_rfl fun i => by
      simp only [c]
      rw [coeff_contract q0, hasseDeriv_coeff, coeff_contract q0, ← C_eq_natCast, coeff_C_mul, mul_comm]
      rfl
  let η : Ps → K := fun i => (c i 1).coeff 0
  have η0 : ∀ i, η i ≠ 0 := fun i => (sm i).2.trans_ne (mul_ne_zero hm0 (by
    rw [sh_zero]; exact V3 i i.2))
  have hs := hensel (η := η) hc (fun _ => rfl) h'0 (fun i => (sm i).1) (by omega)
  have hF : ∀ u, Pol P (2 * N * d₂) fun i =>
      η i ^ (2 * N - 1) * ((g i).eval (x u) - MvPolynomial.eval (a i) (W u)) ^ q ^ e := fun u => by
    have a1 : Pol P (2 * N * d₂) fun i =>
        η i ^ (2 * N - 1) * (y i - MvPolynomial.eval (a i) (W u)) ^ q ^ e :=
      (((hc 1 0).pow (2 * N - 1)).mul (((pol_none.mono h3 fun _ => rfl).sub
        ((pol_some (W u)).mono (hW u) fun _ => rfl)).pow (q ^ e))).mono (by
          conv_rhs => rw [show 2 * N = 2 * N - 1 + 1 by omega, add_mul, one_mul]
          omega) fun _ => rfl
    have a2 : Pol P (2 * N * d₂) fun i => ∑ l ∈ range N,
        η i ^ (2 * N - 1) * (h' i).coeff l * ((x u - x₀) ^ q ^ e) ^ l :=
      Pol.sum _ fun l hl => (((hc 1 0).raise (hs l) (t := 2 * N - 1)
        (by have := mem_range.1 hl; omega)).smul _).mono
          (Nat.mul_le_mul_right _ (by omega)) fun _ => rfl
    refine (a1.add a2).mono le_rfl fun i => ?_
    have dg : (h' i).natDegree < N := by
      refine natDegree_map_le.trans_lt ?_
      simp only [h]
      rw [natDegree_sub_C, natDegree_taylor]
      by_cases z : g i = 0
      · rw [z, natDegree_zero]; exact hN
      · exact (natDegree_lt_iff_degree_lt z).2 (hg i i.2)
    have : (g i).eval (x u) - MvPolynomial.eval (a i) (W u) =
        (y i - MvPolynomial.eval (a i) (W u)) + (h i).eval (x u - x₀) := by
      simp [h, taylor_eval_sub]
    rw [this, add_pow_expChar_pow, ← eval_pow, hh, expand_eval, eval_eq_sum_range' dg, mul_add, mul_sum]
    simp only [mul_assoc]
  choose F F1 F2 using hF
  refine ⟨y, E₀, F, fun z => ?_, e1, F1, fun i hi => by simp [e3 i hi, hμ.ne'], fun i hi u => ?_⟩
  · have : (X - C (y i₀)) ^ (q ^ e * (m + 1)) * (V i₀).map (evalRingHom x₀) = 0 :=
      Polynomial.funext fun r => by rw [← e3 i₀ hi₀, z]; simp
    rcases mul_eq_zero.1 this with t | t
    · exact pow_ne_zero _ (X_sub_C_ne_zero _) t
    · exact V3 i₀ hi₀ (by simp [t])
  · rw [← F2 u ⟨i, hi⟩]
    simp only [mul_eq_zero, pow_eq_zero_iff q0, pow_ne_zero _ (η0 _), false_or, sub_eq_zero, agr,
      mem_filter, mem_univ, true_and]

end SeedParamCount
