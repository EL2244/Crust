import ParamCounts.FamilyDefinitions
import ParamCounts.PrimeChainCount
/-! Interpolation with parameters, and expansion along lines through one point. -/
open Finset Polynomial Module
open scoped Classical
namespace SeedParamCount
variable {K τ D : Type} [Field K] [Fintype τ] [Fintype D] {I J : Type} [Fintype I] [Fintype J]

/-- A linear system over the parameter ring with more unknown than known coefficients. -/
lemma solve (dg : I → ℕ) (m : ℕ) (M : J → I → MvPolynomial τ K)
    (hM : ∀ q p, (M q p).totalDegree + dg p ≤ m)
    (h : Fintype.card J * (m + Fintype.card τ).choose (Fintype.card τ) <
      ∑ p, (dg p + Fintype.card τ).choose (Fintype.card τ)) :
    ∃ c : I → MvPolynomial τ K, c ≠ 0 ∧ (∀ p, (c p).totalDegree ≤ dg p) ∧
      ∀ q, ∑ p, M q p * c p = 0 := by
  let L : (∀ p, MvPolynomial.restrictTotalDegree τ K (dg p)) →ₗ[K]
      (J → MvPolynomial.restrictTotalDegree τ K m) :=
    { toFun := fun c q => ⟨∑ p, M q p * (c p).1, Submodule.sum_mem _ fun p _ =>
        (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ((MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add_left ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 (c p).2) _).trans
            (hM q p)))⟩
      map_add' := fun a b => by
        funext q
        exact Subtype.ext (by simp [mul_add, sum_add_distrib])
      map_smul' := fun a b => by
        funext q
        exact Subtype.ext (by simp [smul_sum]) }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_pi_fintype, finrank_pi_fintype]
    simpa only [finrank_deg, sum_const, card_univ, smul_eq_mul] using h)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨fun p => (c p).1, fun e => c0 (_root_.funext fun p => Subtype.ext (congrFun e p)),
    fun p => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (c p).2, fun q => ?_⟩
  exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hc) q)

/-- Degree at most `n` in the line variable, and in the parameters for each coefficient. -/
def Lo (n : ℕ) (q : (MvPolynomial τ K)[X]) : Prop :=
  q.natDegree ≤ n ∧ ∀ l, (q.coeff l).totalDegree ≤ n

lemma Lo.mono {m n : ℕ} {q : (MvPolynomial τ K)[X]} (h : Lo m q) (hn : m ≤ n) : Lo n q :=
  ⟨h.1.trans hn, fun l => (h.2 l).trans hn⟩

lemma Lo.mul {m n : ℕ} {p q : (MvPolynomial τ K)[X]} (hp : Lo m p) (hq : Lo n q) :
    Lo (m + n) (p * q) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun l => by
    rw [coeff_mul]
    exact MvPolynomial.totalDegree_finsetSum_le fun u _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp.2 _) (hq.2 _))⟩

lemma lo_const (a : K) : Lo 0 (C (MvPolynomial.C a) : (MvPolynomial τ K)[X]) :=
  ⟨by simp, fun l => by rw [coeff_C]; split_ifs <;> simp⟩

lemma Lo.pow {q : (MvPolynomial τ K)[X]} (h : Lo 1 q) : ∀ n, Lo n (q ^ n)
  | 0 => by simpa using lo_const (τ := τ) (1 : K)
  | n + 1 => by rw [pow_succ]; exact (Lo.pow h n).mul h

lemma lo_aeval {v : τ → (MvPolynomial τ K)[X]} (hv : ∀ t, Lo 1 (v t)) (f : MvPolynomial τ K) :
    Lo f.totalDegree (MvPolynomial.aeval v f) := by
  have pr : ∀ (s : τ →₀ ℕ) (T : Finset τ), Lo (∑ t ∈ T, s t) (∏ t ∈ T, v t ^ s t) := fun s T => by
    induction T using Finset.induction_on with
    | empty => simpa using lo_const (τ := τ) (1 : K)
    | insert t T ht ih => rw [sum_insert ht, prod_insert ht]; exact ((hv t).pow _).mul ih
  have mo : ∀ s ∈ f.support, Lo f.totalDegree
      (MvPolynomial.aeval v (MvPolynomial.monomial s (f.coeff s))) := fun s hs => by
    rw [MvPolynomial.aeval_monomial]
    exact ((lo_const _).mul (pr s s.support)).mono
      (by rw [zero_add]; exact MvPolynomial.le_totalDegree hs)
  have e : MvPolynomial.aeval v f =
      ∑ s ∈ f.support, MvPolynomial.aeval v (MvPolynomial.monomial s (f.coeff s)) := by
    rw [← map_sum, ← f.as_sum]
  rw [e]
  exact ⟨natDegree_sum_le_of_forall_le _ _ fun s hs => (mo s hs).1, fun l => by
    rw [finsetSum_coeff]
    exact MvPolynomial.totalDegree_finsetSum_le fun s hs => (mo s hs).2 l⟩

/-- A nonzero vector over the parameter ring, expanded along lines: at each value of the parameters
one of `m + 1` vectors is nonzero and keeps all linear relations. -/
lemma line [Infinite K] {c : I → MvPolynomial τ K} (hc : c ≠ 0) {m : ℕ}
    (hm : ∀ p, (c p).totalDegree ≤ m) : ∃ c' : ℕ → I → MvPolynomial τ K,
    (∀ l p, (c' l p).totalDegree ≤ (c p).totalDegree) ∧ ∀ a : τ → K, ∃ l ≤ m,
      (∃ p, MvPolynomial.eval a (c' l p) ≠ 0) ∧ ∀ M : I → MvPolynomial τ K, ∑ p, M p * c p = 0 →
        ∑ p, MvPolynomial.eval a (M p) * MvPolynomial.eval a (c' l p) = 0 := by
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hc
  obtain ⟨b, hb⟩ : ∃ b, MvPolynomial.eval b (c p₀) ≠ 0 := by
    by_contra! h
    exact hp₀ (MvPolynomial.funext fun y => by simp [h y])
  let v : τ → (MvPolynomial τ K)[X] := fun t =>
    C (MvPolynomial.X t) + C (MvPolynomial.C (b t) - MvPolynomial.X t) * X
  have hv : ∀ t, Lo 1 (v t) := fun t => ⟨by simp only [v]; compute_degree, fun l => by
    simp only [v, coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs with h0 h1 h1
    · omega
    · simp
    · rw [zero_add]; exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    · simp⟩
  refine ⟨fun l p => (MvPolynomial.aeval v (c p)).coeff l, fun l p => (lo_aeval hv _).2 l, fun a => ?_⟩
  let ψ : MvPolynomial τ K →+* K[X] :=
    (mapRingHom (MvPolynomial.eval a)).comp (MvPolynomial.aeval v).toRingHom
  have hψ : ∀ f l, (ψ f).coeff l = MvPolynomial.eval a ((MvPolynomial.aeval v f).coeff l) :=
    fun f l => coeff_map _ _
  have e : ∀ (s : K) f, (ψ f).eval s = MvPolynomial.eval (fun t => a t + (b t - a t) * s) f :=
    fun s f => by
      induction f using MvPolynomial.induction_on with
      | C r => simp [ψ]
      | add f g hf hg => simp only [map_add, eval_add, hf, hg]
      | mul_X f t hf => rw [map_mul, eval_mul, hf]; simp [ψ, v]
  have ex : ∃ l, ∃ p, (ψ (c p)).coeff l ≠ 0 := by
    by_contra! h
    have : ψ (c p₀) = 0 := Polynomial.ext fun l => h l p₀
    have e1 := e 1 (c p₀)
    rw [this] at e1
    exact hb (by simpa using e1.symm)
  obtain ⟨p₁, hp₁⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, ?_, ⟨p₁, hψ _ _ ▸ hp₁⟩, fun M hM => ?_⟩
  · exact (le_natDegree_of_ne_zero hp₁).trans
      (natDegree_map_le.trans ((lo_aeval hv _).1.trans (hm p₁)))
  · have := congrArg (fun f => (ψ f).coeff (Nat.find ex)) hM
    simp only [map_sum, map_mul, map_zero, finsetSum_coeff, coeff_zero] at this
    refine Eq.trans (sum_congr rfl fun p _ => ?_) this
    beta_reduce
    rw [coeff_mul, sum_eq_single (0, Nat.find ex), ← hψ, coeff_zero_eq_eval_zero, e]
    · simp
    · intro u hu hne
      have h1 := mem_antidiagonal.1 hu
      have h2 : u.2 < Nat.find ex := by
        by_contra h
        exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
      have := Nat.find_min ex h2
      rw [not_exists] at this
      rw [not_not.1 (this p), mul_zero]
    · simp

lemma add_pow_range {R : Type} [CommRing R] (a b : R) {i m : ℕ} (h : i < m) :
    (a + b) ^ i = ∑ s ∈ range m, a ^ s * b ^ (i - s) * i.choose s := by
  rw [add_pow]
  refine sum_subset (range_subset_range.2 h) fun s _ hs => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hs)]
  simp

/-- Vanishing to order `ω` at `(x, w)`. -/
lemma order (jj ii : I → ℕ) (e : I → K) {x w : K} {ω : ℕ}
    (h : ∀ s t, s + t < ω → ∑ p, x ^ (ii p - s) * (ii p).choose s *
      (w ^ (jj p - t) * (jj p).choose t) * e p = 0) {g : K[X]} (hg : g.eval x = w) :
    (X - C x) ^ ω ∣ ∑ p, C (e p) * X ^ ii p * g ^ jj p := by
  obtain ⟨q, hq⟩ : X - C x ∣ g - C w := dvd_iff_isRoot.2 (by simp [hg])
  let m := (∑ p, (ii p + jj p)) + 1
  have hm : ∀ p, ii p + jj p < m := fun p =>
    Nat.lt_succ_of_le (single_le_sum (f := fun p => ii p + jj p) (fun _ _ => Nat.zero_le _) (mem_univ p))
  have key : ∑ p, C (e p) * X ^ ii p * g ^ jj p = ∑ s ∈ range m, ∑ t ∈ range m,
      C (∑ p, x ^ (ii p - s) * (ii p).choose s * (w ^ (jj p - t) * (jj p).choose t) * e p) *
        ((X - C x) ^ (s + t) * q ^ t) := by
    simp only [map_sum, sum_mul]
    symm
    rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    have a := add_pow_range (X - C x) (C x) (i := ii p) (m := m) (by have := hm p; omega)
    have b := add_pow_range (g - C w) (C w) (i := jj p) (m := m) (by have := hm p; omega)
    rw [sub_add_cancel] at a b
    rw [a, b, hq, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [map_mul, map_pow, map_natCast, mul_pow, pow_add]
    ring
  rw [key]
  refine dvd_sum fun s _ => dvd_sum fun t _ => ?_
  by_cases hst : s + t < ω
  · rw [h s t hst]; simp
  · exact ((pow_dvd_pow _ (not_lt.1 hst)).mul_right _).mul_left _

lemma tri : ∀ ω : ℕ, ∑ m ∈ range ω, (m + 1) = (ω + 1).choose 2
  | 0 => by simp
  | ω + 1 => by rw [sum_range_succ, tri ω, Nat.choose_succ_succ' (ω + 1) 1, Nat.choose_one_right, add_comm]

/-- **Interpolation.** -/
theorem interp [Infinite K] {x : D → K} (hx : Function.Injective x) {W : D → MvPolynomial τ K}
    {d₃ N A ω d₁ d₂ : ℕ} (h3 : 1 ≤ d₃) (hW : ∀ u, (W u).totalDegree ≤ d₃) (hN : 1 ≤ N)
    (hs : Star (Fintype.card D) N A (Fintype.card τ) d₃ ω d₁ d₂) :
    ∃ E : ℕ → (MvPolynomial τ K)[X][X], (∀ i, (E i).natDegree ≤ d₁) ∧
      (∀ i, ∀ j ≤ d₁, ∀ u, (((E i).coeff j).coeff u).totalDegree + j ≤ d₂) ∧
      ∀ (a : τ → K) (g : K[X]), g.degree < N → A ≤ #(agr x W a g) →
        ∃ i ≤ d₂, spec a (E i) ≠ 0 ∧ (spec a (E i)).eval g = 0 := by
  obtain ⟨h12, hs⟩ := hs
  let I := Σ j : Fin (d₁ + 1), Fin (ω * A - (N - 1) * j)
  let jj : I → ℕ := fun p => p.1
  let ii : I → ℕ := fun p => p.2
  have hj : ∀ p, jj p ≤ d₁ := fun p => Nat.le_of_lt_succ p.1.2
  have hi : ∀ p, ii p + (N - 1) * jj p < ω * A := fun p => by
    have : ii p < ω * A - (N - 1) * jj p := p.2.2
    omega
  have inj : ∀ p p', jj p = jj p' → ii p = ii p' → p = p' := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h1 h2
    obtain rfl : j = j' := Fin.ext h1
    obtain rfl : i = i' := Fin.ext h2
    rfl
  have hd : ∀ j ≤ d₁, d₃ * j ≤ d₂ := fun j h => by nlinarith
  let M : D → ℕ → ℕ → I → MvPolynomial τ K := fun u s t p =>
    MvPolynomial.C (x u ^ (ii p - s) * (ii p).choose s * (jj p).choose t) * W u ^ (jj p - t)
  obtain ⟨c, c0, c1, c2⟩ := solve (J := D × Σ m : Fin ω, Fin (m + 1)) (fun p => d₂ - d₃ * jj p) d₂
    (fun q => M q.1 q.2.2 (q.2.1 - q.2.2)) (fun q p => by
      have a := hd _ (hj p)
      have b : (M q.1 q.2.2 (q.2.1 - q.2.2) p).totalDegree ≤ d₃ * jj p :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add, mul_comm]
          exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (hW _)))
      omega) (by
      rw [Fintype.card_prod, Fintype.card_sigma, Fintype.sum_sigma]
      simp only [Fintype.card_fin, jj, sum_const, card_univ, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun m => m + 1), tri, Fin.sum_univ_eq_sum_range (fun j =>
        (ω * A - (N - 1) * j) * (d₂ - d₃ * j + Fintype.card τ).choose (Fintype.card τ))]
      exact hs)
  obtain ⟨c', d1, d2⟩ := line c0 (m := d₂) fun p => (c1 p).trans (Nat.sub_le _ _)
  refine ⟨fun l => ∑ p, monomial (jj p) (monomial (ii p) (c' l p)),
    fun l => natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_monomial_le _).trans (hj p),
    fun l j hjd u => ?_, fun a g hg hA => ?_⟩
  · have a := hd j hjd
    have b : j ≤ d₃ * j := Nat.le_mul_of_pos_left _ h3
    refine Nat.add_le_of_le_sub (by omega) ?_
    rw [finsetSum_coeff, finsetSum_coeff]
    refine MvPolynomial.totalDegree_finsetSum_le fun p _ => ?_
    rw [coeff_monomial]
    split_ifs with h
    · rw [coeff_monomial]
      split_ifs
      · have := (d1 l p).trans (c1 p)
        simp only [h] at this
        omega
      · simp
    · simp
  obtain ⟨l, hl, ⟨p₀, hp₀⟩, rel⟩ := d2 a
  have sp : spec a (∑ p, monomial (jj p) (monomial (ii p) (c' l p))) =
      ∑ p, monomial (jj p) (monomial (ii p) (MvPolynomial.eval a (c' l p))) := by
    simp [spec, Polynomial.map_sum]
  refine ⟨l, hl, fun e => hp₀ ?_, ?_⟩
  · have := congrArg (fun F : K[X][X] => (F.coeff (jj p₀)).coeff (ii p₀)) (sp ▸ e)
    simp only [finsetSum_coeff, coeff_zero] at this
    rw [sum_eq_single p₀] at this
    · simpa using this
    · intro p _ hne
      rw [coeff_monomial]
      split_ifs with h
      · rw [coeff_monomial, ite_eq_right fun h' => hne (inj _ _ h h')]
      · simp
    · simp
  have ev : (spec a (∑ p, monomial (jj p) (monomial (ii p) (c' l p)))).eval g =
      ∑ p, C (MvPolynomial.eval a (c' l p)) * X ^ ii p * g ^ jj p := by
    rw [sp, eval_finsetSum]
    simp only [eval_monomial, C_mul_X_pow_eq_monomial]
  rw [ev]
  have dv : ∏ u ∈ agr x W a g, (X - C (x u)) ^ ω ∣
      ∑ p, C (MvPolynomial.eval a (c' l p)) * X ^ ii p * g ^ jj p := by
    refine Finset.prod_dvd_of_coprime (fun u _ u' _ h => ?_) fun u hu => ?_
    · exact (pairwise_coprime_X_sub_C hx h).pow
    · refine order jj ii _ (fun s t hst => ?_) (mem_filter.1 hu).2
      have := rel _ (c2 (u, ⟨⟨s + t, hst⟩, ⟨s, by simp only; omega⟩⟩))
      simp only [M, add_tsub_cancel_left, map_mul, map_pow, MvPolynomial.eval_C, map_natCast] at this
      rw [← this]
      exact sum_congr rfl fun p _ => by ring
  refine eq_zero_of_dvd_of_natDegree_lt dv ?_
  have gN : g.natDegree ≤ N - 1 := by
    by_cases g0 : g = 0
    · simp [g0]
    · have := (natDegree_lt_iff_degree_lt g0).2 hg
      omega
  rw [natDegree_prod_of_monic _ _ fun u _ => (monic_X_sub_C _).pow _]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul]
  have pos := hi p₀
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := ω * A - 1) fun p _ => ?_) ?_
  · have a1 := hi p
    have a2 : (g ^ jj p).natDegree ≤ (N - 1) * jj p :=
      natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ gN)
    have a3 := natDegree_C_mul_X_pow_le (MvPolynomial.eval a (c' l p)) (ii p)
    exact natDegree_mul_le.trans (by omega)
  · have : ω * A ≤ #(agr x W a g) * ω := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hA
    omega

end SeedParamCount
