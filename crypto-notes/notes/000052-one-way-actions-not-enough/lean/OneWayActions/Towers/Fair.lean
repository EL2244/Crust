import OneWayActions.Towers.Basic

/-!
# Fair samples

A fair sample estimates the mean of one bounded function. Here we see that it estimates many means at once, and that
independent fair samples make a fair sample of the product.
-/

noncomputable section
namespace OneWayActions
open Classical

variable {ι K K' : Type} {μ : Law K} {μ' : Law K'} {sample : K' → Law K} {ε : ℝ}

theorem IsFair.nonneg (fair : IsFair μ μ' sample ε) : 0 ≤ ε := by
  simpa using fair (fun _ => 0) (by simp)

theorem IsFair.mono (fair : IsFair μ μ' sample ε) {ε' : ℝ} (le : ε ≤ ε') : IsFair μ μ' sample ε' :=
  fun f bounded => (fair f bounded).trans le

/-! ## Many means at once -/

/-- Chebyshev's inequality, with a union bound. -/
theorem pr_exists_lt_abs_le (μ : Law K) (S : Finset ι) (X : ι → K → ℝ) {η : ℝ} (pos : 0 < η) :
    (μ.pr fun ω => ∃ i ∈ S, η < |X i ω|) ≤ (∑ i ∈ S, μ.ex fun ω => X i ω ^ 2) / η ^ 2 := by
  rw [Finset.sum_div]
  refine (μ.pr_exists_mem_le S _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (μ.pr_mono fun ω far => ?_).trans (μ.pr_ge_le (fun ω => sq_nonneg (X i ω)) (pow_pos pos 2))
  exact (pow_le_pow_left₀ pos.le far.le 2).trans_eq (sq_abs _)

/-- A fair sample is usually accurate for each of a few functions. -/
theorem IsFair.pr_inaccurate_le (fair : IsFair μ μ' sample ε) (S : Finset ι) (f : ι → K → ℝ)
    (bounded : ∀ i ω, |f i ω| ≤ 1) {η : ℝ} (pos : 0 < η) :
    (μ'.pr fun ω' => ∃ i ∈ S, η < |(sample ω').ex (f i) - μ.ex (f i)|) ≤ S.card * ε / η ^ 2 := by
  refine (pr_exists_lt_abs_le μ' S _ pos).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg η))
  simpa using Finset.sum_le_sum (s := S) fun i _ => fair (f i) (bounded i)

/-- A fair sample estimates functions of any size. -/
theorem IsFair.scale (fair : IsFair μ μ' sample ε) {L : ℝ} (pos : 0 < L) (f : K → ℝ) (bounded : ∀ ω, |f ω| ≤ L) :
    (μ'.ex fun ω' => ((sample ω').ex f - μ.ex f) ^ 2) ≤ ε * L ^ 2 := by
  have scaled := fair (fun ω => f ω / L) fun ω => by rw [abs_div, abs_of_pos pos, div_le_one pos]; exact bounded ω
  simp only [Law.ex_div_const, ← sub_div, div_pow] at scaled
  exact (div_le_iff₀ (pow_pos pos 2)).1 scaled

/-- However many functions there are, if their absolute values add up to at most `L`, then their total error has the
same bound as that of one function of size `L`. For it is the mean error of their sum with random signs. -/
theorem IsFair.sum_le (fair : IsFair μ μ' sample ε) {L : ℝ} (pos : 0 < L) (S : Finset ι) (f : ι → K → ℝ)
    (bounded : ∀ ω, ∑ i ∈ S, |f i ω| ≤ L) :
    (∑ i ∈ S, μ'.ex fun ω' => ((sample ω').ex (f i) - μ.ex (f i)) ^ 2) ≤ ε * L ^ 2 := by
  let error (g : K → ℝ) : ℝ := μ'.ex fun ω' => ((sample ω').ex g - μ.ex g) ^ 2
  have parallelogram (g h : K → ℝ) :
      error (fun ω => g ω + h ω) + error (fun ω => g ω - h ω) = 2 * (error g + error h) := by
    simp only [error]
    rw [← Law.ex_add, ← Law.ex_add, ← Law.ex_const_mul]
    refine μ'.ex_congr fun ω' => ?_
    simp only [Law.ex_add, Law.ex_sub]
    ring
  -- Choose the signs one at a time. The function `g` is the signed sum so far.
  suffices general : ∀ g : K → ℝ, (∀ ω, |g ω| + ∑ i ∈ S, |f i ω| ≤ L) → error g + ∑ i ∈ S, error (f i) ≤ ε * L ^ 2 by
    simpa [error] using general (fun _ => 0) (by simpa using bounded)
  clear bounded
  induction S using Finset.induction_on with
  | empty => exact fun g bounded => by simpa using fair.scale pos g (by simpa using bounded)
  | insert i S new ih =>
    intro g bounded
    simp only [Finset.sum_insert new] at bounded ⊢
    have plus := ih (fun ω => g ω + f i ω) fun ω => by linarith [bounded ω, abs_add_le (g ω) (f i ω)]
    have minus := ih (fun ω => g ω - f i ω) fun ω => by linarith [bounded ω, abs_sub (g ω) (f i ω)]
    linarith [parallelogram g (f i)]

/-- To bound the probability of a union, it is enough to bound that of its finite parts. -/
theorem pr_exists_le_of_finset (μ : Law K) {E : ι → K → Prop} {p : ℝ}
    (finite : ∀ S : Finset ι, (μ.pr fun ω => ∃ i ∈ S, E i ω) ≤ p) : (μ.pr fun ω => ∃ i, E i ω) ≤ p := by
  refine (μ.pr_mono_support fun ω mem h => ?_).trans
    (finite (μ.support.biUnion fun ω => if h : ∃ i, E i ω then {h.choose} else ∅))
  exact ⟨h.choose, Finset.mem_biUnion.2 ⟨ω, mem, by simp [h]⟩, h.choose_spec⟩

/-- Take any number of functions with values in `[0, 1]`, of which few are large at any one point. Then usually none of them
has a large mean in the sample and a small true mean. We keep only the large values, the paper's `F⁺` in Lemma 6.4. -/
theorem IsFair.pr_overrated_le (fair : IsFair μ μ' sample ε) {θ : ℝ} (pos : 0 < θ) (f : ι → K → ℝ)
    (nonneg : ∀ i ω, 0 ≤ f i ω) (bounded : ∀ i ω, f i ω ≤ 1)
    (few : ∀ ω (S : Finset ι), (∀ i ∈ S, θ / 4 ≤ f i ω) → S.card ≤ 2 / (θ / 4)) :
    (μ'.pr fun ω' => ∃ i, θ / 2 ≤ (sample ω').ex (f i) ∧ μ.ex (f i) < θ / 8) ≤ 4096 * ε / θ ^ 4 := by
  let large (i : ι) (ω : K) : ℝ := if θ / 4 ≤ f i ω then f i ω else 0
  have between (i : ι) (ω : K) : f i ω - θ / 4 ≤ large i ω ∧ large i ω ≤ f i ω := by
    simp only [large]
    split_ifs <;> constructor <;> linarith [nonneg i ω]
  refine pr_exists_le_of_finset μ' fun S => ?_
  have total (ω : K) : ∑ i ∈ S, |large i ω| ≤ 2 / (θ / 4) := by
    refine le_trans ?_ (few ω {i ∈ S | θ / 4 ≤ f i ω} fun i mem => (Finset.mem_filter.1 mem).2)
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [large]
    split_ifs
    · exact (abs_of_nonneg (nonneg i ω)).trans_le (bounded i ω)
    · exact abs_zero.le
  calc _ ≤ μ'.pr fun ω' => ∃ i ∈ S, θ / 8 < |(sample ω').ex (large i) - μ.ex (large i)| := by
        refine μ'.pr_mono fun ω' ⟨i, mem, high, low⟩ => ⟨i, mem, lt_of_lt_of_le ?_ (le_abs_self _)⟩
        have inSample := (sample ω').ex_mono fun ω => (between i ω).1
        rw [Law.ex_sub, Law.ex_const] at inSample
        linarith [μ.ex_mono fun ω => (between i ω).2]
    _ ≤ ε * (2 / (θ / 4)) ^ 2 / (θ / 8) ^ 2 :=
        (pr_exists_lt_abs_le μ' S _ (by positivity)).trans
          (div_le_div_of_nonneg_right (fair.sum_le (by positivity) S large total) (sq_nonneg _))
    _ = 4096 * ε / θ ^ 4 := by
        field_simp
        ring

/-! ## Independent samples

We replace the samples by the true laws one at a time, and add up the errors. -/

/-- The triangle inequality for mean squares. -/
theorem ex_add_sq_le (μ : Law K) {X Y : K → ℝ} {a : ℝ} (nonneg : 0 ≤ a) (first : (μ.ex fun ω => X ω ^ 2) ≤ a ^ 2 * ε)
    (second : (μ.ex fun ω => Y ω ^ 2) ≤ ε) : (μ.ex fun ω => (X ω + Y ω) ^ 2) ≤ (a + 1) ^ 2 * ε := by
  have squares := μ.ex_nonneg _ fun ω => sq_nonneg (Y ω)
  have error_nonneg := squares.trans second
  have cross : (μ.ex fun ω => X ω * Y ω) ≤ a * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg nonneg error_nonneg)).2
    exact (μ.ex_mul_sq_le X Y).trans ((mul_le_mul first second squares (by positivity)).trans_eq (by ring))
  simp only [add_sq, mul_assoc, Law.ex_add, Law.ex_const_mul]
  linarith

/-- A fair sample estimates a function that has some independent randomness of its own. -/
theorem IsFair.average {O : Type} (fair : IsFair μ μ' sample ε) (ν : Law O) (f : O → K → ℝ) (bounded : ∀ o ω, |f o ω| ≤ 1) :
    (μ'.ex fun ω' => ((ν.ex fun o => (sample ω').ex (f o)) - ν.ex fun o => μ.ex (f o)) ^ 2) ≤ ε := by
  simp only [ν.ex_comm _ f]
  exact fair _ fun ω => ν.abs_ex_le_const fun o => bounded o ω

/-- Two independent fair samples. -/
theorem IsFair.prod {O O' : Type} {ν : Law O} {ν' : Law O'} {other : O' → Law O} (first : IsFair ν ν' other ε)
    (second : IsFair μ μ' sample ε) : IsFair (ν.prod μ) (ν'.prod μ') (fun ω => (other ω.1).prod (sample ω.2)) (4 * ε) := by
  intro f bounded
  have total := ex_add_sq_le (ε := ε) (ν'.prod μ') zero_le_one
    (X := fun ω => ((other ω.1).prod μ).ex f - (ν.prod μ).ex f)
    (Y := fun ω => ((other ω.1).prod (sample ω.2)).ex f - ((other ω.1).prod μ).ex f)
    (by simpa [Law.ex_prod] using first _ fun o => μ.abs_ex_le_const fun ω => bounded (o, ω))
    (ν'.ex_le_const fun o' => second.average (other o') _ fun o ω => bounded (o, ω))
  simp only [sub_add_sub_cancel'] at total
  linarith

/-- Any number of independent fair samples. -/
theorem IsFair.pi [Fintype ι] {K K' : ι → Type} {μ : ∀ i, Law (K i)} {μ' : ∀ i, Law (K' i)}
    {sample : ∀ i, K' i → Law (K i)} (fair : ∀ i, IsFair (μ i) (μ' i) (sample i) ε) :
    IsFair (.pi μ) (.pi μ') (fun ω' => .pi fun i => sample i (ω' i)) (Fintype.card ι ^ 2 * ε) := by
  intro f bounded
  let hybrid (S : Finset ι) (ω' : ∀ i, K' i) (i : ι) : Law (K i) := if i ∈ S then sample i (ω' i) else μ i
  suffices general : ∀ S : Finset ι,
      ((Law.pi μ').ex fun ω' => ((Law.pi (hybrid S ω')).ex f - (Law.pi μ).ex f) ^ 2) ≤ (S.card : ℝ) ^ 2 * ε by
    simpa [hybrid] using general Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hybrid]
  | insert i S new ih =>
    have step : ((Law.pi μ').ex fun ω' =>
        ((Law.pi (hybrid (insert i S) ω')).ex f - (Law.pi (hybrid S ω')).ex f) ^ 2) ≤ ε := by
      rw [Law.ex_pi_update μ' i]
      refine Law.ex_le_const _ fun ω' => ?_
      have after (k : K' i) :
          hybrid (insert i S) (Function.update ω' i k) = Function.update (hybrid S ω') i (sample i k) := by
        funext j
        obtain rfl | ne := eq_or_ne j i <;> simp [hybrid, *]
      have before (k : K' i) : hybrid S (Function.update ω' i k) = Function.update (hybrid S ω') i (μ i) := by
        funext j
        obtain rfl | ne := eq_or_ne j i <;> simp [hybrid, *]
      simp only [after, before, Law.pi_update]
      exact (fair i).average _ (fun ω k => f (Function.update ω i k)) fun _ _ => bounded _
    simpa [Finset.card_insert_of_notMem new] using ex_add_sq_le _ (Nat.cast_nonneg _) ih step

end OneWayActions
