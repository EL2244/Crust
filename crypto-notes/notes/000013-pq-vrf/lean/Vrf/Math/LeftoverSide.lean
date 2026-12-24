import Common.Tools.StatDist
/-! # The leftover hash lemma with side information

A world `ω` is uniform on a finite type. It gives a public value and a source. Some public values are good. If no
guess from the public value finds the source, on good values, with chance above `ε`, then a universal hash of the
source is within `β + √(|Y| ε) / 2` of uniform given the public value and the hash's key, where `β` bounds the chance
of a value that is not good. -/
noncomputable section
namespace Vrf.Math
open Classical Common Finset
open scoped BigOperators

/-- The fraction of a finite type on which `E` holds. -/
def frac {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := 𝔼 ω, if E ω then (1 : ℝ) else 0

theorem frac_eq_card {Ω : Type} [Fintype Ω] (E : Ω → Prop) [d : DecidablePred E] :
    frac E = #{ω | E ω} / (Fintype.card Ω : ℝ) := by
  obtain rfl : d = fun _ => propDecidable _ := Subsingleton.elim _ _
  simp [frac, Fintype.expect_eq_sum_div_card]

theorem event_unif {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Set Ω) :
    ((unif Ω).toOuterMeasure E).toReal = frac (· ∈ E) := by
  rw [frac_eq_card, unif, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp [Fintype.card_subtype]

theorem event_unif_map {Ω β : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → β) (E : Set β) :
    (((unif Ω).map f).toOuterMeasure E).toReal = frac fun ω => f ω ∈ E := by
  rw [PMF.toOuterMeasure_map_apply, event_unif]; rfl

variable {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y]

/-- Two different arguments have one hash under at most a fraction `1/|Y|` of the keys. -/
def Universal (h : K → X → Y) : Prop :=
  ∀ x x', x ≠ x' → #{k | h k x = h k x'} * Fintype.card Y ≤ Fintype.card K

theorem Universal.squares [Nonempty Y] {h : K → X → Y} (hu : Universal h) {μ : X → ℝ} (h0 : ∀ x, 0 ≤ μ x) {m : ℝ}
    (hm : ∀ x, μ x ≤ m) :
    ∑ k, ∑ y, ((∑ x, if h k x = y then μ x else 0) - (∑ x, μ x) / Fintype.card Y) ^ 2 ≤
      Fintype.card K * (m * ∑ x, μ x) := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set q := ∑ x, μ x with hq
  have e1 k : ∑ y, (∑ x, if h k x = y then μ x else 0) = q := by rw [sum_comm]; simp [hq]
  have e2 k : ∑ y, (∑ x, if h k x = y then μ x else 0) ^ 2 =
      ∑ x, ∑ x', if h k x = h k x' then μ x * μ x' else 0 := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [sum_eq_single (h k x)] <;> simp +contextual [eq_comm]
  have e3 k : ∑ y, ((∑ x, if h k x = y then μ x else 0) - q / Fintype.card Y) ^ 2 =
      (∑ x, ∑ x', if h k x = h k x' then μ x * μ x' else 0) - q ^ 2 / Fintype.card Y := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, e2, ← sum_mul, ← mul_sum, e1]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  have e4 x x' : (∑ k, if h k x = h k x' then μ x * μ x' else 0) ≤
      Fintype.card K * ((if x = x' then m * μ x' else 0) + μ x * μ x' / Fintype.card Y) := by
    have p := mul_nonneg (h0 x) (h0 x')
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    split_ifs with e
    · subst e
      simp only [filter_true, card_univ]
      gcongr
      have := mul_le_mul_of_nonneg_right (hm x) (h0 x)
      have := div_nonneg p hY.le
      linarith
    · have : (#{k | h k x = h k x'} : ℝ) * Fintype.card Y ≤ Fintype.card K := by exact_mod_cast hu x x' e
      rw [zero_add, mul_div_assoc', le_div_iff₀ hY]
      nlinarith
  simp_rw [e3, sum_sub_distrib]
  rw [sum_comm]
  have : ∑ x, ∑ k, (∑ x', if h k x = h k x' then μ x * μ x' else 0) ≤
      Fintype.card K * (m * q + q ^ 2 / Fintype.card Y) := by
    calc _ ≤ ∑ x, ∑ x', (Fintype.card K : ℝ) * ((if x = x' then m * μ x' else 0) + μ x * μ x' / Fintype.card Y) :=
          sum_le_sum fun x _ => by rw [sum_comm]; exact sum_le_sum fun x' _ => e4 x x'
      _ = _ := by
          simp_rw [← mul_sum, sum_add_distrib, ← sum_div, ← sum_mul_sum]
          simp [← mul_sum, hq, sq]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem Universal.weighted [Nonempty K] [Nonempty Y] {h : K → X → Y} (hu : Universal h) {μ : X → ℝ}
    (h0 : ∀ x, 0 ≤ μ x) {m : ℝ} (hm : ∀ x, μ x ≤ m) (g : K → Y → ℝ) (hg : ∀ k y, g k y ^ 2 ≤ 1 / 4) :
    𝔼 k, ((∑ x, μ x * g k (h k x)) - (∑ x, μ x) * 𝔼 y, g k y) ≤ √(Fintype.card Y) / 2 * (√m * √(∑ x, μ x)) := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  set q := ∑ x, μ x with hq
  let d : K × Y → ℝ := fun z => (∑ x, if h z.1 x = z.2 then μ x else 0) - q / Fintype.card Y
  have e k : (∑ x, μ x * g k (h k x)) - q * 𝔼 y, g k y = ∑ y, d (k, y) * g k y := by
    simp_rw [d, sub_mul, sum_sub_distrib, sum_mul, Fintype.expect_eq_sum_div_card, ← mul_sum]
    rw [sum_comm]
    congr 1
    · simp
    · ring
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ d fun z => g z.1 z.2
  have b1 : ∑ z, d z ^ 2 ≤ Fintype.card K * (m * q) := by
    rw [Fintype.sum_prod_type]; exact hu.squares h0 hm
  have b2 : ∑ z : K × Y, g z.1 z.2 ^ 2 ≤ Fintype.card K * (Fintype.card Y / 2 ^ 2) := by
    refine (sum_le_sum fun z _ => hg z.1 z.2).trans (le_of_eq ?_)
    simp; ring
  simp_rw [e, Fintype.expect_eq_sum_div_card, div_le_iff₀ hK]
  rw [← Fintype.sum_prod_type']
  refine cs.trans ((mul_le_mul (Real.sqrt_le_sqrt b1) (Real.sqrt_le_sqrt b2) (by positivity) (by positivity)).trans ?_)
  rw [Real.sqrt_mul hK.le, Real.sqrt_mul hK.le, Real.sqrt_div hY.le, Real.sqrt_sq (by norm_num),
    Real.sqrt_mul' _ (sum_nonneg fun x _ => h0 x)]
  have := Real.mul_self_sqrt hK.le
  exact le_of_eq (by linear_combination (√m * √q * (√(Fintype.card Y) / 2)) * this)

/-- The lemma for tests with values in `[-1/2, 1/2]`. -/
theorem leftover_test {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty K] [Nonempty X] [Nonempty Y]
    {h : K → X → Y} (hu : Universal h) (pub : Ω → A) (src : Ω → X) (G : A → Prop) {ε β : ℝ}
    (guess : ∀ γ : A → X, frac (fun ω => G (pub ω) ∧ src ω = γ (pub ω)) ≤ ε) (bad : frac (fun ω => ¬ G (pub ω)) ≤ β)
    (g : A → K → Y → ℝ) (hg : ∀ a k y, |g a k y| ≤ 1 / 2) :
    𝔼 ω, 𝔼 k, (g (pub ω) k (h k (src ω)) - 𝔼 y, g (pub ω) k y) ≤ β + √(Fintype.card Y * ε) / 2 := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let μ : A → X → ℝ := fun a x => frac fun ω => G (pub ω) ∧ pub ω = a ∧ src ω = x
  have h0 a x : 0 ≤ μ a x := expect_nonneg fun _ _ => by positivity
  have key (φ : A → X → ℝ) : ∑ a, ∑ x, μ a x * φ a x = 𝔼 ω, if G (pub ω) then φ (pub ω) (src ω) else 0 := by
    simp_rw [μ, frac, expect_mul, ← expect_sum_comm]
    refine expect_congr rfl fun ω _ => ?_
    rw [sum_eq_single (pub ω), sum_eq_single (src ω)] <;> simp +contextual [eq_comm]
  choose γ hγ using fun a => Finite.exists_max (μ a)
  have sm : ∑ a, μ a (γ a) ≤ ε := by
    have := key fun a x => if x = γ a then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    refine this.trans_le (le_of_eq_of_le (expect_congr rfl fun ω _ => ?_) (guess γ))
    by_cases G (pub ω) <;> simp [*]
  have sq : ∑ a, ∑ x, μ a x ≤ 1 := by
    have := key fun _ _ => 1
    simp only [mul_one] at this
    exact this.trans_le (expect_le univ_nonempty fun ω _ => by split_ifs <;> norm_num)
  let φ : A → X → ℝ := fun a x => 𝔼 k, (g a k (h k x) - 𝔼 y, g a k y)
  have φ1 a x : φ a x ≤ 1 := expect_le univ_nonempty fun k _ => by
    have := (abs_le.1 (hg a k (h k x))).2
    have : -(1 / 2 : ℝ) ≤ 𝔼 y, g a k y := le_expect univ_nonempty fun y _ => (abs_le.1 (hg a k y)).1
    linarith
  have good : ∑ a, ∑ x, μ a x * φ a x ≤ √(Fintype.card Y * ε) / 2 := by
    calc _ = ∑ a, 𝔼 k, ((∑ x, μ a x * g a k (h k x)) - (∑ x, μ a x) * 𝔼 y, g a k y) := by
          refine sum_congr rfl fun a _ => ?_
          simp_rw [φ, sum_mul, ← sum_sub_distrib, ← mul_sub, expect_sum_comm, ← mul_expect]
      _ ≤ ∑ a, √(Fintype.card Y) / 2 * (√(μ a (γ a)) * √(∑ x, μ a x)) :=
          sum_le_sum fun a _ => hu.weighted (h0 a) (hγ a) (g a) fun k y => by
            have := abs_le.1 (hg a k y); nlinarith
      _ ≤ √(Fintype.card Y) / 2 * (√ε * √1) := by
          rw [← mul_sum]
          gcongr
          exact (Real.sum_sqrt_mul_sqrt_le _ (fun a => h0 a _) fun a => sum_nonneg fun x _ => h0 a x).trans
            (by gcongr)
      _ = _ := by rw [Real.sqrt_mul (by positivity)]; simp; ring
  calc _ ≤ 𝔼 ω, ((if ¬ G (pub ω) then 1 else 0) + if G (pub ω) then φ (pub ω) (src ω) else 0) :=
        expect_le_expect fun ω _ => by
          by_cases G (pub ω) <;> simp only [*, not_true, not_false_iff, if_true, if_false, zero_add, add_zero]
          exacts [le_rfl, φ1 _ _]
    _ ≤ _ := by rw [expect_add_distrib, ← key]; exact add_le_add (le_of_eq_of_le (expect_congr rfl fun ω _ => by congr) bad) good

/-- **The leftover hash lemma with side information.** -/
theorem leftover_side {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty K] [Nonempty X] [Nonempty Y]
    {h : K → X → Y} (hu : Universal h) (pub : Ω → A) (src : Ω → X) (G : A → Prop) {ε β : ℝ}
    (guess : ∀ γ : A → X, frac (fun ω => G (pub ω) ∧ src ω = γ (pub ω)) ≤ ε)
    (bad : frac (fun ω => ¬ G (pub ω)) ≤ β) :
    statDist ((unif (Ω × K)).map fun z => (pub z.1, z.2, h z.2 (src z.1)))
      ((unif ((Ω × K) × Y)).map fun z => (pub z.1.1, z.1.2, z.2)) ≤ β + √(Fintype.card Y * ε) / 2 := by
  refine statDist_le_of_events fun E => ?_
  have := leftover_test hu pub src G guess bad (fun a k y => (if (a, k, y) ∈ E then 1 else 0) - 1 / 2)
    fun a k y => by split_ifs <;> norm_num [abs_of_nonneg]
  rw [event_unif_map, event_unif_map]
  simp only [frac, ← univ_product_univ, expect_product]
  simp only [expect_sub_distrib, Fintype.expect_const] at this
  linarith

end Vrf.Math
