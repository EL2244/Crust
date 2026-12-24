import PrivacyLifting.RepeatedTrials
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y V Ω U : Type}

theorem pair_iid [Fintype U] {Q : U → ℝ} (hQ : IsLaw Q) (f : U → V) {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    pr (iid Q k) (fun b => f (b i) = f (b j)) = pr (both Q Q) (fun z => f z.1 = f z.2) := by
  rw [pr_both]
  simp only [pr_eq]
  exact marg2 hQ i j hij.symm (fun u u' => ind (f u = f u'))
theorem one_iid [Fintype U] {Q : U → ℝ} (hQ : IsLaw Q) (E : U → Prop) {k : ℕ} (i : Fin k) :
    pr (iid Q k) (fun b => E (b i)) = pr Q E := by
  rw [pr_eq, pr_eq]; exact marg1 hQ i (fun u => ind (E u))
theorem cap {m A c r : ℝ} (h1 : m ≤ 1) (h2 : m ≤ A + c) (hA : 0 ≤ A) (h : min 1 c ≤ r) : m ≤ A + r := by
  rcases min_le_iff.mp h with h | h <;> linarith

theorem searchSame : SearchSame := by
  intro W V _ _ h T N N' τ hT hτ U two e tie col miss
  obtain ⟨v1, v2⟩ := searchSameColl W V h T N N' τ hT hτ
  refine ⟨v1, v2, fun n hn => ?_⟩
  have hU : IsLaw U := law_both hT hT
  have hν : IsLaw (both T U) := law_both hT hU
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have r0 := pr_nonneg (law_both hT (law_iid hU n)) (fun z => Rep fun i => h (z.1, z.2 i))
  rcases Nat.eq_zero_or_pos N' with rfl | hk
  · have v : miss ≤ 4 * τ + 2 * ((0 : ℕ) : ℝ) * (tie + col) + e := v2
    simp only [Nat.cast_zero, mul_zero, zero_mul] at v
    linarith
  let Lt : V → Prop := fun v => pr (both T U) (fun x => h x = v) < τ / Fintype.card V
  have per : ∀ w, pr (both (iid U N') (iid (both T U) N)) (fun z => Miss (fun i => h (w, z.1 i)) (fun j => h (z.2 j))) ≤
      (2 * pr U (fun u => Lt (h (w, u))) + e) + 5 * pr (iid U n) (fun b => Rep fun i => h (w, b i)) := fun w => by
    have g0 := pr_nonneg (law_both hU hU) (fun z => h (w, z.1) = h (w, z.2))
    have := core hν (law_iid hU N') h N (fun b i => h (w, b i)) (t := τ / Fintype.card V) (B := e) hk (by positivity) g0 e0
      (fun m m0 m1 => (pow_le_exp N m0 m1).trans (le_of_eq (by simp only [e]; congr 1; ring)))
      (fun i => (one_iid hU (fun u => Lt (h (w, u))) i).le) (fun i j hij => (pair_iid hU (fun u => h (w, u)) i j hij).le)
    have l0 := pr_nonneg hU (fun u => Lt (h (w, u)))
    have : 0 ≤ (N' : ℝ) * pr (both U U) (fun z => h (w, z.1) = h (w, z.2)) := by positivity
    exact cap (pr_le_one (law_both (law_iid hU N') (law_iid hν N)) _) (by linarith) (by linarith)
      (rep (W × W) V U (fun u => h (w, u)) N' n hU hn)
  have m1 : miss = ∑ w, T w * pr (both (iid U N') (iid (both T U) N))
      (fun z => Miss (fun i => h (w, z.1 i)) (fun j => h (z.2 j))) := by
    simp only [miss]
    rw [pr_both, Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [pr_both, mul_sum]
    exact sum_congr rfl fun b _ => mul_assoc _ _ _
  have l1 : ∑ w, T w * pr U (fun u => Lt (h (w, u))) ≤ τ := by
    rw [← pr_both T U (fun x => Lt (h x)), pr_push (both T U) h Lt]
    exact light V (fun v => pr (both T U) (fun x => h x = v)) τ hτ
  rw [m1, pr_both]
  refine (avg_le hT per).trans ?_
  have : ∑ w, T w * ((2 * pr U (fun u => Lt (h (w, u))) + e) + 5 * pr (iid U n) (fun b => Rep fun i => h (w, b i))) =
      2 * ∑ w, T w * pr U (fun u => Lt (h (w, u))) + (∑ w, T w) * e +
        5 * ∑ w, T w * pr (iid U n) (fun b => Rep fun i => h (w, b i)) := by
    rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [this, hT.2]
  linarith

/-- One spread word: an exponential moment replaces Markov on the light places. -/
theorem spread [Fintype X] [Fintype U] {ν : X → ℝ} {Q : U → ℝ} (hν : IsLaw ν) (hQ : IsLaw Q) (g : X → V) (f : U → V)
    (k l n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hn : 2 * √k + 1 ≤ n) (hb : pr Q (fun u => pr ν (fun x => g x = f u) < δ / 2) ≤ 1 / 8) :
    pr (both (iid Q k) (iid ν l)) (fun z => Miss (fun i => f (z.1 i)) (fun j => g (z.2 j))) ≤
      (Real.exp (-k / 32) + Real.exp (-δ * l * k / 4)) + 5 * pr (iid Q n) (fun b => Rep fun i => f (b i)) := by
  refine cap (pr_le_one (law_both (law_iid hQ k) (law_iid hν l)) _) ?_ (by positivity) (rep U V Q f k n hQ hn)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := pr_le_one (law_both (law_iid hQ 0) (law_iid hν l)) (fun z => Miss (fun i => f (z.1 i)) (fun j => g (z.2 j)))
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Real.exp_zero]
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let Lt : V → Prop := fun v => pr ν (fun x => g x = v) < δ / 2
  let θ : ℝ := Real.log (6 / 5)
  have θ0 : 0 ≤ θ := Real.log_nonneg (by norm_num)
  let φ : U → ℝ := fun u => Real.exp (θ * (4 * ind (Lt (f u)) - 1))
  have B0 := (Real.exp_pos (-δ * l * k / 4)).le
  have pt : ∀ a : Fin k → U, pr (iid ν l) (fun b => Miss (fun i => f (a i)) (fun j => g (b j))) ≤
      ∏ i, φ (a i) + 4 / k * dup (fun i => f (a i)) + Real.exp (-δ * l * k / 4) := fun a => by
    obtain ⟨G, hG, hc⟩ := distinct (fun i => f (a i)) Lt
    have d0 := dup_nonneg (fun i => f (a i))
    have n1 : 0 ≤ ∏ i, φ (a i) := prod_nonneg fun i _ => (Real.exp_pos _).le
    have n2 : 0 ≤ 4 / (k : ℝ) * dup (fun i => f (a i)) := by positivity
    have one := pr_le_one (law_iid hν l) (fun b => Miss (fun i => f (a i)) (fun j => g (b j)))
    by_cases h : (k : ℝ) / 2 ≤ G.card
    · obtain ⟨m, m0, m1, e⟩ := fixed hν g (fun i => f (a i)) l G (fun v hv => (hG v hv).1)
      have w : (G.card : ℝ) * (δ / 2) ≤ ∑ v ∈ G, pr ν (fun x => g x = v) := by
        have := card_nsmul_le_sum G (fun v => pr ν (fun x => g x = v)) (δ / 2) (fun v hv => not_lt.mp (hG v hv).2)
        simpa using this
      have := pow_le_exp (s := δ * k / 4) l m0 (by nlinarith [mul_le_mul_of_nonneg_right h hδ])
      have e2 : (l : ℝ) * (-(δ * k / 4)) = -δ * l * k / 4 := by ring
      rw [e2] at this
      rw [e]; linarith
    by_cases h2 : (k : ℝ) / 4 ≤ dup (fun i => f (a i))
    · have : 1 ≤ 4 / (k : ℝ) * dup (fun i => f (a i)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk']; linarith
      linarith
    · have : 1 ≤ ∏ i, φ (a i) := by
        simp only [φ]
        rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, ← mul_sum]
        refine Real.one_le_exp (mul_nonneg θ0 ?_)
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith [not_le.mp h, not_le.mp h2]
      linarith
  have mom : ∑ u, Q u * φ u ≤ 1 - 1 / 32 := by
    have eθ : Real.exp θ = 6 / 5 := Real.exp_log (by norm_num)
    calc _ ≤ ∑ u, Q u * (5 / 6 + ind (Lt (f u))) := avg_le hQ fun u => by
          simp only [φ]
          by_cases c : Lt (f u)
          · rw [ind_pos c, show θ * (4 * 1 - 1) = (3 : ℕ) * θ by push_cast; ring, Real.exp_nat_mul, eθ]; norm_num
          · rw [ind_neg c, show θ * (4 * 0 - 1) = -θ by ring, Real.exp_neg, eθ]; norm_num
      _ = 5 / 6 + pr Q (fun u => Lt (f u)) := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hQ.2, one_mul]; rw [pr_eq]
      _ ≤ _ := by have : pr Q (fun u => Lt (f u)) ≤ 1 / 8 := hb
                  linarith
  have l1 := pow_le_exp k (sum_nonneg fun u _ => mul_nonneg (hQ.1 u) (Real.exp_pos _).le) mom
  rw [← sum_iid_prod, show (k : ℝ) * -(1 / 32) = -k / 32 by ring] at l1
  have l2 := dup_avg (iid Q k) (fun a i => f (a i)) (pr_nonneg (law_both hQ hQ) (fun z => f z.1 = f z.2))
    (fun i j hij => (pair_iid hQ f i j hij).le)
  generalize pr (both Q Q) (fun z => f z.1 = f z.2) = γ at l2 ⊢
  rw [pr_both]
  refine (avg_le (law_iid hQ k) pt).trans ?_
  have e : ∑ a, iid Q k a * (∏ i, φ (a i) + 4 / k * dup (fun i => f (a i)) + Real.exp (-δ * l * k / 4)) =
      ∑ a, iid Q k a * ∏ i, φ (a i) + 4 / k * ∑ a, iid Q k a * dup (fun i => f (a i)) +
        (∑ a, iid Q k a) * Real.exp (-δ * l * k / 4) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have l3 := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ 4 / k by positivity)
  have e3 : 4 / (k : ℝ) * (k * k * γ / 2) = 2 * k * γ := by field_simp; ring
  rw [e, (law_iid hQ k).2]
  linarith

theorem pr_union [Fintype X] {p : X → ℝ} (hp : IsLaw p) {ρ : ℕ} (E : Fin ρ → X → Prop) :
    pr p (fun x => ∃ r, E r x) ≤ ∑ r, pr p (E r) := by
  simp only [pr_eq]
  rw [sum_comm]
  simp only [← mul_sum]
  refine avg_le hp fun x => ?_
  by_cases h : ∃ r, E r x
  · obtain ⟨r, hr⟩ := id h
    have := single_le_sum (f := fun r => ind (E r x)) (fun _ _ => ind_nonneg _) (mem_univ r)
    simp only [ind_pos hr] at this
    rwa [ind_pos h]
  · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _

theorem searchAny : SearchAny := by
  intro W V Ω _ _ _ h T Q μ N N' n ρ w εR ε' hT hQ hμ hn ν δ π hR hε
  have hν : IsLaw ν := law_both hT (law_both hT hT)
  have hδ : 0 ≤ δ := by positivity
  have hL := law_both (law_iid (law_iid hQ N') ρ) (law_iid hν N)
  set A := Real.exp (-N' / 32) + Real.exp (-δ * N * N' / 4) with hA
  have A0 : 0 ≤ A := by positivity
  have pt : ∀ ω, pr (both (iid (iid Q N') ρ) (iid ν N))
      (fun z => ∃ r, Miss (fun i => h (w ω r, z.1 r i)) (fun j => h (z.2 j))) ≤
      ind (∃ r, 1 / 8 < pr Q (fun u => π (h (w ω r, u)) < δ / 2)) +
        ∑ r, (A + 5 * pr (iid Q n) (fun b => Rep fun i => h (w ω r, b i))) := fun ω => by
    by_cases c : ∃ r, 1 / 8 < pr Q (fun u => π (h (w ω r, u)) < δ / 2)
    · rw [ind_pos c]
      exact (pr_le_one hL _).trans (le_add_of_nonneg_right (sum_nonneg fun r _ =>
        add_nonneg A0 (mul_nonneg (by norm_num) (pr_nonneg (law_iid hQ n) _))))
    · rw [ind_neg c, zero_add]
      refine (pr_union hL (fun r z => Miss (fun i => h (w ω r, z.1 r i)) (fun j => h (z.2 j)))).trans (sum_le_sum fun r _ => ?_)
      refine le_trans (le_of_eq ?_) (spread hν hQ h (fun u => h (w ω r, u)) N' N n hδ hn (not_lt.mp fun d => c ⟨r, d⟩))
      rw [pr_both, pr_both]
      exact marg1 (law_iid hQ N') r (fun a => pr (iid ν N) (fun y => Miss (fun i => h (w ω r, a i)) (fun j => h (y j))))
  rw [pr_both]
  refine (avg_le hμ pt).trans ?_
  rw [pr_eq] at hR
  simp only [mul_add (μ _) (ind _), sum_add_distrib (f := fun ω => μ ω * ind _)]
  refine add_le_add hR ?_
  simp only [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _r : Fin ρ, (A + 5 * ε') := sum_le_sum fun r _ => by
        have := hε r
        rw [pr_both] at this
        have e : ∑ ω, μ ω * (A + 5 * pr (iid Q n) (fun b => Rep fun i => h (w ω r, b i))) =
            (∑ ω, μ ω) * A + 5 * ∑ ω, μ ω * pr (iid Q n) (fun b => Rep fun i => h (w ω r, b i)) := by
          rw [sum_mul, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun ω _ => by ring
        rw [e, hμ.2]; linarith
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hA]; ring
end SearchSampler
