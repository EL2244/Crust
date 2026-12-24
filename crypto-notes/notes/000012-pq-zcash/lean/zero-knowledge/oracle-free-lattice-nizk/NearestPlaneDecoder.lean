import Mathlib
import DiscreteGaussianTails
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset Real Classical
namespace ProbeExtraction

section lattice
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : AddSubgroup E)
noncomputable def rho (y : E) : ℝ := Metric.infDist y Λ

theorem rho_le (y v : E) (hv : v ∈ Λ) : rho Λ y ≤ ‖y - v‖ := by
  rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hv

theorem attained (lam : ℝ) (hl : ∀ v ∈ Λ, ‖v‖ < lam → v = 0) (y : E) (h : 2 * rho Λ y < lam) :
    ∃ v ∈ Λ, ‖y - v‖ = rho Λ y := by
  have ne : (Λ : Set E).Nonempty := ⟨0, Λ.zero_mem⟩
  obtain ⟨v, hv, d⟩ := (Metric.infDist_lt_iff ne).1 (show Metric.infDist y Λ < lam / 2 by unfold rho at h; linarith)
  refine ⟨v, hv, le_antisymm ?_ (rho_le Λ y v hv)⟩
  by_contra c; push Not at c
  obtain ⟨w, hw, d'⟩ := (Metric.infDist_lt_iff ne).1 c
  rw [dist_eq_norm] at d d'
  have : v - w = 0 := hl _ (Λ.sub_mem hv hw) (by
    have := norm_sub_le (y - w) (y - v)
    rw [show y - w - (y - v) = v - w by abel] at this; linarith)
  rw [sub_eq_zero.1 this] at d'; exact lt_irrefl _ d'

/-- One common denominator: the near multiples 0<k<K are all multiples of the least one g, ρ(mg y) = m ρ(g y). -/
theorem common (lam r : ℝ) (K : ℕ) (hl : ∀ v ∈ Λ, ‖v‖ < lam → v = 0) (hK : 2 * K * r < lam) (y : E)
    (g : ℕ) (g0 : 0 < g) (hg : rho Λ (g • y) ≤ r) (hmin : ∀ s, 0 < s → s < g → ¬ rho Λ (s • y) ≤ r)
    (k : ℕ) (k0 : 0 < k) (kK : k < K) (hk : rho Λ (k • y) ≤ r) :
    ∃ m : ℕ, k = m * g ∧ rho Λ (k • y) = m * rho Λ (g • y) := by
  have r0 : 0 ≤ r := Metric.infDist_nonneg.trans hg
  have gk : g ≤ k := by by_contra c; exact hmin k k0 (by omega) hk
  have K1 : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have kK' : (k:ℝ) ≤ K := by exact_mod_cast kK.le
  have gK' : (g:ℝ) ≤ K := by exact_mod_cast (by omega : g ≤ K)
  have g0' : (0:ℝ) < g := by exact_mod_cast g0
  obtain ⟨v, hv, ev⟩ := attained Λ lam hl (g • y) (by nlinarith)
  obtain ⟨w, hw, ew⟩ := attained Λ lam hl (k • y) (by nlinarith)
  have x : k • (g • y - v) - g • (k • y - w) = 0 := by
    apply hl
    · have : k • (g • y - v) - g • (k • y - w) = g • w - k • v := by module
      rw [this]; exact Λ.sub_mem (Λ.nsmul_mem hw _) (Λ.nsmul_mem hv _)
    · refine (norm_sub_le _ _).trans_lt ?_
      rw [RCLike.norm_nsmul ℝ, RCLike.norm_nsmul ℝ, ev, ew, nsmul_eq_mul, nsmul_eq_mul]
      have a := mul_le_mul kK' hg Metric.infDist_nonneg (by linarith)
      have b := mul_le_mul gK' hk Metric.infDist_nonneg (by linarith)
      unfold rho at *; linarith
  have dv := Nat.div_add_mod k g
  set m := k / g
  set s := k % g
  have sg : s < g := Nat.mod_lt _ g0
  have s0 : s = 0 := by
    by_contra c
    apply hmin s (by omega) sg
    refine (rho_le Λ _ (w - m • v) (Λ.sub_mem hw (Λ.nsmul_mem hv _))).trans ?_
    have e : g • (s • y - (w - m • v)) = s • (g • y - v) := by
      rw [← dv] at x; rw [← sub_eq_zero, ← neg_eq_zero, ← x]; module
    have := congrArg norm e
    rw [RCLike.norm_nsmul ℝ, RCLike.norm_nsmul ℝ, ev, nsmul_eq_mul, nsmul_eq_mul] at this
    have sg' : (s:ℝ) ≤ g := by exact_mod_cast sg.le
    have a := mul_le_mul sg' hg Metric.infDist_nonneg g0'.le
    exact le_of_mul_le_mul_left (this.le.trans a) g0'
  refine ⟨m, by rw [← dv, s0]; ring, ?_⟩
  have := congrArg norm (sub_eq_zero.1 x)
  rw [RCLike.norm_nsmul ℝ, RCLike.norm_nsmul ℝ, ev, ew, nsmul_eq_mul, nsmul_eq_mul] at this
  have e : (k:ℝ) = g * m := by rw [← dv, s0]; push_cast; ring
  apply mul_left_cancel₀ g0'.ne'
  rw [← this, e]; ring
end lattice

theorem cos_pairs (m : ℕ) (a θ : ℝ) : ∑ i ∈ range m, ∑ j ∈ range m, cos (a + (i - j) * θ) =
    cos a * ((∑ i ∈ range m, cos (i * θ))^2 + (∑ i ∈ range m, sin (i * θ))^2) := by
  have : ∀ i j : ℕ, cos (a + (i - j) * θ) = cos a * (cos (i*θ) * cos (j*θ) + sin (i*θ) * sin (j*θ))
      - sin a * (sin (i*θ) * cos (j*θ) - cos (i*θ) * sin (j*θ)) := fun i j => by
    rw [cos_add, sub_mul, cos_sub, sin_sub]
  simp_rw [this, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

theorem orth (q : ℕ) (hq : 0 < q) (n : ℤ) :
    ∑ k ∈ range q, cos (2 * π * k * n / q) = if (q:ℤ) ∣ n then (q:ℝ) else 0 := by
  have q0 : (q:ℝ) ≠ 0 := by positivity
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    intro k _
    have : 2 * π * k * ((q * c : ℤ):ℝ) / q = ((k * c : ℤ):ℝ) * (2 * π) := by push_cast; field_simp
    rw [this, cos_int_mul_two_pi]
  · have s : sin (π * n / q) ≠ 0 := by
      intro z
      obtain ⟨c, hc⟩ := sin_eq_zero_iff.1 z
      apply h; refine ⟨c, ?_⟩
      have : (n:ℝ) = q * c := by field_simp at hc; linarith
      exact_mod_cast this
    apply mul_left_cancel₀ s
    have t := sum_range_sub (fun k : ℕ => sin (2 * π * k * n / q - π * n / q) / 2) q
    rw [mul_sum, sum_congr rfl (fun k _ => ?_), t]
    · have : 2 * π * q * n / q - π * n / q = - (π * n / q) + n * (2 * π) := by field_simp; ring
      rw [this, sin_add_int_mul_two_pi]; simp
    · have : 2 * π * ((k + 1 : ℕ):ℝ) * n / q - π * n / q = 2 * π * k * n / q + π * n / q := by
        push_cast; field_simp; ring
      rw [this, sin_add, sin_sub]; ring

variable {Ω : Type*} [Fintype Ω]

/-- positive-definite law on (1/q)Z/Z: Pr[|Y/q| ≤ a mod 1] ≥ a (discrete tent). -/
theorem tent (μ : Ω → ℝ) (μ0 : ∀ ω, 0 ≤ μ ω) (μ1 : ∑ ω, μ ω = 1) (q : ℕ) (hq : 0 < q) (Y : Ω → ℤ)
    (pd : ∀ k : ℕ, 0 ≤ ∑ ω, μ ω * cos (2 * π * k * Y ω / q)) (a : ℝ) (a0 : 0 ≤ a) (a1 : a < 1) :
    a ≤ ∑ ω, if ∃ u : ℤ, |(Y ω : ℝ) / q - u| ≤ a then μ ω else 0 := by
  have q0 : (0:ℝ) < q := by positivity
  set m := ⌊a * q⌋₊ + 1 with hm
  have m1 : a * q < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one _
  have m2 : (m:ℝ) - 1 ≤ a * q := by rw [hm]; push_cast; have := Nat.floor_le (mul_nonneg a0 q0.le); linarith
  have mq : m ≤ q := by
    have : (m:ℝ) < q + 1 := by nlinarith
    have : m < q + 1 := by exact_mod_cast this
    omega
  have m0 : (0:ℝ) < m := by rw [hm]; positivity
  have up : ∀ ω, ∑ k ∈ range q, ∑ i ∈ range m, ∑ j ∈ range m, cos (2 * π * k * Y ω / q + (i - j) * (2 * π * k / q)) ≤
      if ∃ u : ℤ, |(Y ω : ℝ) / q - u| ≤ a then (m * q : ℝ) else 0 := fun ω => by
    have e : ∀ i j : ℕ, ∑ k ∈ range q, cos (2 * π * k * Y ω / q + (i - j) * (2 * π * k / q)) =
        if (q:ℤ) ∣ Y ω + i - j then (q:ℝ) else 0 := fun i j => by
      rw [← orth q hq]; refine sum_congr rfl fun k _ => ?_; congr 1; push_cast; ring
    rw [sum_comm]; simp_rw [sum_comm (s := range q), e]
    split_ifs with h
    · have : ∀ i ∈ range m, ∑ j ∈ range m, (if (q:ℤ) ∣ Y ω + i - j then (q:ℝ) else 0) ≤ q := fun i _ => by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_of_le_one_left q0.le ?_
        have : ((range m).filter fun j : ℕ => (q:ℤ) ∣ Y ω + i - j).card ≤ 1 := by
          refine card_le_one.2 fun j hj j' hj' => ?_
          simp only [mem_filter, mem_range] at hj hj'
          have d := dvd_sub hj.2 hj'.2
          have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
          omega
        exact_mod_cast this
      simpa using sum_le_sum this
    · refine (sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg ?_).le
      rintro ⟨u, hu⟩
      apply h; refine ⟨u, ?_⟩
      have hu' : (Y ω : ℝ) + i - j = q * u := by exact_mod_cast hu
      have hi' : (i:ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hi
      have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
      have : (Y ω : ℝ) / q - u = (j - i) / q := by field_simp; linarith
      have i0 : (0:ℝ) ≤ i := by positivity
      have j0 : (0:ℝ) ≤ j := by positivity
      rw [this, abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_le]; constructor <;> linarith
  simp_rw [cos_pairs] at up
  have S := sum_le_sum (s := univ) fun ω _ => mul_le_mul_of_nonneg_left (up ω) (μ0 ω)
  simp_rw [mul_sum] at S
  rw [sum_comm] at S
  simp_rw [← mul_assoc, ← sum_mul] at S
  have low := single_le_sum (s := range q) (a := 0) (fun k _ => mul_nonneg (pd k)
    (add_nonneg (sq_nonneg (∑ i ∈ range m, cos (i * (2 * π * k / q)))) (sq_nonneg (∑ i ∈ range m, sin (i * (2 * π * k / q))))))
    (mem_range.2 hq)
  have S2 := low.trans S
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero, sin_zero, mul_one, μ1, sum_const, card_range, nsmul_eq_mul] at S2
  have e : ∑ ω, μ ω * (if ∃ u : ℤ, |(Y ω : ℝ) / q - u| ≤ a then (m * q : ℝ) else 0) =
      (m * q) * ∑ ω, if ∃ u : ℤ, |(Y ω : ℝ) / q - u| ≤ a then μ ω else 0 := by
    rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_; split_ifs <;> ring
  rw [e] at S2
  refine le_of_mul_le_mul_left ?_ (mul_pos m0 q0)
  nlinarith

noncomputable def Ker (K : ℕ) (θ : ℝ) : ℝ := (∑ i ∈ range K, cos (i * θ))^2 + (∑ i ∈ range K, sin (i * θ))^2
theorem Ker0 (K : ℕ) (θ : ℝ) : 0 ≤ Ker K θ := by unfold Ker; positivity

theorem Ker_closed (K : ℕ) (θ : ℝ) : sin (θ / 2)^2 * Ker K θ = sin (K * (θ / 2))^2 := by
  have a : ∀ n : ℕ, sin (θ/2) * ∑ i ∈ range n, cos (i * θ) = sin (n * (θ/2)) * cos (n * (θ/2) - θ/2) ∧
      sin (θ/2) * ∑ i ∈ range n, sin (i * θ) = sin (n * (θ/2)) * sin (n * (θ/2) - θ/2) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, mul_add, ih.1, ih.2]; push_cast
      rw [show (n:ℝ) * θ = n * (θ/2) + n * (θ/2) by ring, show ((n:ℝ) + 1) * (θ/2) = n * (θ/2) + θ/2 by ring,
        add_sub_cancel_right]
      simp only [sin_add, cos_add, sin_sub, cos_sub]
      constructor <;> ring
  unfold Ker
  rw [mul_add, ← mul_pow, ← mul_pow, (a K).1, (a K).2]
  linear_combination sin (K * (θ/2))^2 * sin_sq_add_cos_sq (K * (θ/2) - θ/2)

/-- sharp Fejer bound 8/π² > 0.8105. -/
theorem fejer (K : ℕ) (θ : ℝ) (h : |θ| * K ≤ π / 2) : 0.8105 * (K:ℝ)^2 ≤ Ker K θ := by
  by_cases z : θ = 0
  · subst z; simp [Ker]; nlinarith [sq_nonneg (K:ℝ)]
  have c := Ker_closed K θ
  have pp := pi_pos
  set t := |θ| * K / 2 with ht
  have t0 : 0 ≤ t := by positivity
  have s1 : t / (π / 4) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have cc := strictConcaveOn_sin_Icc.concaveOn.2 (show π / 4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith⟩)
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pp.le⟩)
    (show 0 ≤ t / (π / 4) by positivity) (show 0 ≤ 1 - t / (π / 4) by linarith) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero, sin_pi_div_four] at cc
  rw [div_mul_cancel₀ _ (by positivity)] at cc
  have c2 := pow_le_pow_left₀ (by positivity) cc 2
  have e : sin t ^ 2 = sin (K * (θ/2))^2 := by
    rw [ht]; rcases abs_cases θ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · congr 2; ring
    · rw [show -θ * K / 2 = -(K * (θ/2)) by ring, sin_neg, neg_sq]
  have e2 : (t / (π / 4) * (√2 / 2))^2 = (θ/2)^2 * (8 / π^2 * K^2) := by
    rw [mul_pow, div_pow √2, sq_sqrt (by norm_num), ht]; simp only [div_pow, mul_pow, sq_abs]; field_simp; ring
  have s := mul_le_mul_of_nonneg_right (sin_sq_le_sq (x := θ/2)) (Ker0 K θ)
  have p : 0 < (θ/2)^2 := by positivity
  have := le_of_mul_le_mul_left (show (θ/2)^2 * (8 / π^2 * K^2) ≤ (θ/2)^2 * Ker K θ by linarith) p
  have b : 0.8105 ≤ 8 / π^2 := by rw [le_div_iff₀ (by positivity)]; have := pi_lt_d4; nlinarith
  nlinarith [sq_nonneg (K:ℝ)]
theorem fejer_low (K : ℕ) (θ : ℝ) (h : |θ| * K ≤ π / 2) :
    0.8105 * (K:ℝ)^2 ≤ (∑ i ∈ range K, cos (i * θ))^2 + (∑ i ∈ range K, sin (i * θ))^2 := fejer K θ h

theorem gauss_sum (th : ℝ) (h : 0 < th) (M : ℕ) :
    ∑ m ∈ range M, exp (-π * (((m + 1 : ℕ):ℝ) * th)^2) ≤ 1 / (2 * th) := by
  have b : 0 < π * th^2 := by positivity
  have an : AntitoneOn (fun x : ℝ => exp (-(π * th^2) * x^2)) (Set.Icc (0:ℝ) (0 + M)) := by
    intro x hx y _ xy
    have := pow_le_pow_left₀ hx.1 xy 2
    exact exp_le_exp.2 (by nlinarith)
  have s := an.sum_le_integral
  have i : ∫ x in (0:ℝ)..0 + M, exp (-(π * th^2) * x^2) ≤ ∫ x in Set.Ioi (0:ℝ), exp (-(π * th^2) * x^2) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq b).integrableOn
      (Filter.Eventually.of_forall fun x => (exp_pos _).le) Set.Ioc_subset_Ioi_self.eventuallyLE
  rw [integral_gaussian_Ioi] at i
  have e : √(π / (π * th^2)) = 1 / th := by
    rw [show π / (π * th^2) = (1 / th)^2 by field_simp, sqrt_sq (by positivity)]
  rw [e] at i
  calc _ = _ := sum_congr rfl fun m _ => by congr 1; ring
    _ ≤ _ := s
    _ ≤ _ := i
    _ = _ := by field_simp

theorem split (F : ℕ → ℝ) (i n : ℕ) : ∑ j ∈ range (i + (n + 1)), F (Int.natAbs (i - j : ℤ)) =
    F 0 + ∑ k ∈ range i, F (k + 1) + ∑ k ∈ range n, F (k + 1) := by
  rw [sum_range_add, sum_range_succ', ← sum_range_reflect (fun k => F (k + 1)) i]
  rw [sum_congr rfl (g := fun j => F (i - 1 - j + 1)) fun j hj => by have := mem_range.1 hj; congr 1; omega]
  rw [sum_congr rfl (s₁ := range n) (g := fun j => F (j + 1)) fun j _ => by congr 1; omega]
  simp; ring

theorem mults (φ : ℕ → ℝ) (ψ : ℕ → ℝ) (ψ0 : ∀ m, 0 ≤ ψ m) (g n : ℕ) (g0 : 0 < g)
    (h : ∀ k, 0 < k → k ≤ n → φ k = 0 ∨ ∃ m, k = m * g ∧ φ k ≤ ψ m) :
    ∑ k ∈ range n, φ (k + 1) ≤ ∑ m ∈ range (n / g), ψ (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun k a b => h k a (by omega)
    rw [sum_range_succ]
    rcases h (n + 1) (by omega) le_rfl with z | ⟨m, e, l⟩
    · rw [z, add_zero]
      exact ih.trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_div_right (by omega))) fun _ _ _ => ψ0 _)
    · have d : (n + 1) / g = n / g + 1 := Nat.succ_div_of_dvd (e ▸ Dvd.intro_left m rfl)
      have d2 : (n + 1) / g = m := by rw [e, Nat.mul_div_cancel _ g0]
      rw [d, sum_range_succ, ← d, d2]; linarith

/-- Probe lemma with constants 2.6, 0.39, th = 1/(0.39aK-1), given the Poisson bounds; C need not be prime. -/
theorem probe_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : AddSubgroup E) (y : E)
    (μ : Ω → ℝ) (μ0 : ∀ ω, 0 ≤ μ ω) (μ1 : ∑ ω, μ ω = 1) (q : ℕ) (hq : 0 < q) (X : Ω → ℤ)
    (C K : ℕ) (a r lam ε : ℝ) (a0 : 0 < a) (a1 : a < 1)
    (hK : 4 * (2.6 / a) ≤ K) (hC : K ≤ C / (4 * a)) (hr : exp (-π * r^2) + ε ≤ a / 100) (r0 : 0 ≤ r)
    (hl : ∀ v ∈ Λ, ‖v‖ < lam → v = 0) (hlam : 2 * K * r < lam)
    (pd : ∀ k : ℕ, 0 ≤ ∑ ω, μ ω * cos (2 * π * k * X ω / q))
    (po : ∀ k : ℕ, ∑ ω, μ ω * cos (2 * π * k * X ω / q) ≤ exp (-π * rho Λ (k • y) ^ 2) + ε)
    (far : ∀ δ : ℕ, 1 ≤ δ → (δ:ℝ) ≤ 2.6 / a → 1 / (0.39 * a * K - 1) ≤ rho Λ (δ • y)) :
    0.394 * a ≤ ∑ ω, if ∃ u : ℤ, ¬ (C:ℤ) ∣ u ∧ |(X ω : ℝ) / q - u / C| ≤ a / C then μ ω else 0 := by
  have aK : 10.4 ≤ a * K := by
    have := mul_le_mul_of_nonneg_left hK a0.le
    have e : a * (4 * (2.6 / a)) = 10.4 := by field_simp; norm_num
    linarith
  have K0 : (0:ℝ) < K := by nlinarith
  rw [le_div_iff₀ (by positivity)] at hC
  have C0 : (0:ℝ) < C := by nlinarith
  have t := tent μ μ0 μ1 q hq (fun ω => C * X ω) (fun k => by
    convert pd (k * C) using 4; push_cast; ring) a a0.le a1
  set f : ℕ → ℝ := fun k => ∑ ω, μ ω * cos (2 * π * k * X ω / q) with hf
  let φ : ℕ → ℝ := fun k => if rho Λ (k • y) ≤ r then exp (-π * rho Λ (k • y) ^ 2) else 0
  have fφ : ∀ k, f k ≤ φ k + a / 100 := fun k => by
    have := po k
    have := exp_pos (-π * r^2)
    simp only [φ]; split_ifs with h
    · linarith
    · have h := pow_le_pow_left₀ r0 (not_le.1 h).le 2
      have : exp (-π * rho Λ (k • y) ^ 2) ≤ exp (-π * r^2) := exp_le_exp.2 (by nlinarith [pi_pos])
      linarith
  have φ0 : φ 0 ≤ 1 := by
    simp only [φ]; split_ifs
    · exact exp_le_one_iff.2 (by nlinarith [pi_pos, sq_nonneg (rho Λ ((0:ℕ) • y))])
    · norm_num
  have row : ∀ i n : ℕ, i + (n + 1) = K →
      1 + ∑ k ∈ range i, φ (k + 1) + ∑ k ∈ range n, φ (k + 1) ≤ 0.4808 * a * K := by
    intro i n e
    by_cases ex : ∃ g : ℕ, 0 < g ∧ rho Λ (g • y) ≤ r
    swap
    · have z : ∀ k, φ (k + 1) = 0 := fun k => if_neg fun h => ex ⟨_, Nat.succ_pos _, h⟩
      simp only [z, sum_const_zero]; linarith
    obtain ⟨g0, hg⟩ := Nat.find_spec ex
    set g := Nat.find ex
    have cm := common Λ lam r K hl hlam y g g0 hg fun s s0 sg h => Nat.find_min ex sg ⟨s0, h⟩
    by_cases D : (g:ℝ) ≤ 2.6 / a
    · have th0 : 0 < 1 / (0.39 * a * K - 1) := one_div_pos.2 (by linarith)
      have fa := far g g0 D
      have H : ∀ n < K, ∑ k ∈ range n, φ (k + 1) ≤ (0.39 * a * K - 1) / 2 := fun n hn => by
        refine (mults φ (fun m => exp (-π * ((m:ℝ) * (1 / (0.39 * a * K - 1)))^2)) (fun _ => (exp_pos _).le) g n g0
          fun k k0 kn => ?_).trans ((gauss_sum _ th0 _).trans_eq (by field_simp))
        by_cases h : rho Λ (k • y) ≤ r
        · obtain ⟨m, e1, e2⟩ := cm k k0 (by omega) h
          refine Or.inr ⟨m, e1, ?_⟩
          simp only [φ, if_pos h]; rw [e2]
          have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left fa (Nat.cast_nonneg m)) 2
          exact exp_le_exp.2 (by nlinarith [pi_pos])
        · exact Or.inl (if_neg h)
      have := H i (by omega); have := H n (by omega); nlinarith
    · have g0' : (0:ℝ) < g := by exact_mod_cast g0
      rw [not_le, div_lt_iff₀ a0] at D
      have H : ∀ n < K, ∑ k ∈ range n, φ (k + 1) ≤ n * a / 2.6 := fun n hn => by
        refine (mults φ (fun _ => 1) (fun _ => zero_le_one) g n g0 fun k k0 kn => ?_).trans ?_
        · by_cases h : rho Λ (k • y) ≤ r
          · obtain ⟨m, e1, _⟩ := cm k k0 (by omega) h
            refine Or.inr ⟨m, e1, ?_⟩
            simp only [φ, if_pos h]
            exact exp_le_one_iff.2 (by nlinarith [pi_pos, sq_nonneg (rho Λ (k • y))])
          · exact Or.inl (if_neg h)
        · simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
          refine Nat.cast_div_le.trans ?_
          rw [div_le_div_iff₀ g0' (by norm_num)]
          nlinarith [mul_le_mul_of_nonneg_left D.le (Nat.cast_nonneg (α := ℝ) n)]
      have := H i (by omega); have := H n (by omega)
      have e' : (i:ℝ) + (n + 1) = K := by exact_mod_cast e
      have : i * a + n * a ≤ a * K := by rw [← e']; nlinarith
      have z : ∀ x : ℝ, x / 2.6 = x * (5 / 13) := fun x => by norm_num; ring
      simp only [z] at *
      linarith
  have up : ∑ i ∈ range K, ∑ j ∈ range K, f (Int.natAbs (i - j : ℤ)) ≤ K * (0.4908 * a * K) := by
    have : ∀ i ∈ range K, ∑ j ∈ range K, f (Int.natAbs (i - j : ℤ)) ≤ 0.4908 * a * K := fun i hi => by
      have hi := mem_range.1 hi
      have e : i + (K - 1 - i + 1) = K := by omega
      have s := split φ i (K - 1 - i); rw [e] at s
      refine (sum_le_sum fun j _ => fφ _).trans ?_
      rw [sum_add_distrib, s]; have := row i _ e
      simp only [sum_const, card_range, nsmul_eq_mul]; linarith
    simpa using sum_le_sum this
  have low : 0.8105 * (K:ℝ)^2 * (∑ ω, if ∃ u : ℤ, |(X ω : ℝ) / q - u| ≤ a / C then μ ω else 0) ≤
      ∑ i ∈ range K, ∑ j ∈ range K, f (Int.natAbs (i - j : ℤ)) := by
    simp only [hf]
    simp_rw [sum_comm (s := range K) (t := univ), ← mul_sum]
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have e : ∀ (u : ℤ) (i j : ℕ), cos (2 * π * (Int.natAbs (i - j : ℤ) : ℕ) * X ω / q) =
        cos (0 + (i - j) * (2 * π * (X ω / q - u))) := fun u i j => by
      rw [← cos_add_int_mul_two_pi (0 + _) ((i - j) * u), Nat.cast_natAbs, ← cos_abs, ← cos_abs (_ + _)]
      congr 1; push_cast
      rw [show 0 + ((i:ℝ) - j) * (2 * π * (X ω / q - u)) + (i - j) * u * (2 * π) = 2 * π * (i - j) * X ω / q by ring]
      simp only [abs_div, abs_mul, abs_abs]
    split_ifs with h
    · obtain ⟨u, hu⟩ := h
      simp_rw [e u]; rw [cos_pairs, cos_zero, one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left (fejer_low K _ ?_) (μ0 ω)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      rw [le_div_iff₀ C0] at hu
      have : |(X ω : ℝ) / q - u| * K ≤ 1 / 4 := by
        refine le_of_mul_le_mul_right ?_ C0; nlinarith
      nlinarith [pi_pos]
    · simp_rw [e 0]; rw [cos_pairs, cos_zero, one_mul, mul_zero]
      exact mul_nonneg (μ0 ω) (by positivity)
  have un : (∑ ω, if ∃ u : ℤ, |((C * X ω : ℤ) : ℝ) / q - u| ≤ a then μ ω else 0) ≤
      (∑ ω, if ∃ u : ℤ, ¬ (C:ℤ) ∣ u ∧ |(X ω : ℝ) / q - u / C| ≤ a / C then μ ω else 0) +
      ∑ ω, if ∃ u : ℤ, |(X ω : ℝ) / q - u| ≤ a / C then μ ω else 0 := by
    rw [← sum_add_distrib]; refine sum_le_sum fun ω _ => ?_
    have := μ0 ω
    split_ifs with h1 h2 h3 h3 <;> try linarith
    exfalso
    obtain ⟨u, hu⟩ := h1
    have b : |(X ω : ℝ) / q - u / C| ≤ a / C := by
      have : (X ω : ℝ) / q - u / C = (((C * X ω : ℤ) : ℝ) / q - u) / C := by push_cast; field_simp
      rw [this, abs_div, abs_of_pos C0]; gcongr
    by_cases d : (C:ℤ) ∣ u
    · obtain ⟨c, rfl⟩ := d
      refine h3 ⟨c, ?_⟩
      convert b using 3; push_cast; field_simp
    · exact h2 ⟨u, d, b⟩
  have fin : 0.8105 * (∑ ω, if ∃ u : ℤ, |(X ω : ℝ) / q - u| ≤ a / C then μ ω else 0) ≤ 0.4908 * a := by
    refine le_of_mul_le_mul_left ?_ (pow_pos K0 2); nlinarith
  linarith

/-- the ratio of theta series that Poisson gives for f(k) lies in [0, exp(-πρ²)+ε]. -/
theorem theta_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (Λ : AddSubgroup E)
    (cl : IsClosed (Λ : Set E)) (su : Summable fun v : Λ => exp (-π * ‖(v:E)‖^2 / 4)) (y : E) :
    (∑' v : Λ, exp (-π * ‖(v:E) + y‖^2)) / (∑' v : Λ, exp (-π * ‖(v:E)‖^2)) ≤
      exp (-π * rho Λ y ^ 2) + ∑' v : Λ, if v = 0 then 0 else exp (-π * ‖(v:E)‖^2 / 4) := by
  obtain ⟨w, hw, e⟩ := cl.exists_infDist_eq_dist ⟨0, Λ.zero_mem⟩ y
  rw [dist_eq_norm] at e
  have b : ∀ v : Λ, exp (-π * ‖(v:E) + (y - w)‖^2) ≤ exp (-π * ‖(v:E)‖^2 / 4) := fun v => by
    have h1 := rho_le Λ y (w - v) (Λ.sub_mem hw v.2)
    rw [show y - (w - v) = v + (y - w) by abel] at h1
    have h2 := norm_sub_le ((v:E) + (y - w)) (y - w)
    rw [add_sub_cancel_right] at h2
    unfold rho at h1
    have := pow_le_pow_left₀ (norm_nonneg _) (show ‖(v:E)‖ ≤ 2 * ‖(v:E) + (y - w)‖ by linarith) 2
    exact exp_le_exp.2 (by nlinarith [pi_pos])
  have s1 := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) b su
  have s0 : Summable fun v : Λ => exp (-π * ‖(v:E)‖^2) := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun v => exp_le_exp.2 (by nlinarith [pi_pos, mul_nonneg pi_pos.le (sq_nonneg ‖(v:E)‖)])) su
  have Z : 1 ≤ ∑' v : Λ, exp (-π * ‖(v:E)‖^2) := by
    simpa using s0.le_tsum 0 fun _ _ => (exp_pos _).le
  refine (div_le_self (tsum_nonneg fun _ => (exp_pos _).le) Z).trans ?_
  rw [← (Equiv.subRight (⟨w, hw⟩ : Λ)).tsum_eq]
  have : ∀ v : Λ, ((Equiv.subRight (⟨w, hw⟩ : Λ) v : Λ) : E) + y = v + (y - w) := fun v => by simp; abel
  simp_rw [this]
  rw [s1.tsum_eq_add_tsum_ite 0]
  have le : ∀ (g : Λ → ℝ), (∀ v, 0 ≤ g v) → Summable g → Summable fun v => if v = 0 then 0 else g v :=
    fun g g0 sg => Summable.of_nonneg_of_le (fun v => by split_ifs <;> simp [g0]) (fun v => by split_ifs <;> simp [g0]) sg
  refine add_le_add (by simp [rho, e]) (Summable.tsum_le_tsum (fun v => ?_) (le _ (fun _ => (exp_pos _).le) s1)
    (le _ (fun _ => (exp_pos _).le) su))
  split_ifs; exacts [le_rfl, b v]

/-- Probe lemma given the Poisson identity. -/
theorem probe_bound' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (Λ : AddSubgroup E)
    (cl : IsClosed (Λ : Set E)) (su : Summable fun v : Λ => exp (-π * ‖(v:E)‖^2 / 4)) (y : E)
    (μ : Ω → ℝ) (μ0 : ∀ ω, 0 ≤ μ ω) (μ1 : ∑ ω, μ ω = 1) (q : ℕ) (hq : 0 < q) (X : Ω → ℤ)
    (C K : ℕ) (a r lam : ℝ) (a0 : 0 < a) (a1 : a < 1)
    (hK : 4 * (2.6 / a) ≤ K) (hC : K ≤ C / (4 * a))
    (hr : exp (-π * r^2) + (∑' v : Λ, if v = 0 then 0 else exp (-π * ‖(v:E)‖^2 / 4)) ≤ a / 100) (r0 : 0 ≤ r)
    (hl : ∀ v ∈ Λ, ‖v‖ < lam → v = 0) (hlam : 2 * K * r < lam)
    (poisson : ∀ k : ℕ, ∑ ω, μ ω * cos (2 * π * k * X ω / q) =
      (∑' v : Λ, exp (-π * ‖(v:E) + k • y‖^2)) / (∑' v : Λ, exp (-π * ‖(v:E)‖^2)))
    (far : ∀ δ : ℕ, 1 ≤ δ → (δ:ℝ) ≤ 2.6 / a → 1 / (0.39 * a * K - 1) ≤ rho Λ (δ • y)) :
    0.394 * a ≤ ∑ ω, if ∃ u : ℤ, ¬ (C:ℤ) ∣ u ∧ |(X ω : ℝ) / q - u / C| ≤ a / C then μ ω else 0 :=
  probe_bound Λ y μ μ0 μ1 q hq X C K a r lam _ a0 a1 hK hC hr r0 hl hlam
    (fun k => poisson k ▸ div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) (tsum_nonneg fun _ => (exp_pos _).le))
    (fun k => poisson k ▸ theta_ratio Λ cl su _) far
end ProbeExtraction

namespace QaryPoisson
open Matrix
variable {M : ℕ} (r : Matrix (Fin M) (Fin M) ℝ)
noncomputable def G (ψ : Fin M → ℤ) : ℝ := LatticeThetaSums.gs (rᵀ * r)⁻¹ (LatticeThetaSums.re ψ)
noncomputable def Gh (x : Fin M → ℝ) : ℝ := exp (-π * ∑ i, (r *ᵥ x) i ^ 2)
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)
noncomputable def cst : ℝ := 1 / √((rᵀ * r)⁻¹).det
theorem pdr (hr : r.det ≠ 0) : (rᵀ * r).PosDef := by
  simpa using PosDef.conjTranspose_mul_self r (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det r).2 hr.isUnit))
theorem cst_pos (hr : r.det ≠ 0) : 0 < cst r := one_div_pos.2 (sqrt_pos.2 (pdr r hr).inv.det_pos)
theorem multi (hr : r.det ≠ 0) (x : Fin M → ℝ) : ∃ S : ℝ, HasSum (fun n : Fin M → ℤ => Gh r fun i => x i - n i) S ∧
    HasSum (fun ψ => (G r ψ : ℂ) * ee (∑ i, ψ i * x i)) ((cst r * S : ℝ) : ℂ) := by
  have pd := pdr r hr
  have p := LatticeThetaSums.poisson M _ pd.inv 0 x
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 pd.isUnit)] at p
  simp only [dotProduct_zero, neg_zero, LatticeThetaSums.ee0, mul_one, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at p
  have h := (LatticeThetaSums.sumC _ (fun v => LatticeThetaSums.re v ⬝ᵥ x) (fun _ => (LatticeThetaSums.gs_pos _ _).le) (LatticeThetaSums.sumInv _ _ pd 0)).hasSum
  rw [p] at h
  refine ⟨_, ?_, by simp only [sub_zero] at h; exact h⟩
  convert (LatticeThetaSums.sumN _ pd x).hasSum using 2 with n
  rw [Gh, LatticeThetaSums.gs, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, show (fun i => x i - n i) = -(LatticeThetaSums.re n - x) by ext; simp [LatticeThetaSums.re], mulVec_neg]
  simp [dotProduct, pow_two]
variable (q : ℕ) [NeZero q] (L : AddSubgroup (Fin M → ZMod q))
def perp (ψ : Fin M → ℤ) : Prop := ∀ l ∈ L, ∑ i, (ψ i : ZMod q) * l i = 0

theorem ind (ψ : Fin M → ℤ) : ∑ l : L, ee (∑ i, ψ i * (((l.1 i).val : ℝ) / q)) =
    if perp q L ψ then (Fintype.card L : ℂ) else 0 := by
  let φ : L →+ ZMod q := AddMonoidHom.mk' (fun l => ∑ i, (ψ i : ZMod q) * l.1 i) (by simp [mul_add, sum_add_distrib])
  have e : ∀ l : L, ee (∑ i, ψ i * (((l.1 i).val : ℝ) / q)) = (ZMod.stdAddChar.compAddMonoidHom φ) l := fun l => by
    have : φ l = ((∑ i, ψ i * (l.1 i).val : ℤ) : ZMod q) := by simp [φ]
    rw [AddChar.compAddMonoidHom_apply, this, ZMod.stdAddChar_coe, ee]; congr 1
    push_cast; rw [mul_div_assoc, sum_div]; simp only [mul_div_assoc]
  simp only [e]; rw [AddChar.sum_eq_ite]
  congr 1; apply propext; constructor
  · intro h l hl
    have := DFunLike.congr_fun h ⟨l, hl⟩
    exact (ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q _ |>.1 this
  · intro h; ext l
    have : φ l = 0 := h l.1 l.2
    simp [this]

/-- Poisson for the q-ary lattice Λ = {v : v mod q ∈ L} and Λ⊥, covariance Σ = rᵀ r, any real y. -/
theorem qary (hr : r.det ≠ 0) (y : Fin M → ℝ) : ∃ S : ℝ,
    HasSum (fun v : Fin M → ℤ => if (fun i => (v i : ZMod q)) ∈ L then Gh r fun i => (v i + y i) / q else 0) S ∧
    HasSum (fun ψ => if perp q L ψ then G r ψ * cos (2 * π * ((∑ i, ψ i * y i) / q)) else 0)
      ((cst r) * S / Fintype.card L) := by
  have q0 : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  choose S h1 h2 using fun l : L => multi r hr fun i => (((l.1 i).val : ℝ) + y i) / q
  refine ⟨∑ l, S l, ?_, ?_⟩
  · have : ∀ l : L, HasSum (fun v : Fin M → ℤ => if (fun i => (v i : ZMod q)) = l.1 then Gh r fun i => (v i + y i) / q else 0) (S l) := by
      intro l
      have inj : Function.Injective fun (n : Fin M → ℤ) i => ((l.1 i).val : ℤ) - q * n i := fun n n' h => by
        funext i; have := congrFun h i; simpa [NeZero.ne q] using this
      rw [← inj.hasSum_iff]
      · convert h1 l using 1; funext n
        simp only [Function.comp]
        rw [if_pos (by funext i; simp)]; congr 1; funext i; push_cast; field_simp; ring
      · intro v hv; refine if_neg fun h => hv ?_
        have : ∀ i, ∃ c, ((l.1 i).val : ℤ) - v i = q * c := fun i => by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
          rw [← h]; simp
        choose c hc using this
        exact ⟨c, by funext i; simp only [← hc]; ring⟩
    convert hasSum_sum (s := univ) fun l _ => this l using 1
    funext v; split_ifs with h
    · rw [sum_eq_single ⟨_, h⟩]
      · simp
      · intro b _ hb; exact if_neg fun e => hb (Subtype.ext e.symm)
      · simp
    · symm; refine sum_eq_zero fun l _ => if_neg fun e => h ?_
      rw [e]; exact l.2
  · have c0 : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    convert (Complex.hasSum_re (hasSum_sum (s := univ) fun l _ => h2 l)).div_const (Fintype.card L) using 1
    · funext ψ
      have : ∀ l : L, ee (∑ i, ψ i * ((((l.1 i).val : ℝ) + y i) / q)) =
          ee ((∑ i, ψ i * y i) / q) * ee (∑ i, ψ i * (((l.1 i).val : ℝ) / q)) := fun l => by
        rw [ee, ee, ee, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, sum_div, ← sum_add_distrib]
        congr 3; exact sum_congr rfl fun _ _ => by ring
      simp only [this, ← mul_sum, ind]
      split_ifs
      · rw [ee, show ∀ x : ℝ, 2 * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I from fun x => by push_cast; ring,
          Complex.re_ofReal_mul, ← Complex.ofReal_natCast, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
        field_simp
      · simp
    · rw [← Complex.ofReal_sum, Complex.ofReal_re, mul_sum]

/-- scaled embedding: ‖emb v‖ = sqrt(vᵗΣv)/q, Σ = rᵀ r -/
noncomputable def emb : (Fin M → ℤ) →+ EuclideanSpace ℝ (Fin M) :=
  AddMonoidHom.mk' (fun v => WithLp.toLp 2 (r *ᵥ fun i => (v i : ℝ) / q)) (fun a b => by
    ext i; simp [mulVec, dotProduct, add_div, mul_add, sum_add_distrib])
def Lz : AddSubgroup (Fin M → ℤ) := L.comap (AddMonoidHom.mk' (fun v i => (v i : ZMod q)) fun a b => by ext i; simp)
noncomputable def Lam := (Lz q L).map (emb r q)

theorem conv (hr : r.det ≠ 0) (F : EuclideanSpace ℝ (Fin M) → ℝ) (S : ℝ)
    (h : HasSum (fun v : Fin M → ℤ => if (fun i => (v i : ZMod q)) ∈ L then F (emb r q v) else 0) S) :
    HasSum (fun v : Lam r q L => F v) S := by
  have q0 : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have inj : Function.Injective (emb r q) := fun a b e => by
    have := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det r).2 hr.isUnit) (WithLp.toLp_injective 2 e)
    funext i; simpa [q0] using congrFun this i
  refine ((Lz q L).equivMapOfInjective _ inj).toEquiv.hasSum_iff.1 ?_
  have := (Subtype.val_injective (p := fun v => v ∈ Lz q L)).hasSum_iff (a := S)
    (f := fun v : Fin M → ℤ => if (fun i => (v i : ZMod q)) ∈ L then F (emb r q v) else 0)
    (fun v hv => if_neg fun m => hv ⟨⟨v, m⟩, rfl⟩) |>.2 h
  convert this using 1; funext v
  exact (if_pos v.2).symm

theorem nrm (v : Fin M → ℤ) : ‖emb r q v‖ ^ 2 = ∑ i, (r *ᵥ fun i => (v i : ℝ) / q) i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ => sq_abs _

noncomputable def wt (ψ : Fin M → ℤ) : ℝ := if perp q L ψ then G r ψ else 0

/-- The probe lemma (Lemma 6), for any Σ = rᵀ r. The probe ψ has weight exp(-π ψᵀΣ⁻¹ψ) on Λ⊥, and the phase is (⟨ψ,Y⟩ mod q)/q. -/
theorem probe_bound_gen (hr : r.det ≠ 0) (Y : Fin M → ℤ) (C K : ℕ) (a ρ lam : ℝ) (a0 : 0 < a) (a1 : a < 1)
    (hK : 4 * (2.6 / a) ≤ K) (hC : K ≤ C / (4 * a))
    (hρ : exp (-π * ρ^2) + (∑' v : Lam r q L, if v = 0 then 0 else exp (-π * ‖v.1‖^2 / 4)) ≤ a / 100) (r0 : 0 ≤ ρ)
    (hl : ∀ v ∈ Lam r q L, ‖v‖ < lam → v = 0) (hlam : 2 * K * ρ < lam)
    (far : ∀ δ : ℕ, 1 ≤ δ → (δ:ℝ) ≤ 2.6 / a → 1 / (0.39 * a * K - 1) ≤ ProbeExtraction.rho (Lam r q L) (δ • emb r q Y)) :
    0.394 * a ≤ (∑' ψ, wt r q L ψ * if ∃ u : ℤ, ¬ (C:ℤ) ∣ u ∧
      |((((∑ i, ψ i * Y i : ℤ) : ZMod q).val : ℤ) : ℝ) / q - u / C| ≤ a / C then 1 else 0) / ∑' ψ, wt r q L ψ := by
  have q0 : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have w0 : ∀ ψ, 0 ≤ wt r q L ψ := fun ψ => by unfold wt G LatticeThetaSums.gs; split_ifs <;> positivity
  have Q : ∀ k : ℕ, HasSum (fun ψ => wt r q L ψ * cos (2 * π * k * ((((∑ i, ψ i * Y i : ℤ) : ZMod q).val : ℤ) : ℝ) / q))
      ((cst r) / Fintype.card L * ∑' v : Lam r q L, exp (-π * ‖v.1 + k • emb r q Y‖^2)) := fun k => by
    obtain ⟨S, h1, h2⟩ := qary r q L hr fun i => k * Y i
    rw [(conv r q L hr (fun v => exp (-π * ‖v + k • emb r q Y‖^2)) S ?_).tsum_eq]
    · convert h2 using 1
      · funext ψ; unfold wt; split_ifs
        · congr 1
          have d := Int.mul_ediv_add_emod (∑ i, ψ i * Y i) q
          rw [ZMod.val_intCast, ← cos_add_int_mul_two_pi _ (k * ((∑ i, ψ i * Y i) / q))]
          have e : ∑ i, (ψ i : ℝ) * (k * Y i) = k * ((∑ i, ψ i * Y i : ℤ) : ℝ) := by
            push_cast; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [e]; generalize (∑ i, ψ i * Y i) = s at *
          have d' : (s:ℝ) = q * ((s / q : ℤ) : ℝ) + ((s % q : ℤ) : ℝ) := by exact_mod_cast d.symm
          congr 1; rw [Int.cast_mul, Int.cast_natCast]; nth_rewrite 1 [d']; field_simp; ring
        · simp
      · ring
    · convert h1 using 3 with v
      rw [← map_nsmul, ← map_add, nrm, Gh]; simp
  have Z := Q 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero, mul_one, zero_smul, add_zero] at Z
  have Z0 : 0 < ∑' ψ, wt r q L ψ := Z.summable.tsum_pos w0 0 (by simp [wt, perp, G, LatticeThetaSums.gs_pos])
  let c : (Fin M → ℤ) → ZMod q := fun ψ => ((∑ i, ψ i * Y i : ℤ) : ZMod q)
  let μ : ZMod q → ℝ := fun ω => (∑' ψ, if c ψ = ω then wt r q L ψ else 0) / ∑' ψ, wt r q L ψ
  have push : ∀ F : ZMod q → ℝ, ∑ ω, μ ω * F ω = (∑' ψ, wt r q L ψ * F (c ψ)) / ∑' ψ, wt r q L ψ := fun F => by
    have s : ∀ ω, Summable fun ψ => if c ψ = ω then wt r q L ψ else 0 := fun ω =>
      Summable.of_nonneg_of_le (fun ψ => by split_ifs <;> simp [w0]) (fun ψ => by split_ifs <;> simp [w0]) Z.summable
    have := (hasSum_sum (s := univ) fun ω _ => (s ω).hasSum.mul_right (F ω)).tsum_eq
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true] at this
    rw [this, sum_div]; exact sum_congr rfl fun _ _ => by simp only [μ]; ring
  have l0 : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have cl : IsClosed (Lam r q L : Set (EuclideanSpace ℝ (Fin M))) :=
    Metric.isClosed_of_pairwise_le_dist l0 fun x hx y hy ne => by
      simp only [dist_eq_norm]; exact not_lt.1 fun h => ne (sub_eq_zero.1 (hl _ ((Lam r q L).sub_mem hx hy) h))
  have su : Summable fun v : Lam r q L => exp (-π * ‖v.1‖^2 / 4) := by
    obtain ⟨S, h1, -⟩ := qary ((1/2:ℝ) • r) q L (by simp [hr]) 0
    refine (conv r q L hr (fun v => exp (-π * ‖v‖^2 / 4)) S ?_).summable
    convert h1 using 3 with v
    rw [nrm, Gh, mul_div_assoc, sum_div]; congr 2; exact sum_congr rfl fun _ _ => by simp [smul_mulVec]; ring
  have R : (cst r) / (Fintype.card L : ℝ) ≠ 0 :=
    (div_pos (cst_pos r hr) (by exact_mod_cast Fintype.card_pos)).ne'
  have := ProbeExtraction.probe_bound' (Lam r q L) cl su (emb r q Y) μ
    (fun ω => div_nonneg (tsum_nonneg fun ψ => by split_ifs <;> simp [w0]) Z0.le)
    (by simpa [Z0.ne'] using push fun _ => 1) q (NeZero.pos q) (fun ω => (ω.val : ℤ)) C K a ρ lam a0 a1 hK hC (by convert hρ) r0 hl hlam
    (fun k => by rw [push, (Q k).tsum_eq, Z.tsum_eq, mul_div_mul_left _ _ R]) far
  refine this.trans_eq ?_
  rw [← push fun ω => if ∃ u : ℤ, ¬ (C:ℤ) ∣ u ∧ |((ω.val : ℤ) : ℝ) / q - u / C| ≤ a / C then 1 else 0]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp
end QaryPoisson
/-! The extractor's decoder (nearest plane with any GS witness) and the trapdoor basis with its GS bound. -/
namespace TrapdoorDecoder
open Matrix Real Finset
open scoped Classical
noncomputable section
def GS {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (a : ℝ) : Prop := ∀ i, ∃ v : Fin k → ℝ, v i = 1 ∧ (∀ j < i, v j = 0) ∧ v ⬝ᵥ Q *ᵥ v ≤ a
def zq (q : ℕ) {ι : Type} (x : ι → ℤ) : ι → ZMod q := fun i => x i
theorem qf {n k : Type} [Fintype n] [Fintype k] (B : Matrix n k ℝ) (N : Matrix n n ℝ) (v) :
    v ⬝ᵥ (Bᵀ * N * B) *ᵥ v = (B *ᵥ v) ⬝ᵥ N *ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
section dec
variable {M : ℕ} (r : Matrix (Fin M) (Fin M) ℝ) (q : ℕ) [NeZero q] (L : AddSubgroup (Fin M → ZMod q)) (B : Matrix (Fin M) (Fin M) ℤ) (V : Fin M → Fin M → ℝ)
def sweep (s m : Fin M → ℤ) (i : Fin M) : ℤ := s i - q * round (((s i : ℝ) + ∑ j ∈ Ioi i, V i j * m j) / q)
/-- M sweeps of back-substitution on Bᵀ Y, then solve -/
def dec (Y : Fin M → ℤ) : Fin M → ℝ := (B.map (Int.cast : ℤ → ℝ))ᵀ⁻¹ *ᵥ LatticeThetaSums.re ((sweep q V (Y ᵥ* B))^[M] 0)
variable (hr : r.det ≠ 0) (hB : (B.map (Int.cast : ℤ → ℝ)).det ≠ 0) (pp : ∀ j, QaryPoisson.perp q L fun i => B i j) {a th : ℝ}
  (hV : ∀ i, V i i = 1 ∧ (∀ j < i, V i j = 0) ∧ V i ⬝ᵥ ((B.map (Int.cast : ℤ → ℝ))ᵀ * (rᵀ * r)⁻¹ * B.map (Int.cast : ℤ → ℝ)) *ᵥ V i ≤ a)
  (a0 : 0 < a) (ht : a * th^2 ≤ 1/4)
include hr hB pp hV a0 ht
theorem dec_ok (Y e : Fin M → ℤ) (hv : Y - e ∈ QaryPoisson.Lz q L) (he : ‖QaryPoisson.emb r q e‖ < th) : dec q B V Y = LatticeThetaSums.re e := by
  have q0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have cast : LatticeThetaSums.re (e ᵥ* B) = (B.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ LatticeThetaSums.re e := by
    ext i; simp [LatticeThetaSums.re, vecMul, mulVec, dotProduct, mul_comm]
  have small : ∀ i, |(V i ⬝ᵥ LatticeThetaSums.re (e ᵥ* B)) / q| < 1/2 := fun i => by
    obtain ⟨x, hx⟩ : ∃ x, rᵀ *ᵥ x = B.map (Int.cast : ℤ → ℝ) *ᵥ V i :=
      ⟨rᵀ⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ (by simpa using hr), one_mulVec]⟩
    have h3 := (hV i).2.2
    rw [qf, ← hx, ← qf, transpose_transpose, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hr.isUnit, Matrix.one_mul,
      nonsing_inv_mul _ (by simpa using hr), one_mulVec] at h3
    have e1 : (V i ⬝ᵥ LatticeThetaSums.re (e ᵥ* B)) / q = ∑ j, x j * QaryPoisson.emb r q e j := by
      rw [cast, dotProduct_mulVec, vecMul_transpose, ← hx, mulVec_transpose, ← dotProduct_mulVec]
      simp [QaryPoisson.emb, dotProduct, mulVec, sum_div, mul_sum, LatticeThetaSums.re, mul_div_assoc]
    have c := sum_mul_sq_le_sq_mul_sq univ x fun j => QaryPoisson.emb r q e j
    have n := pow_lt_pow_left₀ he (norm_nonneg _) two_ne_zero
    rw [← EuclideanSpace.real_norm_sq_eq (QaryPoisson.emb r q e), show ∑ j, x j^2 = x ⬝ᵥ x by simp [dotProduct, sq]] at c
    rw [e1]; refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖QaryPoisson.emb r q e‖), mul_lt_mul_of_pos_left n a0]
  have it : ∀ t, ∀ i : Fin M, M ≤ i + t → (sweep q V (Y ᵥ* B))^[t] 0 i = (e ᵥ* B) i := fun t => by
    induction t with
    | zero => intro i h; omega
    | succ t ih =>
      intro i h
      obtain ⟨z, hz⟩ : (q:ℤ) ∣ (Y ᵥ* B) i - (e ᵥ* B) i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
        rw [← pp i _ hv]; simp [vecMul, dotProduct, mul_sub, mul_comm])
      have s : V i ⬝ᵥ LatticeThetaSums.re (e ᵥ* B) = (e ᵥ* B) i + ∑ j ∈ Ioi i, V i j * (e ᵥ* B) j := by
        rw [dotProduct, ← sum_subset (subset_univ (Ici i)) fun j _ hj => by rw [(hV i).2.1 j (by simpa using hj), zero_mul],
          ← Ioi_insert, sum_insert (by simp), (hV i).1, one_mul]; rfl
      rw [Function.iterate_succ_apply', sweep, sum_congr rfl fun j hj => by rw [ih j (by have : i < j := mem_Ioi.1 hj; omega)],
        show (((Y ᵥ* B) i : ℝ) + ∑ j ∈ Ioi i, V i j * (e ᵥ* B) j) / q = (V i ⬝ᵥ LatticeThetaSums.re (e ᵥ* B)) / q + z by
          rw [s, eq_add_of_sub_eq hz]; push_cast; field_simp; ring, round_add_intCast,
        round_eq_zero_iff.2 ⟨(abs_lt.1 (small i)).1.le, (abs_lt.1 (small i)).2⟩]
      linear_combination hz
  rw [dec, funext fun i => it M i (by omega), cast, mulVec_mulVec, nonsing_inv_mul _ (by simpa using hB), one_mulVec]
/-- The extractor's test decides ρ(Y) < th exactly. -/
theorem decides (Y : Fin M → ℤ) : ProbeExtraction.rho (QaryPoisson.Lam r q L) (QaryPoisson.emb r q Y) < th ↔
    ∃ e, dec q B V Y = LatticeThetaSums.re e ∧ Y - e ∈ QaryPoisson.Lz q L ∧ ‖QaryPoisson.emb r q e‖ < th := by
  unfold ProbeExtraction.rho
  rw [Metric.infDist_lt_iff ⟨0, zero_mem _⟩]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    rw [dist_eq_norm, ← map_sub] at h
    exact ⟨Y - v, dec_ok r q L B V hr hB pp hV a0 ht _ _ (by simpa using hv) h, by simpa using hv, h⟩
  · rintro ⟨e, -, hv, h⟩
    exact ⟨_, ⟨_, hv, rfl⟩, by rwa [dist_eq_norm, ← map_sub, sub_sub_cancel]⟩
end dec
section Trapdoor
variable {m k : ℕ} (q : ℕ) [NeZero q] (Bt : ℕ) {b d : Type} [Fintype b] [Fintype d]
def Gm : Matrix (Fin (m+1) × d) d (ZMod q) := fun p c => if p.2 = c then Bt^p.1.val else 0
/-- gadget basis: q e_0 and Bt e_n - e_(n+1), per coefficient -/
def Sg : Matrix (Fin (m+1) × d) (Fin (m+1) × d) ℤ := fun p p' =>
  (Fin.cases (motive := fun _ => Fin (m+1) × d → ℤ) (Pi.single (0, p'.2) q) (fun n => Pi.single (n.castSucc, p'.2) Bt - Pi.single (n.succ, p'.2) 1) p'.1) p
theorem sg_single_zero (c : d) : Sg (m := m) q Bt *ᵥ Pi.single (0, c) 1 = Pi.single (0, c) (q:ℤ) := by ext p; simp [Sg]
theorem sg_single_succ (n : Fin m) (c : d) : Sg q Bt *ᵥ Pi.single (n.succ, c) 1 = Pi.single (n.castSucc, c) (Bt:ℤ) - Pi.single (n.succ, c) 1 := by ext p; simp [Sg]
theorem lad (c : d) (n : Fin (m+1)) : ∃ y, (∀ c', y (0, c') = 0) ∧ Sg q Bt *ᵥ y = Pi.single (n, c) 1 - Pi.single (0, c) ((Bt:ℤ)^n.val) := by
  induction n using Fin.induction with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, a, h⟩ := ih
    refine ⟨(Bt:ℤ) • y - Pi.single (n.succ, c) 1, fun c' => by simp [a, Pi.single_apply, (Fin.succ_ne_zero n).symm], ?_⟩
    rw [mulVec_sub, mulVec_smul, h, sg_single_succ]; ext p; simp [Pi.single_apply, pow_succ]; split_ifs <;> ring
theorem zmul {x y : Type} [Fintype y] (A : Matrix x y ℤ) (v) : zq q (A *ᵥ v) = zq q v ᵥ* (A.map (Int.cast : ℤ → ZMod q))ᵀ := by
  ext i; simp [zq, vecMul, mulVec, dotProduct, mul_comm]
theorem kerG (z : Fin (m+1) × d → ℤ) : zq q z ᵥ* Gm q Bt = 0 ↔ ∃ y, z = Sg q Bt *ᵥ y := by
  constructor
  · intro h
    choose y _ hy using lad (m := m) (d := d) q Bt
    have : ∀ c, ∃ t, ∑ n, z (n, c) * (Bt:ℤ)^n.val = q * t := fun c => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
      simpa [vecMul, dotProduct, Gm, zq, Fintype.sum_prod_type] using congrFun h c)
    choose t ht using this
    refine ⟨∑ p, z p • y p.2 p.1 + ∑ c, t c • Pi.single (0, c) 1, ?_⟩
    simp only [mulVec_add, mulVec_sum, mulVec_smul, hy, sg_single_zero]; ext ⟨n, c⟩
    by_cases n0 : n = 0
    · subst n0; simp [Pi.single_apply, mul_sub, Fintype.sum_prod_type, ht, ite_and]; ring
    · simp [Pi.single_apply, n0]
  · rintro ⟨y, rfl⟩
    rw [zmul, vecMul_vecMul, show ((Sg (m := m) (d := d) q Bt).map (Int.cast : ℤ → ZMod q))ᵀ * Gm (m := m) (d := d) q Bt = 0 from ?_, vecMul_zero]
    ext ⟨n, c⟩ c'
    induction n using Fin.cases <;> simp [mul_apply, Sg, Pi.single_apply, sub_mul, -mul_ite] <;> simp [Gm, pow_succ, mul_comm]
variable (A : Matrix b d (ZMod q)) (R : Matrix b (Fin (m+1) × d) ℤ) (W : Matrix (Fin (m+1) × d) b ℤ) (τ : Fin k ≃ b ⊕ Fin (m+1) × d)
/-- basis: e + T W, then T S_g, T = (R; I) -/
def Tm : Matrix (b ⊕ Fin (m+1) × d) (Fin k) ℤ := (fromBlocks 1 R 0 1 * fromBlocks 1 0 W (Sg q Bt)).submatrix id τ
def rk : b ⊕ Fin (m+1) × d → ℕ := Sum.elim (fun _ => 0) fun p => if p.1 = 0 then 1 else 2
theorem act {K : Type} [CommRing K] (u y) : (Tm q Bt R W τ).map (Int.cast : ℤ → K) *ᵥ (Sum.elim u y ∘ τ) =
    Sum.elim (u + R.map Int.cast *ᵥ (W.map Int.cast *ᵥ u + (Sg q Bt).map Int.cast *ᵥ y)) (W.map Int.cast *ᵥ u + (Sg q Bt).map Int.cast *ᵥ y) := by
  rw [Tm, ← submatrix_map, submatrix_mulVec_equiv, Matrix.map_mul_intCast, ← mulVec_mulVec, fromBlocks_map, fromBlocks_map]
  simp [fromBlocks_mulVec, Function.comp_assoc]
/-- With Wᵀ Gm = -A and T = (R; I), the matrix Tm (e + T W, then T S_g) gives a basis with an exact Gram–Schmidt bound. -/
theorem trapdoor_basis (B0 : 0 < Bt) (hW : (W.map (Int.cast : ℤ → ZMod q))ᵀ * Gm (m := m) (d := d) q Bt = -A) (hτ : Monotone (rk ∘ τ)) (t : ℝ)
    (ht : ∀ p, ∑ i, (R i p : ℝ)^2 + 1 ≤ t^2) :
    (∀ x, zq q x ᵥ* fromRows A (Gm q Bt - (R.map (Int.cast : ℤ → ZMod q))ᵀ * A) = 0 ↔ ∃ y, x = Tm q Bt R W τ *ᵥ y) ∧
    Function.Surjective ((Tm q Bt R W τ).map (Int.cast : ℤ → ℝ)).mulVec ∧
    GS (((Tm q Bt R W τ).map (Int.cast : ℤ → ℝ))ᵀ * (1 : Matrix (b ⊕ Fin (m+1) × d) (b ⊕ Fin (m+1) × d) ℝ) * (Tm q Bt R W τ).map (Int.cast : ℤ → ℝ))
      (max 1 ((max (Bt + 1 : ℝ) (q / Bt^m) * t)^2)) := by
  have q0 : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have b0 : (0:ℝ) < Bt := by exact_mod_cast B0
  have up : ∀ y : Fin (m+1) × d → ℤ, (Sg q Bt).map (Int.cast : ℤ → ℝ) *ᵥ (fun p => y p) = fun p => ((Sg q Bt *ᵥ y) p : ℝ) := fun y => by
    ext p; simp [mulVec, dotProduct]
  have su : ∀ z, ∃ y, (Sg (m := m) (d := d) q Bt).map (Int.cast : ℤ → ℝ) *ᵥ y = z := fun z => by
    choose y hy using fun p : Fin (m+1) × d => (kerG q Bt (Pi.single p q)).1 (by
      rw [show zq q (Pi.single p (q:ℤ)) = 0 by ext; simp [zq, Pi.single_apply], zero_vecMul])
    refine ⟨∑ p, (z p / q) • fun p' => (y p p' : ℝ), ?_⟩
    simp only [mulVec_sum, mulVec_smul, up, ← hy]; ext p; simp [Pi.single_apply, q0]
  have syn : ∀ u z, zq q (Sum.elim (u + R *ᵥ z) z) ᵥ* fromRows A (Gm q Bt - (R.map (Int.cast : ℤ → ZMod q))ᵀ * A) = zq q (z - W *ᵥ u) ᵥ* Gm q Bt := fun u z => by
    rw [show zq q (Sum.elim (u + R *ᵥ z) z) = Sum.elim (zq q u + zq q (R *ᵥ z)) (zq q z) by ext (i | i) <;> simp [zq],
      show zq q (z - W *ᵥ u) = zq q z - zq q (W *ᵥ u) by ext; simp [zq], sumElim_vecMul_fromRows, zmul, zmul, sub_vecMul, add_vecMul, vecMul_sub,
      vecMul_vecMul, vecMul_vecMul, hW, vecMul_neg]; abel
  have az := act (K := ℤ) q Bt R W τ
  simp only [Int.cast_id, map_id', show (Int.cast : ℤ → ℤ) = fun x => x from rfl] at az
  refine ⟨fun x => ⟨fun h => ?_, ?_⟩, fun x => ?_, fun i => ?_⟩
  · have e : x = Sum.elim (x ∘ .inl - R *ᵥ (x ∘ .inr) + R *ᵥ (x ∘ .inr)) (x ∘ .inr) := by ext (i | i) <;> simp
    rw [e, syn, kerG] at h; obtain ⟨y, hy⟩ := h
    exact ⟨_, by rw [az, ← hy, add_sub_cancel]; exact e⟩
  · rintro ⟨y, rfl⟩
    rw [show y = Sum.elim (y ∘ τ.symm ∘ .inl) (y ∘ τ.symm ∘ .inr) ∘ τ by
      ext j; obtain ⟨p, rfl⟩ := τ.symm.surjective j; cases p <;> simp, az, syn, kerG]
    exact ⟨_, add_sub_cancel_left _ _⟩
  · obtain ⟨y, hy⟩ := su (x ∘ .inr - W.map Int.cast *ᵥ (x ∘ .inl - R.map Int.cast *ᵥ (x ∘ .inr)))
    exact ⟨_, by rw [act, hy, add_sub_cancel]; ext (i | i) <;> simp⟩
  suffices ∃ u y, Sum.elim u y (τ i) = 1 ∧ (∀ p, p ≠ τ i → rk p ≤ rk (τ i) → Sum.elim u y p = 0) ∧
      ∀ z, z = W.map Int.cast *ᵥ u + (Sg q Bt).map Int.cast *ᵥ y → (u + R.map Int.cast *ᵥ z) ⬝ᵥ (u + R.map Int.cast *ᵥ z) + z ⬝ᵥ z ≤ (max 1 ((max (Bt + 1 : ℝ) (q / Bt^m) * t)^2) : ℝ) by
    obtain ⟨u, y, h1, h2, h3⟩ := this
    exact ⟨Sum.elim u y ∘ τ, h1, fun j hj => h2 _ (fun e => hj.ne (τ.injective e)) (hτ hj.le),
      by rw [qf, one_mulVec, act, sumElim_dotProduct_sumElim]; exact h3 _ rfl⟩
  have t0 := sq_nonneg t
  rcases τ i with j | ⟨n, c⟩
  · obtain ⟨y, hy⟩ := su (-(W.map Int.cast *ᵥ Pi.single j 1))
    refine ⟨Pi.single j 1, y, by simp, ?_, fun z hz => ?_⟩
    · rintro (p | p) h l
      · exact Pi.single_eq_of_ne (by simpa using h) _
      · simp only [rk, Sum.elim_inl, Sum.elim_inr] at l; split_ifs at l <;> omega
    · rw [hy, add_neg_cancel] at hz; simp [hz]
  induction n using Fin.cases with
  | zero =>
    obtain ⟨y, a, h⟩ := lad q Bt c (Fin.last m)
    refine ⟨0, (fun p => ((Pi.single (0, c) 1 : _ → ℤ) p : ℝ)) + (q / Bt^m : ℝ) • fun p => (y p : ℝ), by simp [a], ?_, fun z hz => ?_⟩
    · rintro (p | ⟨n, c'⟩) h l
      · rfl
      · obtain rfl : n = 0 := by by_contra g; simp [rk, g] at l
        simp [a, Pi.single_apply] at h ⊢; exact h
    · have : z = Pi.single (Fin.last m, c) (q / Bt^m : ℝ) := by
        rw [hz, mulVec_add, mulVec_smul, up, up, h, sg_single_zero]; ext p; simp [Pi.single_apply]; split_ifs <;> field_simp <;> ring
      refine le_trans ?_ (le_max_right _ _)
      have g := pow_le_pow_left₀ (by positivity) (le_max_right (Bt + 1 : ℝ) (q / Bt^m)) 2
      rw [this, single_dotProduct, mul_pow]
      refine le_trans (le_of_eq ?_) (mul_le_mul g (ht (Fin.last m, c)) (by positivity) (by positivity))
      simp [dotProduct, mul_add, mul_sum, sq]; exact sum_congr rfl fun _ _ => by ring
  | succ n =>
    refine ⟨0, fun p => ((Pi.single (n.succ, c) 1 : _ → ℤ) p : ℝ), by simp, ?_, fun z hz => ?_⟩
    · rintro (p | p) h l
      · rfl
      · simp [Pi.single_apply] at h ⊢; exact h
    · have : z = Pi.single (n.castSucc, c) (Bt:ℝ) - Pi.single (n.succ, c) 1 := by
        rw [hz, up, sg_single_succ]; ext p; simp [Pi.single_apply]
      refine le_trans ?_ (le_max_right _ _)
      have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left (Bt + 1 : ℝ) (q / Bt^m)) 2) t0
      have ne : n.castSucc ≠ n.succ := (Fin.castSucc_lt_succ (i := n)).ne
      have z2 : z ⬝ᵥ z = Bt^2 + 1 := by rw [this]; simp [Pi.single_apply, ne, ne.symm, sq]
      have z1 : (0 + R.map Int.cast *ᵥ z) ⬝ᵥ (0 + R.map Int.cast *ᵥ z) ≤ ∑ i, ((Bt^2 + Bt) * (R i (n.castSucc, c) : ℝ)^2 + (Bt + 1) * (R i (n.succ, c) : ℝ)^2) := by
        rw [this, mulVec_sub]; refine sum_le_sum fun i _ => ?_
        simp; nlinarith [mul_nonneg b0.le (sq_nonneg ((R i (n.castSucc, c) : ℝ) + R i (n.succ, c)))]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at z1
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left (ht (n.castSucc, c)) (show (0:ℝ) ≤ Bt^2 + Bt by positivity), mul_le_mul_of_nonneg_left (ht (n.succ, c)) (show (0:ℝ) ≤ Bt + 1 by positivity)]
theorem W_ex : ∃ W : Matrix (Fin (m+1) × d) b ℤ, (W.map (Int.cast : ℤ → ZMod q))ᵀ * Gm (m := m) (d := d) q Bt = -A :=
  ⟨fun p i => if p.1 = 0 then -((A i p.2).val : ℤ) else 0, by ext i c; simp [mul_apply, Gm, Fintype.sum_prod_type, Matrix.map, Fin.sum_univ_succ]⟩
end Trapdoor
/-- the decoder's condition follows from the probe lemma's parameters (GS² ≤ 1/lam²) -/
theorem dec_par {al K ρ lam : ℝ} (a0 : 0 < al) (a1 : al < 1) (hK : 4 * (2.6 / al) ≤ K) (r0 : 0 ≤ ρ) (hl : 2 * K * ρ < lam)
    (hρ : exp (-π * ρ^2) ≤ al / 100) : 1 / lam^2 * (1 / (0.39 * al * K - 1))^2 ≤ 1/4 := by
  rw [← mul_div_assoc, div_le_iff₀ a0] at hK
  have K1 : 10 ≤ K := by nlinarith
  have r : 0.4 ≤ ρ := by by_contra c; nlinarith [add_one_le_exp (-π * ρ^2), pi_le_four, pi_pos, sq_nonneg ρ, mul_le_mul_of_nonneg_right pi_le_four (sq_nonneg ρ)]
  have l : 2 ≤ lam := by nlinarith
  have t : (1 / (0.39 * al * K - 1))^2 ≤ 1 := pow_le_one₀ (div_nonneg zero_le_one (by nlinarith)) (by rw [div_le_one (by nlinarith)]; nlinarith)
  exact (mul_le_of_le_one_right (by positivity) t).trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
end
end TrapdoorDecoder
#print axioms TrapdoorDecoder.decides
#print axioms TrapdoorDecoder.trapdoor_basis
#print axioms TrapdoorDecoder.W_ex
#print axioms TrapdoorDecoder.dec_par
#print axioms QaryPoisson.probe_bound_gen
