import RedrawFloors.CoreCellSum
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma d_pick {n0 N : ℕ} (h0 : 1 ≤ n0) (hN : n0 < N) (T : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ n ∈ Ioc n0 N, wD n * T n ≤ B) : 0 < log ((N : ℝ) / n0) ∧
    ∃ n, n0 < n ∧ n ≤ N ∧ T n / n ≤ B / log ((N : ℝ) / n0) := by
  have p0 : (0 : ℝ) < n0 := by exact_mod_cast h0
  have hΛ : 0 < log ((N : ℝ) / n0) := log_pos ((one_lt_div p0).2 (by exact_mod_cast hN))
  have hs : ∀ N : ℕ, n0 ≤ N → log (N : ℝ) - log n0 ≤ ∑ n ∈ Ioc n0 N, wD n * n := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have p : (0 : ℝ) < N := by exact_mod_cast (by omega)
      have := log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / N by positivity)
      rw [log_div (by positivity) p.ne'] at this
      have e : wD (N + 1) * ((N + 1 : ℕ) : ℝ) = (N + 1) / N - 1 := by
        simp only [wD]; push_cast; rw [add_sub_cancel_right]; field_simp; ring
      rw [sum_Ioc_succ_top hN, e]; push_cast; linarith
  have h1 := hs N hN.le
  rw [← log_div (by exact_mod_cast (by omega)) p0.ne'] at h1
  refine ⟨hΛ, ?_⟩
  obtain ⟨n, hn, h2⟩ := exists_le_of_sum_le (f := fun n => wD n * T n)
    (g := fun n : ℕ => wD n * n * (B / log ((N : ℝ) / n0))) (nonempty_Ioc.2 hN) (by
      rw [← sum_mul]
      refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 (by positivity)))
      field_simp)
  obtain ⟨a, b⟩ := mem_Ioc.1 hn
  have p : (1 : ℝ) < n := by exact_mod_cast (by omega)
  have w : 0 < wD n := one_div_pos.2 (mul_pos (by linarith) (by linarith))
  rw [mul_assoc] at h2
  exact ⟨n, a, b, (div_le_iff₀' (by linarith)).2 (le_of_mul_le_mul_left h2 w)⟩

lemma lnp_of_le {z : ℝ} (h0 : 0 ≤ z) (h : z ≤ 1) : lnp z = 0 := max_eq_right (log_nonpos h0 h)
lemma lnp_of_ge {z : ℝ} (h : 1 ≤ z) : lnp z = log z := max_eq_left (log_nonneg h)

/-- with w2 ≤ w1 (w = 1/z) -/
lemma d_step {w1 w2 : ℝ} (h2 : 0 < w2) (h : w2 ≤ w1) :
    lnp w2 * (1 - w2 / w1) ≤ lnp w1 ^ 2 / 2 - lnp w2 ^ 2 / 2 ∧
    min 1 w2 * (1 - w2 / w1) ≤ (min 1 w1 + lnp w1) - (min 1 w2 + lnp w2) ∧
    min 1 (1 / w1) * (w1 - w2) ≤ (min 1 w1 + lnp w1) - (min 1 w2 + lnp w2) := by
  have h1 : 0 < w1 := by linarith
  have l := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne'] at l
  have r0 : 0 < w2 / w1 := div_pos h2 h1
  have r1 : w2 / w1 ≤ 1 := (div_le_one h1).2 h
  have e : w2 / w1 * w1 = w2 := by field_simp
  have e' : 1 / w1 * (w1 - w2) = 1 - w2 / w1 := by field_simp
  by_cases a : 1 ≤ w2
  · have := log_nonneg a
    have := log_le_log h2 h
    rw [lnp_of_ge a, lnp_of_ge (a.trans h), min_eq_left a, min_eq_left (a.trans h),
      min_eq_right ((div_le_one h1).2 (a.trans h)), e']
    exact ⟨by nlinarith, by linarith, by linarith⟩
  · push Not at a
    rw [lnp_of_le h2.le a.le, min_eq_right a.le]
    refine ⟨by nlinarith [sq_nonneg (lnp w1)], ?_⟩
    by_cases b : 1 ≤ w1
    · have l1 := log_le_sub_one_of_pos (one_div_pos.2 h1)
      rw [log_div one_ne_zero h1.ne', log_one] at l1
      have i1 : 1 / w1 ≤ 1 := (div_le_one h1).2 b
      have e2 : w2 / w1 = w2 * (1 / w1) := by ring
      have : 1 - w2 / w1 ≤ 1 + log w1 - w2 := by rw [e2]; nlinarith
      rw [lnp_of_ge b, min_eq_left b, min_eq_right i1, e']
      exact ⟨by nlinarith, by linarith⟩
    · push Not at b
      rw [lnp_of_le h1.le b.le, min_eq_right b.le, min_eq_left ((one_le_div h1).2 b.le)]
      exact ⟨by nlinarith, by linarith⟩

lemma d_minsum {A : ℝ} (hA : 0 < A) : ∀ m : ℕ,
    ∑ t ∈ range m, min 1 (A / ((t + 1 : ℕ) : ℝ)) ≤ A * (min 1 (m / A) + lnp (m / A))
  | 0 => by simp [lnp]
  | 1 => by
      have := lnp_nonneg ((1 : ℝ) / A)
      simp only [range_one, sum_singleton, zero_add, Nat.cast_one, div_one]
      rw [mul_add, mul_min_of_nonneg _ _ hA.le, mul_one, mul_one_div_cancel hA.ne', min_comm]
      nlinarith
  | m + 2 => by
      have ih := d_minsum hA (m + 1)
      have s := (d_step (w1 := ((m + 2 : ℕ) : ℝ) / A) (w2 := ((m + 1 : ℕ) : ℝ) / A) (by positivity)
        (by gcongr; omega)).2.2
      have e : ((m + 2 : ℕ) : ℝ) / A - ((m + 1 : ℕ) : ℝ) / A = 1 / A := by push_cast; ring
      rw [e, one_div_div, mul_one_div, div_le_iff₀' hA] at s
      rw [sum_range_succ]; linarith

lemma d_tails {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ n ∈ Ioc m N, lnp (m / (θ * n)) / n ≤ log (1 / θ) ^ 2 / 2 ∧
    ∑ n ∈ Ioc m N, wD n * ∑ t ∈ range m, min 1 (θ * n / ((t + 1 : ℕ) : ℝ))
      ≤ θ * ((log (1 / θ) + 2) ^ 2 / 2) := by
  have p : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have i1 : 1 ≤ 1 / θ := (one_le_div h0).2 h1
  have y0 := log_nonneg i1
  have e0 : (m : ℝ) / (θ * m) = 1 / θ := by field_simp
  have st : ∀ n : ℕ, m ≤ n → _ := fun n hn => by
    have pn : (0 : ℝ) < n := by exact_mod_cast (by omega)
    have s := d_step (w1 := (m : ℝ) / (θ * n)) (w2 := (m : ℝ) / (θ * (n + 1 : ℕ))) (by positivity)
      (by gcongr; omega)
    have e : 1 - (m : ℝ) / (θ * (n + 1 : ℕ)) / (m / (θ * n)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e, mul_one_div, mul_one_div] at s
    exact s
  have a := d_tele (fun n => lnp (m / (θ * n)) / n) (fun n => lnp (m / (θ * n)) ^ 2 / 2) m
    (fun _ _ => by positivity) (fun n hn => (st n hn).1) N
  have b := d_tele (fun n => min 1 (m / (θ * n)) / n) (fun n => min 1 (m / (θ * n)) + lnp (m / (θ * n))) m
    (fun _ _ => add_nonneg (by positivity) (lnp_nonneg _)) (fun n hn => (st n hn).2.1) N
  simp only [e0, lnp_of_ge i1, min_eq_left i1] at a b
  refine ⟨a, ?_⟩
  have c := (wD_tail hm N).trans ((div_le_one (by linarith)).2 p)
  calc _ ≤ ∑ n ∈ Ioc m N, θ * (lnp (m / (θ * n)) / n + min 1 (m / (θ * n)) / n
        + wD n * (1 + log (1 / θ))) := by
        refine sum_le_sum fun n hn => ?_
        have pn : (m : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        have pn0 : (0 : ℝ) < n := by linarith
        have pn1 : (0 : ℝ) < n - 1 := by linarith
        refine (mul_le_mul_of_nonneg_left (d_minsum (by positivity) m) (wD_nonneg n)).trans ?_
        have g : min 1 (m / (θ * n)) + lnp (m / (θ * n)) ≤ 1 + log (1 / θ) :=
          add_le_add (min_le_left _ _) (max_le (log_le_log (by positivity) (by rw [← e0]; gcongr)) y0)
        have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g (wD_nonneg n)) h0.le
        have e : wD n * (θ * n * (min 1 (m / (θ * n)) + lnp (m / (θ * n)))) =
            θ * (lnp (m / (θ * n)) / n + min 1 (m / (θ * n)) / n)
              + θ * (wD n * (min 1 (m / (θ * n)) + lnp (m / (θ * n)))) := by
          generalize min 1 (m / (θ * n)) = s
          generalize lnp (m / (θ * n)) = t
          simp only [wD]; field_simp; ring
        linarith
    _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul]
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        nlinarith

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma core_split {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (n : ℕ) (φ ψ : ℕ → ℝ)
    (h0 : ∀ t, φ t ≤ 1) (h1 : ∀ t, t ≠ 0 → φ t ≤ ψ t) :
    (sc.EE n fun r f l => ∑ x ∈ sc.Core r f l, φ (sc.tm r f l x)) ≤
      (sc.EE n fun r f l => ∑ x ∈ sc.Core r f l \ sc.D r f [], ψ (sc.tm r f l x)) + Q0 := by
  rw [← sc.EE_const n Q0, ← EE_add]
  refine sc.EE_mono fun r f l _ => ?_
  rw [← sum_sdiff (s₁ := sc.D r f []) (s₂ := sc.Core r f l) subset_union_left]
  refine add_le_add (sum_le_sum fun x hx => h1 _ ?_) ?_
  · have key : ∀ l, x ∈ sc.D r f l → sc.tm r f l x ≠ 0 := by
      intro l
      induction l with
      | nil => exact fun h => absurd h (mem_sdiff.1 hx).2
      | cons ρ l ih =>
        intro _
        simp only [tm]; split_ifs with H
        · exact ih H
        · omega
    exact key l (d_Core_D (mem_sdiff.1 hx).1)
  · refine (sum_le_card_nsmul _ _ 1 fun x _ => h0 _).trans ?_
    have := sc.d_D_card hb hq r f []
    simpa using this

lemma sub_range {n0 N : ℕ} {T : ℕ → ℝ} (h : ∀ n, 0 ≤ T n) :
    ∑ n ∈ Ioc n0 N, wD n * T n ≤ ∑ n ∈ range (N + 1), wD n * T n :=
  sum_le_sum_of_subset_of_nonneg (fun n hn => by simp only [mem_Ioc, mem_range] at *; omega)
    fun n _ _ => mul_nonneg (wD_nonneg n) (h n)

lemma Q0_tail (Q0 : ℕ) {n0 : ℕ} (h : 1 ≤ n0) (N : ℕ) : ∑ n ∈ Ioc n0 N, wD n * Q0 ≤ Q0 / n0 := by
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (wD_tail h N) (by positivity)).trans_eq (by ring)

lemma coreE_sum {Q0 qS v q n0 : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (h : 1 ≤ n0) (N : ℕ) :
    ∑ n ∈ Ioc n0 N, wD n * sc.coreE n ≤ q + Q0 / n0 := by
  refine le_trans ?_ (add_le_add ((sub_range (n0 := n0) fun n => sc.EE_nonneg' n fun _ _ _ => by positivity).trans
    (sc.core_cells_le hb hq N)) (Q0_tail Q0 h N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (wD_nonneg n)
  simpa [coreE, En_eq] using sc.core_split hb hq n (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)
    fun _ _ => le_rfl

lemma d_side {Q0 q n N : ℕ} {h L : ℝ} (hq1 : 1 ≤ q) (h1 : 1 ≤ n) (hn : n ≤ N) (hL : 0 < L)
    (hα : L ≤ sc.alpha * h) (hM : 2 * N * exp (h + 1) ≤ Fintype.card M) :
    (Q0 : ℝ) + q * n ≤ Q0 + q * N ∧ 0 ≤ h ∧ 2 * n * exp (h + 1) ≤ Fintype.card M := by
  have a0 : 0 ≤ sc.alpha :=
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  refine ⟨by gcongr, by by_contra H; nlinarith, le_trans (by gcongr) hM⟩

lemma d_logd {Q0 q N : ℕ} (hq1 : 1 ≤ q) (h1 : 1 ≤ N) : 0 ≤ log ((Q0 : ℝ) + q * N) := by
  have : 1 ≤ Q0 + q * N := by nlinarith
  exact log_nonneg (by exact_mod_cast this)

theorem weighted_floor : sc.LogRatioFloor := by
  intro Q0 qS v q n0 N γ h hb hq hq1 h0 hN Λ d c γ' hγ hα hM
  obtain ⟨hΛ, n, a, b, hc⟩ := d_pick h0 hN _ (by positivity) (sc.coreE_sum hb hq h0 N)
  have hd : 0 ≤ log d := d_logd hq1 (by omega)
  have c0 : 0 ≤ c := div_nonneg (by positivity) hΛ.le
  have l2 := log_pos one_lt_two
  obtain ⟨s1, s2, s3⟩ := sc.d_side (Q0 := Q0) hq1 (show 1 ≤ n by omega) b (by positivity) hα hM
  refine ⟨n, a, b, sc.forgerExplicit Q0 qS v q n d γ h (fun _ => 1) hb hq hq1 (by omega) s1 hγ
    (fun _ => one_pos) s2 (le_trans ?_ hα) s3⟩
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega)
  have e : (sc.En n fun r0 f l => ∑ x ∈ sc.Re r0 f l, log (1 / 1) + ∑ x ∈ sc.Core r0 f l, log (1 + 1))
      = log 2 * sc.coreE n := by
    rw [coreE, En_eq, ← EE_mul]; congr 1; funext r f l; simp [one_add_one_eq_two, mul_comm]
  rw [e, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, one_add_one_eq_two]
  have k : (3 * (sc.coreE n / n) * log d + 3) / γ' ≤ (3 * c * log d + 3) / γ' := by gcongr
  have e2 : (log 2 * sc.coreE n + n * log 2 * ((3 * (sc.coreE n / n) * log d + 3) / γ')) / n
      = (sc.coreE n / n + (3 * (sc.coreE n / n) * log d + 3) / γ') * log 2 := by
    generalize (3 * (sc.coreE n / n) * log d + 3) / γ' = s
    field_simp
  rw [e2]
  have hc' : sc.coreE n / n ≤ c := hc
  nlinarith

theorem weighted_floor_theta : sc.NoRewindFloorTheta := by
  intro Q0 qS v q n0 N γ h θ hb hq hq1 h0 hN θ0 θ1 y Λ d c γ' hγ hα hM
  have hd : 0 ≤ log d := d_logd hq1 (by omega)
  have i1 : 1 ≤ 1 / θ := (one_le_div θ0).2 θ1
  have y0 : 0 ≤ y := log_nonneg i1
  set κ := 3 * θ * (1 + y) * log d / γ' with hκ
  have κ0 : 0 ≤ κ := by positivity
  let T1 : ℕ → ℝ := fun n => sc.EE n fun r f l => ∑ x ∈ sc.Re r f l, lnp (sc.tm r f l x / (θ * n))
  let T2 : ℕ → ℝ := fun n => sc.EE n fun r f l =>
    ∑ x ∈ sc.Core r f l \ sc.D r f [], min 1 (θ * n / sc.tm r f l x)
  have s1 : ∑ n ∈ Ioc n0 N, wD n * T1 n ≤ y ^ 2 / 2 * v :=
    (sub_range fun n => sc.EE_nonneg' n fun _ _ _ => sum_nonneg fun _ _ => lnp_nonneg _).trans
      (sc.re_sum hb N (fun n t => lnp (t / (θ * n))) (fun _ _ => lnp_nonneg _) (fun n => by simp [lnp])
        (by positivity) fun t ht => (d_tails θ0 θ1 ht N).1)
  have s2 : ∑ n ∈ Ioc n0 N, wD n * T2 n ≤ θ * ((y + 2) ^ 2 / 2) * q :=
    (sub_range fun n => sc.EE_nonneg' n fun _ _ _ => sum_nonneg fun _ _ => by positivity).trans
      (sc.core_sum hb hq N (fun n t => min 1 (θ * n / t)) (fun _ _ => by positivity)
        (by positivity) fun t ht => (d_tails θ0 θ1 ht N).2)
  have s3 := mul_le_mul_of_nonneg_left (sc.coreE_sum hb hq h0 N) κ0
  obtain ⟨hΛ, n, a, b, hc⟩ := d_pick h0 hN (fun n => T1 n + T2 n + Q0 + κ * sc.coreE n)
    (B := (v * y ^ 2 / 2 + θ * q * (y + 2) ^ 2 / 2 + Q0 / n0) + κ * (q + Q0 / n0)) (by positivity) (by
      simp only [mul_add (wD _), sum_add_distrib, mul_left_comm (wD _) κ, ← mul_sum _ _ κ]
      linarith [Q0_tail Q0 h0 N])
  have c0 : 0 ≤ c := div_nonneg (by positivity) hΛ.le
  have hΛ' : 0 < Λ := hΛ
  have l2 := log_pos one_lt_two
  obtain ⟨t1, t2, t3⟩ := sc.d_side (Q0 := Q0) hq1 (show 1 ≤ n by omega) b (by positivity) hα hM
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega)
  let u : ℕ → ℝ := fun t => if t = 0 then 1 else min 1 (θ * n / t)
  have u0 : ∀ t, 0 < u t := fun t => by
    simp only [u]; split_ifs with H
    · exact one_pos
    · positivity
  have u1 : ∀ t, u t ≤ 1 := fun t => by
    simp only [u]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have lu : ∀ t, log (1 + u t) ≤ u t := fun t => by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + u t by linarith [u0 t])]
  refine ⟨n, a, b, sc.forgerExplicit Q0 qS v q n d γ h u hb hq hq1 (by omega) t1 hγ u0 t2
    (le_trans ?_ hα) t3⟩
  have e1 : ∀ t : ℕ, log (1 / u t) = lnp (t / (θ * n)) := fun t => by
    simp only [u]; split_ifs with H
    · simp [H, lnp]
    · rw [one_div, log_inv, neg_log_min (by positivity) (by positivity)]
  have e2 := sc.core_split hb hq n (fun t => log (1 + u t)) (fun t => min 1 (θ * n / t))
    (fun t => (lu t).trans (u1 t)) fun t ht => (lu t).trans_eq (if_neg ht)
  have e3 : ∑ i ∈ Icc 1 n, log (1 + u i) ≤ θ * n * (1 + y) := by
    have e : ∑ i ∈ Icc 1 n, log (1 + u i) = ∑ i ∈ range n, log (1 + u (i + 1)) := by
      rw [range_eq_Ico, sum_Ico_add' (fun i => log (1 + u i))]; rfl
    have := d_minsum (show 0 < θ * n by positivity) n
    rw [show (n : ℝ) / (θ * n) = 1 / θ by field_simp, lnp_of_ge i1, min_eq_left i1] at this
    rw [e]
    exact (sum_le_sum fun i _ => (lu _).trans_eq (if_neg (by omega))).trans this
  have cE : 0 ≤ sc.coreE n := sc.EE_nonneg' n fun _ _ _ => by positivity
  have e4 := mul_le_mul_of_nonneg_right e3
    (show 0 ≤ (3 * (sc.coreE n / n) * log d + 3) / γ' by positivity)
  have e5 : θ * n * (1 + y) * ((3 * (sc.coreE n / n) * log d + 3) / γ')
      = κ * sc.coreE n + 3 * θ * (1 + y) / γ' * n := by rw [hκ]; field_simp
  have e6 : ((v * y ^ 2 / 2 + θ * q * (y + 2) ^ 2 / 2 + Q0 / n0) + κ * (q + Q0 / n0)) / Λ
      = (v * y ^ 2 / 2 + θ * q * (y + 2) ^ 2 / 2 + Q0 / n0) / Λ
        + 3 * θ * (1 + y) * c * log d / γ' := by rw [hκ]; simp only [c]; ring
  rw [add_assoc, add_assoc, ← e6, En_eq, EE_add]
  refine add_le_add_right (le_trans ?_ (add_le_add_right hc _)) _
  rw [div_le_iff₀ pn, add_mul, div_mul_cancel₀ _ pn.ne']
  simp only [e1]
  linarith
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.weight_sum_bound
#print axioms PlainSigFloors.Scheme.rule_step_bound
#print axioms PlainSigFloors.Scheme.ineqBadSet
#print axioms PlainSigFloors.Scheme.forgerExplicit
#print axioms PlainSigFloors.Scheme.weighted_floor
#print axioms PlainSigFloors.Scheme.weighted_floor_theta
