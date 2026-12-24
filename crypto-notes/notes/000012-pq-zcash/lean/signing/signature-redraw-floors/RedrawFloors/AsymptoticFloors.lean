import RedrawFloors.ExplicitNoRewindFloor
import RedrawFloors.LevelFloors
import RedrawFloors.AsymptoticStatements
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma dBlock_num {η s x q c ld g L : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 10) (x0 : 0 < x) (hx : 2 * x ≤ s)
    (hs : 20 ≤ η * s) (q0 : 0 ≤ q) (L0 : 0 < L) (L1 : L ≤ 1) (c0 : 0 ≤ c)
    (hc : c * ((1 - η) * x) ≤ q * (1 + η)) (hld : ld ≤ x + η * s) (hg : s - x - 2 * η * s ≤ g)
    (hq : q < (1 - 10 * η) * s * x / (L * (1 + 3 * x / (s - x)))) :
    0 < g ∧ (1 + c + (3 * c * ld + 3) / g) * L ≤ (1 - η) * s := by
  have s0 : 200 ≤ s := by nlinarith
  have w0 : 0 < s - x := by linarith
  have g1 : (1 - 4 * η) * (s - x) ≤ g := by nlinarith
  have g3 : 3 ≤ g := by nlinarith
  have g0 : 0 < g := by linarith
  refine ⟨g0, ?_⟩
  set r := 1 + 3 * x / (s - x) with hr
  have r1 : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have er : r * (s - x) = s + 2 * x := by rw [hr]; field_simp; ring
  have a : ld / g * (1 - 4 * η) * (s - x) ≤ x + 2 * η * (s - x) := by
    have : ld / g ≤ (x + 2 * η * (s - x)) / ((1 - 4 * η) * (s - x)) :=
      div_le_div₀ (by positivity) (by nlinarith) (mul_pos (by linarith) w0) g1
    rw [le_div_iff₀ (mul_pos (by linarith) w0)] at this; linarith
  have b : (1 + 3 * (ld / g)) * (1 - 4 * η) ≤ r * (1 + 2 * η) := by
    refine le_of_mul_le_mul_right ?_ w0
    have : r * (1 + 2 * η) * (s - x) = (s + 2 * x) * (1 + 2 * η) := by rw [← er]; ring
    nlinarith [mul_pos η0 x0]
  rw [lt_div_iff₀ (by positivity)] at hq
  have d : c * (L * r) * (1 - η) ≤ (1 - 10 * η) * s * (1 + η) := by
    refine le_of_mul_le_mul_right ?_ x0
    have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ L * r by positivity)
    have h2 := mul_le_mul_of_nonneg_right hq.le (show 0 ≤ 1 + η by positivity)
    linarith
  have e : c * (1 + 3 * (ld / g)) * L ≤ (1 - 2 * η) * s := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (1 - 4 * η) * (1 - η) from mul_pos (by linarith) (by linarith))
    have h1 := mul_le_mul_of_nonneg_right b (show 0 ≤ c * L * (1 - η) from
      mul_nonneg (by positivity) (by linarith))
    have h2 := mul_le_mul_of_nonneg_right d (show 0 ≤ 1 + 2 * η by positivity)
    have h3 : (1 - 10 * η) * (1 + η) * (1 + 2 * η) ≤ (1 - 2 * η) * ((1 - 4 * η) * (1 - η)) := by
      nlinarith [mul_pos η0 η0, mul_pos η0 (mul_pos η0 η0)]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ s by linarith)
    linarith
  have f : 3 / g ≤ 1 := (div_le_one g0).2 g3
  have f0 : 0 ≤ 3 / g := by positivity
  have : (1 + c + (3 * c * ld + 3) / g) * L = (1 + 3 / g) * L + c * (1 + 3 * (ld / g)) * L := by ring
  nlinarith

set_option maxHeartbeats 2000000 in
theorem asymptotic_floor : LogQueryFloor := by
  intro ε hε
  set η := min (ε / 10) (1 / 10) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 10 := min_le_right _ _
  have η2 : η ≤ ε / 10 := min_le_left _ _
  clear_value η
  set n0 := ⌈1 / η⌉₊
  have n1 : 1 / η ≤ n0 := Nat.le_ceil _
  have n2 : (0 : ℝ) < n0 := lt_of_lt_of_le (by positivity) n1
  refine ⟨⌈exp (n0 / η + 1000 / η ^ 4)⌉₊, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc Q0 qS v q N lam hb hQ hq hq1 hα hM hN hS hL
  have hN' : exp (n0 / η + 1000 / η ^ 4) ≤ N := Nat.ceil_le.1 hN
  have N0 : (0 : ℝ) < N := (exp_pos _).trans_le hN'
  set s := lam * log 2 with hs
  set x := log (N : ℝ) with hx
  have eN : exp x = N := exp_log N0
  have x1 : n0 / η + 1000 / η ^ 4 ≤ x := (le_log_iff_exp_le N0).2 hN'
  have p1 : 0 < n0 / η := by positivity
  have p2 : 0 < 1000 / η ^ 4 := by positivity
  have x0 : 0 < x := by linarith
  have e2 : ∀ a : ℝ, (2 : ℝ) ^ (a * lam) = exp (a * s) := fun a => by
    rw [rpow_def_of_pos two_pos, hs]; congr 1; ring
  have xs : 2 * x ≤ s := by
    have := e2 1
    rw [one_mul, one_mul] at this
    rw [this, ← eN, ← exp_nat_mul] at hS
    exact_mod_cast exp_le_exp.1 hS
  have s4 : 1000 ≤ s * η ^ 4 := (div_le_iff₀ (by positivity)).1 (by linarith)
  have s0 : 0 < s := by linarith
  have hη4 : η ^ 4 ≤ η := pow_le_of_le_one η0.le (by linarith) (by norm_num)
  have s20 : 20 ≤ η * s := by nlinarith
  have s200 : 200 ≤ s := by nlinarith
  have big : 40 * s ^ 3 ≤ exp (η * s) := by
    have := pow_div_factorial_le_exp (η * s) (by positivity) 4
    have h := mul_le_mul_of_nonneg_right s4 (show 0 ≤ s ^ 3 by positivity)
    have h3 : 0 ≤ s ^ 3 := by positivity
    norm_num [Nat.factorial] at this
    nlinarith
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  have w0 : 0 < s - x := by linarith
  have r1 : 1 ≤ 1 + 3 * x / (s - x) := le_add_of_nonneg_right (by positivity)
  by_contra hcon
  have hq2 : (q : ℝ) < (1 - 10 * η) * s * x / (log 2 * (1 + 3 * x / (s - x))) :=
    (not_le.1 hcon).trans_le (by gcongr; linarith)
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have qs : (q : ℝ) ≤ s ^ 2 := by
    rw [lt_div_iff₀ (by positivity)] at hq2
    have a : 1 / 2 ≤ log 2 * (1 + 3 * x / (s - x)) := by nlinarith
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ q by positivity)
    nlinarith [mul_pos s0 x0, mul_pos η0 (mul_pos s0 x0)]
  have q2 : 2 * (q : ℝ) ≤ exp (η * s) := by
    have := mul_le_mul_of_nonneg_right s200 (sq_nonneg s)
    have := sq_nonneg s
    linarith
  have xn : n0 ≤ η * x := by
    have : n0 / η ≤ x := by linarith
    rwa [div_le_iff₀' η0] at this
  have N1 : x + 1 ≤ N := eN ▸ add_one_le_exp x
  have nN : n0 < N := by
    have : (n0 : ℝ) < N := by nlinarith
    exact_mod_cast this
  have hΛ : (1 - η) * x ≤ log ((N : ℝ) / n0) := by
    rw [log_div N0.ne' n2.ne']; linarith [log_le_sub_one_of_pos n2]
  have Λ0 : 0 < (1 - η) * x := mul_pos (by linarith) x0
  have hQ' : (Q0 : ℝ) ≤ q := by exact_mod_cast hQ
  have eγ : (s - x - η * s) / log 2 * log 2 = s - x - η * s := div_mul_cancel₀ _ (by linarith)
  obtain ⟨g0, hmain⟩ := dBlock_num (c := (q + Q0 / n0) / log ((N : ℝ) / n0)) (ld := log (Q0 + q * N))
    (g := (s - x - η * s) / log 2 * log 2 - log q) η0 η1 x0 xs s20 (by positivity) (by linarith)
    (by linarith) (div_nonneg (by positivity) (by linarith))
    (by
      refine (mul_le_mul_of_nonneg_left hΛ (div_nonneg (by positivity) (by linarith))).trans ?_
      rw [div_mul_cancel₀ _ (by linarith)]
      have : (Q0 : ℝ) / n0 ≤ q * η := by
        rw [div_le_iff₀ n2]; rw [div_le_iff₀ η0] at n1; nlinarith
      linarith)
    (by
      rw [log_le_iff_le_exp (by positivity), exp_add, eN]; nlinarith)
    (by
      have : log q ≤ η * s := (log_le_iff_le_exp (by positivity)).2 (by linarith)
      rw [eγ]; linarith) hq2
  set E := exp ((1 - η) * s) with hE
  have e1 : exp ((1 - η) * s + 1) ≤ 3 * E := by
    rw [exp_add, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le
  have NE : (N : ℝ) ≤ E := eN ▸ exp_le_exp.2 (by nlinarith)
  have EE : E * exp (η * s) = exp s := by rw [hE, ← exp_add]; congr 1; ring
  have E1 : 1 ≤ E := by linarith
  have s3 : 1 ≤ s ^ 3 := one_le_pow₀ (by linarith)
  obtain ⟨n, -, hn, A, T, hT, hA, hw⟩ := sc.weighted_floor Q0 qS v q n0 N ((s - x - η * s) / log 2) ((1 - η) * s)
    hb hq hq1 (by exact_mod_cast n2) nN g0 (by rw [hα, one_mul]; exact hmain) (by
      refine le_trans ?_ hM
      rw [e2, two_mul s, exp_add s s]
      have a : 3 * E ≤ exp s := by nlinarith
      exact mul_le_mul (by linarith) (e1.trans a) (exp_pos _).le (exp_pos _).le)
  have lv := hL A (T + 1) (by omega) fun k => ((hA k).monoN hn).mono (by omega)
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hv : (v : ℝ) ≤ q := by exact_mod_cast (by omega)
  have eG : N * (2 : ℝ) ^ ((s - x - η * s) / log 2) = E := by
    rw [rpow_def_of_pos two_pos, mul_comm (log 2), eγ, ← eN, ← exp_add, hE]; congr 1; ring
  have t1 : (n : ℝ) * v ≤ E * q := mul_le_mul (by linarith) hv (by positivity) (by linarith)
  have t2 : 4 * n * q * (2 : ℝ) ^ ((s - x - η * s) / log 2) ≤ 4 * (E * q) := by
    rw [← eG]
    have := mul_le_mul_of_nonneg_right hn'
      (show 0 ≤ q * (2 : ℝ) ^ ((s - x - η * s) / log 2) by positivity)
    linarith
  have t3 : ((⌈2 * exp ((1 - η) * s + 1)⌉₊ : ℕ) : ℝ) * q ≤ (7 * E) * q :=
    mul_le_mul_of_nonneg_right (by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * exp ((1 - η) * s + 1) by positivity)]) (by positivity)
  have t4 : E * q ≤ E * s ^ 2 := mul_le_mul_of_nonneg_left qs (by linarith)
  have t5 : ((T + 1 : ℕ) : ℝ) ≤ 13 * (E * s ^ 2) := by push_cast; nlinarith
  have en := e2 (-1)
  rw [neg_one_mul, neg_one_mul, exp_neg] at en
  rw [en, ← div_eq_mul_inv] at lv
  have h0 : 0 < (1 - η) * s + 1 := by nlinarith
  have fin := hw.trans lv
  rw [hα, mul_one_div, div_le_div_iff₀ h0 (exp_pos _), ← EE] at fin
  have a := mul_le_mul t5 (show (1 - η) * s + 1 ≤ s by linarith) h0.le (by positivity)
  have b := mul_le_mul_of_nonneg_left big (show 0 ≤ E by linarith)
  have c : 0 < E * s ^ 3 := by positivity
  nlinarith

end PlainSigFloors
#print axioms PlainSigFloors.asymptotic_floor
