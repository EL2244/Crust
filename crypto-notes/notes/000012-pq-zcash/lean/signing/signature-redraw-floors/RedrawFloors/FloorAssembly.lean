import RedrawFloors.RedrawBasics
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma lnp_nonneg (z : ℝ) : 0 ≤ lnp z := le_max_right _ _

lemma neg_log_min {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : -log (min 1 (a / r)) = lnp (r / a) := by
  unfold lnp
  by_cases h : r ≤ a
  · rw [min_eq_left ((one_le_div hr).2 h), log_one, neg_zero, max_eq_right]
    exact log_nonpos (by positivity) ((div_le_one ha).2 h)
  · push Not at h
    rw [min_eq_right ((div_le_one hr).2 h.le), max_eq_left (log_nonneg ((one_le_div ha).2 h.le)),
      ← log_inv, inv_div]

def Gf (a x : ℝ) : ℝ := if x ≤ a then x * log 2 else a * log 2 + a * log (x / a)

lemma code_tail {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ r ∈ Icc 1 n, log (1 + min 1 (a / (r : ℝ))) ≤ Gf a n := by
  induction n with
  | zero => simp [Gf, ha.le]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hn : (0 : ℝ) ≤ n := by positivity
    have hm : 0 < min 1 (a / ((n + 1 : ℕ) : ℝ)) := lt_min one_pos (by positivity)
    set g := log (1 + min 1 (a / ((n + 1 : ℕ) : ℝ))) with hg
    have g1 : g ≤ log 2 := log_le_log (by linarith) (by linarith [min_le_left 1 (a / ((n + 1 : ℕ) : ℝ))])
    have g2 : g ≤ a / (n + 1) := by
      have := log_le_sub_one_of_pos (x := 1 + min 1 (a / ((n + 1 : ℕ) : ℝ))) (by linarith)
      have h2 := min_le_right 1 (a / ((n + 1 : ℕ) : ℝ))
      push_cast at *; linarith
    suffices Gf a n + g ≤ Gf a ((n + 1 : ℕ) : ℝ) by linarith
    unfold Gf; push_cast
    by_cases h1 : (n : ℝ) + 1 ≤ a
    · rw [if_pos h1, if_pos (by linarith)]; linarith
    · rw [if_neg h1]
      push Not at h1
      by_cases h2 : (n : ℝ) ≤ a
      · rw [if_pos h2]
        have l1 := one_sub_inv_le_log_of_pos (x := (n + 1) / a) (by positivity)
        rw [inv_div] at l1
        have l2 : a * (1 - a / (n + 1)) = (n + 1 - a) * (a / (n + 1)) := by field_simp
        have l3 := mul_le_mul_of_nonneg_left l1 ha.le
        have l4 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ (n : ℝ) + 1 - a by linarith)
        have l5 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ a - n by linarith)
        nlinarith
      · rw [if_neg h2]
        push Not at h2
        have hn' : (0 : ℝ) < n := by linarith
        have l1 := one_sub_inv_le_log_of_pos (x := (n + 1) / n) (by positivity)
        rw [inv_div] at l1
        have l2 : log ((n + 1) / a) = log (n / a) + log ((n + 1) / n) := by
          rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp
        have l3 := mul_le_mul_of_nonneg_left l1 ha.le
        have l4 : a * (1 - n / (n + 1)) = a / (n + 1) := by field_simp; ring
        rw [l2]; linarith

theorem codeLemma : CodeLemma := by
  intro a d n ha had hn
  have hu : ∀ r ∈ Icc 1 n, 0 < min 1 (a / (r : ℝ)) := fun r hr => by
    have : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.1 hr).1
    exact lt_min one_pos (by positivity)
  constructor
  · have := prod_add (fun r : ℕ => min 1 (a / r) / (1 + min 1 (a / r)))
      (fun r : ℕ => 1 / (1 + min 1 (a / (r : ℝ)))) (Icc 1 n)
    rw [prod_eq_one (fun r hr => by have := hu r hr; field_simp; ring)] at this
    rw [this]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_powerset.1 hs
    rw [code, if_pos hs', prod_ite, filter_mem_eq_inter, inter_eq_right.2 hs', filter_notMem_eq_sdiff]
  · intro s hs
    have hpos : ∀ r ∈ Icc 1 n, 0 < (if r ∈ s then min 1 (a / (r : ℝ)) / (1 + min 1 (a / r))
        else 1 / (1 + min 1 (a / r))) := fun r hr => by
      have := hu r hr; split_ifs <;> positivity
    rw [code, if_pos hs]
    refine ⟨prod_pos hpos, ?_⟩
    rw [log_prod (fun r hr => (hpos r hr).ne'), ← sum_neg_distrib]
    have e1 : ∀ r ∈ Icc 1 n, -log (if r ∈ s then min 1 (a / (r : ℝ)) / (1 + min 1 (a / r))
        else 1 / (1 + min 1 (a / r))) = (if r ∈ s then lnp (r / a) else 0)
          + log (1 + min 1 (a / (r : ℝ))) := fun r hr => by
      have h0 := hu r hr
      have : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.1 hr).1
      split_ifs
      · rw [log_div h0.ne' (by positivity), ← neg_log_min ha this]; ring
      · rw [one_div, log_inv]; ring
    rw [sum_congr rfl e1, sum_add_distrib, sum_ite_mem, inter_eq_right.2 hs]
    have t := code_tail ha n
    have l2 : log (2 * d / a) = log 2 + log (d / a) := by
      rw [mul_div_assoc, log_mul (by norm_num) (by have : 0 < d := by linarith
                                                   positivity)]
    have l3 : 0 ≤ log (d / a) := log_nonneg ((one_le_div ha).2 had)
    have l4 : 0 < log 2 := log_pos (by norm_num)
    suffices Gf a n ≤ a * log (2 * d / a) by linarith
    rw [l2]; unfold Gf
    split_ifs with h
    · nlinarith
    · push Not at h
      have : log (n / a) ≤ log (d / a) :=
        log_le_log (by have : (0:ℝ) < n := by linarith
                       positivity) (by gcongr)
      nlinarith

lemma ramp {e : ℝ} (he : 0 < e) : ∀ (J : ℕ) (y : ℝ),
    ∑ j ∈ range J, max (y - j * e) 0 ≤ (y + e / 2) ^ 2 / (2 * e)
  | 0, y => by simp; positivity
  | J + 1, y => by
    by_cases hy : y ≤ 0
    · rw [sum_eq_zero]
      · positivity
      · intro j _; exact max_eq_right (by have : 0 ≤ (j : ℝ) * e := by positivity
                                          linarith)
    · rw [sum_range_succ']
      have ih := ramp he J (y - e)
      have : ∑ j ∈ range J, max (y - ((j + 1 : ℕ) : ℝ) * e) 0 = ∑ j ∈ range J, max (y - e - j * e) 0 :=
        sum_congr rfl fun j _ => by push_cast; ring_nf
      rw [this]
      have h2 : (y + e / 2) ^ 2 / (2 * e) = (y - e + e / 2) ^ 2 / (2 * e) + y := by field_simp; ring
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      rw [max_eq_left (by linarith)]; linarith

lemma ramp' {e : ℝ} (he : 0 < e) (y : ℝ) : ∀ (J : ℕ) (z : ℝ),
    ∑ j ∈ range J, (if z - j * e ≤ y then max (z - j * e) 0 else 0) ≤ (y + e / 2) ^ 2 / (2 * e)
  | 0, z => by simp; positivity
  | J + 1, z => by
    by_cases hz : z ≤ y
    · refine le_trans (sum_le_sum fun j _ => ?_) (ramp he (J + 1) y)
      split_ifs
      · exact max_le_max (by linarith) le_rfl
      · exact le_max_right _ _
    · rw [sum_range_succ']
      have ih := ramp' he y J (z - e)
      have : ∑ j ∈ range J, (if z - ((j + 1 : ℕ) : ℝ) * e ≤ y then max (z - ((j + 1 : ℕ) : ℝ) * e) 0 else 0)
          = ∑ j ∈ range J, (if z - e - j * e ≤ y then max (z - e - j * e) 0 else 0) :=
        sum_congr rfl fun j _ => by
          rw [show z - ((j + 1 : ℕ) : ℝ) * e = z - e - j * e by push_cast; ring]
      rw [this]
      simp only [Nat.cast_zero, zero_mul, sub_zero, if_neg hz]; linarith

lemma log_sqrt2_mul {D : ℝ} (hD : 0 < D) : log (√2 * D) = log D + log 2 / 2 := by
  rw [log_mul (by positivity) hD.ne', log_sqrt (by norm_num)]; ring

lemma cell_sum (a0 D r : ℝ) (J : ℕ) (ha : 0 < a0) (hD : 1 ≤ D) (hr : 0 < r) :
    ∑ j ∈ range J, (if r ≤ D * (a0 * 2 ^ j) then lnp (r / (a0 * 2 ^ j)) else 0)
      ≤ Real.log (√2 * D) ^ 2 / (2 * Real.log 2) := by
  have hD' : 0 < D := by linarith
  rw [log_sqrt2_mul hD']
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    (ramp' (log_pos (by norm_num)) (log D) J (log (r / a0)))
  have e1 : log (r / a0) - j * log 2 = log (r / (a0 * 2 ^ j)) := by
    rw [← log_pow, ← log_div (by positivity) (by positivity), div_div]
  rw [e1, lnp]
  congr 1
  rw [log_le_log_iff (by positivity) hD', div_le_iff₀ (by positivity)]

lemma const_h (α q : ℝ) (v J : ℕ) (h0 : 0 < α) (h1 : α ≤ 1) (hv : 1 ≤ v) (hq : (v : ℝ) ≤ q)
    (hJ : 1 ≤ J) :
    let θ := α * v / (J * log 2)
    0 < θ ∧ θ ≤ 3 * q / 2 ∧
      α * (v * (log (√2 * (3 * q / θ)) ^ 2 / (2 * log 2))) / J + θ * log (2 * (3 * q / θ))
        + α * log (1 / α) ≤ α * Scheme.hPrime α q v J ∧ 0 ≤ Scheme.hPrime α q v J := by
  intro θ
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hl : 0 < log 2 := by linarith
  have hθ : 0 < θ := by positivity
  have hθ2 : θ ≤ 3 * q / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 / 3 : ℝ) ≤ J * log 2 := by nlinarith
    nlinarith
  have hD : 2 ≤ 3 * q / θ := by rw [le_div_iff₀ hθ]; linarith
  refine ⟨hθ, hθ2, ?_, ?_⟩
  · have e : 12 * q * (J * log 2) / (α * v) = 2 ^ 2 * (3 * q / θ) := by
      simp only [θ]; field_simp; ring
    unfold Scheme.hPrime
    rw [e]
    set D := 3 * q / θ
    have hD0 : 0 < D := by linarith
    have hlD : 0 ≤ log D := log_nonneg (by linarith)
    rw [log_sqrt2_mul hD0, log_mul (by norm_num) hD0.ne', log_mul (by norm_num) hD0.ne', log_pow]
    have k : (log D + log 2 / 2) ^ 2 / 2 + (log 2 + log D) ≤ ((2 : ℕ) * log 2 + log D) ^ 2 / 2 := by
      push_cast; nlinarith
    have k2 := mul_le_mul_of_nonneg_left k hθ.le
    have e1 : α * (v * ((log D + log 2 / 2) ^ 2 / (2 * log 2))) / J
        = θ * ((log D + log 2 / 2) ^ 2 / 2) := by simp only [θ]; field_simp
    have e2 : α * (v * (((2 : ℕ) : ℝ) * log 2 + log D) ^ 2 / (2 * (J * log 2)))
        = θ * ((((2 : ℕ) : ℝ) * log 2 + log D) ^ 2 / 2) := by simp only [θ]; field_simp
    rw [mul_add α, e1, e2]; linarith
  · unfold Scheme.hPrime
    have : 0 ≤ log (1 / α) := log_nonneg ((one_le_div h0).2 h1)
    positivity

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma alpha_le_one : sc.alpha ≤ 1 :=
  Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _

lemma rank_append {r0 : R0} {f : X → Y} {l' : List (M × R)} (l : List (M × R)) {x : X}
    (h : x ∈ sc.Lst r0 f l') : sc.rank r0 f (l ++ l') x = sc.rank r0 f l' x := by
  obtain ⟨t, ht⟩ := sc.Lst_prefix r0 f l' l
  simp only [rank, ← ht, List.idxOf_append_of_mem h]

lemma rank_le {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {r0 : R0} {f : X → Y} {l : List (M × R)}
    {x : X} (h : x ∈ sc.Lst r0 f l) : sc.rank r0 f l x ≤ Q0 + qS * l.length := by
  have := List.idxOf_lt_length_of_mem h
  have := sc.Lst_len hb r0 f l
  unfold rank; omega

def Cmax (D a : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) : ℝ :=
  ∑ x ∈ sc.V r0 f ρ f, if (sc.rank r0 f l x : ℝ) ≤ D * a then lnp (sc.rank r0 f l x / a) else 0

lemma C_le_Cmax {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {D a : ℝ} {r0 : R0} {f : X → Y}
    {l' : List (M × R)} (l : List (M × R)) (ρ : M × R)
    (h : ((Q0 + qS * l'.length : ℕ) : ℝ) ≤ D * a) :
    sc.C a r0 f l' ρ ≤ sc.Cmax D a r0 f (l ++ l') ρ := by
  unfold C Cmax
  refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => ?_)
  · have hx' := sc.mem_Lst_of_U (mem_inter.1 hx).2
    rw [sc.rank_append l hx', if_pos]
    exact le_trans (by exact_mod_cast sc.rank_le hb hx') h
  · split_ifs
    · exact lnp_nonneg _
    · exact le_rfl

lemma sum_Cmax {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) {D a0 : ℝ} (ha : 0 < a0) (hD : 1 ≤ D)
    (J : ℕ) (r0 : R0) (f : X → Y) (l : List (M × R)) (ρ : M × R) :
    ∑ j ∈ range J, sc.Cmax D (a0 * 2 ^ j) r0 f l ρ ≤ v * (log (√2 * D) ^ 2 / (2 * log 2)) := by
  unfold Cmax
  rw [sum_comm]
  refine le_trans (sum_le_card_nsmul _ _ _ fun x _ => cell_sum a0 D _ J ha hD ?_) ?_
  · unfold rank; positivity
  · rw [nsmul_eq_mul]
    have : 0 < log 2 := log_pos (by norm_num)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sc.V_card hb r0 f ρ f) (by positivity)

theorem redraw_tail : sc.BlockTimeBound := by
  intro Q0 qS v J t0 q θ hb hq ht hQ hθ hθ2 r0 f l ρ past hp
  have ht' : (1 : ℝ) ≤ t0 := by exact_mod_cast ht
  have hD : 1 ≤ 3 * q / θ := by rw [le_div_iff₀ hθ]; linarith
  refine le_trans (sum_le_sum fun j hj => ?_)
    (sc.sum_Cmax hb (a0 := θ * t0) (by positivity) hD J r0 f l ρ)
  obtain ⟨⟨t, rfl⟩, hl⟩ := hp j (mem_range.1 hj)
  rw [mul_assoc]
  refine sc.C_le_Cmax hb t ρ ?_
  have e : 3 * q / θ * (θ * (t0 * 2 ^ j)) = 3 * q * (t0 * 2 ^ j) := by field_simp
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hl' : ((past j).length : ℝ) ≤ 2 * (t0 * 2 ^ j) := by exact_mod_cast hl.le
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have h3 : (qS : ℝ) * (past j).length ≤ q * (2 * (t0 * 2 ^ j)) :=
    mul_le_mul hq hl' (by positivity) hq0
  have h4 : q * t0 ≤ q * t0 * 2 ^ j := le_mul_of_one_le_right (by positivity) h2
  rw [e]; push_cast; linarith

theorem no_rewind_floor_of_parts (h1 : sc.EarlyForgerExists) (h2 : sc.NoRewindFloorEvent) : sc.NoRewindFloorEndToEnd := by
  intro Q0 qS v J t0 q hb hv hqS hvq hJ ht hQ hα hM
  have hev := h2 Q0 qS v J t0 q hb hv hqS hvq hJ ht hQ hα
  have hh := (const_h sc.alpha q v J hα sc.alpha_le_one hv hvq hJ).2.2.2
  set h := hPrime sc.alpha q v J
  obtain ⟨A, hA, hw⟩ := h1 Q0 qS v (t0 * 2 ^ J) ⌈2 * exp (h + 1)⌉₊ (exp (-(h + 1))) hb (exp_pos _)
    (by rw [exp_neg, div_inv_eq_mul]; exact hM)
  refine ⟨A, hA, le_trans ?_ hw⟩
  have k1 : (1 : ℝ) ≤ ⌈2 * exp (h + 1)⌉₊ * exp (-(h + 1)) / 2 := by
    have := Nat.le_ceil (2 * exp (h + 1))
    have e : exp (h + 1) * exp (-(h + 1)) = 1 := by rw [← exp_add]; simp
    have := mul_le_mul_of_nonneg_right this (exp_pos (-(h + 1))).le
    nlinarith
  have k2 : exp (-(⌈2 * exp (h + 1)⌉₊ * exp (-(h + 1)) / 2)) ≤ exp (-1) := exp_le_exp.2 (by linarith)
  have k3 := exp_neg_one_lt_d9
  have p : 0 ≤ sc.alpha / (h + 1) := by positivity
  rw [mul_div_assoc, mul_comm]
  exact mul_le_mul hev (by linarith) (by norm_num) (p.trans hev)

end Scheme
end PlainSigFloors
