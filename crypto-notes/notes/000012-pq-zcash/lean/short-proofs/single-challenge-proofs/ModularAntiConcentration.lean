import Mathlib
import RademacherAntiConcentration
import ColumnDensity
section
open Finset Real
namespace SignSumBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000 in
open Classical in

/-- Quantitative anti-concentration mod q for Rademacher sums. -/
theorem anticoncMod (a : ι → ℝ) (B q c τ0 τ1 s2 : ℝ) (hB : 0 < B) (q0 : 0 < q) (τp : 0 < τ0)
    (hτ : τ0 + 2 * π * B / q ≤ τ1) (τ1l : τ1 ≤ 0.75) (ha : ∀ j, |a j| ≤ B) (s0 : 0 ≤ s2)
    (h2 : s2 * B^2 ≤ ∑ j, a j ^ 2) (p : ℝ) (hp : exp (-(τ0^2 * s2 / 2)) ≤ p) :
    ((univ.filter fun ε : ι → Bool => ∃ n : ℤ, |c + ∑ j, sg (ε j) * a j - n * q| ≤ B).card : ℝ)
      ≤ 2 ^ Fintype.card ι * ((3/2 + 2 * p + p^4 / 2) / (2 * (1 - τ1^2/8)^2)^2) := by
  have p3 := pi_gt_three
  set w := 2 * π * B / q with hw
  have w0 : 0 < w := by positivity
  set k : ℤ := ⌈τ0 / w⌉
  have k1 : τ0 ≤ k * w := by have := Int.le_ceil (τ0 / w); rwa [div_le_iff₀ w0] at this
  have k2 : k * w ≤ τ1 := by
    have := (Int.ceil_lt_add_one (τ0 / w)).le
    have h := mul_le_mul_of_nonneg_right this w0.le
    rw [add_mul, div_mul_cancel₀ _ w0.ne'] at h
    exact h.trans (by linarith)
  set t := k * (2 * π / q) with ht
  have tB : t * B = k * w := by rw [ht, hw]; ring
  set τ := k * w
  have t0 : 0 < t := by by_contra h; nlinarith [not_lt.1 h]
  have ta : ∀ j, |t * a j| ≤ τ := fun j => by
    rw [abs_mul, abs_of_pos t0, ← tB]; gcongr; exact ha j
  have c0 : ∀ j, 0 ≤ cos (t * a j) := fun j =>
    cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 (ta j)).1], by linarith [(abs_le.1 (ta j)).2]⟩
  have c20 : ∀ j, 0 ≤ cos (2 * (t * a j)) := fun j =>
    cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 (ta j)).1], by linarith [(abs_le.1 (ta j)).2]⟩
  set P1 := ∏ j, cos (t * a j)
  set P2 := ∏ j, cos (2 * (t * a j))
  have P10 : 0 ≤ P1 := prod_nonneg fun j _ => c0 j
  have P20 : 0 ≤ P2 := prod_nonneg fun j _ => c20 j
  have P1p : P1 ≤ p := by
    calc P1 ≤ ∏ j, exp (-((t * a j)^2/2)) :=
          prod_le_prod₀ (fun j _ => c0 j) fun j _ => cos_le_exp ((ta j).trans (by linarith))
      _ = exp (-(t^2 / 2 * ∑ j, a j ^ 2)) := by
          rw [← exp_sum, mul_sum, ← sum_neg_distrib]; congr 1; exact sum_congr rfl fun _ _ => by ring
      _ ≤ exp (-(τ0^2 * s2 / 2)) := by
          refine exp_le_exp.2 ?_
          have e1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
          have e2 : τ0^2 ≤ (t * B)^2 := by rw [tB]; gcongr
          nlinarith [mul_le_mul_of_nonneg_right e2 s0]
      _ ≤ p := hp
  have P2p : P2 ≤ P1^4 := by
    rw [← prod_pow]
    refine prod_le_prod₀ (fun j _ => c20 j) fun j _ => ?_
    rw [cos_two_mul]; nlinarith [sq_nonneg (cos (t * a j)^2 - 1)]
  have P24 : P2 ≤ p^4 := P2p.trans (pow_le_pow_left₀ P10 P1p 4)
  have tot : ∑ ε : ι → Bool, (1 + cos (t * c + ∑ j, sg (ε j) * (t * a j)))^2 ≤
      2 ^ Fintype.card ι * (3/2 + 2 * p + p^4 / 2) := by
    have e : ∀ ε : ι → Bool, (1 + cos (t * c + ∑ j, sg (ε j) * (t * a j)))^2 = 3/2 +
        2 * cos (t * c + ∑ j, sg (ε j) * (t * a j)) +
        cos (2 * (t * c) + ∑ j, sg (ε j) * (2 * (t * a j))) / 2 := by
      intro ε
      have : 2 * (t * c) + ∑ j, sg (ε j) * (2 * (t * a j)) = 2 * (t * c + ∑ j, sg (ε j) * (t * a j)) := by
        rw [mul_add, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      rw [this, cos_two_mul]; ring
    simp only [e, sum_add_distrib, ← mul_sum, ← sum_div, sum_cos]
    have b1 : cos (t * c) * P1 ≤ p := by nlinarith [cos_le_one (t * c)]
    have b2 : cos (2 * (t * c)) * P2 ≤ p^4 := by nlinarith [cos_le_one (2 * (t * c))]
    have : (0:ℝ) < 2 ^ Fintype.card ι := by positivity
    simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, nsmul_eq_mul]
    push_cast
    change _ + 2 * (_ * (_ * P1)) + _ * (_ * P2) / 2 ≤ _
    linarith [mul_le_mul_of_nonneg_left b1 this.le, mul_le_mul_of_nonneg_left b2 this.le]
  have τ10 : 0 ≤ τ1 := by linarith
  have d1 : 0 < 1 - τ1^2/8 := by nlinarith
  have d0 : 0 < (2 * (1 - τ1^2/8)^2)^2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ d0]
  refine le_trans ?_ tot
  rw [← nsmul_eq_mul]
  refine le_trans (card_nsmul_le_sum _ _ _ fun ε hε => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
  obtain ⟨n, hn⟩ := (mem_filter.1 hε).2
  set d := c + ∑ j, sg (ε j) * a j - n * q with hd
  have e : t * c + ∑ j, sg (ε j) * (t * a j) = 2 * (t * d / 2) + ((k * n : ℤ) : ℝ) * (2 * π) := by
    have : ∑ j, sg (ε j) * (t * a j) = t * ∑ j, sg (ε j) * a j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, hd, ht]; push_cast; field_simp; ring
  rw [e, cos_add_int_mul_two_pi, cos_two_mul]
  have l1 := one_sub_sq_div_two_le_cos (x := t * d / 2)
  have l2 : (t * d)^2 ≤ τ1^2 := by
    rw [← sq_abs (t * d), abs_mul, abs_of_pos t0]
    have : t * |d| ≤ τ1 := le_trans (by gcongr) (tB.le.trans k2)
    gcongr
  have l3 : (1 - τ1^2/8)^2 ≤ cos (t * d / 2)^2 := by gcongr; nlinarith
  gcongr; linarith

lemma sum_exp (θ : ι → ℝ) :
    ∑ ε : ι → Bool, exp (∑ j, sg (ε j) * θ j) ≤ 2 ^ Fintype.card ι * exp ((∑ j, θ j ^ 2) / 2) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool)) (fun j b => exp (sg b * θ j))
  rw [Fintype.piFinset_univ] at h
  simp only [exp_sum, ← h, sum_div]
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  have := cosh_le_exp_half_sq (θ j)
  rw [cosh_eq] at this
  simp [sg]; linarith

open Classical in
/-- Two-sided Hoeffding bound for signs. -/
lemma hoeff (θ : ι → ℝ) (t V : ℝ) (ht : 0 ≤ t) (hV : 0 < V) (h : ∑ j, θ j ^ 2 ≤ V) :
    ((univ.filter fun ε : ι → Bool => t ≤ |∑ j, sg (ε j) * θ j|).card : ℝ)
      ≤ 2 ^ Fintype.card ι * (2 * exp (-(t^2 / (2 * V)))) := by
  set l := t / V with hl
  have l0 : 0 ≤ l := by positivity
  have k : ∀ s : ℝ, s^2 = l^2 → ∑ ε : ι → Bool, exp (s * ∑ j, sg (ε j) * θ j) ≤
      2 ^ Fintype.card ι * exp (l^2 * V / 2) := fun s hs => by
    have := sum_exp (fun j => s * θ j)
    simp only [mul_pow, ← mul_sum, hs, mul_left_comm _ s] at this
    refine this.trans ?_
    gcongr
  have e : exp (-(t^2 / (2 * V))) * exp (l * t) = exp (l^2 * V / 2) := by
    rw [← exp_add]; congr 1; rw [hl]; field_simp; ring
  refine le_of_mul_le_mul_right ?_ (exp_pos (l * t))
  rw [← nsmul_eq_mul]
  refine le_trans (le_trans (card_nsmul_le_sum _
    (fun ε => exp (l * ∑ j, sg (ε j) * θ j) + exp (-l * ∑ j, sg (ε j) * θ j)) _ fun ε hε => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)) ?_
  · have := (mem_filter.1 hε).2
    set S := ∑ j, sg (ε j) * θ j
    rcases le_abs.1 this with h | h
    · linarith [exp_pos (-l * S), exp_le_exp.2 (mul_le_mul_of_nonneg_left h l0)]
    · have := exp_le_exp.2 (mul_le_mul_of_nonneg_left h l0)
      rw [show l * -S = -l * S by ring] at this
      linarith [exp_pos (l * S)]
  · rw [sum_add_distrib, mul_assoc, mul_assoc, e]
    linarith [k l rfl, k (-l) (by ring)]

lemma expb (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (h : 1 ≤ r * (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720)) : exp (-x) ≤ r := by
  have := Real.sum_le_exp_of_nonneg hx 7
  simp only [sum_range_succ, Nat.factorial] at this
  norm_num at this
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hr)

lemma exp2 (x : ℝ) (n : ℕ) (h : n * 0.6932 ≤ x) : exp (-x) ≤ (1/2)^n := by
  have := log_two_lt_d9
  have e : (1/2:ℝ)^n = exp (-(n * log 2)) := by
    rw [exp_neg, exp_nat_mul, exp_log two_pos]; simp
  rw [e]; refine exp_le_exp.2 ?_
  nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

open Classical in
/-- Numbers for q ≥ 200B: for γ² = g ≤ 64 there are V ≥ g and a pass bound p ≥ 1/2 with tail·(2p)^226 ≤ 2^-24. -/
lemma pieces (a : ι → ℝ) (B q : ℝ) (hB : 0 < B) (hq : 200 * B ≤ q) (ha : ∀ j, |a j| ≤ B)
    (h64 : ∑ j, a j ^ 2 ≤ 16 * B^2) : ∃ V p : ℝ, 0 < V ∧ 4 * ∑ j, a j ^ 2 ≤ V * B^2 ∧ 1 ≤ 2 * p ∧
    exp (-(2401 / V)) * (2 * p)^226 ≤ (1/2)^24 ∧ ∀ c,
    ((univ.filter fun ε : ι → Bool => ∃ n : ℤ, |c + ∑ j, sg (ε j) * a j - n * q| ≤ B).card : ℝ)
      ≤ 2 ^ Fintype.card ι * p := by
  have q0 : 0 < q := by linarith
  have w : 0.7 + 2 * π * B / q ≤ 0.7315 := by
    have : 2 * π * B / q ≤ 0.0315 := by rw [div_le_iff₀ q0]; nlinarith [pi_lt_d2, pi_pos]
    linarith
  have K : ∀ lo V r p : ℝ, ∀ n : ℕ, 0 ≤ lo → 0 < V → lo * B^2 ≤ 4 * ∑ j, a j ^ 2 → 4 * ∑ j, a j ^ 2 ≤ V * B^2 →
      exp (-(0.7^2 * (lo/4) / 2)) ≤ r → (3/2 + 2 * r + r^4 / 2) / (2 * (1 - 0.7315^2/8)^2)^2 ≤ p → 1 ≤ 2 * p →
      n * 0.6932 ≤ 2401 / V → (1/2)^n * (2 * p)^226 ≤ (1/2)^24 → ∃ V p : ℝ, 0 < V ∧ 4 * ∑ j, a j ^ 2 ≤ V * B^2 ∧ 1 ≤ 2 * p ∧
    exp (-(2401 / V)) * (2 * p)^226 ≤ (1/2)^24 ∧ ∀ c,
    ((univ.filter fun ε : ι → Bool => ∃ n : ℤ, |c + ∑ j, sg (ε j) * a j - n * q| ≤ B).card : ℝ)
      ≤ 2 ^ Fintype.card ι * p := by
    intro lo V r p n h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨V, p, h1, h3, h6, le_trans (by gcongr; exact exp2 _ _ h7) h8, fun c => ?_⟩
    refine (anticoncMod a B q c 0.7 0.7315 (lo/4) hB q0 (by norm_num) w (by norm_num) ha (by positivity)
      (by linarith) r h4).trans (by gcongr)
  set S := 4 * ∑ j, a j ^ 2 with hS
  rcases le_total S (13 * B^2) with h | h1
  · refine ⟨13, 1, by norm_num, h, by norm_num, le_trans (mul_le_mul_of_nonneg_right (exp2 _ 255 (by norm_num)) (by positivity)) (by norm_num), fun c => ?_⟩
    have := card_le_univ (univ.filter fun ε : ι → Bool => ∃ n : ℤ, |c + ∑ j, sg (ε j) * a j - n * q| ≤ B)
    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ] at this
    rw [mul_one]; exact_mod_cast this
  rcases le_total S (19 * B^2) with h | h2
  · exact K 13 19 0.452 0.8 182 (by norm_num) (by norm_num) h1 h (expb _ _ (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total S (25 * B^2) with h | h3
  · exact K 19 25 0.313 0.704 138 (by norm_num) (by norm_num) h2 h (expb _ _ (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total S (32 * B^2) with h | h4
  · exact K 25 32 0.218 0.64 108 (by norm_num) (by norm_num) h3 h (expb _ _ (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total S (44 * B^2) with h | h5
  · exact K 32 44 0.142 0.589 78 (by norm_num) (by norm_num) h4 h (expb _ _ (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact K 44 64 0.07 0.545 54 (by norm_num) (by norm_num) h5 (by linarith) (expb _ _ (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

open Classical in
/-- A wrap at response a0 together with acceptance of all responses. -/
theorem wrap {X E J : Type*} [Fintype X] [Fintype E] [Fintype J] (hE : Fintype.card E ≤ 227)
    (par : X → E → J → Prop) (u : J → ℝ) (B q : ℝ) (hB : 0 < B) (hq : 200 * B ≤ q)
    (hu : ∀ j, |u j| ≤ 2 * B) (h64 : ∑ j, u j ^ 2 ≤ (8 * B)^2) (c : X × (E × J → Bool) → E → ℝ) (a0 : E)
    (Acc : (X × (E × J → Bool)) × (E → J → Bool) → Prop)
    (h : ∀ ω, Acc ω → (∀ a, ∃ n : ℤ, |c ω.1 a + ∑ j, sg (ω.2 a j) * (u j / 2) - n * q| ≤ B) ∧
      98 * B ≤ |∑ j, ((if par ω.1.1 a0 j then sg (ω.1.2 (a0, j)) else 0) + sg (ω.2 a0 j)) * u j|) :
    ((univ.filter Acc).card : ℝ) * 2 ^ Fintype.card E * 2^22 ≤
      Fintype.card ((X × (E × J → Bool)) × (E → J → Bool)) := by
  obtain ⟨V, p, V0, hV, p1, num, pass⟩ := pieces (fun j => u j / 2) B q hB hq
    (fun j => by rw [abs_div, abs_two]; linarith [hu j]) (by simp only [div_pow, ← sum_div]; linarith)
  have hV' : ∑ j, u j ^ 2 ≤ V * B^2 := by simp only [div_pow, ← sum_div] at hV; linarith
  set Wr : X × (E × J → Bool) → (J → Bool) → Prop := fun x ε =>
    98 * B ≤ |∑ j, ((if par x.1 a0 j then sg (x.2 (a0, j)) else 0) + sg (ε j)) * u j| with hWr
  set P : X × (E × J → Bool) → E → (J → Bool) → Prop := fun x a ε =>
    if a = a0 then Wr x ε else ∃ n : ℤ, |c x a + ∑ j, sg (ε j) * (u j / 2) - n * q| ≤ B with hP
  have h1 : (univ.filter Acc).card ≤ ∑ x, ∏ a, (univ.filter (P x a)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    rw [← card_filter, ← Fintype.card_piFinset]
    refine card_le_card fun ε hε => Fintype.mem_piFinset.2 fun a => mem_filter.2 ⟨mem_univ _, ?_⟩
    have := h (x, ε) (mem_filter.1 hε).2
    simp only [hP]
    split_ifs with e
    · subst e; exact this.2
    · exact this.1 a
  obtain ⟨e, he⟩ : ∃ e, Fintype.card E = e + 1 :=
    ⟨Fintype.card E - 1, by have := Fintype.card_pos_iff.2 ⟨a0⟩; omega⟩
  have h2 : ∀ x, ((∏ a, (univ.filter (P x a)).card : ℕ) : ℝ) ≤
      (univ.filter (Wr x)).card * (2 ^ Fintype.card J * p)^e := fun x => by
    rw [Nat.cast_prod, ← mul_prod_erase univ _ (mem_univ a0)]
    have : univ.filter (P x a0) = univ.filter (Wr x) := by ext; simp [hP]
    rw [this]
    gcongr
    have ce : (univ.erase a0).card = e := by rw [card_erase_of_mem (mem_univ _), card_univ, he]; rfl
    rw [← ce, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun a ha => ?_
    convert pass (c x a) using 3
    ext; simp [hP, (mem_erase.1 ha).1]
  have h3 : ∀ x : X, ∑ σ, ((univ.filter (Wr (x, σ))).card : ℝ) ≤
      2 ^ (Fintype.card E * Fintype.card J + Fintype.card J) * (2 * exp (-(2401 / V))) := fun x => by
    have H := hoeff (ι := (E × J) ⊕ J)
      (Sum.elim (fun z => if z.1 = a0 then (if par x a0 z.2 then u z.2 else 0) else 0) u) (98 * B) (2 * (V * B^2))
      (by positivity) (by positivity) (by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type_right, ite_pow]
        have : ∀ j, (∑ a : E, if a = a0 then (if par x a0 j then u j ^ 2 else 0^2) else 0^2) ≤ u j ^ 2 := fun j => by
          simp; split_ifs <;> simp [sq_nonneg]
        linarith [sum_le_sum fun j (_ : j ∈ univ) => this j])
    rw [Fintype.card_sum, Fintype.card_prod, show (98 * B)^2 / (2 * (2 * (V * B^2))) = 2401 / V by field_simp; ring] at H
    refine le_trans (le_of_eq ?_) H
    rw [card_filter, ← (Equiv.sumArrowEquivProdArrow (E × J) J Bool).symm.sum_comp, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun σ _ => ?_
    rw [card_filter]; push_cast
    refine sum_congr rfl fun ε _ => ?_
    congr 1
    simp only [hWr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type_right,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, if_true, add_mul, sum_add_distrib, ite_mul, zero_mul]
  have h4 : ((univ.filter Acc).card : ℝ) ≤ Fintype.card X *
      (2 ^ (Fintype.card E * Fintype.card J + Fintype.card J) * (2 * exp (-(2401 / V)))) * (2 ^ Fintype.card J * p)^e := by
    refine le_trans (Nat.cast_le.2 h1) ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun x _ => h2 x).trans ?_
    rw [← sum_mul, Fintype.sum_prod_type]
    have : 0 ≤ p := by linarith
    gcongr
    refine (sum_le_sum fun x _ => h3 x).trans (by simp)
  have h5 : exp (-(2401 / V)) * (2 * p)^e ≤ (1/2)^24 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 (by omega)) (exp_pos _).le) num
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, prod_const, card_univ]
  push_cast
  rw [he] at h4 ⊢
  set N : ℝ := Fintype.card X * 2 ^ ((e + 1) * Fintype.card J) * (2 ^ Fintype.card J) ^ (e + 1) with hN
  have N0 : 0 ≤ N := by positivity
  calc _ ≤ (Fintype.card X * (2 ^ ((e+1) * Fintype.card J + Fintype.card J) * (2 * exp (-(2401 / V)))) *
        (2 ^ Fintype.card J * p)^e) * 2^(e+1) * 2^22 := by gcongr
    _ = N * (exp (-(2401 / V)) * (2 * p)^e) * 2^24 := by rw [hN, mul_pow, mul_pow]; ring
    _ ≤ N * (1/2)^24 * 2^24 := by gcongr
    _ = N := by ring
end SignSumBounds
end
open Finset Polynomial
namespace LaneReading

open Classical in
lemma count_half {X E J : Type*} [Fintype X] [Fintype E] [Fintype J]
    (Acc : X × (E → J → Bool) → Prop) (P : X → E → (J → Bool) → Prop)
    (hP : ∀ x a, ((univ.filter (P x a)).card : ℝ) ≤ 2 ^ Fintype.card J / 2)
    (h : ∀ ω, Acc ω → ∀ a, P ω.1 a (ω.2 a)) :
    (univ.filter Acc).card * Fintype.card Bool ^ Fintype.card E ≤ Fintype.card (X × (E → J → Bool)) := by
  have hP' : ∀ x a, (univ.filter (P x a)).card * 2 ≤ 2 ^ Fintype.card J := fun x a => by
    have := hP x a
    rw [le_div_iff₀ (by norm_num)] at this
    exact_mod_cast this
  have h1 : (univ.filter Acc).card ≤ ∑ x, ∏ a, (univ.filter (P x a)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    rw [← card_filter, ← Fintype.card_piFinset]
    exact card_le_card fun ε hε => Fintype.mem_piFinset.2 fun a =>
      mem_filter.2 ⟨mem_univ _, h (x, ε) (mem_filter.1 hε).2 a⟩
  calc _ ≤ (∑ x, ∏ a, (univ.filter (P x a)).card) * 2 ^ Fintype.card E := by
        rw [Fintype.card_bool]; gcongr
    _ = ∑ x, ∏ a, ((univ.filter (P x a)).card * 2) := by simp [sum_mul, prod_mul_distrib]
    _ ≤ ∑ _x : X, ∏ _a : E, 2 ^ Fintype.card J := by gcongr with x _ a; exact hP' x a
    _ = _ := by simp

open Classical in
/-- Variant of two_lift_trichotomy with the bound on Σ C u abstracted (hsum).  Coin = (x, τ, ε), UNFILTERED and uniform; C = m + 2 δ(ε).
Acc is any acceptance predicate that implies hacc. -/
theorem two_lift_core_sum {R F X Y E J G Δ S : Type*} [CommRing R] [Field F] [Fintype X] [Fintype Y] [Fintype E]
    [Fintype J] [Fintype Δ] (nrm : R → ℝ) (n0 : ∀ x, 0 ≤ nrm x)
    (nsub : ∀ x y, nrm (x - y) ≤ nrm x + nrm y) (nmul : ∀ x y, nrm (x * y) ≤ nrm x * nrm y)
    (n2 : nrm 2 ≤ 2) (q : R) (Q B sl c1 : ℝ) (hq : ∀ x, q ∣ x → nrm x < Q → x = 0)
    (odd : IsCoprime q 2) (two : ∀ x : R, 2 * x = 0 → x = 0)
    (lam : R) (δ : Δ → R) (hδ : ∀ a b, a ≠ b → ∃ κ, κ * (δ a - δ b) = lam ∧ nrm κ ≤ sl) (sl0 : 0 ≤ sl)
    (hQ : 4 * B * nrm lam + 2 * c1 < Q)
    (π : S → R →+* F) (π2 : (2 : F) = 0) (πker : ∀ x, (∀ s, π s x = 0) → 2 ∣ x)
    (ev : X → F) (hev : Function.Injective ev) (Bp : E → F[X]) (Lp : J → F[X]) (d : ℕ)
    (dB : ∀ a, (Bp a).natDegree ≤ d) (dL : ∀ j, (Lp j).natDegree ≤ d)
    (ind : ∀ s (y : E → R) (u : J → R), ∑ a, C (π s (y a)) * Bp a + ∑ j, C (π s (u j)) * Lp j = 0 →
      (∀ a, π s (y a) = 0) ∧ ∀ j, π s (u j) = 0)
    (m : X × Y → E → J → R) (φm : G → E → R) (φ : G → J → R)
    (Acc : (X × Y) × (E → J → Δ) → Prop) (v : (X × Y) × (E → J → Δ) → G → E → R)
    (hacc : ∀ ω, Acc ω →
      (∀ g a, nrm (v ω g a) ≤ B ∧ q ∣ v ω g a - (φm g a + ∑ j, (m ω.1 a j + 2 * δ (ω.2 a j)) * φ g j)) ∧
      ∀ s j, ∑ a, π s (m ω.1 a j + 2 * δ (ω.2 a j)) * (Bp a).eval (ev ω.1.1) = (Lp j).eval (ev ω.1.1))
    (hsum : ∀ u : G → J → R, (∀ g j, q ∣ u g j - 2 * lam * φ g j ∧ nrm (u g j) ≤ sl * (2 * B)) →
      (univ.filter Acc).card * Fintype.card Δ ^ Fintype.card E ≤ Fintype.card ((X × Y) × (E → J → Δ)) ∨
      ∀ ω, Acc ω → ∀ g a, nrm (∑ j, (m ω.1 a j + 2 * δ (ω.2 a j)) * u g j) ≤ c1) :
    (univ.filter Acc).card * Fintype.card Δ ^ Fintype.card E ≤ Fintype.card ((X × Y) × (E → J → Δ)) ∨
    (univ.filter Acc).card * Fintype.card X ≤ d * Fintype.card ((X × Y) × (E → J → Δ)) ∨
    ∃ (W : G → J → R) (Ym : G → E → R),
      (∀ g j, q ∣ W g j - lam * φ g j ∧ nrm (2 * W g j) ≤ sl * (2 * B)) ∧
      (∀ g a, q ∣ Ym g a - lam * φm g a ∧ 2 * nrm (2 * Ym g a) < Q) ∧
      ∀ ω, Acc ω → ∀ g s, π s lam * ∑ a, π s (v ω g a) * (Bp a).eval (ev ω.1.1) =
        (∑ a, C (π s (Ym g a)) * Bp a + ∑ j, C (π s (W g j)) * Lp j).eval (ev ω.1.1) := by
  by_cases hne : ∃ ω, Acc ω
  swap
  · left; push Not at hne; simp [hne]
  obtain ⟨ω0, h0⟩ := hne
  by_cases hs : ∀ g j, ∃ u, q ∣ u - 2 * lam * φ g j ∧ nrm u ≤ sl * (2 * B)
  swap
  · left
    push Not at hs
    obtain ⟨g, j, hs⟩ := hs
    refine count_col Acc j fun x ε ε' a1 a2 off a => ?_
    by_contra hc
    obtain ⟨κ, k1, k2⟩ := hδ _ _ hc
    obtain ⟨b1, d1⟩ := (hacc _ a1).1 g a
    obtain ⟨b2, d2⟩ := (hacc _ a2).1 g a
    dsimp only at d1 d2
    have e : ∑ i, (m x a i + 2 * δ (ε a i)) * φ g i - ∑ i, (m x a i + 2 * δ (ε' a i)) * φ g i =
        2 * (δ (ε a j) - δ (ε' a j)) * φ g j := by
      rw [← sum_sub_distrib, sum_eq_single j]
      · ring
      · intro i _ hi; rw [off a i hi, sub_self]
      · simp
    refine absurd (hs (κ * (v (x, ε) g a - v (x, ε') g a)) ?_) (not_lt.2 ?_)
    · convert (dvd_sub d1 d2).mul_left κ using 1
      rw [← k1]; linear_combination κ * e
    · exact (nmul _ _).trans (mul_le_mul k2 ((nsub _ _).trans (by linarith)) (n0 _) sl0)
  choose u hu using hs
  rcases hsum u hu with hl | hl
  · exact Or.inl hl
  right
  set c := fun (ω : (X × Y) × (E → J → Δ)) a j => m ω.1 a j + 2 * δ (ω.2 a j) with hc
  set Y2 := fun ω g a => 2 * lam * v ω g a - ∑ j, c ω a j * u g j with hY
  have pY : ∀ ω, Acc ω → ∀ g a, q ∣ Y2 ω g a - 2 * lam * φm g a ∧ 2 * nrm (Y2 ω g a) < Q := by
    intro ω h g a
    obtain ⟨b1, d1⟩ := (hacc ω h).1 g a
    have B0 : 0 ≤ B := (n0 _).trans b1
    constructor
    · convert dvd_sub (d1.mul_left (2 * lam)) (dvd_sum (s := univ) fun j _ => (hu g j).1.mul_left (c ω a j)) using 1
      have : ∑ j, c ω a j * (u g j - 2 * lam * φ g j) = ∑ j, c ω a j * u g j - 2 * lam * ∑ j, c ω a j * φ g j := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; simp only [hY, hc]; ring
    · have t1 := nsub (2 * lam * v ω g a) (∑ j, c ω a j * u g j)
      have t2 : nrm (2 * lam * v ω g a) ≤ 2 * nrm lam * B :=
        (nmul _ _).trans (mul_le_mul ((nmul _ _).trans (mul_le_mul_of_nonneg_right n2 (n0 _))) b1 (n0 _)
          (mul_nonneg (by norm_num) (n0 _)))
      have t3 : nrm (∑ j, c ω a j * u g j) ≤ c1 := hl ω h g a
      simp only [hY]; linarith
  have eY : ∀ ω, Acc ω → ∀ g a, Y2 ω g a = Y2 ω0 g a := by
    intro ω h g a
    refine sub_eq_zero.1 (hq _ ?_ ?_)
    · convert dvd_sub (pY ω h g a).1 (pY ω0 h0 g a).1 using 1; ring
    · linarith [nsub (Y2 ω g a) (Y2 ω0 g a), (pY ω h g a).2, (pY ω0 h0 g a).2]
  have ev1 : ∀ ω, Acc ω → ∀ s (l : R) (w y : E → R) (z : J → R), (∀ a, l * w a = y a + ∑ j, c ω a j * z j) →
      π s l * ∑ a, π s (w a) * (Bp a).eval (ev ω.1.1) =
        (∑ a, C (π s (y a)) * Bp a + ∑ j, C (π s (z j)) * Lp j).eval (ev ω.1.1) := by
    intro ω h s l w y z e
    simp only [eval_add, eval_finset_sum, eval_mul, eval_C, ← (hacc ω h).2 s, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← map_mul, e a, map_add, map_sum, add_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [map_mul]; simp only [hc]; ring
  by_cases hz : ∀ g s, ∑ a, C (π s (Y2 ω0 g a)) * Bp a + ∑ j, C (π s (u g j)) * Lp j = 0
  swap
  · left
    push Not at hz
    obtain ⟨g, s, hz⟩ := hz
    refine count_root ev hev _ hz d ?_ Acc fun ω h => ?_
    · refine natDegree_add_le_of_degree_le ?_ ?_ <;>
        refine natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans ?_
      exacts [dB a, dL a]
    · rw [← ev1 ω h s (2 * lam) (v ω g) _ _ fun a => by rw [← eY ω h g a]; simp only [hY]; ring]
      simp [map_ofNat, π2]
  right
  choose Ym hYm using fun g a => πker (Y2 ω0 g a) fun s => (ind s _ _ (hz g s)).1 a
  choose W hW using fun g j => πker (u g j) fun s => (ind s _ _ (hz g s)).2 j
  refine ⟨W, Ym, fun g j => ⟨odd.dvd_of_dvd_mul_left ?_, hW g j ▸ (hu g j).2⟩,
    fun g a => ⟨odd.dvd_of_dvd_mul_left ?_, hYm g a ▸ (pY ω0 h0 g a).2⟩, fun ω h g s => ev1 ω h s _ _ _ _ fun a => ?_⟩
  · convert (hu g j).1 using 1; rw [hW]; ring
  · convert (pY ω0 h0 g a).1 using 1; rw [hYm]; ring
  · refine sub_eq_zero.1 (two _ ?_)
    have e := (eY ω h g a).trans (hYm g a)
    simp only [hY, hW] at e
    have : ∑ j, c ω a j * (2 * W g j) = 2 * ∑ j, c ω a j * W g j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    linear_combination e + this

open Classical in
/-- Trichotomy with the filter Σ_j |C_aj| ≤ c1 replaced by 'no wrap': |Σ C u| ≤ c1 for every short representative u.  e = |I| f responses, k = |J| lanes, C = m ± 1, centred phases.
Third case: zw_g = Z(x) Σ_a b_a(x) (v mod 2) equals w_g(x), W = φ mod 2, Y = mask phases mod 2. -/
theorem trichotomy_no_wrap {F X Y I J G : Type*} [Field F] [CharP F 2] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    (f : ℕ) (q B : ℤ) (c1 : ℝ) (odd : Odd q) (hQ : 4 * B + 2 * c1 < q) (B0 : 0 < B) (hB : 70 * B ≤ q)
    (al : J → F) (hal : Function.Injective al) (β : I → F)
    (hβ : ∀ y : I → ℤ, ∑ i, (y i : F) * β i = 0 → ∀ i, (y i : F) = 0)
    (ev : X → F) (hev : Function.Injective ev)
    (m : X × Y → I × Fin f → J → ℤ) (φm : G → I × Fin f → ℤ) (φ : G → J → ℤ)
    (cm : ∀ g a, 2 * |φm g a| ≤ q) (cφ : ∀ g j, 2 * |φ g j| ≤ q)
    (Acc : (X × Y) × (I × Fin f → J → Bool) → Prop) (v : (X × Y) × (I × Fin f → J → Bool) → G → I × Fin f → ℤ)
    (Cc : (X × Y) × (I × Fin f → J → Bool) → I × Fin f → J → ℤ)
    (hC : ∀ ω a j, Cc ω a j = m ω.1 a j + if ω.2 a j then 1 else -1)
    (hacc : ∀ ω, Acc ω →
      (∀ g a, |v ω g a| ≤ B ∧ q ∣ v ω g a - (φm g a + ∑ j, Cc ω a j * φ g j)) ∧
      (∀ g a (u : J → ℤ), (∀ j, q ∣ u j - 2 * 1 * φ g j ∧ |u j| ≤ 2 * B) → ∑ j, (u j : ℝ)^2 ≤ (8 * B)^2 →
        |∑ j, (Cc ω a j : ℝ) * u j| ≤ c1) ∧
      ∀ j, (Lagrange.nodal univ al).eval (ev ω.1.1) * ∑ a, (Cc ω a j : F) * (β a.1 * ev ω.1.1 ^ a.2.val) =
        (Lagrange.basis univ al j).eval (ev ω.1.1)) :
    (univ.filter Acc).card * 2 ^ (Fintype.card I * f) ≤ Fintype.card ((X × Y) × (I × Fin f → J → Bool)) ∨
    (univ.filter Acc).card * Fintype.card X ≤
      (Fintype.card J + f - 1) * Fintype.card ((X × Y) × (I × Fin f → J → Bool)) ∨
    ∀ ω, Acc ω → ∀ g,
      (Lagrange.nodal univ al).eval (ev ω.1.1) * ∑ a, (v ω g a : F) * (β a.1 * ev ω.1.1 ^ a.2.val) =
      (∑ j, C (φ g j : F) * Lagrange.basis univ al j +
        Lagrange.nodal univ al * ∑ a, C (φm g a : F) * (C (β a.1) * Polynomial.X ^ a.2.val)).eval (ev ω.1.1) := by
  have hC' : ∀ ω a j, m ω.1 a j - 1 + 2 * (if ω.2 a j then 1 else 0) = Cc ω a j := by
    intro ω a j; rw [hC]; split_ifs <;> ring
  have key := two_lift_core_sum (S := Unit) (fun x : ℤ => ((|x| : ℤ) : ℝ)) (fun x => by positivity)
    (fun x y => by exact_mod_cast abs_sub x y) (fun x y => by rw [abs_mul]; push_cast; rfl)
    (by norm_num) q q B 1 c1 (fun x h1 h2 => Int.eq_zero_of_abs_lt_dvd h1 (by exact_mod_cast h2))
    (by obtain ⟨r, hr⟩ := odd; exact ⟨1, -r, by rw [hr]; ring⟩) (fun x h => by omega)
    1 (fun b : Bool => if b then 1 else 0)
    (fun a b h => by
      cases a <;> cases b
      · exact absurd rfl h
      · exact ⟨-1, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
      · exact absurd rfl h) zero_le_one
    (by simp; linarith)
    (fun _ => Int.castRingHom F) CharTwo.two_eq_zero
    (fun x h => (CharP.intCast_eq_zero_iff F 2 x).1 (h ())) ev hev
    (fun a : I × Fin f => Lagrange.nodal univ al * (C (β a.1) * Polynomial.X ^ a.2.val)) (Lagrange.basis univ al)
    (Fintype.card J + f - 1)
    (fun a => by
      refine natDegree_mul_le.trans ?_
      have := natDegree_C_mul_X_pow_le (β a.1) a.2.val
      have := a.2.isLt
      rw [Lagrange.natDegree_nodal, card_univ]; omega)
    (fun j => by rw [Lagrange.natDegree_basis hal.injOn (mem_univ _), card_univ]; omega)
    (fun _ y u h => indep f al hal β (fun a => (y a : F)) (fun j => (u j : F)) (fun t => hβ fun i => y (i, t)) h)
    (fun x a j => m x a j - 1) φm φ Acc v
    (fun ω h => by
      obtain ⟨h1, h2, h3⟩ := hacc ω h
      simp only [hC']
      refine ⟨fun g a => ⟨by exact_mod_cast (h1 g a).1, (h1 g a).2⟩, fun _ j => ?_⟩
      rw [← h3, mul_sum]
      exact sum_congr rfl fun a _ => by simp; ring)
    (fun u hu => by
      have Br : (0:ℝ) < B := by exact_mod_cast B0
      by_cases hl : ∀ g, ∑ j, (u g j : ℝ)^2 ≤ (8 * B)^2
      · right
        intro ω h g a
        simp only [hC']
        push_cast
        exact (hacc ω h).2.1 g a (u g) (fun j => ⟨(hu g j).1, by have := (hu g j).2; rw [one_mul] at this; exact_mod_cast this⟩) (hl g)
      · left
        push Not at hl
        obtain ⟨g, hg⟩ := hl
        refine count_half Acc (fun x a ε => ∃ n : ℤ,
          |((φm g a + ∑ j, (m x a j - 1) * φ g j : ℤ) + ∑ j, (u g j : ℝ) / 2) +
            ∑ j, SignSumBounds.sg (ε j) * ((u g j : ℝ) / 2) - n * q| ≤ B) (fun x a => ?_) (fun ω h a => ?_)
        · convert SignSumBounds.anticonc (fun j => (u g j : ℝ) / 2) B q _ Br (by exact_mod_cast hB) (fun j => ?_) ?_
          · have := (hu g j).2
            push_cast at this
            rw [abs_div, abs_two]; linarith
          · simp only [div_pow, ← sum_div]; linarith
        · obtain ⟨b1, d1⟩ := (hacc ω h).1 g a
          have d2 : q ∣ ∑ j, (if ω.2 a j then 1 else 0) * (u g j - 2 * 1 * φ g j) :=
            dvd_sum fun j _ => (hu g j).1.mul_left _
          obtain ⟨n, hn⟩ := dvd_sub d2 d1
          refine ⟨n, ?_⟩
          have e1 : φm g a + ∑ j, (m ω.1 a j - 1) * φ g j + ∑ j, (if ω.2 a j then 1 else 0) * u g j - n * q
              = v ω g a := by
            have : ∑ j, (m ω.1 a j - 1) * φ g j + ∑ j, (if ω.2 a j then 1 else 0) * u g j =
                ∑ j, (if ω.2 a j then 1 else 0) * (u g j - 2 * 1 * φ g j) + ∑ j, Cc ω a j * φ g j := by
              rw [← sum_add_distrib, ← sum_add_distrib]
              exact sum_congr rfl fun j _ => by rw [← hC']; ring
            linear_combination this + hn
          have e2 : ∑ j, (u g j : ℝ) / 2 + ∑ j, SignSumBounds.sg (ω.2 a j) * ((u g j : ℝ) / 2) =
              ((∑ j, (if ω.2 a j then 1 else 0) * u g j : ℤ) : ℝ) := by
            rw [← sum_add_distrib, Int.cast_sum]
            exact sum_congr rfl fun j _ => by unfold SignSumBounds.sg; split_ifs <;> simp
          rw [add_assoc, e2]
          rw [← e1] at b1
          exact_mod_cast b1)
  refine key.imp (fun h => by convert h <;> simp) (Or.imp (fun h => by convert h) ?_)
  rintro ⟨W, Ym, h1, h2, h3⟩ ω h g
  have fin : ∀ a b : ℤ, q ∣ a - 1 * b → 2 * |2 * a| < q → 2 * |b| ≤ q → a = b := by
    intro a b d l1 l2
    have := Int.eq_zero_of_abs_lt_dvd d (by
      rw [abs_mul, abs_two] at l1; rw [one_mul]; linarith [abs_sub a b, abs_nonneg a])
    omega
  have e1 : W g = φ g := funext fun j => fin _ _ (h1 g j).1 (by
    have : |2 * W g j| ≤ 1 * (2 * B) := by exact_mod_cast (h1 g j).2
    linarith) (cφ g j)
  have e2 : Ym g = φm g := funext fun a => fin _ _ (h2 g a).1 (by exact_mod_cast (h2 g a).2) (cm g a)
  have := h3 ω h g ()
  rw [e1, e2] at this
  simp only [eval_add, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eq_intCast, Int.cast_one, one_mul,
    mul_sum, eval_intCast, map_intCast] at this ⊢
  rw [add_comm]
  convert this using 2
  · ring
  · exact sum_congr rfl fun _ _ => by ring
open Classical in
/-- **Unfiltered regime: q ≥ 200B, any k, no filter on C.**  Coin (x, σ, ε) uniform, C = ε (odd coordinate)
or σ + ε (even).  For e ≤ 227 and eH ≤ 2^22 there is a set Bad of accepted coins of density ≤ 2^-e
off which the trichotomy holds. -/
theorem trichotomy_unfiltered {F X I J G : Type*} [Field F] [CharP F 2] [Fintype X] [Fintype I] [Fintype J] [Fintype G]
    (f : ℕ) (q B : ℤ) (odd : Odd q) (B0 : 0 < B) (hB : 200 * B ≤ q)
    (he : Fintype.card I * f ≤ 227) (hH : Fintype.card G * (Fintype.card I * f) ≤ 2^22)
    (al : J → F) (hal : Function.Injective al) (β : I → F)
    (hβ : ∀ y : I → ℤ, ∑ i, (y i : F) * β i = 0 → ∀ i, (y i : F) = 0)
    (ev : X → F) (hev : Function.Injective ev)
    (par : X → I × Fin f → J → Prop) (φm : G → I × Fin f → ℤ) (φ : G → J → ℤ)
    (cm : ∀ g a, 2 * |φm g a| ≤ q) (cφ : ∀ g j, 2 * |φ g j| ≤ q)
    (Acc : (X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool) → Prop)
    (v : (X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool) → G → I × Fin f → ℤ)
    (Cc : (X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool) → I × Fin f → J → ℤ)
    (hC : ∀ ω a j, Cc ω a j = (if par ω.1.1 a j then (if ω.1.2 (a, j) then 1 else -1) else 0) + if ω.2 a j then 1 else -1)
    (hacc : ∀ ω, Acc ω →
      (∀ g a, |v ω g a| ≤ B ∧ q ∣ v ω g a - (φm g a + ∑ j, Cc ω a j * φ g j)) ∧
      ∀ j, (Lagrange.nodal univ al).eval (ev ω.1.1) * ∑ a, (Cc ω a j : F) * (β a.1 * ev ω.1.1 ^ a.2.val) =
        (Lagrange.basis univ al j).eval (ev ω.1.1)) :
    ∃ Bad : (X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool) → Prop,
    (univ.filter fun ω => Acc ω ∧ Bad ω).card * 2 ^ (Fintype.card I * f) ≤
      Fintype.card ((X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool)) ∧
    ((univ.filter fun ω => Acc ω ∧ ¬ Bad ω).card * 2 ^ (Fintype.card I * f) ≤
      Fintype.card ((X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool)) ∨
    (univ.filter fun ω => Acc ω ∧ ¬ Bad ω).card * Fintype.card X ≤
      (Fintype.card J + f - 1) * Fintype.card ((X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool)) ∨
    ∀ ω, Acc ω ∧ ¬ Bad ω → ∀ g,
      (Lagrange.nodal univ al).eval (ev ω.1.1) * ∑ a, (v ω g a : F) * (β a.1 * ev ω.1.1 ^ a.2.val) =
      (∑ j, C (φ g j : F) * Lagrange.basis univ al j +
        Lagrange.nodal univ al * ∑ a, C (φm g a : F) * (C (β a.1) * Polynomial.X ^ a.2.val)).eval (ev ω.1.1)) := by
  have Br : (0:ℝ) < B := by exact_mod_cast B0
  have qr : 200 * (B:ℝ) ≤ q := by exact_mod_cast hB
  set Bd := fun (z : G × (I × Fin f)) (ω : (X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool)) =>
    ∃ u : J → ℤ, (∀ j, q ∣ u j - 2 * 1 * φ z.1 j ∧ |u j| ≤ 2 * B) ∧ ∑ j, (u j : ℝ)^2 ≤ (8 * B)^2 ∧
      98 * B ≤ |∑ j, Cc ω z.2 j * u j| with hBd
  refine ⟨fun ω => ∃ z, Bd z ω, ?_, ?_⟩
  swap
  · have := trichotomy_no_wrap (Y := (I × Fin f) × J → Bool) f q B (98 * B - 1) odd (by linarith) B0 (by omega) al hal β hβ ev hev
      (fun x a j => if par x.1 a j then (if x.2 (a, j) then 1 else -1) else 0) φm φ cm cφ
      (fun ω => Acc ω ∧ ¬ ∃ z, Bd z ω) v Cc hC (fun ω h => ⟨(hacc ω h.1).1, fun g a u h1 h2 => by
        have : |∑ j, Cc ω a j * u j| ≤ 98 * B - 1 := by
          by_contra hc
          exact h.2 ⟨(g, a), u, h1, h2, by simp only; omega⟩
        exact_mod_cast this, (hacc ω h.1).2⟩)
    convert this
  set N := Fintype.card ((X × ((I × Fin f) × J → Bool)) × (I × Fin f → J → Bool)) with hN
  have cE : Fintype.card (I × Fin f) = Fintype.card I * f := by simp
  have one : ∀ z, (univ.filter fun ω => Acc ω ∧ Bd z ω).card * 2 ^ (Fintype.card I * f) * 2^22 ≤ N := by
    rintro ⟨g, a0⟩
    by_cases ex : ∃ u : J → ℤ, (∀ j, q ∣ u j - 2 * 1 * φ g j ∧ |u j| ≤ 2 * B) ∧ ∑ j, (u j : ℝ)^2 ≤ (8 * B)^2
    swap
    · have : (univ.filter fun ω => Acc ω ∧ Bd (g, a0) ω) = ∅ :=
        filter_eq_empty_iff.2 fun ω _ h => by obtain ⟨u, h1, h2, -⟩ := h.2; exact ex ⟨u, h1, h2⟩
      rw [this]; simp
    obtain ⟨u, hu, h64⟩ := ex
    set m := fun (x : X × ((I × Fin f) × J → Bool)) a j =>
      (if par x.1 a j then (if x.2 (a, j) then 1 else -1) else 0 : ℤ) with hm
    have hC' : ∀ ω a j, m ω.1 a j - 1 + 2 * (if ω.2 a j then 1 else 0) = Cc ω a j := by
      intro ω a j; rw [hC]; simp only [hm]; split_ifs <;> ring
    have := SignSumBounds.wrap (X := X) (E := I × Fin f) (J := J) (cE ▸ he) par (fun j => (u j : ℝ)) B q Br qr
      (fun j => by exact_mod_cast (hu j).2) h64
      (fun x a => ((φm g a + ∑ j, (m x a j - 1) * φ g j : ℤ) + ∑ j, (u j : ℝ) / 2)) a0
      (fun ω => Acc ω ∧ Bd (g, a0) ω) (fun ω h => ⟨fun a => ?_, ?_⟩)
    · rw [cE] at this
      have t2 : (((univ.filter fun ω => Acc ω ∧ Bd (g, a0) ω).card * 2 ^ (Fintype.card I * f) * 2^22 : ℕ) : ℝ) ≤ (N : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        convert this
      exact_mod_cast t2
    · obtain ⟨b1, d1⟩ := (hacc ω h.1).1 g a
      have d2 : q ∣ ∑ j, (if ω.2 a j then 1 else 0) * (u j - 2 * 1 * φ g j) :=
        dvd_sum fun j _ => (hu j).1.mul_left _
      obtain ⟨n, hn⟩ := dvd_sub d2 d1
      refine ⟨n, ?_⟩
      have e1 : φm g a + ∑ j, (m ω.1 a j - 1) * φ g j + ∑ j, (if ω.2 a j then 1 else 0) * u j - n * q
          = v ω g a := by
        have : ∑ j, (m ω.1 a j - 1) * φ g j + ∑ j, (if ω.2 a j then 1 else 0) * u j =
            ∑ j, (if ω.2 a j then 1 else 0) * (u j - 2 * 1 * φ g j) + ∑ j, Cc ω a j * φ g j := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by rw [← hC']; ring
        linear_combination this + hn
      have e2 : ∑ j, (u j : ℝ) / 2 + ∑ j, SignSumBounds.sg (ω.2 a j) * ((u j : ℝ) / 2) =
          ((∑ j, (if ω.2 a j then 1 else 0) * u j : ℤ) : ℝ) := by
        rw [← sum_add_distrib, Int.cast_sum]
        exact sum_congr rfl fun j _ => by unfold SignSumBounds.sg; split_ifs <;> simp
      rw [add_assoc, e2]
      rw [← e1] at b1
      exact_mod_cast b1
    · obtain ⟨u', h1, -, h3⟩ := h.2
      have : u' = u := funext fun j => sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := q)
        (by convert dvd_sub (h1 j).1 (hu j).1 using 1; ring)
        (by linarith [abs_sub (u' j) (u j), (h1 j).2, (hu j).2]))
      subst this
      have h4 : 98 * (B:ℝ) ≤ |∑ j, (Cc ω a0 j : ℝ) * u' j| := by exact_mod_cast h3
      convert h4 using 4
      rw [hC]; unfold SignSumBounds.sg; split_ifs <;> norm_num
  have un : (univ.filter fun ω => Acc ω ∧ ∃ z, Bd z ω).card ≤ ∑ z, (univ.filter fun ω => Acc ω ∧ Bd z ω).card := by
    refine le_trans (card_le_card fun ω h => ?_) card_biUnion_le
    obtain ⟨h1, z, h2⟩ := (mem_filter.1 h).2
    exact mem_biUnion.2 ⟨z, mem_univ _, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
  refine Nat.le_of_mul_le_mul_right (c := 2^22) ?_ (by norm_num)
  calc _ ≤ (∑ z, (univ.filter fun ω => Acc ω ∧ Bd z ω).card) * 2 ^ (Fintype.card I * f) * 2^22 := by
        gcongr; convert un
    _ ≤ ∑ _z : G × (I × Fin f), N := by rw [sum_mul, sum_mul]; exact sum_le_sum fun z _ => one z
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_prod, cE, smul_eq_mul, mul_comm N]; gcongr
end LaneReading
#print axioms SignSumBounds.anticoncMod
#print axioms SignSumBounds.wrap
#print axioms LaneReading.trichotomy_unfiltered
