import Mathlib
/-! Counting cores of the view lemma (Lemma 2), and the tilt theorem (Theorem 1). -/
open Finset Classical
namespace SpotCheckBinding.KeepingAttackCore

variable {Tb Z Hh I : Type} [Fintype Tb] [Fintype Z] [Fintype Hh]

/-- Guessing core. (t,z) uniform on Tb × Z (tables, hidden variables); the view
is F t (h t z), h t z ∈ Hh (|Hh| = 2^(B'|K|)). Any nonnegative weighting q(view,·) of total mass
≤ L has Σ_{t,z} q ≤ |Tb|·|Hh|·L. -/
theorem guess_sum (h : Tb → Z → Hh) (F : Tb → Hh → I) (q : I → Z → ℝ) (L : ℝ)
    (hq : ∀ i z, 0 ≤ q i z) (hL : ∀ i, ∑ z, q i z ≤ L) :
    ∑ t, ∑ z, q (F t (h t z)) z ≤ Fintype.card Tb * (Fintype.card Hh * L) := by
  have : ∀ t, ∑ z, q (F t (h t z)) z ≤ Fintype.card Hh * L := by
    intro t
    calc ∑ z, q (F t (h t z)) z ≤ ∑ z, ∑ η, q (F t η) z :=
          sum_le_sum fun z _ => single_le_sum (f := fun η => q (F t η) z) (fun η _ => hq _ _) (mem_univ _)
      _ = ∑ η, ∑ z, q (F t η) z := sum_comm
      _ ≤ ∑ _η : Hh, L := sum_le_sum fun η _ => hL _
      _ = _ := by simp
  calc _ ≤ ∑ _t : Tb, (Fintype.card Hh * L) := sum_le_sum fun t _ => this t
    _ = _ := by simp

/-- Tilt theorem: keeping probability η(d) = ((w-f)/(1-f))^+. -/
noncomputable def eta (w f : ℝ) : ℝ := max ((w - f) / (1 - f)) 0

/-- Tilt theorem, one step: η ∈ [0,1] and the conditional mean of 1[i∈K] + 1[i∉K] f is max(w,f) ≥ w
(f = 1 included, where η = 0). -/
theorem tilt_bound_step (w f : ℝ) (hw : w ≤ 1) (hf : f ≤ 1) :
    0 ≤ eta w f ∧ eta w f ≤ 1 ∧ eta w f * 1 + (1 - eta w f) * f = max w f := by
  unfold eta
  rcases eq_or_lt_of_le hf with rfl | hf
  · simp [hw]
  have h1 : 0 < 1 - f := by linarith
  refine ⟨le_max_right _ _, max_le ((div_le_one h1).mpr (by linarith)) zero_le_one, ?_⟩
  rcases le_total w f with h | h
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le), max_eq_right h]; ring
  · rw [max_eq_left (div_nonneg (by linarith) h1.le), max_eq_left h]; field_simp; ring

example : eta (1/2) (1/4) = 1/3 := by unfold eta; norm_num

/-! ### The tilt theorem from the three parts of the view lemma: the deficiency sum bound, deficiencies as functions of the history, and the acceptance bound.
A history h : List Bool records, newest first, whether calls p-1, p-2, ... were kept; the call being
decided after h has index h.length. Its deficiency is a function d h of the history. -/
/-- Expectation of F over N more steps, keeping w.p. η h. -/
def Ex (η : List Bool → ℝ) (F : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, h => F h
  | N+1, h => η h * Ex η F N (true :: h) + (1 - η h) * Ex η F N (false :: h)
/-- |K| (the call p is always kept). -/
def kk (h : List Bool) : ℝ := 1 + h.count true
/-- Σ_{i ∉ K} d_i. -/
def DD (d : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b :: h => DD d h + if b then 0 else d h
/-- Π_{i ∈ J \ K} f(d_i). -/
noncomputable def wt (f : ℝ → ℝ) (d : List Bool → ℝ) (J : Finset ℕ) : List Bool → ℝ
  | [] => 1
  | b :: h => wt f d J h * if h.length ∈ J ∧ b = false then f (d h) else 1

lemma Ex_le {η F : List Bool → ℝ} (h0 : ∀ h, 0 ≤ η h) (h1 : ∀ h, η h ≤ 1) (ε : ℝ) :
    ∀ N h, (∀ h', h'.length = h.length + N → F h' ≤ ε) → Ex η F N h ≤ ε
  | 0, h, H => H h rfl
  | N+1, h, H => by
    have a := Ex_le h0 h1 ε N (true :: h) fun h' e => H h' (by simp at e; omega)
    have b := Ex_le h0 h1 ε N (false :: h) fun h' e => H h' (by simp at e; omega)
    simp only [Ex]; nlinarith [h0 h, h1 h]

lemma Ex_nonneg {η F : List Bool → ℝ} (h0 : ∀ h, 0 ≤ η h) (h1 : ∀ h, η h ≤ 1) (hF : ∀ h, 0 ≤ F h) :
    ∀ N h, 0 ≤ Ex η F N h
  | 0, h => hF h
  | N+1, h => add_nonneg (mul_nonneg (h0 h) (Ex_nonneg h0 h1 hF N _))
      (mul_nonneg (by linarith [h1 h]) (Ex_nonneg h0 h1 hF N _))

lemma Ex_sum {Cn : Type} [Fintype Cn] (η : List Bool → ℝ) (π : Cn → ℝ) (F : Cn → List Bool → ℝ) :
    ∀ N h, Ex η (fun h => ∑ c, π c * F c h) N h = ∑ c, π c * Ex η (F c) N h
  | 0, h => rfl
  | N+1, h => by
    simp only [Ex, Ex_sum η π F N, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring

lemma wt_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (d J) : ∀ h, 0 ≤ wt f d J h
  | [] => zero_le_one
  | b :: h => mul_nonneg (wt_nonneg hf d J h) (by split_ifs; exacts [hf _, zero_le_one])

lemma tilt (f : ℝ → ℝ) (d : List Bool → ℝ) (J : Finset ℕ) (w r c : ℝ) (F : List Bool → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hc : 0 ≤ c)
    (hr : ∀ h, 0 ≤ r * d h) (hF0 : ∀ h, 0 ≤ F h)
    (hm : ∀ h, eta w (f (d h)) ≤ (1 - eta w (f (d h))) * (r * d h)) :
    ∀ N h, (∀ h', h'.length = h.length + N → wt f d J h' * (1 - c * (kk h' - r * DD d h')) ≤ F h') →
      wt f d J h * w ^ (J ∩ Ico h.length (h.length + N)).card *
        (1 - c * (kk h - r * DD d h + (J ∩ Ico h.length (h.length + N)).card))
      ≤ Ex (fun h => eta w (f (d h))) F N h
  | 0, h, H => by simpa [Ex] using H h rfl
  | N+1, h, H => by
    have a := tilt f d J w r c F hf0 hf1 hw0 hw1 hc hr hF0 hm N (true :: h)
      fun h' e => H h' (by simp at e; omega)
    have b := tilt f d J w r c F hf0 hf1 hw0 hw1 hc hr hF0 hm N (false :: h)
      fun h' e => H h' (by simp at e; omega)
    have hnn := Ex_nonneg (η := fun h => eta w (f (d h))) (fun h => (tilt_bound_step w _ hw1 (hf1 _)).1)
      (fun h => (tilt_bound_step w _ hw1 (hf1 _)).2.1) hF0 (N+1) h
    obtain ⟨e0, e1, e2⟩ := tilt_bound_step w (f (d h)) hw1 (hf1 _)
    have hI : Ico h.length (h.length + (N+1)) = insert h.length (Ico (h.length+1) (h.length+1+N)) := by
      ext x; simp; omega
    have kt : kk (true :: h) = kk h + 1 := by simp [kk]; ring
    have kf : kk (false :: h) = kk h := by simp [kk]
    have W0 := wt_nonneg hf0 d J h
    simp only [List.length_cons, kt, kf, wt, DD] at a b
    have hm' := hm h
    have hr' := hr h
    have f0 := hf0 (d h)
    by_cases hJ : h.length ∈ J
    · rw [hI, inter_insert_of_mem hJ, card_insert_of_notMem (by simp)]
      simp [hJ] at a b
      generalize (J ∩ Ico (h.length+1) (h.length+1+N)).card = j at *
      push_cast
      have P0 : 0 ≤ wt f d J h * w^j := by positivity
      by_cases hs : 0 ≤ 1 - c * (kk h - r * DD d h + (j+1))
      swap
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hnn
      simp only [Ex]
      set s := 1 - c * (kk h - r * DD d h + (j+1)) with hsd
      set P := wt f d J h * w^j with hP
      have a' : P * s ≤ Ex (fun h => eta w (f (d h))) F N (true :: h) :=
        le_trans (le_of_eq (by rw [hsd]; ring)) a
      have b' : f (d h) * (P * s) ≤ Ex (fun h => eta w (f (d h))) F N (false :: h) := by
        refine le_trans ?_ b
        have : s ≤ 1 - c * (kk h - r * (DD d h + d h) + j) := by
          rw [hsd]; nlinarith [mul_nonneg hc hr']
        calc _ = f (d h) * P * s := by ring
          _ ≤ f (d h) * P * (1 - c * (kk h - r * (DD d h + d h) + j)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by rw [hP]; ring
      have Ps : 0 ≤ P * s := mul_nonneg P0 hs
      have hw : w ≤ eta w (f (d h)) * 1 + (1 - eta w (f (d h))) * f (d h) := e2 ▸ le_max_left _ _
      calc _ = w * (P * s) := by rw [hP]; ring
        _ ≤ (eta w (f (d h)) * 1 + (1 - eta w (f (d h))) * f (d h)) * (P * s) :=
          mul_le_mul_of_nonneg_right hw Ps
        _ = eta w (f (d h)) * (P * s) + (1 - eta w (f (d h))) * (f (d h) * (P * s)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left a' e0)
          (mul_le_mul_of_nonneg_left b' (by linarith))
    · rw [hI, inter_insert_of_notMem hJ]
      simp [hJ] at a b
      generalize (J ∩ Ico (h.length+1) (h.length+1+N)).card = j at *
      have P0 : 0 ≤ wt f d J h * w^j := by positivity
      simp only [Ex]
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a e0)
          (mul_le_mul_of_nonneg_left b (by linarith)))
      generalize wt f d J h * w^j = P at *
      generalize eta w (f (d h)) = η at *
      nlinarith [mul_nonneg (mul_nonneg P0 hc) (sub_nonneg.mpr hm')]

/-- **Tilt theorem**, given the view lemma. N = p-1 calls; d h ≥ 0; Σ_{i∉K} d_i ≤ B'|K| for every K;
for every K with |K| ≤ κ, E_c Π_{J(c) minus K} f(d_i) ≤ ε; |J(c)| ≤ t = v-1;
η(d) ≤ (m/B')(1-η(d)) d for d ≥ 0, 0 ≤ m < 1, κ ≥ 2v/(1-m). Then w^(v-1)/2 ≤ ε. -/
theorem tilt_bound {Cn : Type} [Fintype Cn] (π : Cn → ℝ) (hπ : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (J : Cn → Finset ℕ) (t : ℕ) (hJ : ∀ c, (J c).card ≤ t) (N : ℕ)
    (f : ℝ → ℝ) (d : List Bool → ℝ) (w m B' κ ε : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hd : ∀ h, 0 ≤ d h)
    (hB : 0 < B') (hm0 : 0 ≤ m) (hm1 : m < 1) (hε : 0 ≤ ε)
    (hm : ∀ x, 0 ≤ x → eta w (f x) ≤ m / B' * ((1 - eta w (f x)) * x))
    (hκ : 2 * (t + 1) / (1 - m) ≤ κ)
    (ha : ∀ h, h.length = N → DD d h ≤ B' * kk h)
    (hc : ∀ h, h.length = N → kk h ≤ κ → ∑ c, π c * wt f d (J c) h ≤ ε) :
    w ^ t / 2 ≤ ε := by
  have h1m : 0 < 1 - m := by linarith
  rw [div_le_iff₀ h1m] at hκ
  have hpos : 0 < κ * (1 - m) := lt_of_lt_of_le (by positivity) hκ
  have hκ0 : 0 < κ := by by_contra h; push Not at h; nlinarith
  let F : Cn → List Bool → ℝ := fun c h => if kk h ≤ κ then wt f d (J c) h else 0
  have up : Ex (fun h => eta w (f (d h))) (fun h => ∑ c, π c * F c h) N [] ≤ ε := by
    apply Ex_le (fun h => (tilt_bound_step w _ hw1 (hf1 _)).1) (fun h => (tilt_bound_step w _ hw1 (hf1 _)).2.1)
    intro h e
    by_cases hk : kk h ≤ κ
    · simpa [F, hk] using hc h (by simpa using e) hk
    · simpa [F, hk] using hε
  rw [Ex_sum] at up
  refine le_trans ?_ up
  have : ∀ c, w ^ t / 2 ≤ Ex (fun h => eta w (f (d h))) (F c) N [] := by
    intro c
    refine le_trans ?_ (tilt f d (J c) w (m / B') (1 / (κ * (1 - m))) (F c) hf0 hf1 hw0 hw1
      (by positivity) (fun h => mul_nonneg (by positivity) (hd h))
      (fun h => by simp only [F]; split_ifs; exacts [wt_nonneg hf0 _ _ _, le_rfl])
      (fun h => (hm _ (hd h)).trans (le_of_eq (by ring))) N [] ?_)
    · have hj : (J c ∩ Ico ([] : List Bool).length (([] : List Bool).length + N)).card ≤ t :=
        (card_le_card inter_subset_left).trans (hJ c)
      generalize (J c ∩ Ico ([] : List Bool).length (([] : List Bool).length + N)).card = j at *
      have hj' : (j:ℝ) ≤ t := by exact_mod_cast hj
      have a : w ^ t ≤ w ^ j := pow_le_pow_of_le_one hw0 hw1 hj
      have b : 1 / (κ * (1 - m)) * (1 + j) ≤ 1/2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hpos]; linarith
      simp only [wt, kk, DD, List.count_nil, Nat.cast_zero, add_zero, mul_zero, sub_zero, one_mul]
      have : 0 ≤ w ^ t := by positivity
      nlinarith
    · intro h e
      have hD := ha h (by simpa using e)
      have W0 := wt_nonneg hf0 d (J c) h
      have k0 : 0 ≤ kk h := by unfold kk; positivity
      have y : kk h * (1 - m) ≤ kk h - m / B' * DD d h := by
        have : m / B' * DD d h ≤ m / B' * (B' * kk h) := mul_le_mul_of_nonneg_left hD (by positivity)
        have e : m / B' * (B' * kk h) = m * kk h := by field_simp
        linarith
      simp only [F]
      split_ifs with hk
      · have : 0 ≤ 1 / (κ * (1 - m)) * (kk h - m / B' * DD d h) :=
          mul_nonneg (by positivity) (le_trans (by positivity) y)
        nlinarith
      · apply mul_nonpos_of_nonneg_of_nonpos W0
        rw [one_div_mul_eq_div, sub_nonpos, le_div_iff₀ hpos]
        push Not at hk; nlinarith
  calc w ^ t / 2 = ∑ c, π c * (w ^ t / 2) := by rw [← sum_mul, hπ1, one_mul]
    _ ≤ _ := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (this c) (hπ c)

/-- Non-vacuity of tilt_bound with η ≠ 0 (f = 1[d ≤ 1], w = 1/3, m = 1/2, B' = 1). -/
example : ∀ x : ℝ, 0 ≤ x → eta (1/3) (if x ≤ 1 then 1 else 0)
    ≤ (1/2) / 1 * ((1 - eta (1/3) (if x ≤ 1 then 1 else 0)) * x) := by
  intro x hx; split_ifs with h
  · simp [eta]; positivity
  · have : eta (1/3) 0 = 1/3 := by unfold eta; norm_num
    rw [this]; push Not at h; linarith
example : (1:ℝ) ^ 1 / 2 ≤ 1 :=
  tilt_bound (Cn := Unit) (fun _ => 1) (by simp) (by simp) (fun _ => {0}) 1 (by simp) 1 (fun _ => 1)
    (fun _ => 1) 1 0 1 4 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [eta]) (by norm_num)
    (by rintro (_ | ⟨b, _ | _⟩) h <;> simp at h; cases b <;> norm_num [DD, kk])
    (by rintro (_ | ⟨b, _ | _⟩) h <;> simp at h; simp [wt])

/-! ### The deficiency sum bound with the chain rule. z = (w, y), w = (u,r), y = answers outside K in time order. -/
section Chain
variable {W : Type} [Fintype W] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)]
/-- #{(t,z') : view i, same w, same y_j for j < k}. -/
noncomputable def cnt (V : Tb → W × (∀ i, Y i) → I) (i : I) (z : W × (∀ i, Y i)) (k : ℕ) : ℝ :=
  ((univ.filter fun tz : Tb × (W × (∀ i, Y i)) =>
    V tz.1 tz.2 = i ∧ tz.2.1 = z.1 ∧ ∀ j : Fin N, j.1 < k → tz.2.2 j = z.2 j).card : ℝ)
/-- d_k = log|Y_k| - H(y_k | w, y_{<k}, view); the posterior of y_k is cnt(k+1)/cnt(k). -/
noncomputable def defic (V : Tb → W × (∀ i, Y i) → I) (k : Fin N) : ℝ :=
  Real.log (Fintype.card (Y k)) -
    (∑ t, ∑ z, - Real.log (cnt V (V t z) z (k+1) / cnt V (V t z) z k))
      / (Fintype.card Tb * Fintype.card (W × (∀ i, Y i)))

/-- **Deficiency sum bound**: Σ_k d_k ≤ log|Hh| (nats), the k ranging over the answers outside K. -/
theorem deficiency_sum_bound [Nonempty Tb] [Nonempty W] [∀ i, Nonempty (Y i)]
    (h : Tb → W × (∀ i, Y i) → Hh) (F : Tb → Hh → I) :
    ∑ k, defic (fun t z => F t (h t z)) k ≤ Real.log (Fintype.card Hh) := by
  set V : Tb → W × (∀ i, Y i) → I := fun t z => F t (h t z)
  have : Nonempty Hh := ⟨h (Classical.arbitrary _) (Classical.arbitrary _)⟩
  have hT : (0:ℝ) < Fintype.card Tb := by exact_mod_cast Fintype.card_pos
  have hW : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hY : (0:ℝ) < Fintype.card (∀ i, Y i) := by exact_mod_cast Fintype.card_pos
  have hH : (0:ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hpos : ∀ t z k, 0 < cnt V (V t z) z k := fun t z k => by
    unfold cnt; exact_mod_cast card_pos.mpr ⟨(t, z), by simp⟩
  have tele : ∀ t z, ∑ k : Fin N, - Real.log (cnt V (V t z) z (k+1) / cnt V (V t z) z k)
      = - Real.log (cnt V (V t z) z N / cnt V (V t z) z 0) := by
    intro t z
    simp only [Real.log_div (hpos t z _).ne' (hpos t z _).ne', sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.log (cnt V (V t z) z (k+1)) - Real.log (cnt V (V t z) z k)),
      sum_range_sub (fun k => Real.log (cnt V (V t z) z k))]
  have hs := guess_sum h F (fun i z => cnt V i z N / cnt V i z 0) (Fintype.card W)
    (fun i z => by unfold cnt; positivity) (fun i => by
      rw [Fintype.sum_prod_type]
      refine le_trans (sum_le_card_nsmul _ _ 1 fun w _ => ?_) (by simp)
      set S := univ.filter fun tz : Tb × (W × (∀ i, Y i)) => V tz.1 tz.2 = i ∧ tz.2.1 = w
      have e0 : ∀ y, cnt V i (w, y) 0 = S.card := fun y => by simp [cnt, S]
      have eN : ∀ y, cnt V i (w, y) N = (S.filter fun tz => tz.2.2 = y).card := fun y => by
        unfold cnt; congr 2; ext tz; simp [S, funext_iff, and_assoc]
      simp only [e0, eN]
      rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
      exact div_self_le_one _)
  set c : ℝ := Fintype.card (∀ i, Y i) / Fintype.card Hh
  have hc : 0 < c := by positivity
  have key : ∀ t z, Real.log c + 1 - c * (cnt V (V t z) z N / cnt V (V t z) z 0)
      ≤ - Real.log (cnt V (V t z) z N / cnt V (V t z) z 0) := by
    intro t z
    have hp := div_pos (hpos t z N) (hpos t z 0)
    have := Real.log_le_sub_one_of_pos (mul_pos hc hp)
    rw [Real.log_mul hc.ne' hp.ne'] at this
    linarith
  have hsum := sum_le_sum fun t (_ : t ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => key t z
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hsum
  have hZ : (Fintype.card (W × (∀ i, Y i)) : ℝ) = Fintype.card W * Fintype.card (∀ i, Y i) := by
    rw [Fintype.card_prod]; push_cast; rfl
  have hcs : c * ∑ t, ∑ z, cnt V (V t z) z N / cnt V (V t z) z 0
      ≤ Fintype.card Tb * Fintype.card (W × (∀ i, Y i)) := by
    calc _ ≤ c * (Fintype.card Tb * (Fintype.card Hh * Fintype.card W)) :=
          mul_le_mul_of_nonneg_left hs hc.le
      _ = _ := by simp only [c]; rw [hZ]; field_simp
  have hl : ∑ k, Real.log (Fintype.card (Y k)) = Real.log c + Real.log (Fintype.card Hh) := by
    rw [Real.log_div hY.ne' hH.ne', sub_add_cancel, Fintype.card_pi, Nat.cast_prod, Real.log_prod]
    intro k _; exact_mod_cast Fintype.card_ne_zero
  unfold defic
  rw [sum_sub_distrib, hl, ← sum_div, sum_comm]
  have e : ∑ t, ∑ k : Fin N, ∑ z, - Real.log (cnt V (V t z) z (k+1) / cnt V (V t z) z k)
      = ∑ t, ∑ z, - Real.log (cnt V (V t z) z N / cnt V (V t z) z 0) :=
    sum_congr rfl fun t _ => by rw [sum_comm]; exact sum_congr rfl fun z _ => tele t z
  rw [e]
  have hD : (0:ℝ) < Fintype.card Tb * Fintype.card (W × (∀ i, Y i)) := by rw [hZ]; positivity
  have : Real.log c ≤ (∑ t, ∑ z, - Real.log (cnt V (V t z) z N / cnt V (V t z) z 0))
      / (Fintype.card Tb * Fintype.card (W × (∀ i, Y i))) := by
    rw [le_div_iff₀ hD]; nlinarith
  linarith

/-- Non-vacuity: two one-bit answers, the view is their XOR. -/
example := deficiency_sum_bound (Tb := Unit) (W := Unit) (N := 2) (Y := fun _ => Bool) (Hh := Bool) (I := Bool)
  (fun _ z => xor (z.2 0) (z.2 1)) (fun _ η => η)
end Chain
#print axioms deficiency_sum_bound
#print axioms tilt_bound
#print axioms guess_sum
#print axioms tilt_bound_step
end SpotCheckBinding.KeepingAttackCore
