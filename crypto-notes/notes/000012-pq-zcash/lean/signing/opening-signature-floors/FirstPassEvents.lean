import Mathlib
open Finset
namespace OracleFloors.RetrySums
open Classical

/-- first-pass events are disjoint and lie in "pass by t0" -/
lemma first_sum {O : Type*} [Fintype O] (P : O → ℝ) (hP : ∀ o, 0 ≤ P o) (pass : ℕ → O → Prop) (T : ℕ) :
    ∑ t ∈ range T, ∑ o with (pass t o ∧ ∀ s < t, ¬ pass s o), P o ≤ ∑ o with (∃ t < T, pass t o), P o := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : ((range T).filter fun t => pass t o ∧ ∀ s < t, ¬ pass s o).card ≤ 1 := by
    refine card_le_one.2 fun s hs t ht => ?_
    have hs := (mem_filter.1 hs).2
    have ht := (mem_filter.1 ht).2
    rcases lt_trichotomy s t with h | h | h
    · exact absurd hs.1 (ht.2 s h)
    · exact h
    · exact absurd ht.1 (hs.2 t h)
  split_ifs with h
  · exact mul_le_of_le_one_left (hP o) (by exact_mod_cast h1)
  · have : ((range T).filter fun t => pass t o ∧ ∀ s < t, ¬ pass s o) = ∅ := by
      refine filter_eq_empty_iff.2 fun t ht h' => h ⟨t, mem_range.1 ht, h'.1⟩
    simp [this]

/-- summing a per-view inequality over a view-measurable event -/
lemma view_sum {O C : Type*} [Fintype O] (c : O → C) (A : C → Prop) (f g : O → ℝ)
    (h : ∀ v, ∑ o with c o = v, f o ≤ ∑ o with c o = v, g o) :
    ∑ o with A (c o), f o ≤ ∑ o with A (c o), g o := by
  have e : ∀ f : O → ℝ, ∑ o with A (c o), f o
      = ∑ v ∈ (univ.image c).filter A, ∑ o with c o = v, f o := by
    intro f
    rw [← sum_fiberwise_of_maps_to (g := c) (t := (univ.image c).filter A)
      (fun o ho => mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 ho).2⟩)]
    refine sum_congr rfl fun v hv => sum_congr ?_ fun _ _ => rfl
    ext o; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hv).2, h⟩⟩
  rw [e f, e g]; exact sum_le_sum fun v _ => h v

/-- in a filtration with pass_t read from c_(t+1), "no pass before t" is read from c_t -/
lemma none_before_view {O C : Type*} (c : ℕ → O → C) (pass : ℕ → O → Prop)
    (filt : ∀ t o o', c (t+1) o = c (t+1) o' → c t o = c t o')
    (read : ∀ t o o', c (t+1) o = c (t+1) o' → pass t o → pass t o') (t : ℕ) :
    ∃ A : C → Prop, ∀ o, A (c t o) ↔ ∀ s < t, ¬ pass s o := by
  have mono : ∀ t s, s ≤ t → ∀ o o', c t o = c t o' → c s o = c s o' := by
    intro t s h
    induction h with
    | refl => exact fun _ _ h => h
    | step _ ih => exact fun o o' h => ih o o' (filt _ o o' h)
  refine ⟨fun v => ∀ o, c t o = v → ∀ s < t, ¬ pass s o, fun o => ⟨fun h => h o rfl, fun h o' ho s hs hp => ?_⟩⟩
  exact h s hs (read s o' o (mono t (s+1) hs _ _ ho) hp)

/-- **The sum in Lemma 4.** Y t stands for pi_t Y(c_t), eta for z t, and B t is an event read from the view c_t. -/
theorem retry_sum {O C : Type*} [Fintype O] (P : O → ℝ) (hP : ∀ o, 0 ≤ P o)
    (c : ℕ → O → C) (pass : ℕ → O → Prop)
    (filt : ∀ t o o', c (t+1) o = c (t+1) o' → c t o = c t o')
    (read : ∀ t o o', c (t+1) o = c (t+1) o' → pass t o → pass t o')
    (Y : ℕ → O → ℝ) (B : ℕ → C → Prop) (eta : ℝ) (he : eta < 1) (T : ℕ)
    (retry : ∀ t < T, ∀ v, (1 - eta) * ∑ o with c t o = v, P o * Y t o ≤ ∑ o with (c t o = v ∧ pass t o), P o) :
    ∑ t ∈ range T, ∑ o with (B t (c t o) ∧ ∀ s < t, ¬ pass s o), P o * Y t o
      ≤ (∑ o with (∃ t < T, B t (c t o) ∧ pass t o ∧ ∀ s < t, ¬ pass s o), P o) / (1 - eta) := by
  have hp : 0 < 1 - eta := by linarith
  rw [le_div_iff₀' hp, mul_sum]
  have key := first_sum P hP (fun t o => B t (c t o) ∧ pass t o ∧ ∀ s < t, ¬ pass s o) T
  refine le_trans ?_ (key.trans (le_of_eq (by congr)))
  refine sum_le_sum fun t ht => ?_
  obtain ⟨A, hA⟩ := none_before_view c pass filt read t
  have := view_sum (c t) (fun v => B t v ∧ A v) (fun o => (1 - eta) * (P o * Y t o))
    (fun o => if pass t o then P o else 0) (fun v => by
      rw [← mul_sum, ← sum_filter, filter_filter]; exact retry t (mem_range.1 ht) v)
  rw [← mul_sum, ← sum_filter, filter_filter] at this
  simp only [hA] at this
  convert this using 3
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2.2⟩, h.1.2.1⟩, fun h => ⟨⟨h.1.1, h.2, h.1.2⟩, fun s hs g => h.1.2 s hs g.2.1⟩⟩

/-- **Stopping bound**, general form (the events D_t need not be disjoint; Ps is ANY weight function). -/
theorem stopping_bound_general {O C : Type*} [Fintype O] (P Ps : O → ℝ) (hP : ∀ o, 0 ≤ P o)
    (c : ℕ → O → C) (pass : ℕ → O → Prop)
    (filt : ∀ t o o', c (t+1) o = c (t+1) o' → c t o = c t o')
    (read : ∀ t o o', c (t+1) o = c (t+1) o' → pass t o → pass t o')
    (Y : ℕ → O → ℝ) (eta K : ℝ) (he : eta < 1) (hK : 0 ≤ K) (T : ℕ)
    (retry : ∀ t < T, ∀ v, (1 - eta) * ∑ o with c t o = v, P o * Y t o ≤ ∑ o with (c t o = v ∧ pass t o), P o)
    (D : ℕ → O → Prop)
    (tilt : ∀ t < T, ∀ v, ∑ o with (c t o = v ∧ D t o), Ps o ≤ K * ∑ o with c t o = v, P o * Y t o) :
    ∑ t ∈ range T, ∑ o with (D t o ∧ ∀ s < t, ¬ pass s o), Ps o
      ≤ K * (∑ o with (∃ t < T, pass t o), P o) / (1 - eta) := by
  have hp : 0 < 1 - eta := by linarith
  have step : ∀ t ∈ range T, ∑ o with (D t o ∧ ∀ s < t, ¬ pass s o), Ps o
      ≤ K / (1 - eta) * ∑ o with (pass t o ∧ ∀ s < t, ¬ pass s o), P o := by
    intro t ht
    have ht := mem_range.1 ht
    obtain ⟨A, hA⟩ := none_before_view c pass filt read t
    have := view_sum (c t) A (fun o => if D t o then Ps o else 0)
      (fun o => K / (1 - eta) * if pass t o then P o else 0) (fun v => by
        rw [← mul_sum, ← sum_filter, ← sum_filter, filter_filter, filter_filter]
        refine (tilt t ht v).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hp]
        have := mul_le_mul_of_nonneg_left (retry t ht v) hK
        linarith)
    rw [← mul_sum, ← sum_filter, ← sum_filter, filter_filter, filter_filter] at this
    simp only [hA] at this
    simpa only [and_comm] using this
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (first_sum P hP pass T) (by positivity)

/-- **Stopping bound** at T = t0+1: P*(tau<=t0, no pass before tau) <= K P(pass by t0)/(1-eta). -/
theorem stopping_bound {O C : Type*} [Fintype O] (P Ps : O → ℝ) (hP : ∀ o, 0 ≤ P o)
    (c : ℕ → O → C) (pass : ℕ → O → Prop)
    (filt : ∀ t o o', c (t+1) o = c (t+1) o' → c t o = c t o')
    (read : ∀ t o o', c (t+1) o = c (t+1) o' → pass t o → pass t o')
    (Y : ℕ → O → ℝ) (eta K : ℝ) (he : eta < 1) (hK : 0 ≤ K) (T : ℕ)
    (retry : ∀ t < T, ∀ v, (1 - eta) * ∑ o with c t o = v, P o * Y t o ≤ ∑ o with (c t o = v ∧ pass t o), P o)
    (tau : O → ℕ)
    (tilt : ∀ t < T, ∀ v, ∑ o with (c t o = v ∧ tau o = t), Ps o ≤ K * ∑ o with c t o = v, P o * Y t o) :
    ∑ o with (tau o < T ∧ ∀ s < tau o, ¬ pass s o), Ps o
      ≤ K * (∑ o with (∃ t < T, pass t o), P o) / (1 - eta) := by
  have h := stopping_bound_general P Ps hP c pass filt read Y eta K he hK T retry (fun t o => tau o = t)
    (fun t ht v => by convert tilt t ht v)
  refine le_trans (le_of_eq ?_) h
  rw [← sum_fiberwise_of_maps_to (g := tau) (t := range T)
      (fun o ho => mem_range.2 (mem_filter.1 ho).2.1)]
  refine sum_congr rfl fun t ht => sum_congr ?_ fun _ _ => rfl
  ext o; simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, h⟩, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨⟨mem_range.1 ht, h⟩, rfl⟩

/-- K P*(Ev, no acc) <= 2 B P(acc), B = 2^Lam. -/
theorem retry_pass_bound {O C : Type*} [Fintype O] (P Ps : O → ℝ) (hP : ∀ o, 0 ≤ P o) (hPs : ∀ o, 0 ≤ Ps o)
    (c : ℕ → O → C) (acc : ℕ → O → Prop)
    (filt : ∀ t o o', c (t+1) o = c (t+1) o' → c t o = c t o')
    (read : ∀ t o o', c (t+1) o = c (t+1) o' → acc t o → acc t o')
    (Succ : ℕ → O → Prop) (Ev : O → Prop) (B : ℝ) (hB : 0 ≤ B) (K : ℕ)
    (retry : ∀ t < K, ∀ v, (∑ o with (c t o = v ∧ Succ t o), P o) / 2 ≤ ∑ o with (c t o = v ∧ acc t o), P o)
    (dens : ∀ t < K, ∀ v, ∑ o with (c t o = v ∧ Ev o), Ps o ≤ B * ∑ o with (c t o = v ∧ Succ t o), P o) :
    K * ∑ o with (Ev o ∧ ¬ ∃ t < K, acc t o), Ps o ≤ 2 * B * ∑ o with (∃ t < K, acc t o), P o := by
  have e : ∀ t v, ∑ o with c t o = v, P o * (if Succ t o then 1 else 0) = ∑ o with (c t o = v ∧ Succ t o), P o := by
    intro t v
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_filter]
  have h := stopping_bound_general P Ps hP c acc filt read (fun t o => if Succ t o then 1 else 0) (1/2) B (by norm_num) hB K
    (fun t ht v => by rw [e]; have := retry t ht v; linarith) (fun _ o => Ev o)
    (fun t ht v => by rw [e]; exact dens t ht v)
  have h2 : ∑ _t ∈ range K, ∑ o with (Ev o ∧ ¬ ∃ t < K, acc t o), Ps o
      ≤ ∑ t ∈ range K, ∑ o with (Ev o ∧ ∀ s < t, ¬ acc s o), Ps o := by
    refine sum_le_sum fun t ht => sum_le_sum_of_subset_of_nonneg ?_ fun o _ _ => hPs o
    intro o ho
    have ho := (mem_filter.1 ho).2
    exact mem_filter.2 ⟨mem_univ _, ho.1, fun s hs ha => ho.2 ⟨s, hs.trans (mem_range.1 ht), ha⟩⟩
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have := h2.trans h
  refine this.trans (le_of_eq ?_)
  ring

/-- **Success sums** (13/64 and (7/64) K 2^-Lam). ev = P*(Ev), ea = P*(Ev,acc), pa = P(acc);
ball, ovr = P-masses of the ball and overrun events; del = chance of equal values; ws, w = win chances of the two attackers. -/
theorem success_sums (B K ev ea pa ball ovr del ws w : ℝ) (hB : 0 < B) (hK1 : 1 ≤ K) (hK : K ≤ 4 * B)
    (hev : 1 - 1/8 - 1/16 - 1/16 ≤ ev) (hb : K * (ev - ea) ≤ 2 * B * pa)
    (hball : ball * B ≤ 1/32) (hover : ovr * B ≤ 1/64) (hd0 : 0 ≤ del) (hdel : del * B ≤ 1/32)
    (hws : ea - B * ball - B * ovr - K * del ≤ ws) (hw : pa - ball - ovr - K * del ≤ w) :
    min (13/64) (7/64 * K / B) ≤ max ws w := by
  have h : 13/64 ≤ ws ∨ 7/64 * K / B ≤ w := by
    by_cases h : 3/8 ≤ ea
    · left; nlinarith [mul_le_mul_of_nonneg_right hK hd0]
    · right
      push Not at h
      rw [div_le_iff₀ hB]
      have h1 : K * (3/8) ≤ K * (ev - ea) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hw hB.le
      have h3 : K * (del * B) ≤ K * (1/32) := mul_le_mul_of_nonneg_left hdel (by linarith)
      nlinarith
  rcases h with h | h
  · exact (min_le_left _ _).trans (h.trans (le_max_left _ _))
  · exact (min_le_right _ _).trans (h.trans (le_max_right _ _))

/-- Accounting shape: s_i = P*(E_i, stop in time), split into pass (p_i, total <= adv) and
no pass (<= C_i (adv+del) by stopping_bound). -/
theorem stop_accounting_shape {I : Type*} [Fintype I] (s p C : I → ℝ) (adv del : ℝ)
    (h : ∀ i, s i - p i ≤ C i * (adv + del)) (hp : ∑ i, p i ≤ adv + del) :
    ∑ i, s i ≤ (adv + del) * (1 + ∑ i, C i) := by
  have := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [sum_sub_distrib, ← sum_mul] at this
  linarith

/-- **Closures** (Lemma 2, from its recurrence). p i = P(the closures make an (i+1)-th ask), f i = the mean number of
members left before it. Making more than (y+1)N/t + 2 asks has chance at most e^(-y). -/
theorem closure_tail (p f : ℕ → ℝ) (N t y : ℝ) (ht : 0 < t) (hN : 0 < N) (hy : 0 ≤ y) (anti : Antitone p)
    (p1 : p 0 ≤ 1) (f0 : ∀ i, 0 ≤ f i) (fN : ∀ i, f i ≤ N * p i) (drop : ∀ i, f (i+1) ≤ f i - t * p i)
    (n : ℕ) (hn : (y + 1) * N / t + 2 < n + 1) : p n ≤ Real.exp (-y) := by
  have decay : ∀ i, f i ≤ N * Real.exp (-(i * (t / N))) := by
    intro i
    induction i with
    | zero => simpa using (fN 0).trans (mul_le_of_le_one_right hN.le p1)
    | succ i ih =>
      have h1 : t / N * f i ≤ t * p i := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hN]; nlinarith [fN i]
      have h2 : (1 - t / N) * f i ≤ Real.exp (-(t / N)) * f i :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(t / N))]) (f0 i)
      have h3 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-(t / N))).le
      have h4 : Real.exp (-(((i + 1 : ℕ) : ℝ) * (t / N))) = Real.exp (-(t / N)) * Real.exp (-(i * (t / N))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [h4]; linarith [drop i]
  have sums : ∀ i M : ℕ, f (i + M) + M * (t * p (i + M)) ≤ f i := by
    intro i M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : t * p (i + (M + 1)) ≤ t * p (i + M) := mul_le_mul_of_nonneg_left (anti (by omega)) ht.le
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M : (0:ℝ) ≤ M)
      have h3 : f (i + (M + 1)) ≤ f (i + M) - t * p (i + M) := drop (i + M)
      push_cast; linarith
  set i := ⌈y * N / t⌉₊
  set M := ⌈N / t⌉₊
  have hi : y * N / t ≤ i := Nat.le_ceil _
  have hM : N / t ≤ M := Nat.le_ceil _
  have hi' : (i:ℝ) < y * N / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM' : (M:ℝ) < N / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hle : i + M ≤ n := by
    have e : (y + 1) * N / t = y * N / t + N / t := by ring
    have : ((i + M : ℕ) : ℝ) < (n + 1 : ℕ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  refine (anti hle).trans ?_
  have pn : 0 ≤ p (i + M) := nonneg_of_mul_nonneg_right ((f0 _).trans (fN _)) hN
  have h1 : N * p (i + M) ≤ M * (t * p (i + M)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).1 hM) pn
  have h2 : Real.exp (-(i * (t / N))) ≤ Real.exp (-y) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ ht] at hi
    rw [← mul_div_assoc, le_div_iff₀ hN]; exact hi
  have h3 := mul_le_mul_of_nonneg_left h2 hN.le
  exact le_of_mul_le_mul_left (by linarith [sums i M, decay i, f0 (i + M)]) hN
end OracleFloors.RetrySums
#print axioms OracleFloors.RetrySums.retry_sum
#print axioms OracleFloors.RetrySums.stopping_bound_general
#print axioms OracleFloors.RetrySums.stopping_bound
#print axioms OracleFloors.RetrySums.retry_pass_bound
#print axioms OracleFloors.RetrySums.success_sums
#print axioms OracleFloors.RetrySums.stop_accounting_shape
#print axioms OracleFloors.RetrySums.closure_tail
