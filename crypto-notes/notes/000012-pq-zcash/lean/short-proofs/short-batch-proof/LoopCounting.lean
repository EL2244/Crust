import Mathlib
/-! The two counts of the wallet fork: the progress loop and the collection of distinct values. Model: a process with
state s, finite answer set W, an answer law p s that may depend on the state, and a stopping predicate. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset
namespace SamplingProcesses
variable {σ W : Type*} [Fintype W]

structure Proc (σ W : Type*) [Fintype W] where
  p : σ → W → ℝ
  step : σ → W → σ
  stop : σ → Prop
  nonneg : ∀ s w, 0 ≤ p s w
  total : ∀ s, ∑ w, p s w = 1

open Classical in
/-- E[ cost * (number of draws) + g(final state) ] for the process cut after N draws. -/
noncomputable def Proc.val (P : Proc σ W) (cost : ℝ) (g : σ → ℝ) : ℕ → σ → ℝ
  | 0, s => g s
  | N+1, s => if P.stop s then g s else cost + ∑ w, P.p s w * P.val cost g N (P.step s w)

open Classical in
/-- indicator -/
noncomputable def ind (q : Prop) : ℝ := if q then 1 else 0
lemma ind_nonneg (q : Prop) : 0 ≤ ind q := by unfold ind; split_ifs <;> norm_num
lemma ind_le (q : Prop) : ind q ≤ 1 := by unfold ind; split_ifs <;> norm_num

/-- probability that the state reached (at the stop or after N draws) satisfies E. -/
noncomputable def Proc.pr (P : Proc σ W) (E : σ → Prop) := P.val 0 (fun s => ind (E s))
/-- expected number of draws, cut at N. -/
noncomputable def Proc.draws (P : Proc σ W) := P.val 1 (fun _ => 0)

open Classical in
/-- final state on an answer sequence (answers after the stop are ignored). -/
noncomputable def Proc.run (P : Proc σ W) : (N : ℕ) → σ → (Fin N → W) → σ
  | 0, s, _ => s
  | N+1, s, ω => if P.stop s then s else P.run N (P.step s (ω 0)) (Fin.tail ω)

lemma sum_prod_one (q : W → ℝ) (h : ∑ w, q w = 1) (N : ℕ) :
    ∑ ω : Fin N → W, ∏ i, q (ω i) = 1 := by
  classical
  have := Finset.prod_univ_sum (fun _ : Fin N => (univ : Finset W)) (fun _ w => q w)
  simp only [h, prod_const_one, Fintype.piFinset_univ] at this
  exact this.symm

/-- For iid answers the recursion is the product-measure expectation over answer sequences. -/
theorem val_iid (P : Proc σ W) (q : W → ℝ) (hq : ∀ s, P.p s = q) (g : σ → ℝ) (N : ℕ) (s : σ) :
    P.val 0 g N s = ∑ ω : Fin N → W, (∏ i, q (ω i)) * g (P.run N s ω) := by
  have h1 : ∑ w, q w = 1 := by rw [← hq s]; exact P.total s
  induction N generalizing s with
  | zero => simp [Proc.val, Proc.run]
  | succ N ih =>
    by_cases hs : P.stop s
    · simp only [Proc.val, Proc.run, if_pos hs]
      rw [← sum_mul, sum_prod_one q h1, one_mul]
    · simp only [Proc.val, Proc.run, if_neg hs, zero_add, ih, hq]
      rw [← (Fin.consEquiv (fun _ : Fin (N+1) => W)).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl; intro w _
      rw [mul_sum]
      apply sum_congr rfl; intro ω _
      simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

/-- supermartingale bound with a time-dependent potential and an invariant. -/
lemma val_le (P : Proc σ W) (cost : ℝ) (g : σ → ℝ) (I : σ → Prop) (φ : ℕ → σ → ℝ)
    (hI : ∀ s w, I s → ¬ P.stop s → I (P.step s w))
    (h0 : ∀ s, I s → g s ≤ φ 0 s) (hs : ∀ N s, I s → P.stop s → g s ≤ φ N s)
    (hp : ∀ N s, I s → ¬ P.stop s → cost + ∑ w, P.p s w * φ N (P.step s w) ≤ φ (N+1) s) :
    ∀ N s, I s → P.val cost g N s ≤ φ N s := by
  intro N
  induction N with
  | zero => exact h0
  | succ N ih =>
    intro s hi
    by_cases h : P.stop s
    · simp only [Proc.val, if_pos h]; exact hs _ s hi h
    · simp only [Proc.val, if_neg h]
      refine le_trans ?_ (hp N s hi h)
      gcongr with w
      · exact P.nonneg s w
      · exact ih _ (hI s w hi h)

lemma val_const (P : Proc σ W) (c : ℝ) (N : ℕ) (s : σ) : P.val 0 (fun _ => c) N s = c := by
  induction N generalizing s with
  | zero => simp [Proc.val]
  | succ N ih => simp [Proc.val, ih, ← sum_mul, P.total]

/-- Markov: N * Pr[still running after N draws] ≤ E draws. -/
lemma markov (P : Proc σ W) (N : ℕ) (s : σ) :
    N * P.pr (fun s => ¬ P.stop s) N s ≤ P.draws N s := by
  have h1 : ∀ N s, P.pr (fun s => ¬ P.stop s) N s ≤ 1 := fun N s =>
    val_le P 0 _ (fun _ => True) (fun _ _ => 1) (by simp) (fun _ _ => ind_le _)
      (fun _ _ _ _ => ind_le _) (fun _ s _ _ => by simp [P.total]) N s trivial
  unfold Proc.pr Proc.draws at *
  induction N generalizing s with
  | zero => simp [Proc.val]
  | succ N ih =>
    by_cases h : P.stop s
    · simp [Proc.val, h, ind]
    · simp only [Proc.val, if_neg h, zero_add]
      have : (1:ℝ) = ∑ w, P.p s w * 1 := by simp [P.total]
      rw [mul_sum]
      nth_rewrite 1 [this]
      rw [← sum_add_distrib]
      apply sum_le_sum; intro w _
      have := mul_le_mul_of_nonneg_left (ih (P.step s w)) (P.nonneg s w)
      have := mul_le_mul_of_nonneg_left (h1 N (P.step s w)) (P.nonneg s w)
      push_cast; nlinarith

/-! ### Progress processes -/
/-- a counts additions; at most A additions while running; each draw stops or adds w.p. ≥ π. -/
structure Progress (P : Proc σ W) (a : σ → ℕ) (A : ℕ) (π : ℝ) : Prop where
  mono : ∀ s w, ¬ P.stop s → a s ≤ a (P.step s w)
  cap : ∀ s, ¬ P.stop s → a s ≤ A
  prog : ∀ s, ¬ P.stop s → π ≤ ∑ w, P.p s w * ind (P.stop (P.step s w) ∨ a s < a (P.step s w))

theorem prog_draws {P : Proc σ W} {a A π} (h : Progress P a A π) (hπ : 0 < π) (N : ℕ) (s : σ) :
    P.draws N s ≤ ind (¬ P.stop s) * ((A:ℝ) + 1 - a s) / π := by
  have hn : ∀ s, 0 ≤ ind (¬ P.stop s) * ((A:ℝ) + 1 - a s) / π := by
    intro s
    by_cases hs : P.stop s
    · simp [ind, hs]
    · have : (a s : ℝ) ≤ A := by exact_mod_cast h.cap s hs
      simp only [ind, hs, not_false_iff, if_true]; apply div_nonneg <;> linarith
  refine val_le P 1 _ (fun _ => True) (fun _ s => ind (¬ P.stop s) * ((A:ℝ) + 1 - a s) / π)
    (by simp) (fun s _ => hn s) (fun _ s _ _ => hn s) ?_ N s trivial
  intro _ s _ hs
  have hc : (a s : ℝ) ≤ A := by exact_mod_cast h.cap s hs
  have key : ∀ w, ind (¬ P.stop (P.step s w)) * ((A:ℝ) + 1 - a (P.step s w)) ≤
      ((A:ℝ) + 1 - a s) - ind (P.stop (P.step s w) ∨ a s < a (P.step s w)) := by
    intro w
    have hm : (a s : ℝ) ≤ a (P.step s w) := by exact_mod_cast h.mono s w hs
    by_cases h1 : P.stop (P.step s w)
    · simp [ind, h1]; linarith
    · by_cases h2 : a s < a (P.step s w)
      · have : (a s : ℝ) + 1 ≤ a (P.step s w) := by exact_mod_cast h2
        simp [ind, h1, h2]; linarith
      · simp [ind, h1, h2]; linarith
  have h3 : ∑ w, P.p s w * (ind (¬ P.stop (P.step s w)) * ((A:ℝ) + 1 - a (P.step s w)))
      ≤ ((A:ℝ) + 1 - a s) - π := by
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (key w) (P.nonneg s w)).trans ?_
    have := h.prog s hs
    simp only [mul_sub (P.p s _) (_ - _), sum_sub_distrib, ← sum_mul, P.total]
    linarith
  simp only [← mul_div_assoc, ← sum_div]
  rw [add_comm (1:ℝ) _, div_add' _ _ _ hπ.ne']
  apply div_le_div_of_nonneg_right _ hπ.le
  simp only [ind, hs, not_false_iff, if_true] at h3 ⊢
  linarith

theorem prog_exp {P : Proc σ W} {a A π} (h : Progress P a A π) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hπ : π ≤ 1) (N : ℕ) (s : σ) :
    P.pr (fun s => ¬ P.stop s) N s ≤ (1 - π * (1 - θ)) ^ N * (ind (¬ P.stop s) * θ ^ a s) / θ ^ A := by
  have hρ : 0 ≤ 1 - π * (1 - θ) := by nlinarith
  refine val_le P 0 _ (fun _ => True)
    (fun N s => (1 - π * (1 - θ)) ^ N * (ind (¬ P.stop s) * θ ^ a s) / θ ^ A)
    (by simp) ?_ (fun _ s _ hs => by simp [ind, hs]) ?_ N s trivial
  · intro s _
    by_cases hs : P.stop s
    · simp [ind, hs]
    · simp only [ind, hs, not_false_iff, if_true, pow_zero, one_mul]
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one h0.le h1 (h.cap s hs)
  intro N s _ hs
  have key : ∀ w, ind (¬ P.stop (P.step s w)) * θ ^ a (P.step s w) ≤
      θ ^ a s - ind (P.stop (P.step s w) ∨ a s < a (P.step s w)) * ((1 - θ) * θ ^ a s) := by
    intro w
    have hp : 0 < θ ^ a s := by positivity
    by_cases h3 : P.stop (P.step s w)
    · simp [ind, h3]; nlinarith
    · by_cases h2 : a s < a (P.step s w)
      · have := pow_le_pow_of_le_one h0.le h1 (Nat.succ_le_of_lt h2)
        rw [pow_succ] at this
        simp [ind, h3, h2]; nlinarith
      · simp [ind, h3, h2]; exact pow_le_pow_of_le_one h0.le h1 (h.mono s w hs)
  have h3 : ∑ w, P.p s w * (ind (¬ P.stop (P.step s w)) * θ ^ a (P.step s w))
      ≤ (1 - π * (1 - θ)) * θ ^ a s := by
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (key w) (P.nonneg s w)).trans ?_
    have h4 := mul_le_mul_of_nonneg_right (h.prog s hs)
      (mul_nonneg (sub_nonneg.2 h1) (pow_pos h0 (a s)).le)
    generalize (1 - θ) = η at *
    simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, P.total] at h4 ⊢
    nlinarith
  simp only [← mul_div_assoc, ← sum_div, zero_add, mul_left_comm (P.p s _), ← mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := mul_le_mul_of_nonneg_left h3 (pow_nonneg hρ N)
  simp only [mul_left_comm (P.p s _)] at this
  refine this.trans (le_of_eq ?_)
  simp [ind, hs, pow_succ, mul_assoc]

/-- **Progress, long loop.** No-progress ≤ 5/8 per iteration (adaptive), at most A additions,
M = 6(A+1) iterations: failure ≤ e^(-M/12). -/
theorem progress_long_loop {P : Proc σ W} {a A} (h : Progress P a A (1 - (1/8+1/4+1/8+1/8))) (s : σ) :
    P.pr (fun s => ¬ P.stop s) (6*(A+1)) s ≤ Real.exp (-((6*(A+1) : ℕ) : ℝ) / 12) := by
  refine (prog_exp h (θ := 1/3) (by norm_num) (by norm_num) (by norm_num) _ s).trans ?_
  have h1 : ind (¬ P.stop s) * (1/3:ℝ) ^ a s ≤ 1 :=
    mul_le_one₀ (ind_le _) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have h2 : (2187/4096 : ℝ) ≤ Real.exp (-1/2) := by
    have h := Real.add_one_le_exp (-1/4)
    have : Real.exp (-1/2) = Real.exp (-1/4) * Real.exp (-1/4) := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have h3 : Real.exp (-((6*(A+1) : ℕ) : ℝ) / 12) = Real.exp (-1/2) ^ (A+1) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h2 (A+1))
  rw [div_le_iff₀ (by positivity), pow_mul]
  refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
  rw [pow_succ, pow_succ (2187/4096:ℝ), mul_right_comm (_ ^ A), ← mul_pow]
  norm_num
  try positivity

/-- **Progress, wide case (adaptive form).** Each draw adds w.p. ≥ 1/8, stop at K+1 values:
16(K+1) draws stop w.p. ≥ 1/2. -/
theorem progress_wide_adaptive {P : Proc σ W} {a K} (h : Progress P a K (1/8)) (s : σ) :
    P.pr (fun s => ¬ P.stop s) (16*(K+1)) s ≤ 1/2 := by
  have h1 := (markov P (16*(K+1)) s).trans (prog_draws h (by norm_num) _ s)
  have h2 : ind (¬ P.stop s) * ((K:ℝ) + 1 - a s) ≤ K + 1 := by
    unfold ind; split_ifs
    · simp; positivity
    · simp
  have h3 : (0:ℝ) < K + 1 := by positivity
  push_cast at h1
  nlinarith

/-! ### Collecting values (iid continuations; none = continuation returns nothing) -/
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Law (q : Option V → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ q w
  total : ∑ w, q w = 1

/-- L is a set of heaviest values. -/
def Heaviest (q : Option V → ℝ) (L : Finset V) : Prop := ∀ v ∈ L, ∀ u ∉ L, q (some u) ≤ q (some v)

/-- mass of the returned values outside S -/
def out (q : Option V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ Sᶜ, q (some v)

/-- any ≤ K values leave at least the unlisted mass. -/
lemma out_ge {q : Option V → ℝ} (hq : Law q) {L S : Finset V} (hL : Heaviest q L) (h : #S ≤ #L) :
    out q L ≤ out q S := by
  have e : ∀ A B : Finset V, out q A = ∑ v ∈ B \ A, q (some v) + ∑ v ∈ (A ∪ B)ᶜ, q (some v) := by
    intro A B
    rw [← sum_union]
    · apply sum_congr _ (fun _ _ => rfl); ext x; simp; tauto
    · rw [disjoint_left]; intro x; simp; tauto
  rw [e L S, e S L, union_comm]
  have hc : #(S \ L) ≤ #(L \ S) := by
    have := card_sdiff_add_card_inter S L
    have := card_sdiff_add_card_inter L S
    rw [inter_comm] at this; omega
  suffices ∑ v ∈ S \ L, q (some v) ≤ ∑ v ∈ L \ S, q (some v) by linarith
  rcases (L \ S).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty, Nat.le_zero, card_eq_zero] at hc; rw [h0, hc]
  obtain ⟨m, hm, hmin⟩ := exists_min_image (L \ S) (fun v => q (some v)) h0
  have h1 := sum_le_card_nsmul (S \ L) (fun v => q (some v)) (q (some m))
    (fun x hx => hL m (mem_sdiff.1 hm).1 x (mem_sdiff.1 hx).2)
  have h2 := card_nsmul_le_sum (L \ S) (fun v => q (some v)) (q (some m)) hmin
  rw [nsmul_eq_mul] at h1 h2
  have : (#(S \ L) : ℝ) ≤ #(L \ S) := by exact_mod_cast hc
  nlinarith [hq.nonneg (some m)]

/-- plain collection until K+1 values are held. -/
def collect {q : Option V → ℝ} (hq : Law q) (K : ℕ) : Proc (Finset V) (Option V) where
  p _ := q
  step s w := match w with
    | none => s
    | some v => insert v s
  stop s := K + 1 ≤ #s
  nonneg _ := hq.nonneg
  total _ := hq.total

lemma out_le {q : Option V → ℝ} (hq : Law q) (S : Finset V) (E : Option V → Prop)
    (h : ∀ v ∉ S, E (some v)) : out q S ≤ ∑ w, q w * ind (E w) := by
  rw [Fintype.sum_option, ← sum_add_sum_compl S]
  have h1 := mul_nonneg (hq.nonneg none) (ind_nonneg (E none))
  have h2 : 0 ≤ ∑ v ∈ S, q (some v) * ind (E (some v)) :=
    sum_nonneg fun v _ => mul_nonneg (hq.nonneg _) (ind_nonneg _)
  have h3 : out q S = ∑ v ∈ Sᶜ, q (some v) * ind (E (some v)) :=
    sum_congr rfl fun v hv => by simp [ind, h v (mem_compl.1 hv)]
  linarith

/-- **Wide case.** q = law of a useful sample, L the K heaviest values, mass outside
≥ 1/8: 16(K+1) samples hold K+1 distinct values except w.p. ≤ 1/2. -/
theorem progress_wide {q : Option V → ℝ} (hq : Law q) {K} {L : Finset V} (hL : Heaviest q L)
    (hK : #L = K) (hw : 1/8 ≤ out q L) :
    (collect hq K).pr (fun S => ¬ K + 1 ≤ #S) (16*(K+1)) ∅ ≤ 1/2 := by
  refine progress_wide_adaptive (P := collect hq K) (a := card) ⟨?_, ?_, ?_⟩ ∅
  · rintro s (_|v) _
    · exact le_rfl
    · exact card_le_card (subset_insert _ _)
  · intro s hs; simp only [collect] at hs; omega
  · intro s hs
    simp only [collect] at hs
    refine hw.trans ((out_ge hq hL (S := s) (by omega)).trans (out_le hq s _ ?_))
    intro v hv; right; simp [collect, card_insert_of_notMem hv]

/-! ### Instances, and processes that lose -/
/-- Each draw adds an entry with probability π and otherwise does nothing; the loop stops above A entries. -/
noncomputable def counter (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) (A : ℕ) : Proc ℕ Bool where
  p _ b := if b then π else 1 - π
  step n b := if b then n + 1 else n
  stop n := A < n
  nonneg _ b := by cases b <;> simp <;> linarith
  total _ := by simp

/-- The hypothesis of progress_long_loop holds, with equality in the rate, for every cap A. -/
theorem counter_progress (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) (A : ℕ) : Progress (counter π h0 h1 A) id A π where
  mono s w _ := by cases w <;> simp [counter]
  cap s hs := by simpa [counter] using hs
  prog s hs := by
    have : ¬ A < s := hs
    simp [counter, ind, this]

/-- A loop that never makes progress survives any number of draws with probability 1. -/
theorem counter_stuck (A N : ℕ) :
    (counter 0 le_rfl zero_le_one A).pr (fun s => ¬ (counter 0 le_rfl zero_le_one A).stop s) N 0 = 1 := by
  unfold Proc.pr
  induction N with
  | zero => simp [Proc.val, ind, counter]
  | succ N ih =>
    have h : ¬ (counter 0 le_rfl zero_le_one A).stop 0 := by simp [counter]
    rw [Proc.val, if_neg h, Fintype.sum_bool]
    have e : (counter 0 le_rfl zero_le_one A).step 0 false = 0 := rfl
    rw [e, ih]; simp [counter]

/-- The uniform law on 2K+2 values is wide for every K: it meets the hypotheses of progress_wide. -/
theorem uniform_wide (K : ℕ) :
    let q : Option (Fin (2*K+2)) → ℝ := fun w => if w = none then 0 else 1 / (2*K+2)
    Law q ∧ ∃ L, Heaviest q L ∧ #L = K ∧ 1/8 ≤ out q L := by
  intro q
  have hp : (0:ℝ) < 2*K+2 := by positivity
  obtain ⟨L, -, hL⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*K+2)))) (n := K) (by simp; omega)
  refine ⟨⟨fun w => by simp only [q]; split_ifs <;> positivity, ?_⟩, L, fun v _ u _ => by simp [q], hL, ?_⟩
  · simp [q, Fintype.sum_option]; field_simp
  · have : out q L = ((K:ℝ) + 2) / (2*K+2) := by
      simp only [out, q, reduceCtorEq, if_false, sum_const, card_compl, hL, Fintype.card_fin, nsmul_eq_mul]
      rw [show 2*K+2-K = K+2 by omega]; push_cast; ring
    rw [this, le_div_iff₀ hp]; nlinarith [Nat.cast_nonneg (α := ℝ) K]

/-- With at most K values, collection fails with probability 1 after any number of draws. -/
theorem collect_narrow {q : Option V → ℝ} (hq : Law q) {K} (hK : Fintype.card V ≤ K) (N : ℕ) :
    (collect hq K).pr (fun S => ¬ K + 1 ≤ #S) N ∅ = 1 := by
  have : (fun S : Finset V => ind (¬ K + 1 ≤ #S)) = fun _ => 1 := funext fun S => by
    have := card_le_univ S
    simp only [ind]; rw [if_pos (by omega)]
  rw [Proc.pr, this, val_const]

#print axioms val_iid
#print axioms progress_long_loop
#print axioms progress_wide_adaptive
#print axioms progress_wide
#print axioms counter_progress
#print axioms counter_stuck
#print axioms uniform_wide
#print axioms collect_narrow
end SamplingProcesses
