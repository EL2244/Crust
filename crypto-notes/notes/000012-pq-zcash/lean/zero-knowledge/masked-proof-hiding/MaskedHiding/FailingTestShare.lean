import MaskedHiding.ThinSamples
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law

section search
variable {A : Type} (μ : Law A) (P : A → Prop)
theorem search_none : ∀ n, ((search μ P n).Pr fun o => o = none) = (1 - μ.Pr P) ^ n
  | 0 => by simp [search, Pr]
  | n + 1 => by
    have ih := search_none n
    rw [pow_succ', ← ih, ← Pr_not]
    simp only [search, Pr, E_bind]
    rw [← E_mul']
    refine E_congr _ fun a => ?_
    by_cases h : P a <;> simp [h]
theorem search_some (B : A → Prop) : ∀ n,
    μ.Pr P * ((search μ P n).Pr fun o => ∃ a, o = some a ∧ B a) ≤ μ.Pr fun a => P a ∧ B a
  | 0 => by simpa [search, Pr] using Pr_nonneg μ _
  | n + 1 => by
    have ih := search_some B n
    have e : ((search μ P (n + 1)).Pr fun o => ∃ a, o = some a ∧ B a) = (μ.Pr fun a => P a ∧ B a)
        + (1 - μ.Pr P) * (search μ P n).Pr fun o => ∃ a, o = some a ∧ B a := by
      rw [← Pr_not]
      simp only [search, Pr, E_bind]
      rw [← E_mul', ← E_add]
      refine E_congr _ fun a => ?_
      by_cases h : P a <;> simp [h]
    rw [e]
    nlinarith [Pr_le_one μ P]
theorem search_supp : ∀ n a, (search μ P n).w (some a) ≠ 0 → P a
  | 0, a, h => by cases supp_ret h
  | n + 1, a, h => by
    obtain ⟨b, -, hb⟩ := supp_bind h
    split_ifs at hb with c
    · cases supp_ret hb; exact c
    · exact search_supp n a hb
end search

theorem pow_small {p : ℝ} {n : ℕ} (h1 : p ≤ 1) (h : 255.9 ≤ n * p) : (1 - p) ^ n ≤ 1 / 2 ^ 369 := by
  have a : (1 - p) ^ n ≤ Real.exp (-p) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n
  refine a.trans ?_
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_log (x := 2) two_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
  refine Real.exp_le_exp.mpr ?_
  have := Real.log_two_lt_d9
  push_cast; linarith

theorem Pr_grind {A : Type} [Finite A] [Nonempty A] (κ : ℕ) (p : A → Prop) :
    ((unif ((Fin κ → Bool) × A)).Pr fun x => (x.1 = fun _ => false) ∧ p x.2)
      = (2 ^ κ : ℝ)⁻¹ * (unif A).Pr p := by
  have := Pr_eq (α := Fin κ → Bool) fun _ => false
  rw [show (Nat.card (Fin κ → Bool) : ℝ) = 2 ^ κ by simp] at this
  rw [Pr_prod, ← this]
  conv_rhs => rw [Pr, ← E_mul']
  refine E_congr _ fun g => ?_
  by_cases h : g = fun _ => false <;> simp [h, Pr]

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Finite F] [Finite K] [Algebra (ZMod 2) K]

theorem sdim_le {n : ℕ} (r : Fin n → K) : sdim r ≤ 2 ^ n := by
  have : sdim r ≤ Fintype.card (Fin n → Bool) := finrank_range_le_card _
  simpa using this

theorem sdim_step (hK : Nat.card K = 2 ^ 128) {n : ℕ} (hn : n ≤ 5) (r : Fin n → K) (hr : sdim r = 2 ^ n) :
    ((unif K).Pr fun y => sdim (Fin.cons y r : Fin (n + 1) → K) ≠ 2 ^ (n + 1)) ≤ 1 / 2 ^ 64 := by
  refine (Pr_le _ fun y hy => ?_).trans ((sA hK (2 ^ n) _ hr.ge).trans ?_)
  · have := sdim_le (Fin.cons y r : Fin (n + 1) → K)
    rw [← eqSpan_cons]; unfold sdim at *; omega
  · interval_cases n <;> norm_num

theorem sdim_two (hK : Nat.card K = 2 ^ 128) {n : ℕ} (hn : n ≤ 4) (r : Fin n → K) (hr : sdim r = 2 ^ n) :
    ((unif (Ans K)).Pr fun c => sdim (Fin.cons (c 1) (Fin.cons (c 0) r) : Fin (n + 2) → K) ≠ 2 ^ (n + 2))
      ≤ 1 / 2 ^ 63 := by
  rw [Pr_two 0 1 (by decide) fun p => sdim (Fin.cons p.2 (Fin.cons p.1 r) : Fin (n + 2) → K) ≠ 2 ^ (n + 2),
    Pr_prod]
  refine (E_le_bad _ (bad := fun y => sdim (Fin.cons y r : Fin (n + 1) → K) ≠ 2 ^ (n + 1)) (x := 1 / 2 ^ 64)
    (by positivity) (fun _ => Pr_le_one _ _) fun y hy => ?_).trans
    ((add_le_add (sdim_step hK (by omega) r hr) le_rfl).trans (by norm_num))
  exact sdim_step hK (n := n + 1) (by omega) (Fin.cons y r) (not_not.mp hy)

theorem sdim_nil (r : Fin 0 → K) : sdim r = 2 ^ 0 := by
  refine le_antisymm (sdim_le r) (Nat.pos_of_ne_zero fun h => ?_)
  have h0 : eqSpan (ZMod 2) r = ⊥ := Submodule.finrank_eq_zero.mp h
  have : eqv r (fun _ => false) ∈ eqSpan (ZMod 2) r := Submodule.subset_span ⟨_, rfl⟩
  simp [h0, eqv] at this

omit [Finite K] [Algebra (ZMod 2) K] in
theorem eqv_ne {n : ℕ} (r : Fin n → K) (h : ∀ j, ¬ InL (r j)) (b) : eqv r b ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ e => h j (by
    split_ifs at e
    · simp [InL, e]
    · simp [InL, ← sub_eq_zero.mp e])

namespace Leaf
variable (P : Leaf F K)

omit [Finite F] [Finite K] in
theorem Test_congr {j : ℕ} {s s' : ℕ → Ans K} (h : ∀ l < j, s l = s' l) (c : Ans K) (t : P.Test j s c) :
    P.Test j s' c := by
  have c0 : 17 ≤ j → P.w0 s = P.w0 s' := fun e => by
    funext c a b d e f; simp (disch := omega) only [w0, ρ, eqI, r5, h]
  have c1 : 18 ≤ j → P.w1 s = P.w1 s' := fun e => by
    funext c a b d e; simp (disch := omega) only [w1, c0, h]
  have c2 : 19 ≤ j → P.w2 s = P.w2 s' := fun e => by
    funext c a b d; simp (disch := omega) only [w2, c1, h]
  have c3 : 20 ≤ j → P.w3 s = P.w3 s' := fun e => by
    funext c a b; simp (disch := omega) only [w3, c2, h]
  have c4 : 21 ≤ j → P.w4 s = P.w4 s' := fun e => by
    funext c a; simp (disch := omega) only [w4, c3, h]
  have c5 : 22 ≤ j → P.w5 s = P.w5 s' := fun e => by
    funext c; simp (disch := omega) only [w5, c4, h]
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := t
  refine ⟨t0, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e => ?_, fun e => ?_, fun e => ?_⟩
  all_goals subst e
  · simpa (disch := omega) only [h] using t1 rfl
  · simpa (disch := omega) only [h] using t2 rfl
  · simpa (disch := omega) only [r5, h] using t3 rfl
  · simpa (disch := omega) only [r5, h] using t4 rfl
  · simpa (disch := omega) only [c0] using t5 rfl
  · simpa (disch := omega) only [c1] using t6 rfl
  · simpa (disch := omega) only [c2] using t7 rfl
  · simpa (disch := omega) only [c3] using t8 rfl
  · simpa (disch := omega) only [c4, h] using t9 rfl
  · simpa (disch := omega) only [c5] using t10 rfl

omit [Finite F] [Finite K] in
theorem Ok_congr {i : ℕ} {h h' : ℕ → Ans K} (e : ∀ l < i, h l = h' l) (c : Ans K) (t : P.Ok i h c) :
    P.Ok i h' c := ⟨t.1, fun j hj => P.Test_congr (fun l hl => e _ (by omega)) c (t.2 j hj)⟩

omit [Finite F] [Finite K] in
theorem Passing.step {n : ℕ} {h : ℕ → Ans K} (p : P.Passing n h) {c : Ans K} (t : P.Ok n h c) :
    P.Passing (n + 1) (Function.update h n c) := fun i hi => by
  refine P.Ok_congr (h := h) (fun l hl => (Function.update_of_ne (by omega) _ _).symm) _ ?_
  by_cases e : i = n
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact p i (by omega)

omit [Finite K] [Algebra (ZMod 2) K] in
theorem eqI_eq (s : ℕ → Ans K) (c : Fin 6 → Bool) (u : Fin 2) : eqI s c u =
    eqv ![s 5 1, s 5 0, s 4 1, s 4 0, s 3 1] (fun _ => false) * eqv (Fin.cons (s 3 0) (r5 s)) c
      * eqv ![s 0 0] ![decide (u = 1)] := by
  simp only [eqI, eqv_append, Fin.append_left, Fin.append_right]

omit [Finite K] [Algebra (ZMod 2) K] in
theorem eqI_ne {s : ℕ → Ans K} (o : ∀ l < 6, ∀ m, ¬ InL (s l m)) :
    eqv ![s 5 1, s 5 0, s 4 1, s 4 0, s 3 1] (fun _ => false) ≠ 0 ∧
    (∀ c, eqv (Fin.cons (s 3 0) (r5 s) : Fin 6 → K) c ≠ 0) ∧ ∀ b, eqv ![s 0 0] b ≠ 0 := by
  refine ⟨eqv_ne _ (fun j => ?_) _, eqv_ne _ fun j => ?_, eqv_ne _ fun j => ?_⟩
  all_goals fin_cases j <;> exact o _ (by norm_num) _

/-- failing share of the tests, at every step allowed by hj -/
theorem test_share (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {j : ℕ} (hj : j ≠ 16)
    {s : ℕ → Ans K} (o : ∀ l < j, ∀ m, ¬ InL (s l m)) (t : ∀ l < j, P.Test l s (s l)) :
    ((unif (Ans K)).Pr fun c => ¬ P.Test j s c) ≤ 1.001 / 2 ^ 16 := by
  have q4 : 4 * (Nat.card K : ℝ)⁻¹ ≤ 1.001 / 2 ^ 16 := by rw [hK]; norm_num
  by_cases h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22
  swap
  · refine (Pr_false _ fun c hc => hc ?_).le.trans (by positivity)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; omega)
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Pr_le _ (q := fun c => sdim ![c 1] ≠ 2) fun c hc e => hc (by simp [Test, e])).trans ?_
    rw [Pr_coord 1 fun y : K => sdim ![y] ≠ 2]
    exact (sdim_step hK (n := 0) (by norm_num) _ (sdim_nil _)).trans (by norm_num)
  · refine (Pr_le _ (q := fun c => sdim ![c 1, c 0, s 0 1] ≠ 8) fun c hc e => hc (by simp [Test, e])).trans ?_
    exact (sdim_two hK (n := 1) (by norm_num) _ ((t 0 (by norm_num)).1 rfl)).trans (by norm_num)
  · refine (Pr_le _ (q := fun c => sdim ![c 1, c 0, s 1 1, s 1 0, s 0 1] ≠ 32)
      fun c hc e => hc (by simp [Test, e])).trans ?_
    exact (sdim_two hK (n := 3) (by norm_num) _ ((t 1 (by norm_num)).2.1 rfl)).trans (by norm_num)
  · have r : sdim (r5 s) = 32 := (t 2 (by norm_num)).2.2.1 rfl
    have a := (Pr_coord (0 : Fin 8) _).le.trans (sdim_step hK (n := 5) le_rfl _ r)
    have b := Pr_ex (unif (Ans K)) (fun (l : Fin 6) c => ¬ P.N2 (Fin.cons (c 0) (r5 s)) (c l.succ.succ))
      fun l => (Pr_two 0 l.succ.succ (Fin.succ_ne_zero _).symm
        fun p => ¬ P.N2 (Fin.cons p.1 (r5 s)) p.2).le.trans (P.sample_fail hK _ r)
    refine (Pr_le_or _ (fun c hc => ?_) a b).trans (by rw [Nat.card_fin]; norm_num)
    by_contra e
    simp only [not_or, not_not, not_exists] at e
    exact hc (by simp [Test, e.1, e.2])
  · refine (Pr_le _ (q := fun c => P.w0 s c 0 0 0 0 0 = 0) fun c hc => by simpa [Test] using hc).trans ?_
    simp only [w0]
    refine (sigma_zero (fun i₀ i₁ => (P.ρ s 0 0 0 0 * eqI s (fun _ => false) 0) ^ 2 ^ ((i₀ : ℕ) + 4 * i₁))
      (pow_ne_zero _ ?_)).trans (by rw [hK]; norm_num)
    obtain ⟨a, b, c⟩ := eqI_ne fun l hl => o l (by omega)
    have l := fun m hm d i hi => P.lag_ne hF (m := m) hm d (o i hi 0)
    rw [eqI_eq]; unfold ρ
    simp (disch := norm_num) only [ne_eq, mul_eq_zero, a, b, c, l, or_self, not_false_eq_true]
  · have t' : P.w0 s (s 17) 0 0 0 0 0 ≠ 0 := (t 17 (by norm_num)).2.2.2.2.2.1 rfl
    have b : ((unif (Ans K)).Pr fun c => P.w1 s (c 0) 0 0 0 0 = 0) ≤ 4 * (Nat.card K : ℝ)⁻¹ := by
      have := P.fold_zero (m := 5) (by norm_num) 18 (fun d => P.w0 s (s 17) d 0 0 0 0) 0 t' (fun x => P.w1 s x 0 0 0 0)
        fun _ => by simp only [w1]
      simpa only using this
    exact (Pr_le _ fun c hc => by simpa [Test] using hc).trans (b.trans q4)
  · have t' : P.w1 s (s 18 0) 0 0 0 0 ≠ 0 := (t 18 (by norm_num)).2.2.2.2.2.2.1 rfl
    have b : ((unif (Ans K)).Pr fun c => P.w2 s (c 0) 0 0 0 = 0) ≤ 4 * (Nat.card K : ℝ)⁻¹ := by
      have := P.fold_zero (m := 4) (by norm_num) 19 (fun d => P.w1 s (s 18 0) d 0 0 0) 0 t' (fun x => P.w2 s x 0 0 0)
        fun _ => by simp only [w2]
      simpa only using this
    exact (Pr_le _ fun c hc => by simpa [Test] using hc).trans (b.trans q4)
  · have t' : P.w2 s (s 19 0) 0 0 0 ≠ 0 := (t 19 (by norm_num)).2.2.2.2.2.2.2.1 rfl
    have b : ((unif (Ans K)).Pr fun c => P.w3 s (c 0) 0 0 = 0) ≤ 4 * (Nat.card K : ℝ)⁻¹ := by
      have := P.fold_zero (m := 4) (by norm_num) 20 (fun d => P.w2 s (s 19 0) d 0 0) 0 t' (fun x => P.w3 s x 0 0)
        fun _ => by simp only [w3]
      simpa only using this
    exact (Pr_le _ fun c hc => by simpa [Test] using hc).trans (b.trans q4)
  · have t' : P.w3 s (s 20 0) 0 0 ≠ 0 := (t 20 (by norm_num)).2.2.2.2.2.2.2.2.1 rfl
    have b : ((unif (Ans K)).Pr fun c => P.w4 s (c 0) 0 = 0) ≤ 4 * (Nat.card K : ℝ)⁻¹ := by
      have := P.fold_zero (m := 4) (by norm_num) 21 (fun d => P.w3 s (s 20 0) d 0) 0 t' (fun x => P.w4 s x 0)
        fun _ => by simp only [w4]
      simpa only using this
    have a := (Pr_coord (0 : Fin 8) _).le.trans (P.check_fail_bound hF hK (o 20 (by norm_num) 0))
    refine (Pr_le_or _ (fun c hc => ?_) a b).trans (by rw [hK]; norm_num)
    by_contra e
    rw [not_or, not_not] at e
    exact hc (by simp [Test, e.1, e.2])
  · have t' : P.w4 s (s 21 0) 0 ≠ 0 := ((t 21 (by norm_num)).2.2.2.2.2.2.2.2.2.1 rfl).2
    have b : ((unif (Ans K)).Pr fun c => P.w5 s (c 0) = 0) ≤ 4 * (Nat.card K : ℝ)⁻¹ := by
      have := P.fold_zero (m := 2) (by norm_num) 22 (fun d => P.w4 s (s 21 0) d) 0 t' (fun x => P.w5 s x)
        fun _ => by simp only [w5]
      simpa only using this
    exact (Pr_le _ fun c hc => by simpa [Test] using hc).trans (b.trans q4)

theorem share (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {i : ℕ} (hi : i ≠ P.q + 16)
    {h : ℕ → Ans K} (p : P.Passing i h) : ((unif (Ans K)).Pr fun c => ¬ P.Ok i h c) < 1 / 2 ^ 15 := by
  by_cases c : i < P.q
  · refine ((Pr_le _ fun a ha => ?_).trans (Pr_out hK)).trans_lt (by norm_num)
    by_contra e; exact ha ⟨not_exists.mp e, fun j hj => by omega⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp c)
    refine (Pr_le_or _ (fun a ha => ?_) (Pr_out hK) (P.test_share hF hK (j := j) (s := fun j => h (P.q + j))
      (by omega) (fun l hl => (p _ (by omega)).1) fun l hl => (p _ (by omega)).2 l rfl)).trans_lt (by norm_num)
    by_contra e
    rw [not_or, not_not, not_exists] at e
    exact ha ⟨e.1, fun j' hj => by rw [show j' = j by omega]; exact e.2⟩
end Leaf
end MaskedHiding
