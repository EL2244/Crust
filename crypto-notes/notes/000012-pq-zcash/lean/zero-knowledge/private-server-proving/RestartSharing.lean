import Mathlib
open Finset

/-! Restart lemma, ideal 1/2-leaky boxes. k = m+1 shares, m sessions per sharing. -/
namespace Restart

/-- Index of the first leak among m sessions; last = no leak. -/
def first : (m : ℕ) → (Fin m → Bool) → Fin (m + 1)
  | 0, _ => 0
  | m + 1, B => if B 0 then 0 else (first m (Fin.tail B)).succ

theorem first_clean : ∀ (m : ℕ) (B : Fin m → Bool) (i : Fin m), i.val < (first m B).val → B i = false
  | 0, _, i, _ => i.elim0
  | m + 1, B, i, h => by
    unfold first at h
    by_cases h0 : B 0 = true
    · simp [h0] at h
    · refine Fin.cases (fun _ => by simpa using h0) (fun j hj => ?_) i h
      simp only [h0] at hj
      exact first_clean m (Fin.tail B) j (by simpa using hj)

theorem first_leak : ∀ (m : ℕ) (B : Fin m → Bool) (i : Fin m), i.val = (first m B).val → B i = true
  | 0, _, i, _ => i.elim0
  | m + 1, B, i, h => by
    unfold first at h
    by_cases h0 : B 0 = true
    · have : i = 0 := by simpa [h0] using h
      rw [this, h0]
    · refine Fin.cases (fun hj => by simp [h0] at hj) (fun j hj => ?_) i h
      simp only [h0] at hj
      exact first_leak m (Fin.tail B) j (by simpa using hj)

section View
variable {m : ℕ} {P : Type} (F : Fin (m + 1) → P → Bool)

/-- Leak bits: session i runs on (p_i, guess y_i) and leaks iff y_i != F_i(p_i). -/
def leak (p : Fin (m + 1) → P) (y : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (y i) (F i.castSucc (p i.castSucc))

/-- What session i of a sharing shows the server, given that it is run:
nothing but "clean" if y_i is right, the share and the guess if not. -/
def box (p : Fin (m + 1) → P) (y : Fin m → Bool) (i : Fin m) : Option (P × Bool) :=
  if leak F p y i then some (p i.castSucc, y i) else none

/-- Server's view of one sharing: the boxes of the sessions that are run (those up to the first
leak), and the last share in clear iff all m sessions were clean. -/
def view (p : Fin (m + 1) → P) (y : Fin m → Bool) : (Fin m → Option (Option (P × Bool))) × Option P :=
  (fun i => if i.val ≤ (first m (leak F p y)).val then some (box F p y i) else none,
   if first m (leak F p y) = Fin.last m then some (p (Fin.last m)) else none)

/-- Rebuild the view from an index and ONE share. -/
def rebuild (j : Fin (m + 1)) (s : P) : (Fin m → Option (Option (P × Bool))) × Option P :=
  (fun i => if i.val < j.val then some none else if i.val = j.val then some (some (s, !F j s)) else none,
   if j = Fin.last m then some s else none)

/-- Each sharing shows at most one share. -/
theorem one_share (p : Fin (m + 1) → P) (y : Fin m → Bool) :
    view F p y = rebuild F (first m (leak F p y)) (p (first m (leak F p y))) := by
  unfold view rebuild
  refine Prod.ext ?_ ?_
  · funext i
    rcases lt_trichotomy i.val (first m (leak F p y)).val with h | h | h
    · simp [h, h.le, box, first_clean _ _ i h]
    · have h1 := first_leak _ _ i h
      have h2 : first m (leak F p y) = i.castSucc := Fin.ext h.symm
      have h3 : y i = !F i.castSucc (p i.castSucc) := by
        unfold leak at h1
        revert h1; cases y i <;> cases F i.castSucc (p i.castSucc) <;> simp
      simp [h2, box, h1, h3]
    · simp [not_le.mpr h, h.ne', not_lt.mpr h.le]
  · by_cases h : first m (leak F p y) = Fin.last m <;> simp [h]

/-- Correctness: after m clean sessions the guesses and F_last(p_last) are all the F_i(p_i). -/
theorem correct (p : Fin (m + 1) → P) (y : Fin m → Bool) (h : first m (leak F p y) = Fin.last m) :
    (Fin.snoc y (F (Fin.last m) (p (Fin.last m))) : Fin (m + 1) → Bool) = fun i => F i (p i) := by
  funext i
  refine Fin.lastCases (by simp) (fun j => ?_) i
  have h1 := first_clean _ (leak F p y) j (by rw [h]; simp)
  unfold leak at h1
  simp only [Fin.snoc_castSucc]
  revert h1; cases y j <;> cases F j.castSucc (p j.castSucc) <;> simp

lemma unif_map_bij {α : Type} [Fintype α] [Nonempty α] (g : α → α) (hg : Function.Bijective g) :
    (PMF.uniformOfFintype α).map g = PMF.uniformOfFintype α := by
  classical
  ext a
  obtain ⟨b, rfl⟩ := hg.2 a
  rw [PMF.map_apply, tsum_eq_single b]
  · simp
  · intro c hc
    have : g b ≠ g c := fun h => hc (hg.1 h).symm
    simp [this]

/-- The leak bits are iid fair coins whatever the shares are. -/
theorem leak_uniform (p : Fin (m + 1) → P) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (leak F p) = PMF.uniformOfFintype _ := by
  apply unif_map_bij
  apply Function.Involutive.bijective
  intro y; funext i; simp [leak]

noncomputable def attempt (D : PMF (Fin (m + 1) → P)) :=
  D.bind fun p => (PMF.uniformOfFintype (Fin m → Bool)).map (view F p)

/-- Simulator: uses only the single-share marginals. -/
noncomputable def sim (μ : Fin (m + 1) → PMF P) :=
  (PMF.uniformOfFintype (Fin m → Bool)).bind fun B => (μ (first m B)).map (rebuild F (first m B))

theorem attempt_eq_sim (D : PMF (Fin (m + 1) → P)) :
    attempt F D = sim F (fun j => D.map (· j)) := by
  unfold attempt sim
  have h : ∀ p, (PMF.uniformOfFintype (Fin m → Bool)).map (view F p) =
      (PMF.uniformOfFintype (Fin m → Bool)).bind
        fun B => PMF.pure (rebuild F (first m B) (p (first m B))) := by
    intro p
    have : view F p = (fun B => rebuild F (first m B) (p (first m B))) ∘ leak F p :=
      funext fun y => one_share F p y
    rw [this, ← PMF.map_comp, leak_uniform]; rfl
  simp only [h]
  rw [PMF.bind_comm]
  congr 1; funext B
  rw [PMF.map_comp]; rfl

/-- Up to n sharings, stop when the last share has been sent in clear. -/
noncomputable def run {V : Type} (a : PMF (V × Option P)) : ℕ → PMF (List (V × Option P))
  | 0 => PMF.pure []
  | n + 1 => a.bind fun v => if v.2.isSome then PMF.pure [v] else (run a n).map (v :: ·)

/-- Perfect privacy, no leak term: if each single share has a law independent of z, the whole
view (any cap n) is the simulator's. -/
theorem restart_private {Z : Type} (D : Z → PMF (Fin (m + 1) → P)) (μ : Fin (m + 1) → PMF P)
    (h : ∀ z j, (D z).map (· j) = μ j) (z : Z) (n : ℕ) :
    run (attempt F (D z)) n = run (sim F μ) n := by
  rw [attempt_eq_sim]; simp only [h]
end View

/-! ## Number of sessions -/
lemma sum_cons {α : Type} [Fintype α] {n : ℕ} (f : (Fin (n + 1) → α) → ℚ) :
    ∑ ω, f ω = ∑ a, ∑ ω : Fin n → α, f (Fin.cons a ω) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ (fun _ => rfl)).symm

/-- Sessions run in one sharing = number of i with i <= first. -/
def cost (m : ℕ) (B : Fin m → Bool) : ℕ := min ((first m B).val + 1) m

lemma sum_cost (m : ℕ) : ∑ B, (cost m B : ℚ) = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    have h1 : ∀ B, cost (m + 1) (Fin.cons true B) = 1 := by intro B; simp [cost, first]
    have h2 : ∀ B, cost (m + 1) (Fin.cons false B) = 1 + cost m B := by
      intro B; simp [cost, first]; omega
    rw [sum_cons, Fintype.sum_bool]
    simp only [h1, h2]
    push_cast
    rw [sum_add_distrib, ih]; simp; ring

lemma sum_fail (m : ℕ) : ∑ B, (if first m B = Fin.last m then (0 : ℚ) else 1) = 2 ^ m - 1 := by
  induction m with
  | zero => simp [first]
  | succ m ih =>
    have h1 : ∀ B, ¬ first (m + 1) (Fin.cons true B) = Fin.last _ := by
      intro B; simp [first, Fin.ext_iff]
    have h2 : ∀ B, first (m + 1) (Fin.cons false B) = Fin.last _ ↔ first m B = Fin.last m := by
      intro B; simp [first, Fin.ext_iff]
    rw [sum_cons, Fintype.sum_bool]
    simp only [h1, h2]
    rw [ih]; simp; ring

/-- Total sessions over at most n sharings. -/
def Q (m : ℕ) : (n : ℕ) → (Fin n → Fin m → Bool) → ℕ
  | 0, _ => 0
  | n + 1, ω => cost m (ω 0) + if first m (ω 0) = Fin.last m then 0 else Q m n (Fin.tail ω)

lemma sum_Q (m n : ℕ) : ∑ ω, (Q m n ω : ℚ) = (2 ^ (m + 1) - 2) * ((2 ^ m) ^ n - (2 ^ m - 1) ^ n) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    have h : ∀ B ω, (Q m (n + 1) (Fin.cons B ω) : ℚ) =
        cost m B + (if first m B = Fin.last m then (0 : ℚ) else 1) * Q m n ω := by
      intro B ω; by_cases hb : first m B = Fin.last m <;> simp [Q, hb]
    rw [sum_cons]
    simp only [h, sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul, ← sum_mul, sum_cost, sum_fail]
    simp; ring

/-- Mean number of sessions with cap n sharings (uniform leak bits); k = m+1. -/
theorem mean_Q (m n : ℕ) :
    (∑ ω, (Q m n ω : ℚ)) / Fintype.card (Fin n → Fin m → Bool) =
      (2 ^ (m + 1) - 2) * (1 - (1 - 1 / 2 ^ m) ^ n) := by
  rw [sum_Q]
  have : (1 - 1 / 2 ^ m : ℚ) = (2 ^ m - 1) / 2 ^ m := by field_simp
  rw [this, div_pow]; simp; field_simp

theorem mean_Q_tendsto (m : ℕ) :
    Filter.Tendsto (fun n => (∑ ω, (Q m n ω : ℚ)) / Fintype.card (Fin n → Fin m → Bool))
      Filter.atTop (nhds (2 ^ (m + 1) - 2)) := by
  simp only [mean_Q]
  have h1 : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℚ) < 1 / 2 ^ m := by positivity
  have h2 : (1 : ℚ) / 2 ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 - 1 / 2 ^ m : ℚ)) (by linarith) (by linarith)
  simpa using (this.const_sub 1).const_mul (2 ^ (m + 1) - 2 : ℚ)

/-- All n sharings leak with probability (1-2^-m)^n (count form). -/
theorem fail_count (m n : ℕ) :
    ∑ ω : Fin n → Fin m → Bool, (if ∀ i, first m (ω i) ≠ Fin.last m then (1 : ℚ) else 0) = (2 ^ m - 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ B (ω : Fin n → Fin m → Bool),
        (if ∀ i, first m ((Fin.cons B ω : Fin (n + 1) → Fin m → Bool) i) ≠ Fin.last m then (1 : ℚ) else 0) =
        (if first m B = Fin.last m then (0 : ℚ) else 1) * (if ∀ i, first m (ω i) ≠ Fin.last m then (1 : ℚ) else 0) := by
      intro B ω; by_cases hb : first m B = Fin.last m <;> simp [Fin.forall_fin_succ, hb]
    rw [sum_cons]
    simp only [h, ← mul_sum, ih, ← sum_mul, sum_fail]; ring

lemma sum_pow_cost (s : ℚ) (m : ℕ) :
    (2 - s) * ∑ B, s ^ cost m B * (if first m B = Fin.last m then 1 else 2)
      = (2 - s) * s ^ m + 2 * s * (2 ^ m - s ^ m) := by
  induction m with
  | zero => simp [cost, first]
  | succ m ih =>
    have h1 : ∀ B, cost (m + 1) (Fin.cons true B) = 1 := by intro B; simp [cost, first]
    have h2 : ∀ B, cost (m + 1) (Fin.cons false B) = 1 + cost m B := by
      intro B; simp [cost, first]; omega
    have h3 : ∀ B, ¬ first (m + 1) (Fin.cons true B) = Fin.last _ := by
      intro B; simp [first, Fin.ext_iff]
    have h4 : ∀ B, first (m + 1) (Fin.cons false B) = Fin.last _ ↔ first m B = Fin.last m := by
      intro B; simp [first, Fin.ext_iff]
    rw [sum_cons, Fintype.sum_bool]
    simp only [h1, h2, h3, h4, if_false, pow_add, pow_one, mul_assoc s, ← mul_sum, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination s * ih

/-- With s = 1 + 2^-(m+2), the mean of s^Q is at most 2. -/
lemma sum_pow_Q (m n : ℕ) (s : ℚ) (hs : s = 1 + 1 / 2 ^ (m + 2)) : ∑ ω, s ^ Q m n ω ≤ 2 * (2 ^ m) ^ n := by
  have p : (0 : ℚ) < 1 / 2 ^ (m + 2) := by positivity
  have q : (1 : ℚ) / 2 ^ (m + 2) ≤ 1 / 4 := by
    have : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_add]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have s1 : 1 ≤ s := by linarith
  have one : ∑ B, s ^ cost m B * (if first m B = Fin.last m then 1 else 2) ≤ 2 * 2 ^ m := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 - s)
    have e : 2 ^ m * (s - 1) = 1 / 4 := by rw [hs, pow_add]; field_simp; ring
    have := one_le_pow₀ (n := m) s1
    rw [sum_pow_cost]; nlinarith
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    have h : ∀ B, ∑ ω, s ^ Q m (n + 1) (Fin.cons B ω)
        ≤ (2 ^ m) ^ n * (s ^ cost m B * (if first m B = Fin.last m then 1 else 2)) := fun B => by
      by_cases hb : first m B = Fin.last m
      · simp [Q, hb]
      · simp only [Q, Fin.cons_zero, Fin.tail_cons, hb, if_false, pow_add, ← mul_sum]
        have := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ s ^ cost m B)
        linarith
    rw [sum_cons]
    refine (sum_le_sum fun B _ => h B).trans ?_
    rw [← mul_sum, pow_succ]
    have := mul_le_mul_of_nonneg_left one (by positivity : (0 : ℚ) ≤ (2 ^ m) ^ n)
    linarith

/-- If every sharing leaks, each has taken a session. -/
theorem fail_long {m : ℕ} (hm : 1 ≤ m) : ∀ n (ω : Fin n → Fin m → Bool),
    (∀ i, first m (ω i) ≠ Fin.last m) → n ≤ Q m n ω
  | 0, _, _ => Nat.zero_le _
  | n + 1, ω, h => by
    have := fail_long hm n (Fin.tail ω) fun i => h i.succ
    simp only [Q, if_neg (h 0), cost]; omega

/-- The cap of Theorem 3(b), λ 2^(k+1) sessions with k = m + 1. Allow more sharings than that. The run that
gives up at the cap fails exactly when all sharings leak or the sessions pass the cap, and for λ ≥ 4 this has
probability at most 2^-λ. -/
theorem session_cap (m n lam : ℕ) (hm : 1 ≤ m) (hl : 4 ≤ lam) (hn : lam * 2 ^ (m + 2) < n) :
    #{ω : Fin n → Fin m → Bool | (∀ i, first m (ω i) ≠ Fin.last m) ∨ lam * 2 ^ (m + 2) < Q m n ω} * 2 ^ lam
      ≤ Fintype.card (Fin n → Fin m → Bool) := by
  set s : ℚ := 1 + 1 / 2 ^ (m + 2) with hs
  have p : (0 : ℚ) < 1 / 2 ^ (m + 2) := by positivity
  have s1 : 1 ≤ s := by linarith
  have a : (5 / 4 : ℚ) ≤ s ^ 2 ^ m := by
    have := one_add_mul_le_pow (a := (1 : ℚ) / 2 ^ (m + 2)) (by linarith) (2 ^ m)
    have e : ((2 ^ m : ℕ) : ℚ) * (1 / 2 ^ (m + 2)) = 1 / 4 := by push_cast; rw [pow_add]; field_simp; ring
    rw [e] at this; linarith
  have b : 2 * 2 ^ lam ≤ s ^ (lam * 2 ^ (m + 2)) := by
    have e : lam * 2 ^ (m + 2) = 2 ^ m * (4 * lam) := by ring
    rw [e, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) a _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
    have : (2 : ℚ) ^ j ≤ ((5 / 4) ^ 4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [pow_mul, pow_add, pow_add]
    have : (0 : ℚ) ≤ 2 ^ j := by positivity
    nlinarith
  have c := sum_pow_Q m n s hs
  have d : (#{ω : Fin n → Fin m → Bool | (∀ i, first m (ω i) ≠ Fin.last m) ∨ lam * 2 ^ (m + 2) < Q m n ω} : ℚ)
      * (2 * 2 ^ lam) ≤ ∑ ω, s ^ Q m n ω := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun ω hω => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    refine b.trans (pow_le_pow_right₀ s1 ?_)
    rcases (mem_filter.1 hω).2 with h | h
    · exact hn.le.trans (fail_long hm n ω h)
    · exact h.le
  rw [← Nat.cast_le (α := ℚ)]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  linarith

/-- Sessions that a view shows. -/
def sessions {m : ℕ} {P : Type} (v : (Fin m → Option (Option (P × Bool))) × Option P) : ℕ :=
  #{i | (v.1 i).isSome}

lemma sessions_view {m : ℕ} {P : Type} (F : Fin (m + 1) → P → Bool) (p : Fin (m + 1) → P) (y : Fin m → Bool) :
    sessions (view F p y) = cost m (leak F p y) := by
  have : ∀ i : Fin m, ((view F p y).1 i).isSome ↔ i.val < (first m (leak F p y)).val + 1 := fun i => by
    simp only [view]; split_ifs with h <;> simp <;> omega
  simp only [sessions, this, cost]
  rw [Fin.card_filter_val_lt, min_comm]

lemma unif_cons {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (n : ℕ) :
    PMF.uniformOfFintype (Fin (n + 1) → α) = (PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype (Fin n → α)).map (Fin.cons a) := by
  ext ω
  rw [PMF.bind_apply, tsum_eq_single (ω 0), PMF.map_apply, tsum_eq_single (Fin.tail ω)]
  · simp only [Fin.cons_self_tail, if_true, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]
    rw [← ENNReal.mul_inv (by simp) (by simp), pow_succ']
  · intro t ht
    rw [if_neg]; intro e; exact ht (by rw [e]; simp)
  · intro a ha
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.map_apply]
    exact ENNReal.tsum_eq_zero.2 fun t => if_neg fun e => ha (by rw [e]; simp)

/-- The number of sessions in a run has the law of Q on uniform bits. -/
theorem run_sessions {m : ℕ} {P : Type} (F : Fin (m + 1) → P → Bool) (D : PMF (Fin (m + 1) → P)) (n : ℕ) :
    (run (attempt F D) n).map (fun l => (l.map sessions).sum)
      = (PMF.uniformOfFintype (Fin n → Fin m → Bool)).map (Q m n) := by
  induction n with
  | zero =>
    have : Q m 0 = Function.const _ 0 := rfl
    rw [this, PMF.map_const, run, PMF.pure_map]; rfl
  | succ n ih =>
    let k : (Fin m → Bool) → PMF ℕ := fun B => if first m B = Fin.last m then PMF.pure (cost m B)
      else ((PMF.uniformOfFintype (Fin n → Fin m → Bool)).map (Q m n)).map (cost m B + ·)
    have r : (PMF.uniformOfFintype (Fin (n + 1) → Fin m → Bool)).map (Q m (n + 1))
        = (PMF.uniformOfFintype (Fin m → Bool)).bind k := by
      rw [unif_cons, PMF.map_bind]
      congr 1; funext B
      simp only [k, PMF.map_comp]
      split_ifs with h
      · rw [← PMF.map_const (PMF.uniformOfFintype (Fin n → Fin m → Bool))]
        congr 1; funext ω; simp [Q, h]
      · congr 1; funext ω; simp [Q, h]
    rw [r, run, PMF.map_bind]
    generalize hR : run (attempt F D) n = R at ih
    rw [attempt, PMF.bind_bind, ← PMF.bind_const D ((PMF.uniformOfFintype (Fin m → Bool)).bind k)]
    congr 1; funext p
    conv_rhs => rw [← leak_uniform F p]
    rw [PMF.bind_map, PMF.bind_map]
    congr 1; funext y
    simp only [Function.comp, k, ← ih, ← sessions_view]
    by_cases h : first m (leak F p y) = Fin.last m
    · have : (view F p y).2.isSome := by simp [view, h]
      simp [this, h, PMF.pure_map]
    · have : ¬ (view F p y).2.isSome := by simp [view, h]
      simp only [this, h, if_false, PMF.map_comp, Bool.false_eq_true]
      rfl

/-! ## Degree-d line sharing, k = d+1 -/
section Line
variable {K : Type} [Field K] {ι : Type} {d : ℕ}

def share (a : Fin (d + 1) → K) (z r : ι → K) : Fin (d + 1) → ι → K := fun j => z + a j • r

/-- Lagrange coefficient of the point a j for the value at 0. -/
noncomputable def lam (a : Fin (d + 1) → K) (j : Fin (d + 1)) : K := (Lagrange.basis univ a j).eval 0

theorem line_rec (a : Fin (d + 1) → K) (ha : Function.Injective a) (f : MvPolynomial ι K)
    (hf : f.totalDegree ≤ d) (z r : ι → K) :
    MvPolynomial.eval z f = ∑ j, lam a j * MvPolynomial.eval (share a z r j) f := by
  classical
  let g : Polynomial K := MvPolynomial.aeval (fun i => Polynomial.C (r i) * Polynomial.X + Polynomial.C (z i)) f
  have hg : ∀ t, g.eval t = MvPolynomial.eval (z + t • r) f := by
    intro t
    simp only [g]
    clear hf g
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul, hp]
      simp; left; ring
  have hd : g.natDegree ≤ d * 1 :=
    MvPolynomial.aeval_natDegree_le f hf _ (fun i => Polynomial.natDegree_linear_le)
  have hdeg : g.degree < (univ : Finset (Fin (d + 1))).card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast (by omega)
  have hi := Lagrange.eq_interpolate (s := univ) (v := a) (ha.injOn) hdeg
  have h0 := hg 0
  rw [zero_smul, add_zero] at h0
  rw [← h0]
  conv_lhs => rw [hi]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hg, share, lam]
  exact sum_congr rfl fun j _ => mul_comm _ _

section Bits
variable [Algebra (ZMod 2) K]

/-- The bit computed from share j. On the page π is x ↦ Tr(θ x) with Tr θ = 1. -/
noncomputable def lineBit (a : Fin (d + 1) → K) (π : K →+ ZMod 2) (f : MvPolynomial ι (ZMod 2))
    (j : Fin (d + 1)) (p : ι → K) : Bool :=
  decide (π (lam a j * MvPolynomial.eval p (MvPolynomial.map (algebraMap (ZMod 2) K) f)) = 1)

theorem exists_pi : ∃ π : K →+ ZMod 2, π 1 = 1 := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (ZMod 2) K)
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod 2) K).injective)
  exact ⟨π.toAddMonoidHom, by simpa using LinearMap.congr_fun hπ 1⟩

/-- Degree d over F_2, lifted to an extension K with d+1 distinct points: f(z) is the XOR of the d+1 bits. -/
theorem line_rec_F2 (a : Fin (d + 1) → K) (ha : Function.Injective a) (π : K →+ ZMod 2) (hπ : π 1 = 1)
    (f : MvPolynomial ι (ZMod 2)) (hf : f.totalDegree ≤ d) (z : ι → ZMod 2) (r : ι → K) :
    MvPolynomial.eval z f
      = ∑ j, if lineBit a π f j (share a (fun i => algebraMap _ K (z i)) r j) then 1 else 0 := by
  have hd : (MvPolynomial.map (algebraMap (ZMod 2) K) f).totalDegree ≤ d :=
    le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) hf
  have h1 : MvPolynomial.eval (fun i => algebraMap _ K (z i)) (MvPolynomial.map (algebraMap (ZMod 2) K) f)
      = algebraMap _ K (MvPolynomial.eval z f) := by
    clear hd hf
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval_X]
  have b : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : ∀ x : ZMod 2, π (algebraMap _ K x) = x := fun x => by
    rcases b x with rfl | rfl <;> simp [hπ]
  have h3 : ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0) = x := by decide
  refine Eq.trans ?_ (sum_congr rfl fun j _ => (h3 _).symm)
  rw [← map_sum, ← line_rec a ha _ hd, h1, h2]

/-- A finished run on the line sharing outputs f(z). -/
theorem line_correct (a : Fin (d + 1) → K) (ha : Function.Injective a) (π : K →+ ZMod 2) (hπ : π 1 = 1)
    (f : MvPolynomial ι (ZMod 2)) (hf : f.totalDegree ≤ d) (z : ι → ZMod 2) (r : ι → K) (y : Fin d → Bool)
    (p : Fin (d + 1) → ι → K) (hp : p = share a (fun i => algebraMap _ K (z i)) r)
    (h : first d (leak (lineBit a π f) p y) = Fin.last d) :
    (∑ j, if (Fin.snoc y (lineBit a π f (Fin.last d) (p (Fin.last d))) : Fin (d + 1) → Bool) j then 1 else 0)
      = MvPolynomial.eval z f := by
  rw [correct _ p y h, line_rec_F2 a ha π hπ f hf z r, hp]
end Bits

variable [Fintype K] [Fintype ι] [DecidableEq ι]

theorem share_uniform (a : Fin (d + 1) → K) (ha : ∀ j, a j ≠ 0) (z : ι → K) (j : Fin (d + 1)) :
    ((PMF.uniformOfFintype (ι → K)).map (share a z)).map (· j) = PMF.uniformOfFintype (ι → K) := by
  rw [PMF.map_comp]
  apply unif_map_bij
  apply Finite.injective_iff_bijective.mp
  intro r r' h
  exact smul_right_injective _ (ha j) (add_left_cancel h)

/-- The restart protocol on the line sharing hides z perfectly, for any one-bit F and any cap. -/
theorem line_private (a : Fin (d + 1) → K) (ha : ∀ j, a j ≠ 0) (F : Fin (d + 1) → (ι → K) → Bool)
    (z z' : ι → K) (n : ℕ) :
    run (attempt F ((PMF.uniformOfFintype (ι → K)).map (share a z))) n =
    run (attempt F ((PMF.uniformOfFintype (ι → K)).map (share a z'))) n := by
  have h := restart_private F (fun z => (PMF.uniformOfFintype (ι → K)).map (share a z)) _
    (share_uniform a ha)
  rw [h z n, h z' n]

/-- A field with at least d+2 elements has the points that the sharing needs. -/
theorem exists_points (h : d + 2 ≤ Fintype.card K) :
    ∃ a : Fin (d + 1) → K, Function.Injective a ∧ ∀ j, a j ≠ 0 := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (d + 1) ↪ Kˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_units, Fintype.card_fin]; omega)
  exact ⟨fun j => e j, Units.val_injective.comp e.injective, fun j => (e j).ne_zero⟩

/-- The restart is needed. If the client runs all sessions on one sharing and then sends the last share,
the server's view has a different law for every input. -/
theorem no_restart_leaks (a : Fin (d + 1) → K) (ha : Function.Injective a) (hd : 0 < d)
    (F : Fin (d + 1) → (ι → K) → Bool) (z z' : ι → K)
    (h : ((PMF.uniformOfFintype (ι → K)).map (share a z)).bind (fun p =>
        (PMF.uniformOfFintype (Fin d → Bool)).map fun y => (box F p y, p (Fin.last d))) =
      ((PMF.uniformOfFintype (ι → K)).map (share a z')).bind (fun p =>
        (PMF.uniformOfFintype (Fin d → Bool)).map fun y => (box F p y, p (Fin.last d)))) : z = z' := by
  let i : Fin d := ⟨0, hd⟩
  have h1 := Set.ext_iff.1 (congrArg PMF.support h)
    (box F (share a z 0) (fun i => !F i.castSucc (share a z 0 i.castSucc)), share a z 0 (Fin.last d))
  simp only [PMF.support_bind, PMF.support_map, PMF.support_uniformOfFintype, Set.top_eq_univ, Set.image_univ,
    Set.mem_iUnion, Set.mem_range, exists_prop] at h1
  obtain ⟨_, ⟨r, rfl⟩, y, e⟩ := h1.1 ⟨_, ⟨0, rfl⟩, _, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e3 := congrFun e1 i
  have e4 : share a z' r i.castSucc = share a z 0 i.castSucc := by
    simp only [box, leak, Bool.not_xor_self, if_true] at e3
    by_cases hb : (y i ^^ F i.castSucc (share a z' r i.castSucc)) = true
    · exact (Prod.mk.inj (Option.some.inj ((if_pos hb).symm.trans e3))).1
    · cases (if_neg hb).symm.trans e3
  have ne : a i.castSucc - a (Fin.last d) ≠ 0 := sub_ne_zero.2 fun e => (Fin.castSucc_lt_last i).ne (ha e)
  funext t
  have u := congrFun e2 t
  have w := congrFun e4 t
  simp only [share, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero] at u w
  have : r t = 0 := (mul_eq_zero.1 (by linear_combination w - u : (a i.castSucc - a (Fin.last d)) * r t = 0)).resolve_left ne
  rw [← u, this]; simp
end Line
end Restart
#print axioms Restart.one_share
#print axioms Restart.correct
#print axioms Restart.leak_uniform
#print axioms Restart.attempt_eq_sim
#print axioms Restart.restart_private
#print axioms Restart.mean_Q
#print axioms Restart.mean_Q_tendsto
#print axioms Restart.fail_count
#print axioms Restart.fail_long
#print axioms Restart.session_cap
#print axioms Restart.run_sessions
#print axioms Restart.line_rec
#print axioms Restart.exists_pi
#print axioms Restart.line_rec_F2
#print axioms Restart.line_correct
#print axioms Restart.share_uniform
#print axioms Restart.line_private
#print axioms Restart.exists_points
#print axioms Restart.no_restart_leaks
