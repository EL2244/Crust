import PrivacyLifting.Statements
open Finset Classical
noncomputable section
namespace SearchSampler
variable {X Y V Ω : Type}

def ind (P : Prop) : ℝ := if P then 1 else 0
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

theorem pr_eq [Fintype X] (p : X → ℝ) (E : X → Prop) : pr p E = ∑ x, p x * ind (E x) := by
  unfold pr ind; refine sum_congr rfl fun x _ => ?_; split_ifs <;> simp
theorem pr_nonneg [Fintype X] {p : X → ℝ} (hp : IsLaw p) (E : X → Prop) : 0 ≤ pr p E := by
  rw [pr_eq]; exact sum_nonneg fun x _ => mul_nonneg (hp.1 x) (ind_nonneg _)
theorem pr_le_one [Fintype X] {p : X → ℝ} (hp : IsLaw p) (E : X → Prop) : pr p E ≤ 1 := by
  rw [← hp.2]; unfold pr; refine sum_le_sum fun x _ => ?_; split_ifs; exacts [le_rfl, hp.1 x]
theorem pr_both [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ) (E : X × Y → Prop) :
    pr (both p q) E = ∑ x, p x * pr q (fun y => E (x, y)) := by
  simp only [pr_eq, both, Fintype.sum_prod_type, mul_sum, mul_assoc]
theorem law_both [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q) : IsLaw (both p q) :=
  ⟨fun z => mul_nonneg (hp.1 _) (hq.1 _), by simp only [both, Fintype.sum_prod_type, ← mul_sum, hq.2, mul_one, hp.2]⟩
theorem law_iid [Fintype X] {p : X → ℝ} (hp : IsLaw p) (n : ℕ) : IsLaw (iid p n) :=
  ⟨fun b => prod_nonneg fun j _ => hp.1 _, by unfold iid; rw [← Fintype.sum_pow, hp.2, one_pow]⟩
theorem pr_iid_all [Fintype X] (ν : X → ℝ) (G : X → Prop) (l : ℕ) :
    pr (iid ν l) (fun b => ∀ j, G (b j)) = (pr ν G) ^ l := by
  rw [pr_eq, pr_eq, Fintype.sum_pow]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : ∀ j, G (b j)
  · simp [iid, ind_pos h, fun j => ind_pos (h j)]
  · rw [ind_neg h, mul_zero]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (by rw [ind_neg hj, mul_zero])).symm
theorem avg_le [Fintype X] {p : X → ℝ} (hp : IsLaw p) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    ∑ x, p x * f x ≤ ∑ x, p x * g x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.1 x)

/-- For a fixed table: a miss has chance m^l with m at most 1 minus the weight of any set of tabulated values. -/
theorem fixed [Fintype X] {ν : X → ℝ} (hν : IsLaw ν) (g : X → V) {k : ℕ} (a : Fin k → V) (l : ℕ) (G : Finset V)
    (hG : ∀ v ∈ G, ∃ i, a i = v) : ∃ m, 0 ≤ m ∧ m ≤ 1 - ∑ v ∈ G, pr ν (fun x => g x = v) ∧
      pr (iid ν l) (fun b => Miss a (fun j => g (b j))) = m ^ l := by
  refine ⟨pr ν (fun x => ∀ i, a i ≠ g x), pr_nonneg hν _, ?_, ?_⟩
  · rw [le_sub_iff_add_le]
    simp only [pr_eq]
    rw [sum_comm, ← sum_add_distrib, ← hν.2]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum, ← mul_add]
    refine mul_le_of_le_one_right (hν.1 x) ?_
    have e : ∑ v ∈ G, ind (g x = v) = ind (g x ∈ G) := by
      unfold ind; rw [sum_ite_eq]; congr
    rw [e]
    by_cases h : g x ∈ G
    · obtain ⟨i, hi⟩ := hG _ h
      rw [ind_pos h, ind_neg (fun hh : ∀ i, a i ≠ g x => hh i hi)]; norm_num
    · rw [ind_neg h]; unfold ind; split_ifs <;> norm_num
  · rw [← pr_iid_all]
    congr 1
    funext b
    exact propext ⟨fun h j i => h i j, fun h i j => h j i⟩

def dup {k : ℕ} (a : Fin k → V) : ℝ := ∑ i, ∑ j, ind (j < i ∧ a j = a i)
theorem dup_nonneg {k : ℕ} (a : Fin k → V) : 0 ≤ dup a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _

/-- k places are light, repeat an earlier value, or give distinct heavy values. -/
theorem distinct {k : ℕ} (a : Fin k → V) (Lt : V → Prop) : ∃ G : Finset V, (∀ v ∈ G, (∃ i, a i = v) ∧ ¬ Lt v) ∧
    (k : ℝ) ≤ G.card + (∑ i, ind (Lt (a i)) + dup a) := by
  let F : Finset (Fin k) := univ.filter fun i => ¬ Lt (a i) ∧ ∀ j, j < i → a j ≠ a i
  refine ⟨F.image a, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact ⟨⟨i, rfl⟩, (mem_filter.mp hi).2.1⟩
  · have inj : Set.InjOn a F := by
      intro i hi j hj e
      have hi := (mem_filter.mp (mem_coe.mp hi)).2.2
      have hj := (mem_filter.mp (mem_coe.mp hj)).2.2
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (hj i h)
      · exact h
      · exact absurd e.symm (hi j h)
    rw [card_image_of_injOn inj]
    have c : (F.card : ℝ) = ∑ i, ind (i ∈ F) := by
      have : ∀ i, ind (i ∈ F) = if i ∈ F then 1 else 0 := fun i => by by_cases h : i ∈ F <;> simp [ind, h]
      simp only [this, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [c, dup, ← sum_add_distrib, ← sum_add_distrib]
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        have n1 := ind_nonneg (i ∈ F)
        have n2 := ind_nonneg (Lt (a i))
        have n3 : 0 ≤ ∑ j, ind (j < i ∧ a j = a i) := sum_nonneg fun _ _ => ind_nonneg _
        by_cases h1 : Lt (a i)
        · rw [ind_pos h1]; linarith
        by_cases h2 : ∀ j, j < i → a j ≠ a i
        · rw [ind_pos (show i ∈ F from mem_filter.mpr ⟨mem_univ _, h1, h2⟩)]; linarith
        · push Not at h2
          obtain ⟨j, hj⟩ := h2
          have := single_le_sum (f := fun j => ind (j < i ∧ a j = a i)) (fun _ _ => ind_nonneg _) (mem_univ j)
          simp only [ind_pos hj] at this
          linarith

theorem dup_avg [Fintype Ω] (μ : Ω → ℝ) {k : ℕ} (a : Ω → Fin k → V) {γ : ℝ} (hγ : 0 ≤ γ)
    (hp : ∀ i j, i ≠ j → pr μ (fun ω => a ω i = a ω j) ≤ γ) : ∑ ω, μ ω * dup (a ω) ≤ k * k * γ / 2 := by
  have s : ∑ i : Fin k, ∑ j : Fin k, ind (j < i) ≤ (k : ℝ) * k / 2 := by
    have t : ∑ i : Fin k, ∑ j : Fin k, ind (j < i) + ∑ i : Fin k, ∑ j : Fin k, ind (i < j) ≤ (k : ℝ) * k := by
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _i : Fin k, (k : ℝ) := sum_le_sum fun i _ => by
            rw [← sum_add_distrib]
            calc _ ≤ ∑ _j : Fin k, (1 : ℝ) := sum_le_sum fun j _ => by
                  by_cases h : j < i
                  · rw [ind_pos h, ind_neg (not_lt.mpr h.le)]; norm_num
                  · rw [ind_neg h]; unfold ind; split_ifs <;> norm_num
              _ = k := by simp
        _ = _ := by simp
    rw [sum_comm (f := fun i j : Fin k => ind (i < j))] at t
    linarith
  calc ∑ ω, μ ω * dup (a ω) = ∑ i, ∑ j, ∑ ω, μ ω * ind (j < i ∧ a ω j = a ω i) := by
        simp only [dup, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ind (j < i) * γ := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        by_cases h : j < i
        · have := hp j i h.ne
          rw [pr_eq] at this
          simpa [h, ind_pos trivial] using this
        · simp [h, ind_neg not_false]
    _ = (∑ i : Fin k, ∑ j : Fin k, ind (j < i)) * γ := by simp only [sum_mul]
    _ ≤ k * k / 2 * γ := mul_le_mul_of_nonneg_right s hγ
    _ = _ := by ring

/-- One use of Markov on light places plus repeats; gives 2λ + kγ. -/
theorem core [Fintype X] [Fintype Ω] {ν : X → ℝ} {μ : Ω → ℝ} (hν : IsLaw ν) (hμ : IsLaw μ) (g : X → V) {k : ℕ} (l : ℕ)
    (a : Ω → Fin k → V) {t lam γ B : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hB0 : 0 ≤ B)
    (hB : ∀ m : ℝ, 0 ≤ m → m ≤ 1 - t * k / 2 → m ^ l ≤ B)
    (hl : ∀ i, pr μ (fun ω => pr ν (fun x => g x = a ω i) < t) ≤ lam)
    (hp : ∀ i j, i ≠ j → pr μ (fun ω => a ω i = a ω j) ≤ γ) :
    pr (both μ (iid ν l)) (fun z => Miss (a z.1) (fun j => g (z.2 j))) ≤ 2 * lam + k * γ + B := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have pt : ∀ ω, pr (iid ν l) (fun b => Miss (a ω) (fun j => g (b j))) ≤
      2 / k * (∑ i, ind (pr ν (fun x => g x = a ω i) < t) + dup (a ω)) + B := by
    intro ω
    obtain ⟨G, hG, hc⟩ := distinct (a ω) (fun v => pr ν (fun x => g x = v) < t)
    have nn : 0 ≤ ∑ i, ind (pr ν (fun x => g x = a ω i) < t) + dup (a ω) :=
      add_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (dup_nonneg _)
    generalize ∑ i, ind (pr ν (fun x => g x = a ω i) < t) + dup (a ω) = s at hc nn ⊢
    by_cases h : (k : ℝ) / 2 ≤ G.card
    · obtain ⟨m, m0, m1, e⟩ := fixed hν g (a ω) l G (fun v hv => (hG v hv).1)
      have w : (G.card : ℝ) * t ≤ ∑ v ∈ G, pr ν (fun x => g x = v) := by
        have := card_nsmul_le_sum G (fun v => pr ν (fun x => g x = v)) t (fun v hv => not_lt.mp (hG v hv).2)
        simpa using this
      have := hB m m0 (by nlinarith [mul_le_mul_of_nonneg_right h ht])
      have : 0 ≤ 2 / (k : ℝ) * s := by positivity
      rw [e]; linarith
    · have := pr_le_one (law_iid hν l) (fun b => Miss (a ω) (fun j => g (b j)))
      have : 1 ≤ 2 / (k : ℝ) * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk']; linarith [not_le.mp h]
      linarith
  rw [pr_both]
  refine (avg_le hμ pt).trans ?_
  have e : ∑ ω, μ ω * (2 / k * (∑ i, ind (pr ν (fun x => g x = a ω i) < t) + dup (a ω)) + B) =
      2 / k * (∑ ω, μ ω * ∑ i, ind (pr ν (fun x => g x = a ω i) < t) + ∑ ω, μ ω * dup (a ω)) + (∑ ω, μ ω) * B := by
    rw [← sum_add_distrib, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have l1 : ∑ ω, μ ω * ∑ i, ind (pr ν (fun x => g x = a ω i) < t) ≤ k * lam := by
    simp only [mul_sum]
    rw [sum_comm]
    calc _ ≤ ∑ _i : Fin k, lam := sum_le_sum fun i _ => by rw [← pr_eq]; exact hl i
      _ = _ := by simp
  have l2 := dup_avg μ a hγ hp
  rw [e, hμ.2, one_mul]
  have : 2 / (k : ℝ) * (k * lam + k * k * γ / 2) = 2 * lam + k * γ := by field_simp
  have h2 : (0 : ℝ) ≤ 2 / k := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add l1 l2) h2
  linarith

theorem pr_point [Fintype V] (π : V → ℝ) (v : V) : pr π (fun x => x = v) = π v := by
  unfold pr; simp
theorem card_pos_of_law [Fintype V] {π : V → ℝ} (h : IsLaw π) : (0 : ℝ) < Fintype.card V := by
  have : Nonempty V := by
    by_contra c
    have := not_nonempty_iff.mp c
    have := h.2
    simp at this
  exact_mod_cast Fintype.card_pos

theorem meeting_lemma : MeetingLemma := by
  intro V Ω _ _ π μ k l a τ lam γ hπ hμ h0 h1 hγ hl hp
  have hV := card_pos_of_law hπ
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at h0
    · exact h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hτ : 0 < τ := by by_contra c; nlinarith [not_lt.mp c]
  have e : τ / Fintype.card V * k / 2 = τ * k / (2 * Fintype.card V) := by field_simp
  have b0 : 0 ≤ 1 - τ * k / (2 * Fintype.card V) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact h1
  have := core hπ hμ (fun x => x) l a (t := τ / Fintype.card V) (lam := lam) hk (by positivity) hγ (pow_nonneg b0 l)
    (fun m m0 m1 => pow_le_pow_left₀ m0 (e ▸ m1) l) (fun i => by simpa only [pr_point] using hl i) hp
  have l0 : 0 ≤ lam := (pr_nonneg hμ _).trans (hl ⟨0, hk⟩)
  have : 0 ≤ (k : ℝ) * γ := by positivity
  linarith

theorem light : Light := by
  intro V _ π τ hτ
  rcases isEmpty_or_nonempty V with h | h
  · simpa [pr] using hτ
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  calc _ ≤ ∑ _v : V, τ / Fintype.card V := by
        unfold pr
        refine sum_le_sum fun v _ => ?_
        split_ifs with h
        · exact h.le
        · positivity
    _ = τ := by simp; field_simp

theorem pow_le_exp {m s : ℝ} (l : ℕ) (m0 : 0 ≤ m) (m1 : m ≤ 1 - s) : m ^ l ≤ Real.exp (l * (-s)) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ m0 (by linarith [Real.add_one_le_exp (-s)]) l
end SearchSampler
