import TwoSource.NorCircuits.Conjunctions

/-!
# Truncated inclusion–exclusion

The NOR of rare events is close to a polynomial of low degree in them. So its probability is the same under bounded
independence as under full independence, and it is approximated by a family of events as soon as the short products
are.
-/

noncomputable section

namespace TwoSource.NorCircuit

open Finset

variable {V Ω : Type} {D : Finset V} {b m : V → ℝ}

/-- The elementary symmetric function: the sum of the products of `k` of the numbers `b c`. -/
def esymm (D : Finset V) (b : V → ℝ) (k : ℕ) : ℝ := (D.val.map b).esymm k

/-- The expansion of `∏ (1 - b c)`, without the terms of degree `T` and above. -/
def truncated (D : Finset V) (b : V → ℝ) (T : ℕ) : ℝ := ∑ k ∈ range T, (-1) ^ k * esymm D b k

@[simp] theorem esymm_zero : esymm D b 0 = 1 := by simp [esymm, Multiset.esymm]

@[simp] theorem esymm_empty (k : ℕ) : esymm ∅ b (k + 1) = 0 := by
  simp [esymm, Multiset.esymm, Multiset.powersetCard_zero_right]

theorem esymm_insert [DecidableEq V] {a : V} (ha : a ∉ D) (k : ℕ) :
    esymm (insert a D) b (k + 1) = esymm D b (k + 1) + b a * esymm D b k := by
  simp [esymm, insert_val_of_notMem ha, Multiset.esymm, Multiset.sum_map_mul_left]

theorem truncated_insert [DecidableEq V] {a : V} (ha : a ∉ D) (T : ℕ) :
    truncated (insert a D) b (T + 1) = truncated D b (T + 1) - b a * truncated D b T := by
  unfold truncated
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih, esymm_insert ha]
    simp only [sum_range_succ]
    ring

/-- The Bonferroni inequalities, for numbers between 0 and 1. -/
theorem bonferroni (hb : ∀ c, 0 ≤ b c ∧ b c ≤ 1) (D : Finset V) (T : ℕ) :
    |∏ c ∈ D, (1 - b c) - truncated D b T| ≤ esymm D b T := by
  classical
  induction D using Finset.induction_on generalizing T with
  | empty => cases T <;> simp [truncated, sum_range_succ']
  | insert a D ha ih =>
    obtain ⟨h0, h1⟩ := hb a
    rw [prod_insert ha]
    cases T with
    | zero =>
      have := ih 0
      simp only [truncated, range_zero, sum_empty, sub_zero, esymm_zero, abs_le] at this ⊢
      constructor <;> nlinarith [this.1, this.2]
    | succ T =>
      obtain ⟨l, u⟩ := abs_le.1 (ih T)
      obtain ⟨l', u'⟩ := abs_le.1 (ih (T + 1))
      rw [truncated_insert ha, esymm_insert ha, abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left l h0, mul_le_mul_of_nonneg_left u h0]

theorem esymm_mono (h : ∀ c ∈ D, 0 ≤ b c ∧ b c ≤ m c) (k : ℕ) : esymm D b k ≤ esymm D m k := by
  simp only [esymm, esymm_map_val]
  exact sum_le_sum fun _ hS =>
    prod_le_prod₀ (fun c hc => (h c ((mem_powersetCard.1 hS).1 hc)).1) fun c hc => (h c ((mem_powersetCard.1 hS).1 hc)).2

theorem esymm_const (D : Finset V) (q : ℝ) (k : ℕ) : esymm D (fun _ => q) k = (#D).choose k * q ^ k := by
  rw [esymm, esymm_map_val, sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.1 hS).2]]
  simp [card_powersetCard]

variable {μ : Law Ω} {E : V → Ω → Prop} {G : Set V} {T k N : ℕ} {δ : ℝ}

/-- Any `T` of the events `E v` with `v ∈ G` occur together about as often as independent events with the
probabilities `m v` would. -/
def AlmostIndependent (μ : Law Ω) (G : Set V) (E : V → Ω → Prop) (m : V → ℝ) (T : ℕ) (δ : ℝ) : Prop :=
  ∀ U : Finset V, (∀ v ∈ U, v ∈ G) → #U ≤ T → |(μ.pr fun ω => ∀ v ∈ U, E v ω) - ∏ v ∈ U, m v| ≤ δ

theorem AlmostIndependent.products (h : AlmostIndependent μ G E m T δ) (sub : ∀ c ∈ D, c ∈ G) (hk : k ≤ T) :
    |(μ.ex fun ω => esymm D (fun c => indicator (E c) ω) k) - esymm D m k| ≤ (#D).choose k * δ := by
  simp only [esymm, esymm_map_val, μ.ex_sum, ← sum_sub_distrib, ← pr_forall]
  rw [← card_powersetCard, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun S hS => ?_)
  obtain ⟨hD, rfl⟩ := mem_powersetCard.1 hS
  exact h S (fun c hc => sub c (hD hc)) hk

/-- A NOR does not notice the difference between bounded and full independence. -/
theorem AlmostIndependent.nor (h : AlmostIndependent μ G E m T δ) (hm : ∀ c, 0 ≤ m c ∧ m c ≤ 1) (sub : ∀ c ∈ D, c ∈ G) :
    |(μ.pr fun ω => ∀ c ∈ D, ¬E c ω) - ∏ c ∈ D, (1 - m c)| ≤
      (∑ k ∈ range (T + 1), (#D).choose k : ℕ) * δ + 2 * esymm D m T := by
  have actual := μ.abs_ex_sub_le fun ω => bonferroni (fun c => indicator_mem (E c) ω) D T
  have ideal := bonferroni hm D T
  have low : |(μ.ex fun ω => truncated D (fun c => indicator (E c) ω) T) - truncated D m T| ≤
      ∑ k ∈ range T, (#D).choose k * δ := by
    simp only [truncated, μ.ex_sum, μ.ex_const_mul, ← sum_sub_distrib, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    simpa [abs_mul] using h.products sub (mem_range.1 hk).le
  have top := h.products sub le_rfl
  rw [pr_forall μ D fun c ω => ¬E c ω, Nat.cast_sum, sum_mul, sum_range_succ]
  simp only [indicator_not]
  rw [abs_le] at *
  constructor <;> linarith [actual.1, actual.2, ideal.1, ideal.2, low.1, low.2, top.2]

/-- A NOR is approximated as soon as the short products of its inputs are. -/
theorem approximated_nor {𝓕 : Set (Ω → Prop)}
    (h : ∀ S ⊆ D, #S ≤ T → Approximated μ 𝓕 (indicator fun ω => ∀ c ∈ S, E c ω) N δ) :
    Approximated μ 𝓕 (indicator fun ω => ∀ c ∈ D, ¬E c ω) ((∑ k ∈ range T, (#D).choose k) * N)
      ((μ.ex fun ω => esymm D (fun c => indicator (E c) ω) T) + (∑ k ∈ range T, (#D).choose k : ℕ) * δ) := by
  rw [indicator_forall D fun c ω => ¬E c ω, Nat.cast_sum, sum_mul, sum_mul]
  simp only [indicator_not]
  refine .of_near (.sum _ fun k hk => .sign ?_ k) (μ.ex_mono fun ω => bonferroni (fun c => indicator_mem (E c) ω) D T)
  simpa [indicator_forall, esymm, esymm_map_val] using Approximated.sum (D.powersetCard k) fun S hS =>
    h S (mem_powersetCard.1 hS).1 ((mem_powersetCard.1 hS).2.trans_le (mem_range.1 hk).le)

end TwoSource.NorCircuit
