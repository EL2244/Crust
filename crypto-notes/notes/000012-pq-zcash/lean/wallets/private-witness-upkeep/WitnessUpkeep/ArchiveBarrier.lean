import WitnessUpkeep.SequentialFilter
/-! The archive barrier (Worlds.card_divergence_bound, Worlds.card_counting_bound).
o : public history. World 0: slots are filled by kernels κ; the offline owner's secret k ~ ν is
independent of them. World i: the owner spends in slot i (kernel tx); earlier slots as in world 0,
later slots by any kernels that do not read k. St is whatever is retained. -/
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace WitnessUpkeep.RetainedStateBound
variable {O S U Ky : Type} [Fintype O] [Fintype S] [Fintype U] [Nonempty U] [Fintype Ky]

theorem Causal.tail {n : ℕ} {k : Fin (n+1) → (Fin (n+1) → U) → U → ℝ} (hc : Causal k) (t : U) :
    Causal fun i y => k i.succ (Fin.cons t y) := fun i y y' h => hc _ _ _ fun j hj => by
  revert hj; refine Fin.cases (fun _ => rfl) (fun j hj => ?_) j
  simpa using h j (Fin.succ_lt_succ_iff.1 hj)

theorem sum_cons {n : ℕ} {k : Fin (n+1) → (Fin (n+1) → U) → U → ℝ} (hc : Causal k)
    (F : (Fin (n+1) → U) → ℝ) (y0 : Fin (n+1) → U) : ∑ y, (∏ j, k j y (y j)) * F y
      = ∑ t, k 0 y0 t * ∑ y : Fin n → U, (∏ j, k j.succ (Fin.cons t y) (y j)) * F (Fin.cons t y) := by
  rw [← (Fin.consEquiv (fun _ => U)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hc 0 y0 (Fin.cons t y) fun j hj => by simp at hj]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc]

/-- marginal on the first i+1 slots -/
theorem marginal : ∀ {n : ℕ} (k k' f : Fin n → (Fin n → U) → U → ℝ) (i : Fin n), Causal k →
    Causal k' → Causal f → (∀ j y, ∑ u, k j y u = 1) → (∀ j y, ∑ u, k' j y u = 1) →
    (∀ j < i, k' j = k j) →
    ∑ y, (∏ j, k' j y (y j)) * f i y (y i) = ∑ y, (∏ j, k j y (y j)) * ∑ u, k' i y u * f i y u
  | 0, _, _, _, i, _, _, _, _, _, _ => i.elim0
  | n+1, k, k', f, i, hc, hc', hf, h1, h1', ha => by
    let y0 : Fin (n+1) → U := Classical.arbitrary _
    revert ha
    refine Fin.cases (fun _ => ?_) (fun i ha => ?_) i
    · have e : ∀ y, f 0 y = f 0 y0 := fun y => hf _ _ _ fun j hj => by simp at hj
      have e' : ∀ y, k' 0 y = k' 0 y0 := fun y => hc' _ _ _ fun j hj => by simp at hj
      rw [sum_cons hc' _ y0]
      symm
      rw [sum_congr rfl fun y _ => by rw [e y, e' y], ← sum_mul, causal_sum k hc h1, one_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_congr rfl fun y _ => by rw [e, Fin.cons_zero], ← sum_mul,
        causal_sum _ (hc'.tail t) fun _ _ => h1' _ _, one_mul]
    · rw [sum_cons hc' _ y0, sum_cons hc _ y0, ha 0 (Fin.succ_pos i)]
      refine sum_congr rfl fun t _ => congrArg _ ?_
      simpa only [Fin.cons_succ] using marginal _ _ _ i (hc.tail t) (hc'.tail t) (hf.tail t)
        (fun _ _ => h1 _ _) (fun _ _ => h1' _ _)
        fun j hj => by rw [ha j.succ (Fin.succ_lt_succ_iff.2 hj)]

structure Worlds (O S U Ky : Type) [Fintype O] [Fintype S] [Fintype U] [Fintype Ky] (n : ℕ)
    (ε η δ : ℝ) where
  μ : O → ℝ
  ν : O → Ky → ℝ
  κ : O → Fin n → (Fin n → U) → U → ℝ
  κ' : O → Fin n → Fin n → (Fin n → U) → U → ℝ
  tx : O → Ky → Fin n → (Fin n → U) → U → ℝ
  St : O → (Fin n → U) → S
  Rej : O → S → Ky → Prop
  μ0 : ∀ o, 0 ≤ μ o
  μ1 : ∑ o, μ o = 1
  ν0 : ∀ o k, 0 ≤ ν o k
  κ0 : ∀ o i y u, 0 ≤ κ o i y u
  κ1 : ∀ o i y, ∑ u, κ o i y u = 1
  κc : ∀ o, Causal (κ o)
  κ'1 : ∀ o i j y, ∑ u, κ' o i j y u = 1
  κ'c : ∀ o i, Causal (κ' o i)
  tx0 : ∀ o k i y u, 0 ≤ tx o k i y u
  tx1 : ∀ o k i y, ∑ u, tx o k i y u = 1
  txc : ∀ o k, Causal (tx o k)
  before : ∀ o i, ∀ j < i, κ' o i j = κ o j
  slot : ∀ o i y u, κ' o i i y u = ∑ k, ν o k * tx o k i y u
  /-- world 0: the unspent token is rejected with probability ≤ ε -/
  burn : ∑ o, ∑ y, μ o * (∏ j, κ o j y (y j)) * ∑ k with Rej o (St o y) k, ν o k ≤ ε
  /-- world i: the replay is rejected with probability ≥ 1 - η -/
  replay : ∀ i, 1 - η ≤ ∑ o, ∑ y, μ o * (∏ j ∈ univ.erase i, κ' o i j y (y j)) *
    ∑ k with Rej o (St o y) k, ν o k * tx o k i y (y i)
  /-- public transcripts of worlds 0 and i are δ-close -/
  priv : ∀ i (f : O → (Fin n → U) → ℝ), (∀ o y, 0 ≤ f o y ∧ f o y ≤ 1) →
    |∑ o, ∑ y, μ o * (∏ j, κ o j y (y j)) * f o y
      - ∑ o, ∑ y, μ o * (∏ j, κ' o i j y (y j)) * f o y| ≤ δ

variable {n : ℕ} {ε η δ : ℝ} (W : Worlds O S U Ky n ε η δ)

noncomputable def Worlds.φ (o : O) (σ : S) (i : Fin n) (y : Fin n → U) (u : U) : ℝ :=
  (∑ k with W.Rej o σ k, W.ν o k * W.tx o k i y u) / W.κ' o i i y u

theorem Worlds.φ_facts (o σ i y u) : 0 ≤ W.κ' o i i y u ∧ (0 ≤ W.φ o σ i y u ∧ W.φ o σ i y u ≤ 1) ∧
    W.κ' o i i y u * W.φ o σ i y u = ∑ k with W.Rej o σ k, W.ν o k * W.tx o k i y u := by
  have a : 0 ≤ ∑ k with W.Rej o σ k, W.ν o k * W.tx o k i y u :=
    sum_nonneg fun k _ => mul_nonneg (W.ν0 ..) (W.tx0 ..)
  have b : ∑ k with W.Rej o σ k, W.ν o k * W.tx o k i y u ≤ W.κ' o i i y u := by
    rw [W.slot]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mul_nonneg (W.ν0 ..) (W.tx0 ..)
  refine ⟨a.trans b, ⟨div_nonneg a (a.trans b), div_le_one_of_le₀ b (a.trans b)⟩, ?_⟩
  by_cases h : W.κ' o i i y u = 0
  · rw [h] at b ⊢; linarith
  · exact mul_div_cancel₀ _ h

noncomputable def Worlds.toSeq [Nonempty S] : Seq O S U n (ε + δ) (η + δ) where
  μ := W.μ
  κ := W.κ
  P o σ y := if W.St o y = σ then W.μ o * ∏ j, W.κ o j y (y j) else 0
  φ := W.φ
  μ0 := W.μ0
  μ1 := W.μ1
  κ0 := W.κ0
  κ1 := W.κ1
  κc := W.κc
  φc o σ i y y' h := by
    funext u; simp only [Worlds.φ, W.κ'c o i i y y' h, fun k => W.txc o k i y y' h]
  φ0 o σ i y u := (W.φ_facts ..).2.1
  P0 o σ y := by
    split
    · exact mul_nonneg (W.μ0 _) (prod_nonneg fun _ _ => W.κ0 ..)
    · rfl
  marg o y := by simp
  fp := by
    rw [sum_congr rfl fun o _ => sum_comm]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [sum_congr rfl fun o _ => by rw [sum_congr rfl fun y _ => mul_sum .., sum_comm], sum_comm]
    refine (sum_le_card_nsmul _ _ (ε + δ) fun i _ => ?_).trans (by simp [mul_add])
    let f := fun o j y u => if W.κ' o i j y u ≤ W.κ o j y u then (1:ℝ) else 0
    have fc : ∀ o, Causal (f o) := fun o j y y' h => by
      simp only [f, W.κc o j y y' h, W.κ'c o i j y y' h]
    have h := (abs_le.1 (W.priv i (fun o y => f o i y (y i)) fun o y => by
      simp only [f]; split <;> simp)).2
    simp only [mul_assoc, ← mul_sum] at h
    simp only [fun o => marginal _ _ _ i (W.κc o) (W.κc o) (fc o) (W.κ1 o) (W.κ1 o) fun _ _ => rfl,
      fun o => marginal _ _ _ i (W.κc o) (W.κ'c o i) (fc o) (W.κ1 o) (W.κ'1 o i) (W.before o i)] at h
    refine le_trans ?_ (add_le_add W.burn h)
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun o _ => ?_
    rw [← mul_sub, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sub, ← mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (W.μ0 _) (prod_nonneg fun _ _ => W.κ0 ..))
    have e : ∑ k with W.Rej o (W.St o y) k, W.ν o k
        = ∑ u, W.κ' o i i y u * W.φ o (W.St o y) i y u := by
      simp only [fun u => (W.φ_facts o (W.St o y) i y u).2.2]
      rw [sum_comm]; simp only [← mul_sum, W.tx1, mul_one]
    rw [e, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    obtain ⟨-, ⟨a, b⟩, -⟩ := W.φ_facts o (W.St o y) i y u
    simp only [f]; split <;> nlinarith
  hit := by
    rw [sum_congr rfl fun o _ => sum_comm]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [sum_congr rfl fun o _ => by rw [sum_congr rfl fun y _ => mul_sum .., sum_comm], sum_comm]
    refine le_trans (by simp) (card_nsmul_le_sum _ _ (1 - (η + δ)) fun i _ => ?_)
    have h := (abs_le.1 (W.priv i (fun o y => W.φ o (W.St o y) i y (y i))
      fun o y => (W.φ_facts ..).2.1)).1
    have r := W.replay i
    simp only [← fun o y => (W.φ_facts o (W.St o y) i y (y i)).2.2, ← mul_assoc] at r
    simp only [mul_assoc (W.μ _) (∏ j ∈ univ.erase i, _),
      fun o y => prod_erase_mul univ (fun j => W.κ' o i j y (y j)) (mem_univ i)] at r
    linarith

include W in
/-- log |S| ≥ n d(η+δ ‖ 1-ε-δ). -/
theorem Worlds.card_divergence_bound [Nonempty S] (h0 : 0 < ε + δ) (hg : 0 < η + δ) (h : ε + δ + (η + δ) ≤ 1) :
    n * ((η + δ) * log ((η + δ) / (1 - (ε + δ)))
      + (1 - (η + δ)) * log ((1 - (η + δ)) / (ε + δ))) ≤ log (Fintype.card S) :=
  W.toSeq.kl h0 hg h

include W in
/-- log2 |S| ≥ n ((1-η-δ) log2 (1/(ε+δ)) - 1). -/
theorem Worlds.card_counting_bound [Nonempty S] (h0 : 0 < ε + δ) (h1 : ε + δ ≤ 1) :
    n * ((1 - (η + δ)) * logb 2 (1 / (ε + δ)) - 1) ≤ logb 2 (Fintype.card S) :=
  W.toSeq.counting h0 h1

/-- η = δ = 0: log |S| ≥ n log (1/ε). -/
theorem Worlds.card_divergence_bound_exact [Nonempty S] (W : Worlds O S U Ky n ε 0 0) (h0 : 0 < ε) :
    n * log (1/ε) ≤ log (Fintype.card S) := by
  have := W.toSeq
  rw [add_zero, add_zero] at this
  exact this.exact h0

end WitnessUpkeep.RetainedStateBound
