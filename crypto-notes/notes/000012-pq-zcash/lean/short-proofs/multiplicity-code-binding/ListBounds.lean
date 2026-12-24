import Mathlib
/-! The list bounds and the stratified AM-GM step. -/
open Finset
namespace AgreementListBound
variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S]

/-- agreement set of a word c with a partial word w. -/
def agr (w : ι → Option S) (c : ι → S) : Finset ι := {i | w i = some (c i)}

lemma inter_le {K : ℕ} {w : ι → Option S} {c c' : ι → S} (h : #{i | c i = c' i} < K) :
    #(agr w c ∩ agr w c') < K := by
  refine lt_of_le_of_lt (card_le_card ?_) h
  intro i hi
  simp only [agr, mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
  exact Option.some.inj (hi.1.symm.trans hi.2)

/-- **MDS list bound.** Distinct words share < K positions; all agree with the partial
word w on ≥ j positions. Then |L| C(j,K) ≤ C(n,K). -/
theorem mds_list (K j : ℕ) (w : ι → Option S) (L : Finset (ι → S))
    (hd : ∀ c ∈ L, ∀ c' ∈ L, c ≠ c' → #{i | c i = c' i} < K) (hj : ∀ c ∈ L, j ≤ #(agr w c)) :
    #L * j.choose K ≤ (Fintype.card ι).choose K := by
  rw [← card_univ, ← card_powersetCard K univ, ← mul_one #(powersetCard K univ)]
  apply card_mul_le_card_mul (fun c s => s ⊆ agr w c)
  · intro c hc
    refine (Nat.choose_le_choose K (hj c hc)).trans ?_
    rw [← card_powersetCard]
    apply card_le_card
    intro s hs
    rw [mem_powersetCard] at hs
    simp [mem_bipartiteAbove, hs]
  · intro s hs
    rw [card_le_one]
    intro c hc c' hc'
    rw [mem_bipartiteBelow] at hc hc'
    by_contra hne
    have := inter_le (w := w) (hd c hc.1 c' hc'.1 hne)
    have h2 := card_le_card (subset_inter hc.2 hc'.2)
    rw [(mem_powersetCard.1 hs).2] at h2
    omega

/-- **Johnson bound.** With K = e+1: |L| (j² - n e) ≤ n (j - e), over ℤ. -/
theorem johnson (e j : ℕ) (w : ι → Option S) (L : Finset (ι → S)) (hL : L.Nonempty)
    (hd : ∀ c ∈ L, ∀ c' ∈ L, c ≠ c' → #{i | c i = c' i} < e + 1) (hj : ∀ c ∈ L, j ≤ #(agr w c)) :
    (#L : ℤ) * (j ^ 2 - Fintype.card ι * e) ≤ Fintype.card ι * (j - e) := by
  have : ∀ c, ∃ t : Finset ι, c ∈ L → t ⊆ agr w c ∧ #t = j := fun c => by
    by_cases hc : c ∈ L
    · obtain ⟨t, h⟩ := exists_subset_card_eq (hj c hc); exact ⟨t, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hc⟩
  choose t ht using this
  let x : (ι → S) → ι → ℤ := fun c i => if i ∈ t c then 1 else 0
  have h1 : ∑ i, ∑ c ∈ L, x c i = #L * j := by
    rw [sum_comm, sum_congr rfl (g := fun _ => (j : ℤ))]; · simp
    intro c hc; simp [x, (ht c hc).2]
  have hx : ∀ c c', ∑ i, x c i * x c' i = #(t c ∩ t c') := by
    intro c c'
    simp only [x, ite_zero_mul_ite_zero, mul_one, ← mem_inter]
    rw [sum_boole, filter_univ_mem]
  have h2 : ∑ i, (∑ c ∈ L, x c i) ^ 2 ≤ #L * (j + (#L - 1) * e) := by
    simp only [pow_two, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro c hc
    rw [sum_comm, ← add_sum_erase _ _ hc, hx, inter_self, (ht c hc).2]
    have : ∑ c' ∈ L.erase c, ∑ i, x c i * x c' i ≤ #(L.erase c) • (e : ℤ) := by
      apply sum_le_card_nsmul
      intro c' hc'
      rw [mem_erase] at hc'
      have := inter_le (w := w) (hd c hc c' hc'.2 hc'.1.symm)
      have h3 := card_le_card (inter_subset_inter (ht c hc).1 (ht c' hc'.2).1)
      rw [hx]; omega
    rw [card_erase_of_mem hc, nsmul_eq_mul, Nat.cast_sub hL.card_pos] at this
    simpa using this
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => ∑ c ∈ L, x c i)
  rw [h1, card_univ] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hp : (0 : ℤ) < #L := by exact_mod_cast hL.card_pos
  apply le_of_mul_le_mul_left _ hp
  nlinarith

/-- **Stratified check (AM-GM).** t strata of sizes n_s, j_s agreeing leaves:
∏ (j_s/n_s) ≤ (j/t)^t / ∏ n_s, j = ∑ j_s; the right side is (j/n*)^t for n* = t (∏ n_s)^(1/t). -/
theorem strata (t : ℕ) (ht : 0 < t) (j n : Fin t → ℕ) :
    ∏ s, ((j s : ℝ) / n s) ≤ ((∑ s, (j s : ℝ)) / t) ^ t / ∏ s, (n s : ℝ) := by
  rw [prod_div_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) (fun s => (j s : ℝ))
    (fun _ _ => zero_le_one) (by simpa using ht) (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at this
  have h2 := pow_le_pow_left₀ (by positivity) this t
  rwa [Real.rpow_inv_natCast_pow (by positivity) ht.ne'] at h2

/-- non-vacuity, both bounds tight: repetition code of length 2 (K = 1), w = (0,1), j = 1. -/
example : let L : Finset (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}
    (∀ c ∈ L, ∀ c' ∈ L, c ≠ c' → #{i | c i = c' i} < 1) ∧
    (∀ c ∈ L, 1 ≤ #(agr ![some 0, some 1] c)) ∧ #L * Nat.choose 1 1 = Nat.choose 2 1 := by decide

#print axioms mds_list
#print axioms johnson
#print axioms strata
end AgreementListBound
