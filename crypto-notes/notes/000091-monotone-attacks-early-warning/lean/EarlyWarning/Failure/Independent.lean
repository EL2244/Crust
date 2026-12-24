import EarlyWarning.Failure.Tables
import EarlyWarning.Failure.Types
import Shared.Probability.Concentration.Binomial

/-!
# Failure with independent entries (Step 4 of Section 8.2)

The number of correct entries is binomial, and given that number, so is the number of incorrect ones. The kernel adds up
the terms of this trinomial sum in which decoding succeeds.
-/

namespace EarlyWarning.Failure
open Finset

/-- The probability that an entry is not erased, given that it is not correct. -/
noncomputable def kept : ℝ := (M - 1) / (q - 1)

/-- One coin says whether an entry is correct. If it is not, another says whether it escapes erasure. -/
def ofCoins (correct kept : Bool) : EntryType := if correct then .correct else if kept then .incorrect else .erased

theorem p_mem : 0 ≤ p ∧ p ≤ 1 := by norm_num [p]

theorem kept_mem : 0 ≤ kept ∧ kept ≤ 1 := by norm_num [kept, M_eq, q_eq]

theorem ν_eq_coins : ν = ((coin p).prod (coin kept)).map fun coins => ofCoins coins.1 coins.2 := Law.ext' fun φ => by
  rw [Law.ex_eq_sum_mass, sum_entryType, Law.ex_map, Law.ex_prod]
  simp only [ex_coin p_mem.1 p_mem.2, ex_coin kept_mem.1 kept_mem.2]
  norm_num [ofCoins, EntryType.chance, kept, M_eq, q_eq]
  ring

theorem pr_trinomial (ι : Type) [Fintype ι] (E : ℕ → ℕ → Prop) :
    ((ν.iid ι).pr fun types => E #{i | types i = .correct} #{i | types i = .incorrect}) =
      (binomial (Fintype.card ι) p).ex fun c => (binomial (Fintype.card ι - c) kept).pr (E c) := by
  have heads {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (S : Finset ι) :
      binomial #S r = ((coin r).iid ι).map fun x => #{i ∈ S | x i = true} := by
    rw [Law.iid_map_count (coin r) S (· = true), pr_coin h.1 h.2]
  rw [ν_eq_coins, Law.iid, Law.pi_map, Law.pi_prod, Law.pr_map, Law.pr_map, Law.pr_prod, ← card_univ, heads p_mem, Law.ex_map]
  refine Law.ex_congr _ fun first => ?_
  rw [← Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not (s := univ) fun i => first i = true), heads kept_mem, Law.pr_map]
  refine Law.pr_congr _ fun second => iff_of_eq (congrArg₂ E (congrArg card ?_) (congrArg card ?_)) <;> ext i <;>
    cases h : first i <;> cases h' : second i <;> simp [ofCoins, h, h']

/-- The first probabilities of the binomial distribution with `N` trials and the odds `a : b`. -/
def binomialTable (N a b length : ℕ) : List ℕ :=
  (List.range' 0 length).map fun c =>
    scale * (N.descFactorial c / c.factorial) * (a ^ c * b ^ (N - c)) / (a + b) ^ (c + (N - c))

theorem below_binomialTable {a b : ℕ} {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (heads : r = a / (a + b)) (tails : 1 - r = b / (a + b))
    (N length : ℕ) : Below (binomialTable N a b length) (binomial N r) := by
  refine below_of_le_mass (fun c => Nat.cast_div_le.trans_eq ?_) length
  rw [mass_binomial h.1 h.2, tails, heads, div_pow, div_pow, div_mul_div_comm, ← pow_add,
    ← Nat.choose_eq_descFactorial_div_factorial]
  push_cast
  simp only [mul_div_assoc, mul_assoc]

/-- The terms with fewer than 50 correct and 14 incorrect entries are enough. -/
theorem trinomial_evaluated : 887900 ≤ lowerMean (binomialTable 225 105417 894583 50) fun correct =>
    lowerMean (binomialTable (225 - correct) 756 64764 14) fun incorrect => if incorrect + K ≤ correct then 1000000 else 0 := by
  rw [K_eq]
  decide +kernel

theorem pr_not_decodable_independent : (((ν.iid (Fin J)).iid (Fin J)).pr fun types => ¬Decodable types) ≤ 0.1121 := by
  have pairs : ν.iid (Fin J × Fin J) = ((ν.iid (Fin J)).iid (Fin J)).map fun types x => types x.2 x.1 := by
    rw [Law.iid, ← Law.pi_map_comp (fun _ : Fin J × Fin J => ν) Prod.swap_injective, Law.pi_uncurry]
    rfl
  have trinomial : ((ν.iid (Fin J)).iid (Fin J)).pr Decodable =
      (binomial 225 p).ex fun correct => (binomial (225 - correct) kept).pr (· + K ≤ correct) := by
    rw [← show Fintype.card (Fin J × Fin J) = 225 by rw [Fintype.card_prod, Fintype.card_fin, J_eq],
      ← pr_trinomial, pairs, Law.pr_map]
    rfl
  have inner (correct : ℕ) := (below_binomialTable (a := 756) (b := 64764) kept_mem (by norm_num [kept, M_eq, q_eq])
    (by norm_num [kept, M_eq, q_eq]) (225 - correct) 14).lowerMean_le
      (ψ := fun incorrect => if incorrect + K ≤ correct then 1000000 else 0)
      (φ := fun incorrect => 1000000 * if incorrect + K ≤ correct then 1 else 0) fun _ _ => by split_ifs <;> norm_num
  have outer := (Nat.cast_le.2 trinomial_evaluated).trans ((below_binomialTable (a := 105417) (b := 894583) p_mem
    (by norm_num [p]) (by norm_num [p]) 225 50).lowerMean_le fun correct _ => inner correct)
  simp only [Law.ex_const_mul, ← Law.pr_eq, Nat.cast_ofNat] at outer
  rw [Law.pr_not, trinomial]
  linarith

end EarlyWarning.Failure
