import Shared.Probability.Basic

/-!
# The covering lemma (Lemma 6.11)

An execution `ω` has pieces `v ω j` and an input `z ω`. We sample a list for each `j`, independently, and ask how many
inputs have an execution with all its pieces in the lists. If no combination of pieces is concentrated on one input,
the answer is many. The proof is a second-moment calculation.
-/

noncomputable section

namespace CostOfPrivacy

open Finset Classical

variable {Ω ι V Z : Type} [Fintype ι] [Fintype Z]

/-- Independent lists, the `j`th of which has `t j` independent samples from `Q j`. -/
def lists (Q : ι → Law V) (t : ι → ℕ) : Law (∀ j, Fin (t j) → V) := Law.pi fun j => (Q j).iid (Fin (t j))

/-- The inputs of the possible executions in `G` that have all their pieces in the lists (Definition 6.10). -/
def covered (P : Law Ω) (G : Ω → Prop) (v : Ω → ι → V) (z : Ω → Z) {t : ι → ℕ} (L : ∀ j, Fin (t j) → V) : Finset Z :=
  {z₀ | ∃ ω ∈ P.support, G ω ∧ z ω = z₀ ∧ ∀ j, ∃ i, L j i = v ω j}

theorem mem_covered {P : Law Ω} {G : Ω → Prop} {v : Ω → ι → V} {z : Ω → Z} {t : ι → ℕ} {L : ∀ j, Fin (t j) → V}
    {z₀ : Z} : z₀ ∈ covered P G v z L ↔ ∃ ω ∈ P.support, G ω ∧ z ω = z₀ ∧ ∀ j, ∃ i, L j i = v ω j := by
  simp only [covered, mem_filter, mem_univ, true_and]

section OneList

variable {Q : Law V} {t : ℕ} {a a' : V}

/-- How often `a` is in the list, in proportion to how often it is expected. -/
def frequency (Q : Law V) (L : Fin t → V) (a : V) : ℝ := (∑ i, if L i = a then 1 else 0) / (t * Q.mass a)

private theorem ex_hit (i : Fin t) : ((Q.iid (Fin t)).ex fun L => if L i = a then 1 else 0) = Q.mass a :=
  (Law.ex_pi_apply (fun _ => Q) i fun b : V => if b = a then 1 else 0).trans (Q.pr_eq (· = a)).symm

theorem ex_frequency (ht : 0 < t) (ha : 0 < Q.mass a) : (Q.iid (Fin t)).ex (frequency Q · a) = 1 := by
  simp only [frequency, Law.ex_div_const, Law.ex_sum, ex_hit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact div_self (mul_pos (Nat.cast_pos.2 ht) ha).ne'

theorem ex_frequency_mul (ht : 0 < t) (ha : 0 < Q.mass a) (ha' : 0 < Q.mass a') :
    ((Q.iid (Fin t)).ex fun L => frequency Q L a * frequency Q L a') ≤
      (if a' = a then 1 else 0) / (t * Q.mass a) + 1 := by
  have pair (i i' : Fin t) : ((Q.iid (Fin t)).ex fun L => (if L i = a then 1 else 0) * if L i' = a' then 1 else 0) ≤
      (if i = i' then (if a' = a then 1 else 0) * Q.mass a else 0) + Q.mass a * Q.mass a' := by
    by_cases h : i = i'
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [ite_eq_left h, ← h, ← ex_hit (Q := Q) i, ← Law.ex_const_mul]
      exact Law.ex_mono _ fun L => by split_ifs <;> simp_all
    · rw [ite_eq_right h, zero_add, Law.ex_pi_update _ i']
      simp only [Function.update_self, Function.update_of_ne h, Law.ex_const_mul, Law.ex_mul_const, ex_hit]
      rw [← Law.pr_eq]; rfl
  have t_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  simp only [frequency, div_mul_div_comm, Law.ex_div_const, sum_mul_sum, Law.ex_sum]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun i _ => sum_le_sum fun i' _ => pair i i').trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs with h
  · rw [h]; field_simp
  · ring

end OneList

variable {P : Law Ω} {G : Ω → Prop} {v : Ω → ι → V} {z : Ω → Z} {Q : ι → Law V} {t : ι → ℕ} {θ : ι → ℝ} {M : ℝ}

/-- Two tuples tend to appear in the lists together only to the extent that they share pieces. -/
theorem ex_prod_frequency_mul (ht : ∀ j, 0 < t j) {a a' : ι → V} (ha : ∀ j, 0 < (Q j).mass (a j))
    (ha' : ∀ j, 0 < (Q j).mass (a' j)) :
    ((lists Q t).ex fun L => (∏ j, frequency (Q j) (L j) (a j)) * ∏ j, frequency (Q j) (L j) (a' j)) ≤
      ∑ I : Finset ι, (if ∀ j ∈ I, a' j = a j then 1 else 0) / ∏ j ∈ I, t j * (Q j).mass (a j) := by
  simp only [← prod_mul_distrib, lists]
  rw [Law.ex_pi_prod _ fun j (L : Fin (t j) → V) => frequency (Q j) L (a j) * frequency (Q j) L (a' j)]
  refine (prod_le_prod₀ (fun j _ => ?_) fun j _ => ex_frequency_mul (ht j) (ha j) (ha' j)).trans_eq ?_
  · exact Law.ex_nonneg _ _ fun L => by unfold frequency; positivity
  rw [prod_add_one, powerset_univ]
  refine sum_congr rfl fun I _ => ?_
  rw [prod_div_distrib, prod_boole]
  split_ifs <;> rfl

/-- **The covering lemma.** Suppose that, on `G`, the pieces in `I` together with an input are at most `β I` times as
likely as those pieces are among independent samples. Then the lists cover `P(G) / ∑ (β I / t I)` inputs on average. -/
theorem covering {β : Finset ι → ℝ} (hβ : ∀ I, 0 ≤ β I) (empty : 0 < β ∅) (ht : ∀ j, 0 < t j)
    (spread : ∀ ω ∈ P.support, G ω → ∀ I : Finset ι,
      P.pr (fun ω' => (∀ j ∈ I, v ω' j = v ω j) ∧ z ω' = z ω) ≤ β I * ∏ j ∈ I, (Q j).mass (v ω j)) :
    P.pr G / ∑ I, β I / ∏ j ∈ I, (t j : ℝ) ≤ (lists Q t).ex fun L => #(covered P G v z L) := by
  have t_pos (j) : (0 : ℝ) < t j := Nat.cast_pos.2 (ht j)
  have possible (ω) (hω : ω ∈ P.support) (hG : G ω) (j) : 0 < (Q j).mass (v ω j) := by
    have := (Law.pr_pos_iff.2 ⟨ω, hω, fun _ _ => rfl, rfl⟩).trans_le (spread ω hω hG {j})
    rw [prod_singleton] at this
    exact pos_of_mul_pos_right this (hβ _)
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ I, β I / ∏ j ∈ I, (t j : ℝ) := ⟨_, rfl⟩
  have c_pos : 0 < c := hc ▸ sum_pos' (fun I _ => div_nonneg (hβ I) (prod_nonneg fun j _ => (t_pos j).le))
    ⟨∅, mem_univ _, by simpa using empty⟩
  -- `W L ω` is how strongly the lists represent `ω`, and `Y L z₀` is how strongly they represent the input `z₀`.
  let W (L : ∀ j, Fin (t j) → V) (ω : Ω) : ℝ := if G ω then ∏ j, frequency (Q j) (L j) (v ω j) else 0
  let Y (L : ∀ j, Fin (t j) → V) (z₀ : Z) : ℝ := P.ex fun ω => if z ω = z₀ then W L ω else 0
  have sum_mul_Y (L) (φ : Z → ℝ) : ∑ z₀, Y L z₀ * φ z₀ = P.ex fun ω => W L ω * φ (z ω) := by
    simp only [Y, ← Law.ex_mul_const, ← Law.ex_sum, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  have first : ((lists Q t).ex fun L => ∑ z₀, Y L z₀ * 1) = P.pr G := by
    simp only [sum_mul_Y]
    rw [Law.ex_comm, Law.pr_eq]
    refine Law.ex_congr_support _ fun ω hω => ?_
    by_cases hG : G ω
    · simp only [W, ite_eq_left hG, mul_one, lists]
      rw [Law.ex_pi_prod _ fun j L => frequency (Q j) L (v ω j)]
      exact prod_eq_one fun j _ => ex_frequency (ht j) (possible ω hω hG j)
    · simp [W, hG]
  have second : ((lists Q t).ex fun L => ∑ z₀, Y L z₀ * Y L z₀) ≤ c * P.pr G := by
    simp only [sum_mul_Y]
    rw [Law.ex_comm, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono_support _ fun ω hω => ?_
    by_cases hG : G ω
    swap; · simp [W, hG]
    have den_pos (I : Finset ι) : 0 < ∏ j ∈ I, t j * (Q j).mass (v ω j) :=
      prod_pos fun j _ => mul_pos (t_pos j) (possible ω hω hG j)
    calc _ = P.ex fun ω' => (lists Q t).ex fun L => W L ω * if z ω' = z ω then W L ω' else 0 := by
          rw [Law.ex_comm]; simp only [Y, Law.ex_const_mul]
      _ ≤ P.ex fun ω' => ∑ I : Finset ι,
            (if (∀ j ∈ I, v ω' j = v ω j) ∧ z ω' = z ω then 1 else 0) / ∏ j ∈ I, t j * (Q j).mass (v ω j) := by
          refine Law.ex_mono_support _ fun ω' hω' => ?_
          by_cases h : z ω' = z ω ∧ G ω'
          · simp only [W, ite_eq_left hG, ite_eq_left h.2, h.1, ite_true, and_true]
            exact ex_prod_frequency_mul ht (possible ω hω hG) (possible ω' hω' h.2)
          · refine le_of_eq_of_le ?_ (sum_nonneg fun I _ => div_nonneg (by positivity) (den_pos I).le)
            simp only [W, ← ite_and, ite_eq_right h, mul_zero, Law.ex_const]
      _ ≤ ∑ I : Finset ι, β I / ∏ j ∈ I, (t j : ℝ) := by
          rw [Law.ex_sum]
          refine sum_le_sum fun I _ => ?_
          rw [Law.ex_div_const, ← Law.pr_eq, div_le_iff₀ (den_pos I), prod_mul_distrib, ← mul_assoc,
            div_mul_cancel₀ _ (prod_pos fun j _ => t_pos j).ne']
          exact spread ω hω hG I
      _ = _ := by simp only [hc, ite_eq_left hG, mul_one]
  -- An input that is represented at all is covered.
  have pointwise (L) : 2 * c * ∑ z₀, Y L z₀ * 1 - ∑ z₀, Y L z₀ * Y L z₀ ≤ c ^ 2 * #(covered P G v z L) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_subset (subset_univ (covered P G v z L)), mul_comm (c ^ 2), ← nsmul_eq_mul]
    · exact sum_le_card_nsmul _ _ _ fun z₀ _ => by linarith [sq_nonneg (c - Y L z₀)]
    · intro z₀ _ missed
      suffices Y L z₀ = 0 by simp [this]
      refine (Law.ex_congr_support _ fun ω hω => ?_).trans (P.ex_const 0)
      simp only [W, ite_eq_right_iff]
      intro hz hG
      obtain ⟨j, hj⟩ := not_forall.1 fun h => missed (mem_covered.2 ⟨ω, hω, hG, hz, h⟩)
      exact prod_eq_zero (mem_univ j) (by rw [frequency, sum_eq_zero fun i _ => ite_eq_right fun h => hj ⟨i, h⟩, zero_div])
  have total := (lists Q t).ex_mono pointwise
  rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul, first] at total
  rw [← hc, div_le_iff₀' c_pos]
  exact le_of_mul_le_mul_left (by linarith) c_pos

/-- The form that the bounds use, where `β I = ∏ θ j / M`. Lists of length about `θ j` cover about `M P(G)` inputs. -/
theorem covering_prod (hM : 0 < M) (hθ : ∀ j, 0 ≤ θ j) (ht : ∀ j, 0 < t j)
    (spread : ∀ ω ∈ P.support, G ω → ∀ I : Finset ι,
      M * P.pr (fun ω' => (∀ j ∈ I, v ω' j = v ω j) ∧ z ω' = z ω) ≤ ∏ j ∈ I, θ j * (Q j).mass (v ω j)) :
    M * P.pr G ≤ (∏ j, (θ j / t j + 1)) * (lists Q t).ex fun L => #(covered P G v z L) := by
  have cover := covering (P := P) (G := G) (v := v) (z := z) (Q := Q) (β := fun I => (∏ j ∈ I, θ j) / M)
    (fun I => div_nonneg (prod_nonneg fun j _ => hθ j) hM.le) (by simpa using hM) ht fun ω hω hG I => by
      rw [div_mul_eq_mul_div, le_div_iff₀' hM, ← prod_mul_distrib]; exact spread ω hω hG I
  have pos : 0 < ∏ j, (θ j / t j + 1) := prod_pos fun j _ => by linarith [div_nonneg (hθ j) (Nat.cast_nonneg (t j))]
  simp only [div_right_comm _ M, ← prod_div_distrib, ← sum_div] at cover
  rwa [← powerset_univ, ← prod_add_one, div_div_eq_mul_div, div_le_iff₀' pos, mul_comm] at cover

end CostOfPrivacy
