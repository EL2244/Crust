import AffineExtractors.Statements
import AffineExtractors.Rank.Coins
import AffineExtractors.Rank.Zeros
import Shared.Probability.Fourier.Cube

/-!
# Counting zeros by leading forms

This is Section 7, which proves the three facts about `ρ` from Section 2.

* It bounds the bias, because the number of ones is at least a rank (`Rank.Zeros`).
* Slicing cannot raise it (`Rank.Slicing`).
* For disjoint terms it is a probability (`Rank.SideBySide` and `Rank.Coins`).

Together they say that if one slice of the leading form is a sum of read-once formulas in disjoint variables, then the
whole function is at least as balanced as the XOR of that many coins. `Rank.Examples` does this for the circle of
Section 2.
-/

namespace AffineExtractors

open Finset MvPolynomial

/-- **Corollary 7.3.** The functions `g` and `g + 1` have the same leading form, so each is 1 with probability at least
`ρ`. -/
theorem rank_bounds_bias : RankBoundsBias := by
  intro 𝕃 _ _ N D g Q pos degree values
  have often (b : 𝔽₂) : ρ (homogeneousComponent D Q) ≤ (unif (BitString N)).pr fun x => ¬g x = b := by
    have := ρ_le_pr_ne_zero (Q := Q - C (algebraMap 𝔽₂ 𝕃 b)) (totalDegree_sub_le degree (by simp))
    rw [map_sub, homogeneousComponent_eq_zero D (C _) (by simpa using pos), sub_zero] at this
    simpa only [map_sub, eval_C, ← values, ne_eq, sub_eq_zero, (algebraMap 𝔽₂ 𝕃).injective.eq_iff] using this
  have ones := (often 0).trans (Law.pr_mono _ fun x => (by decide : ∀ b : 𝔽₂, ¬b = 0 → b = 1) (g x))
  have zeros := (often 1).trans_eq (Law.pr_not _ _)
  rw [bias, Law.ex_bitSign, abs_le]
  constructor <;> linarith

/-- **Lemma 7.4.** -/
theorem slicing_lowers_rank : SlicingLowersRank := fun _ _ _ _ _ _ _ Q _ linear =>
  ρ_bind₁_le (fun i => (linear i).coeff_eq_zero zero_ne_one) Q

/-- **Lemma 7.5.** -/
theorem rank_of_disjoint_forms : RankOfDisjointForms := fun _ _ _ _ _ _ _ _ _ pos pos' form form' disjoint =>
  ⟨ρ_mul disjoint, ρ_add disjoint (form.coeff_eq_zero pos.ne) (form'.coeff_eq_zero pos'.ne)⟩

theorem rank_of_variable : RankOfVariable := fun _ _ _ _ _ => ρ_X

/-! ## Correlation on the whole space -/

/-- The bound on the bias of a form does not notice terms of lower degree. -/
theorem uncorrelated_of_form {n d : ℕ} {Q : MvPolynomial (Fin n) 𝔽₂} (form : Q.IsHomogeneous (d + 1)) {ε : ℝ}
    (rank : 1 - 2 * ρ Q ≤ ε) : Uncorrelated (unif (BitString n)) d ε fun x => eval x Q := fun h ⟨H, low, values⟩ => by
  have := rank_bounds_bias 𝔽₂ n (d + 1) (fun x => eval x Q + h x) (Q + H) d.succ_pos
    (totalDegree_add_le form.totalDegree_le (low.trans d.le_succ)) fun x => by simp [values]
  rw [map_add, homogeneousComponent_eq_self form, homogeneousComponent_eq_zero _ H (Nat.lt_succ_of_le low),
    add_zero] at this
  exact this.trans rank

/-- `Ψ R` is a form of degree `R`. -/
theorem isHomogeneous_Ψ_of_linear {σ 𝕃 : Type} [Field 𝕃] {R : ℕ} (pos : 0 < R) {y : ℕ → MvPolynomial σ 𝕃}
    (linear : ∀ e, (y e).IsHomogeneous 1) : (Ψ R y).IsHomogeneous R := by
  induction R using halving_induction generalizing y with
  | leaf R h => exact Ψ_leaf h y ▸ le_antisymm pos h ▸ linear 0
  | node R h left right =>
    rw [Ψ_node h]
    refine .sum _ _ _ fun i _ => ?_
    exact fun s hs => ((left (by omega) fun e => linear _).mul (right (by omega) fun e => linear _) hs).trans (by omega)

/-- **Corollary 7.8.** Each copy of the formula is a coin of bias at most `1/5`. -/
theorem correlation_of_copies : CorrelationOfCopies := by
  intro n R s pos fits
  let y (i : ℕ) : MvPolynomial (Fin n) 𝔽₂ := if h : i < n then X ⟨i, h⟩ else 0
  have linear (i) : (y i).IsHomogeneous 1 := by by_cases h : i < n <;> simp [y, h, isHomogeneous_X, isHomogeneous_zero]
  have bit {i} (h : i < n) : IsCoin {v | v.val = i} 0.4 (y i) := by
    simpa only [y, dite_eq_left h] using (IsCoin.var (𝕃 := 𝔽₂) (⟨i, h⟩ : Fin n)).mono (by simp) (by norm_num)
  have copy (j) (hj : j ∈ range s) : IsCoin {v | v.val / leaves R = j} 0.4 (Ψ R fun e => y (leaves R * j + e)) := by
    have : leaves R * j + leaves R ≤ leaves R * s := Nat.mul_le_mul_left _ (mem_range.1 hj)
    refine (IsCoin.formula R (fun e he => bit (i := leaves R * j + e) (by omega))
      fun _ _ _ _ _ h h' => add_left_cancel (Eq.trans (Eq.symm h) h')).mono (fun v ⟨e, he, hv⟩ => ?_) le_rfl
    rw [Set.mem_ofPred_eq, hv, Nat.mul_add_div (leaves_pos R), Nat.div_eq_of_lt he, add_zero]
  have rank := (IsCoin.sum copy fun _ _ _ _ _ h h' => Eq.trans (Eq.symm h) h').le_rank
  rw [card_range, show (1 - 2 * 0.4 : ℝ) = 1 / 5 by norm_num] at rank
  have form : (∑ j ∈ range s, Ψ R fun e => y (leaves R * j + e)).IsHomogeneous (R - 1 + 1) := by
    rw [Nat.sub_add_cancel pos]
    exact .sum _ _ _ fun j _ => isHomogeneous_Ψ_of_linear pos fun e => linear _
  simpa only [map_sum, map_Ψ, y, apply_dite, eval_X, map_zero] using
    uncorrelated_of_form form (ε := (1 / 5) ^ s) (by linarith)

end AffineExtractors
