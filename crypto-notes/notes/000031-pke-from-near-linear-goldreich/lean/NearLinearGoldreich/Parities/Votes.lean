import NearLinearGoldreich.Parities.Chance
import NearLinearGoldreich.Parities.SmallCircuits

/-! # The vote on the bits of the key (Lemma 7.4)

We have a guess for the parity of a tuple. If a sample has j as its first position, we replace j by a fixed position j₀.
The guess for the new tuple, plus the label of the sample, is a vote for the sum of the key bits j and j₀. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)

/-- A key of 2^v bits, indexed by strings. -/
abbrev Secret (v : ℕ) : Type := V v → F2
/-- A tuple of k positions. -/
abbrev Tuple (v k : ℕ) : Type := Fin k → V v

variable {v k r : ℕ} {J S N : Type} [Fintype J] [Fintype S] [Nonempty S] [Finite N] [Nonempty N]

/-- The parity of the key x on the tuple a. -/
def xorAt (x : Secret v) (a : Tuple v k) : F2 := ∑ l, x (a l)

/-- A tuple and its noisy parity. -/
def sample (ν : N → F2) (x : Secret v) (o : Tuple v k × N) : Tuple v k × F2 := (o.1, xorAt x o.1 + ν o.2)

theorem xorAt_add (x x' : Secret v) (a : Tuple v k) : xorAt (x + x') a = xorAt x a + xorAt x' a := sum_add_distrib

theorem xorAt_update (x : Secret v) (a : Tuple v (r + 1)) (j : V v) : xorAt x (update a 0 j) = x j + (x (a 0) + xorAt x a) := by
  simp only [xorAt, Fin.sum_univ_succ, update_self, update_of_ne (Fin.succ_ne_zero _)]
  rw [← add_assoc (x (a 0)), CharTwo.add_self_eq_zero, zero_add]

/-- The samples whose first position is j are a fraction 2^-v. -/
theorem ex_first_position (F : Tuple v (r + 1) → ℝ) (j j₀ : V v) :
    ((unif (Tuple v (r + 1))).ex fun a => (if a 0 = j then 1 else 0) * F (update a 0 j₀)) =
      1 / 2 ^ v * (unif (Tuple v (r + 1))).ex fun a => F (update a 0 j₀) := by
  rw [ex_update 0, ← Law.ex_const_mul]
  refine ex_congr _ fun a => ?_
  simp only [update_self, update_idem, mul_comm _ (F _)]
  rw [Law.ex_const_mul, ← Law.pr_eq, pr_unif_eq]
  simp

/-- The key that the samples s vote for. The guess has coins in S, and all their values vote. A sample with another first
position abstains, by casting one vote each way. -/
def vote (guess : Tuple v (r + 1) → S → F2) (s : J → Tuple v (r + 1) × F2) (j₀ : V v) (flip : F2) : Secret v := fun j =>
  most fun q : J × S × F2 => if (s q.1).1 0 = j then guess (update (s q.1).1 0 j₀) q.2.1 + ((s q.1).2 + flip) else q.2.2

/-- **Lemma 7.4.** Let ψ be the mean sign of the guess. It is enough that its correlation with the parity is a quarter of
its largest value, however small that is. -/
theorem vote_finds_key {ν : N → F2} {Q : ℕ} (noise : 1 ≤ bias ν * Q) (many : 128 * (v + 1) * Q ^ 2 * 2 ^ v ≤ Fintype.card J)
    {guess : Tuple v (r + 1) → S → F2} {ψ : Tuple v (r + 1) → ℝ} (hψ : ∀ a, ((unif S).ex fun c => sign (guess a c)) = ψ a)
    {x : Secret v} {μ : ℝ} (pos : 0 < μ) (bounded : ∀ a, |ψ a| ≤ μ) (correlated : μ / 4 ≤ |(unif _).ex fun a => ψ a * sign (xorAt x a)|) :
    1 / 2 ≤ (unif (J → Tuple v (r + 1) × N)).pr fun ω => ∃ j₀ flip, vote guess (fun i => sample ν x (ω i)) j₀ flip = x := by
  have Q1 : (1 : ℝ) ≤ Q := noise.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_le.1 (abs_bias_le ν)).2)
  have Q0 : (0 : ℝ) < Q := by linarith
  -- Fix a first position j₀ that keeps the correlation, and the sign σ of this correlation.
  obtain ⟨j₀, best⟩ := Finite.exists_max fun j : V v =>
    |(unif (Tuple v (r + 1))).ex fun a => ψ (update a 0 j) * sign (xorAt x (update a 0 j))|
  rw [ex_update 0, Law.ex_comm] at correlated
  obtain ⟨σ, hσ⟩ : ∃ σ, μ / 4 ≤ sign σ * (unif (Tuple v (r + 1))).ex fun a => ψ (update a 0 j₀) * sign (xorAt x (update a 0 j₀)) :=
    (le_abs.1 (correlated.trans (abs_ex_le _ best))).elim (fun h => ⟨0, by rwa [F2.sign_zero, one_mul]⟩)
      fun h => ⟨1, by rwa [F2.sign_one, neg_one_mul]⟩
  -- X is the net vote of one sample for the right value of bit j.
  let F (a : Tuple v (r + 1)) : ℝ := μ⁻¹ * (sign σ * (ψ a * sign (xorAt x a)))
  let X (j : V v) (o : Tuple v (r + 1) × N) : ℝ := (if o.1 0 = j then 1 else 0) * F (update o.1 0 j₀) * sign (ν o.2)
  have size (j o) : |X j o| ≤ if o.1 0 = j then 1 else 0 := by
    simp only [X, F, abs_mul, F2.abs_sign, mul_one, one_mul]
    split_ifs
    · rw [abs_one, one_mul, abs_of_pos (inv_pos.2 pos)]
      exact (mul_le_mul_of_nonneg_left (bounded _) (inv_pos.2 pos).le).trans_eq (inv_mul_cancel₀ pos.ne')
    · simp
  have size' (j o) : |X j o| ≤ 1 := (size j o).trans (by split_ifs <;> norm_num)
  have rarely (j : V v) : ((unif (J → Tuple v (r + 1) × N)).pr fun ω => ∑ i, X j (ω i) ≤ 0) ≤ (1 / 2) ^ (v + 1) := by
    refine pr_sum_nonpos (p := 1 / 2 ^ v) (β := 1 / Q / 4) (size' j) (by positivity) (by linarith [(div_le_one Q0).2 Q1]) ?_ ?_ ?_
    · have share := ex_first_position (r := r) (fun _ => 1) j j₀
      simp only [Law.ex_const, mul_one] at share
      rw [ex_unif_pair, ← share]
      exact Law.ex_mono _ fun a => Law.ex_le_const _ fun c =>
        (sq_abs _).ge.trans ((sq _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (size' j _)).trans (size j (a, c))))
    · have mean : (unif _).ex (X j) = bias ν * (1 / 2 ^ v * (unif (Tuple v (r + 1))).ex fun a => F (update a 0 j₀)) := by
        rw [← ex_first_position F j, ← Law.ex_const_mul, ex_unif_pair]
        exact ex_congr _ fun a =>
          ((unif N).ex_const_mul ((if a 0 = j then 1 else 0) * F (update a 0 j₀)) fun c => sign (ν c)).trans (mul_comm _ _)
      have quarter : 1 / 4 ≤ (unif (Tuple v (r + 1))).ex fun a => F (update a 0 j₀) := by
        simp only [F, Law.ex_const_mul]
        linarith [mul_le_mul_of_nonneg_left hσ (inv_pos.2 pos).le, inv_mul_cancel₀ pos.ne']
      have low : 1 / (Q : ℝ) ≤ bias ν := (div_le_iff₀ Q0).2 noise
      have := mul_le_mul_of_nonneg_right (mul_le_mul low quarter (by norm_num) (le_trans (by positivity) low))
        (show (0 : ℝ) ≤ 1 / 2 ^ v by positivity)
      exact (le_of_eq (by ring)).trans (this.trans (le_of_eq (by rw [mean]; ring)))
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 many) (by positivity))
      push_cast
      field_simp
      ring
  have right (ω : J → Tuple v (r + 1) × N) (j : V v) (h : 0 < ∑ i, X j (ω i)) :
      vote guess (fun i => sample ν x (ω i)) j₀ (σ + x j₀) j = x j := by
    have card : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
    have all (a) : ∑ c, sign (guess a c) = ψ a * Fintype.card S := by
      rw [← hψ, ex_unif, expect_eq_sum_div_card, card_univ, div_mul_cancel₀ _ card.ne']
    refine most_eq ((mul_pos (mul_pos (mul_pos two_pos card) pos) h).trans_eq ?_)
    rw [Fintype.sum_prod_type, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type, F2.sum_univ, sample, X, F]
    by_cases first : (ω i).1 0 = j
    · simp only [first, ite_true, xorAt_update, F2.sign_add, sum_add_distrib, ← sum_mul, all]
      field_simp
      ring
    · simp [first]
  have fails := Law.pr_exists_le_card_mul_const _ rarely
  have half : (Fintype.card (V v) : ℝ) * (1 / 2) ^ (v + 1) = 1 / 2 := by
    rw [show (Fintype.card (V v) : ℝ) = 2 ^ v by simp, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  refine le_trans ?_ (Law.pr_mono _ (E := fun ω => ¬∃ j, ∑ i, X j (ω i) ≤ 0) fun ω none =>
    ⟨j₀, σ + x j₀, funext fun j => right ω j (not_le.1 fun h => none ⟨j, h⟩)⟩)
  rw [Law.pr_not]
  linarith

end NearLinearGoldreich.Recovery
