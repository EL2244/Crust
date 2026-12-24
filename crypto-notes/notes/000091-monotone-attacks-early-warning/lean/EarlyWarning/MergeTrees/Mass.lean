import EarlyWarning.Definitions.MergeTrees
import EarlyWarning.Background.RandomCode
import EarlyWarning.MergeTrees.Norms
import Shared.LinearAlgebra.Numerical

/-!
# Any one nonzero vector is very unlikely

The paper evaluates the norm of `μ_v` from the Markov chain of the weight. A bound in closed form is just as good: a vector of weight `w`
has probability at most about `2 ^ (-v) (2 v / (n q)) ^ w`, and the sum of the `p`-th powers of these bounds is a product.
-/

noncomputable section
namespace EarlyWarning.Merging

/-- A little more than the probability that an error leaves `m` given entries as they are. The factor 1.012 bounds `(1 + 2 / n) ^ t`,
which is what all the other errors gain when one entry no longer has to be avoided. -/
def miss (m : ℝ) : ℝ := 1 - m * (1 - 1.012 / 65521) / 65536

/-- A little more than `2 / (n q)`. -/
def hit : ℝ := 2.024 / (65521 * 65536)

theorem hit_pos : 0 < hit := by norm_num [hit]

theorem half_le_miss {m : ℝ} (h : m ≤ 32768) : 1 / 2 ≤ miss m := by norm_num [miss]; linarith

theorem miss_pred_pow_le {m : ℝ} (h : m ≤ 32768) {v : ℕ} (hv : v ≤ 384) : miss (m - 1) ^ v ≤ 1.012 * miss m ^ v := by
  have := half_le_miss h
  calc miss (m - 1) ^ v ≤ ((1 + 2 / 65536) * miss m) ^ v :=
        pow_le_pow_left₀ (le_trans (by norm_num) (half_le_miss (by linarith))) (by norm_num [miss]; linarith) v
    _ ≤ 1.012 * miss m ^ v := by
        rw [mul_pow]
        gcongr
        exact (pow_le_pow_right₀ (by norm_num) hv).trans (by numerical)

/-- The probability that the sum of `v` errors agrees with `x` on `I`. -/
def agrees (x : ErrorVector) (v : ℕ) (I : Finset Position) : ℝ := (χ v).pr fun e => ∀ i ∈ I, e i = x i

/-- An error at a position of `I` makes that entry uniform. -/
theorem agrees_succ (x : ErrorVector) (v : ℕ) (I : Finset Position) :
    agrees x (v + 1) I = ((∑ i ∈ I, agrees x v (I.erase i)) / 65521 + (65536 - I.card) * agrees x v I) / 65536 := by
  classical
  let after (i : Position) : ℝ := (χ v).ex fun e => (unif 𝔽).pr fun a => ∀ j ∈ I, (Pi.single i a + e : ErrorVector) j = x j
  have inside (i) (hi : i ∈ I) : after i = agrees x v (I.erase i) / 65521 := by
    rw [agrees, Law.pr_eq, ← Law.ex_div_const]
    refine Law.ex_congr _ fun e => ?_
    have event (a : 𝔽) : (∀ j ∈ I, (Pi.single i a + e : ErrorVector) j = x j) ↔ a = x i - e i ∧ ∀ j ∈ I.erase i, e j = x j := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.forall_mem_insert, Pi.add_apply, Pi.single_eq_same, eq_sub_iff_add_eq]
      exact and_congr_right' (forall₂_congr fun j hj => by rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_add])
    split_ifs with h
    · rw [Law.pr_congr _ fun a => (event a).trans (and_iff_left h), pr_unif_eq, card_field, q_eq, Nat.cast_ofNat]
    · rw [Law.pr_eq_zero _ fun a ha => h ((event a).1 ha).2, zero_div]
  have outside (i) (hi : i ∈ Iᶜ) : after i = agrees x v I := by
    have event (a : 𝔽) (e : ErrorVector) : (∀ j ∈ I, (Pi.single i a + e : ErrorVector) j = x j) ↔ ∀ j ∈ I, e j = x j :=
      forall₂_congr fun j hj => by rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj (Finset.mem_compl.1 hi)), zero_add]
    simp only [after, event]
    exact Law.ex_congr _ fun e => Law.ex_const _ _
  have : agrees x (v + 1) I = (unif Position).ex after := by
    rw [agrees, χ_succ, Law.pr_bind, ex_unif_pair]
    exact Law.ex_congr _ fun i => Law.ex_comm _ _ _
  rw [this, ex_unif, ← Finset.sum_add_sum_compl I, Finset.sum_congr rfl inside, Finset.sum_congr rfl outside, Finset.sum_const,
    Finset.card_compl, nsmul_eq_mul, Nat.cast_sub I.card_le_univ, card_position, Nat.cast_ofNat, Finset.sum_div]

theorem agrees_le (x : ErrorVector) {v : ℕ} (hv : v ≤ 384) {I : Finset Position} (hI : (I.card : ℝ) ≤ 32768) :
    agrees x v I ≤ miss I.card ^ v * (v * hit) ^ (I.filter (x · ≠ 0)).card := by
  induction v generalizing I with
  | zero =>
    rcases (I.filter (x · ≠ 0)).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h, Finset.card_empty, pow_zero, pow_zero, one_mul]
      exact Law.pr_le_one _ _
    · rw [Finset.mem_filter] at hi
      rw [agrees, χ_zero, Law.pr_pure, ite_eq_right fun h => hi.2 (h i hi.1).symm, pow_zero, one_mul, Nat.cast_zero, zero_mul]
      exact pow_nonneg le_rfl _
  | succ v ih =>
    have half := half_le_miss hI
    have base : 0 ≤ v * hit := mul_nonneg v.cast_nonneg hit_pos.le
    have R_nonneg : 0 ≤ miss I.card ^ v := pow_nonneg (by linarith) v
    have same := ih (by omega) hI
    generalize hw : (I.filter (x · ≠ 0)).card = w at same ⊢
    have fewer (i) (hi : i ∈ I) : agrees x v (I.erase i) ≤
        1.012 * miss I.card ^ v * ((v * hit) ^ w + if x i ≠ 0 then (v * hit) ^ (w - 1) else 0) := by
      have card : ((I.erase i).card : ℝ) = I.card - 1 := by rw [← Finset.card_erase_add_one hi, Nat.cast_succ, add_sub_cancel_right]
      refine (ih (by omega) (by linarith)).trans (mul_le_mul (card ▸ miss_pred_pow_le hI (by omega)) ?_ (pow_nonneg base _) (by linarith))
      rw [Finset.filter_erase]
      split_ifs with h
      · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hi, h⟩), hw]
        exact le_add_of_nonneg_left (pow_nonneg base _)
      · rw [Finset.erase_eq_of_notMem (s := I.filter (x · ≠ 0)) (a := i) fun mem => h (Finset.mem_filter.1 mem).2, hw, add_zero]
    have sum := Finset.sum_le_sum fewer
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, hw, nsmul_eq_mul,
      nsmul_eq_mul] at sum
    have others := mul_le_mul_of_nonneg_left same (show (0 : ℝ) ≤ 65536 - I.card by linarith)
    have gain := mul_le_mul_of_nonneg_right half (mul_nonneg R_nonneg (mul_nonneg w.cast_nonneg (pow_nonneg base (w - 1))))
    rw [agrees_succ, Nat.cast_succ, add_one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_add_mul_le_add_pow base (by linarith [hit_pos]) w) (pow_nonneg (by linarith) _))
    rw [pow_succ]
    generalize miss I.card ^ v = R, (v * hit) ^ w = X, (v * hit) ^ (w - 1) = Y at sum others gain ⊢
    rw [miss] at gain ⊢
    rw [hit]
    norm_num only at sum others gain ⊢
    linarith

theorem mass_firstEntries_le {v : ℕ} (hv : v ≤ 384) (x : Fin (k - 24) → 𝔽) :
    (firstEntries v).mass x ≤ miss 32744 ^ v * (v * hit) ^ hammingNorm x := by
  obtain ⟨first, h⟩ : ∃ first : Fin (k - 24) ↪ Position, ∀ i, .inl (i.castLE (Nat.sub_le k 24)) = first i :=
    ⟨⟨_, Sum.inl_injective.comp (Fin.castLE_injective (Nat.sub_le k 24))⟩, fun _ => rfl⟩
  have card : ((Finset.univ.map first).card : ℝ) = 32744 := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, k_eq]; norm_num
  have := agrees_le (Function.extend first x 0) hv (I := Finset.univ.map first) (by rw [card]; norm_num)
  rw [card, Finset.filter_map, Finset.card_map] at this
  simpa only [agrees, firstEntries, Law.mass_map, h, funext_iff, Finset.forall_mem_map, Finset.mem_univ, forall_const,
    first.injective.extend_apply, Function.comp_def, hammingNorm] using this

/-- The factor by which `‖μ_v‖_p` can exceed `2 ^ (-v)`, for up to `w` errors. -/
def excess (w : ℕ) (p : ℝ) : ℝ := (2 * miss 32744) ^ w * Real.exp (32744 * (65520 * (w * hit) ^ p) / p)

theorem norm_firstEntries_le {v w d : ℕ} (hv : v ≤ w) (hw : w ≤ 384) (hd : 1 ≤ d) :
    ‖WithLp.toLp (1 + 1 / d) (firstEntries v).mass‖ ≤ excess w (1 + 1 / d) / 2 ^ v := by
  have half := half_le_miss (m := 32744) (by norm_num)
  have := hit_pos
  refine (norm_mass_le (by positivity) (by positivity) hd (mass_firstEntries_le (hv.trans hw))).trans ?_
  rw [Fintype.card_fin, card_field, show ((k - 24 : ℕ) : ℝ) = 32744 by norm_num [k_eq],
    show ((q - 1 : ℕ) : ℝ) = 65520 by norm_num [q_eq], le_div_iff₀' (by positivity), ← mul_assoc, ← mul_pow, excess]
  gcongr
  linarith

end EarlyWarning.Merging
