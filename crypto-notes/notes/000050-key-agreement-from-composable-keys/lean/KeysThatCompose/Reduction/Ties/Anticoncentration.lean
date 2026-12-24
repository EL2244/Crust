import KeysThatCompose.Background.RandomPermutations
import Shared.Probability.Concentration.LittlewoodOfford
import Shared.Probability.Part

/-!
# A sum over a random set is rarely zero

Integer weights are dealt to the letters at random, and are summed over a set `A`. Suppose that many of the weights are
zero and many are not. Pair off letters inside `A` with letters outside. Then many pairs have two different weights.
Exchanging the letters of such a pair changes the sum, so by Sperner's theorem, in the form of Littlewood and Offord,
random exchanges rarely make it zero.
-/

noncomputable section
namespace KeysThatCompose
open Equiv Finset

variable {Ω ι : Type} [Fintype ι] {A : Finset Ω}

/-- The lemma of Littlewood and Offord, when only some of the coins matter. -/
theorem pr_sum_of_coins_eq_le (X : ι → Bool → ℤ) (c : ℤ) :
    ((unif (ι → Bool)).pr fun coins => ∑ i, X i (coins i) = c) ≤ 1 / √(#{i | X i true ≠ X i false} + 1) := by
  let Matters (i : ι) : Prop := X i true ≠ X i false
  have bound := littlewood_offord_sqrt (fun (i : {i // Matters i}) b => (X i b : ℝ)) (d := 1)
    (fun i => by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 i.2)) (c - ∑ i : {i // ¬Matters i}, X i false : ℤ)
  rw [Fintype.card_subtype, ← pr_unif_comp (law_restrict Subtype.val_injective)] at bound
  refine le_trans (Law.pr_mono _ fun coins total => ?_) bound
  have idle (i : {i // ¬Matters i}) : X i (coins i) = X i false := by
    cases coins i
    exacts [rfl, not_not.1 i.2]
  simp only [← Fintype.sum_subtype_add_sum_subtype Matters, idle] at total
  simp [← total]

namespace Pairing
variable (P : Pairing ι A) (weight : Ω → ℤ)

theorem pr_exchange_sum_eq_zero_le :
    ((unif (ι → Bool)).pr fun coins => ∑ z ∈ A, weight (P.exchange coins z) = 0) ≤
      1 / √(#{i | weight (P.outside i) ≠ weight (P.inside i)} + 1) := by
  classical
  refine le_trans (Law.pr_mono _ fun coins total => ?_) (pr_sum_of_coins_eq_le
    (fun i b => weight (if b then P.outside i else P.inside i)) (-∑ z ∈ A \ univ.map P.inside, weight z))
  have paired : univ.map P.inside ⊆ A := by simpa [subset_iff] using P.inside_mem
  have unpaired : ∀ z ∈ A \ univ.map P.inside, weight (P.exchange coins z) = weight z := fun z hz => by
    obtain ⟨mem, ne⟩ : z ∈ A ∧ ∀ i, P.inside i ≠ z := by simpa using hz
    rw [P.exchange_of_avoids coins fun i => ⟨ne i, fun eq => P.outside_notMem i (eq ▸ mem)⟩]
  rw [← sum_sdiff paired, sum_congr rfl unpaired, sum_map] at total
  simp only [exchange_inside] at total
  exact eq_neg_of_add_eq_zero_right total

/-- The same letters, with the partners outside `A` rearranged. -/
def rematch (τ : Perm ι) : Pairing ι A :=
  { P with outside := τ.toEmbedding.trans P.outside, outside_notMem := fun i => P.outside_notMem (τ i) }

/-- Choose the partners at random, and exchange each pair with probability one half. -/
def stir : Law (Perm Ω) := (unif (Perm ι)).bind fun τ => law (P.rematch τ).exchange

theorem apply_of_mem_stir {σ : Perm Ω} (hσ : σ ∈ P.stir.support) {z : Ω} (hz : P.Avoids z) : σ z = z := by
  obtain ⟨τ, -, hσ⟩ := Law.mem_support_bind.1 hσ
  obtain ⟨coins, rfl⟩ := mem_support_law.1 hσ
  exact exchange_of_avoids _ _ fun i => ⟨(hz i).1, (hz (τ i)).2⟩

/-- The expected number of pairs with a nonzero weight inside and a zero weight outside, when the partners are chosen at
random. -/
def contrast : ℝ := #{i | weight (P.inside i) ≠ 0} * (#{i | weight (P.outside i) = 0} / Fintype.card ι)

/-- If the contrast is high, stirring rarely makes the sum zero. -/
theorem pr_stir_sum_eq_zero_le [Nonempty ι] {M : ℝ} (pos : 0 < M) (high : M ≤ P.contrast weight) :
    (P.stir.pr fun σ => ∑ z ∈ A, weight (σ z) = 0) ≤ 1 / √(M / 2) + Real.exp (-(M / 8)) := by
  have fewPairs := pr_small_overlap_le (.refl ι) {i | weight (P.inside i) ≠ 0} (fun i => weight (P.outside i) = 0)
    pos.le high
  rw [stir, Law.pr_bind]
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun τ manyPairs => ?_).trans
    (add_le_add le_rfl fewPairs)
  refine ((P.rematch τ).pr_exchange_sum_eq_zero_le weight).trans (one_div_le_one_div_of_le (by positivity) ?_)
  refine Real.sqrt_le_sqrt ((not_le.1 manyPairs).le.trans (le_add_of_le_of_nonneg ?_ zero_le_one))
  refine Nat.cast_le.2 (card_le_card fun i hi => ?_)
  obtain ⟨inside, outside⟩ := mem_filter.1 hi
  exact mem_filter.2 ⟨mem_univ i, fun eq => (mem_filter.1 inside).2 (eq.symm.trans outside)⟩

end Pairing

variable [Fintype Ω]

/-- At least `h` of the weights are zero, and at least `h` are not. -/
def Varied (h : ℝ) (weight : Ω → ℤ) : Prop := h ≤ #{z | weight z ≠ 0} ∧ h ≤ #{z | weight z = 0}

/-- If a third of the letters are paired, varied weights that are dealt at random almost always have high contrast. -/
theorem Pairing.pr_low_contrast_le [Nonempty Ω] (P : Pairing ι A) (many : Fintype.card Ω ≤ 6 * Fintype.card ι)
    {weight : Ω → ℤ} {h : ℝ} (varied : Varied h weight) :
    ((unif (Perm Ω)).pr fun π => P.contrast (fun z => weight (π z)) < h / 48) ≤ 2 * Real.exp (-(h / 48)) := by
  have letters : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨p, hp, sixth⟩ : ∃ p : ℝ, Fintype.card ι = p * Fintype.card Ω ∧ 1 / 6 ≤ p :=
    ⟨Fintype.card ι / Fintype.card Ω, (div_mul_cancel₀ _ letters.ne').symm, by
      rw [le_div_iff₀ letters]
      linarith [show (Fintype.card Ω : ℝ) ≤ 6 * Fintype.card ι by exact_mod_cast many]⟩
  -- Either side of the pairing almost always gets half of its fair share of a large set.
  have share (place : ι ↪ Ω) (T : Ω → Prop) [DecidablePred T] (large : h ≤ #{z | T z}) :
      ((unif (Perm Ω)).pr fun π => #{i | T (π (place i))} ≤ p * #{z | T z} / 2) ≤ Real.exp (-(h / 48)) := by
    have fair := mul_le_mul_of_nonneg_right sixth (Nat.cast_nonneg #{z | T z})
    refine (pr_small_overlap_le place univ T (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (le_of_eq ?_)).trans
      (Real.exp_le_exp.2 (by linarith))
    rw [card_univ, hp]
    field_simp
  rw [two_mul]
  refine le_trans (Law.pr_le_add _ fun π low => ?_)
    (add_le_add (share P.inside (weight · ≠ 0) varied.1) (share P.outside (weight · = 0) varied.2))
  have total : (#{z | weight z = 0} + #{z | weight z ≠ 0} : ℝ) = Fintype.card Ω := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) (weight · = 0)
  obtain ⟨nonzeros, zeros⟩ := varied
  have ha := Nat.cast_nonneg (α := ℝ) #{z | weight z ≠ 0}
  have hb := Nat.cast_nonneg (α := ℝ) #{z | weight z = 0}
  generalize (#{z | weight z ≠ 0} : ℝ) = a at *
  generalize (#{z | weight z = 0} : ℝ) = b at *
  have pos : 0 < p := by linarith
  by_contra! enough
  refine low.not_ge ?_
  rw [contrast, ← mul_div_assoc, le_div_iff₀ (hp ▸ mul_pos pos letters), hp, ← total]
  calc h / 48 * (p * (b + a)) = p / 48 * (h * b + a * h) := by ring
    _ ≤ p / 48 * (a * b + a * b) := by gcongr
    _ = p * a / 2 * (1 / 6 * b / 2) := by ring
    _ ≤ p * a / 2 * (p * b / 2) := by gcongr
    _ ≤ _ := mul_le_mul enough.1.le enough.2.le (by positivity) (Nat.cast_nonneg _)

end KeysThatCompose
