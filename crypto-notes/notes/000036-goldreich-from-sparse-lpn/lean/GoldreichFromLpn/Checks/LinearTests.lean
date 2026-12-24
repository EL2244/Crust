import GoldreichFromLpn.Background.Circuits
import GoldreichFromLpn.Statements
import Shared.Probability.Fourier.Bias
import SparseSearchToDecision.Statements

/-! # The range (3.1), and linear tests

A sum of labels has a bias only if the parities in it cancel. The paper on search and decision (note 000035) shows that in the range
(3.1) even the shortest such sum is long enough to contain many errors. -/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset Shared
open SparseSearchToDecision (GirthIsLarge GirthAbove GirthBound)

variable {k m n w M : ℕ} {η : ℝ}

/-- The bias of a sum of labels is that of the sum of the parities, times that of the sum of the noise bits. -/
theorem ex_bitSign_labels [NeZero n] (nonneg : 0 ≤ η) (one : η ≤ 1) (chosen : Tuples n m k → Finset (Fin m)) :
    (((unif (Str n)).bind (lpnSamples k m η)).ex fun v => bitSign (∑ i ∈ chosen v.1, v.2 i)) =
      (distinctTuples n m k).ex fun G =>
        ((unif (Str n)).ex fun x => bitSign (∑ i ∈ chosen G, ∑ j, x (G i j))) * (1 - 2 * η) ^ #(chosen G) := by
  have bit : (bernoulliBit η).ex bitSign = 1 - 2 * η := by
    rw [ex_bernoulliBit nonneg one, bitSign_one, bitSign_zero]; ring
  have noise (I : Finset (Fin m)) : ((bernoulliBits (Fin m) η).ex fun e => bitSign (∑ i ∈ I, e i)) = (1 - 2 * η) ^ #I :=
    (piling_up (fun _ => bernoulliBit η) I fun _ b => b).trans (by rw [prod_const, ← bit])
  simp only [lpnSamples, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure, Pi.add_apply, sum_add_distrib, bitSign_add,
    Law.ex_const_mul, noise, ← Law.ex_mul_const]
  exact Law.ex_comm ..

/-- A short sum of parities does not cancel, so it is a uniform bit. -/
theorem ex_bitSign_parities {G : Tuples n m k} (girth : GirthAbove k w G) {I : Finset (Fin m)} (nonempty : I.Nonempty)
    (short : #I ≤ w) :
    ((unif (Str n)).ex fun x => bitSign (∑ i ∈ I, ∑ j, x (G i j))) = 0 := by
  obtain ⟨v, odd⟩ : ∃ v, ¬Even (∑ i ∈ I, #{j | G i j = v}) :=
    not_forall.1 fun even => short.not_gt (girth I ⟨nonempty, fun _ => univ, by simp, even⟩)
  have flips : ∑ i ∈ I, ∑ j, (Pi.single v 1 : Str n) (G i j) = 1 := by
    have : ((∑ i ∈ I, #{j | G i j = v} : ℕ) : F2) = 1 := ZMod.natCast_eq_one_iff_odd.2 (Nat.not_even_iff_odd.1 odd)
    simpa [Pi.single_apply] using this
  have shifted := ex_unif_comp (law_add_right (Pi.single v 1 : Str n)) fun x => bitSign (∑ i ∈ I, ∑ j, x (G i j))
  simp only [Pi.add_apply, sum_add_distrib, flips, bitSign_add, bitSign_one, Law.ex_mul_const] at shifted
  linarith

/-- The advantage of a linear test, in terms of the girth. -/
theorem advantage_linear_le [NeZero n] (nonneg : 0 ≤ η) (half : η ≤ 1 / 2) (chosen : Tuples n m k → Finset (Fin m))
    (w : ℕ) :
    advantage (fun v => .pure (∑ i ∈ chosen v.1, v.2 i)) ((unif (Str n)).bind (lpnSamples k m η))
      (uniformSamples n m k) ≤ ((1 - 2 * η) ^ w + (distinctTuples n m k).pr fun G => ¬GirthAbove k w G) / 2 := by
  have sign (μ : Law (Samples n m k)) : (μ.bind fun v => .pure (∑ i ∈ chosen v.1, v.2 i)).pr (· = 1) =
      (1 - μ.ex fun v => bitSign (∑ i ∈ chosen v.1, v.2 i)) / 2 := by
    simp only [bitSign_zmod, Law.ex_ite, Law.bind_pure_comp, Law.pr_map]
    ring
  have uniform : uniformSamples n m k = (unif (Str n)).bind (lpnSamples k m (1 / 2)) := by
    rw [funext lpnSamples_half, Law.bind_const]
  rw [advantage, sign, sign, uniform, ex_bitSign_labels nonneg (by linarith),
    ex_bitSign_labels (by norm_num) (by norm_num),
    ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_two, abs_sub_comm, show (1 - 2 * (1 / 2) : ℝ) = 0 by norm_num]
  have low : 0 ≤ 1 - 2 * η := by linarith
  have high : 1 - 2 * η ≤ 1 := by linarith
  classical
  rw [Law.pr_eq, ← (distinctTuples n m k).ex_const ((1 - 2 * η) ^ w), ← Law.ex_add]
  refine div_le_div_of_nonneg_right (Law.abs_ex_sub_le _ fun G => ?_) zero_le_two
  have bound : 0 ≤ (1 - 2 * η) ^ w + if ¬GirthAbove k w G then 1 else 0 :=
    add_nonneg (pow_nonneg low w) (by split_ifs <;> norm_num)
  rcases (chosen G).eq_empty_or_nonempty with empty | nonempty
  · simpa only [empty, card_empty, pow_zero, sub_self, abs_zero] using bound
  rw [zero_pow (card_pos.2 nonempty).ne', mul_zero, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg low _)]
  by_cases unbiased : GirthAbove k w G ∧ #(chosen G) ≤ w
  · rwa [ex_bitSign_parities unbiased.1 nonempty unbiased.2, abs_zero, zero_mul]
  refine (mul_le_of_le_one_left (pow_nonneg low _) (Law.abs_ex_le_const _ fun x => ?_)).trans ?_
  · rw [bitSign_zmod]
    split_ifs <;> norm_num
  · split_ifs with girth
    · exact (pow_le_pow_of_le_one low high (le_of_not_ge fun short => unbiased ⟨girth, short⟩)).trans (add_zero _).ge
    · exact (pow_le_one₀ low high).trans (le_add_of_nonneg_left (pow_nonneg low w))

/-- Dropping tuples does not lower the girth. -/
theorem pr_girthAbove_anti [NeZero n] (le : m ≤ M) :
    (distinctTuples n M k).pr (GirthAbove k w) ≤ (distinctTuples n m k).pr (GirthAbove k w) := by
  rw [distinctTuples_eq (m := m), Law.iid, ← Law.pi_map_comp (fun _ => distinct (Fin k) n) (Fin.castLE_injective le),
    Law.pr_map]
  refine Law.pr_mono _ fun G girth I ⟨nonempty, marked, all, even⟩ => ?_
  have whole (i) (mem : i ∈ I) : marked i = univ :=
    eq_univ_of_card _ ((card_le_univ _).antisymm (by simpa using all i mem))
  refine (girth (I.map ⟨_, Fin.castLE_injective le⟩) ⟨nonempty.map, fun _ => univ, by simp, fun v => ?_⟩).trans_eq
    (card_map _)
  rw [sum_map]
  exact sum_congr rfl (fun i mem => congrArg (fun s => #{j ∈ s | G (i.castLE le) j = v}) (whole i mem)) ▸ even v

theorem linearTestsFail_of_girth (girthIsLarge : GirthIsLarge) : LinearTestsFail := by
  rintro k C σ ⟨stretch, terms⟩ δ ⟨hδ, inRange⟩ ε hε
  -- There is room for a few more samples, and for a girth `n ^ β` that is well above the inverse of the noise rate.
  obtain ⟨β, longer, inRange⟩ := _root_.exists_between inRange
  have two : (0 : ℝ) < k - 2 := by linarith
  have pos := mul_pos (hδ.trans longer) two
  obtain ⟨τ, more, room⟩ :=
    _root_.exists_between (show σ < (k - β * (k - 2)) / 2 by linarith [(lt_div_iff₀ two).1 inRange])
  have girth := girthIsLarge .distinct k k τ (fun n => ⌊(n : ℝ) ^ β⌋₊) (by linarith) (by linarith)
    ⟨by growth, β, (lt_div_iff₀ two).2 (by linarith), .of_forall fun n => Nat.floor_le (by positivity)⟩ ε hε
  have large : ∀ᶠ n : ℕ in atTop, C * ⌈(n : ℝ) ^ σ⌉₊ ≤ ⌊(n : ℝ) ^ τ⌋₊ ∧ (n : ℝ) ^ (-δ) ≤ 1 / 2 ∧
      (1 - 2 * (n : ℝ) ^ (-δ)) ^ ⌊(n : ℝ) ^ β⌋₊ ≤ ε := by growth
  filter_upwards [girth, large] with n girth ⟨samples, half, noisy⟩ _ m le chosen
  refine (advantage_linear_le (by positivity) half chosen ⌊(n : ℝ) ^ β⌋₊).trans ?_
  rw [Law.pr_not]
  linarith [girth.trans (pr_girthAbove_anti (le.trans samples))]

end GoldreichFromLpn
