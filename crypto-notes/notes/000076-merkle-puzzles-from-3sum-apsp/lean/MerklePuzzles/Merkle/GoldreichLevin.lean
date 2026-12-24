import MerklePuzzles.Definitions.Construction.Merkle
import MerklePuzzles.Merkle.Independence
import Shared.Probability.RandomLinear

/-!
# The theorem of Goldreich and Levin (Fact 8.6)

A predictor for random parities of a string `w` is asked `2 ^ h` pairwise independent questions about each bit of `w`.
The questions are combinations of `h + 1` random vectors, the *seed*. The paper lists one candidate for each value that
the parities of the seed could have. Here this value is guessed, since a small probability of success is enough.
-/

noncomputable section
namespace MerklePuzzles.Merkle
open Finset

/-- A bit with more than half of the votes wins. -/
theorem majority_eq {κ : Type} [Fintype κ] {votes : κ → ZMod 2} {b : ZMod 2}
    (most : Fintype.card κ < 2 * #{k | votes k = b}) : majority votes = b := by
  have bit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have total : #{k | votes k = 0} + #{k | votes k = 1} = Fintype.card κ := by
    rw [card_filter, card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    exact sum_congr rfl fun k _ => by rcases bit (votes k) with h | h <;> rw [h] <;> decide
  rcases bit b with rfl | rfl
  · exact ite_eq_right (by omega)
  · exact ite_eq_left (by omega)

/-! ## Pairwise independent vectors from a short seed -/

section
variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] {h : ℕ}

/-- The first vector of the seed, plus those of the others that `I` selects. -/
def combine (seed : M × (Fin h → M)) (I : Fin h → ZMod 2) : M := seed.1 + ∑ k, I k • seed.2 k

variable [Finite M]

/-- A combination is uniform, whatever the other vectors of the seed are. -/
theorem ex_combine (I : Fin h → ZMod 2) (e : M) (φ : M → (Fin h → M) → ℝ) :
    ((unif (M × (Fin h → M))).ex fun seed => φ (combine seed I + e) seed.2) =
      (unif M).ex fun a => (unif (Fin h → M)).ex (φ a) := by
  rw [ex_unif_pair, Law.ex_comm, Law.ex_comm (unif M)]
  refine Law.ex_congr _ fun B => ?_
  simp only [combine, add_assoc]
  exact ex_unif_comp (law_add_right _) (φ · B)

/-- Two different combinations are independent and uniform. -/
theorem ex_combine_pair {I I' : Fin h → ZMod 2} (ne : I ≠ I') (e : M) (φ : M → ℝ) :
    ((unif (M × (Fin h → M))).ex fun seed => φ (combine seed I + e) * φ (combine seed I' + e)) =
      (unif M).ex φ * (unif M).ex φ := by
  have shift (seed : M × (Fin h → M)) : combine seed I' + e = combine seed I + e + ∑ k, (I' - I) k • seed.2 k := by
    simp only [combine, Pi.sub_apply, sub_smul, sum_sub_distrib]
    abel
  have second (a : M) : ((unif (Fin h → M)).ex fun B => φ (a + ∑ k, (I' - I) k • B k)) = (unif M).ex φ := by
    have uniform := law_sum_smul (V := M) (c := I' - I) (sub_ne_zero.2 ne.symm)
    rw [← ex_unif_comp (law_add_left a) φ, ← ex_unif_comp uniform]
  simp only [shift]
  rw [ex_combine I e fun a B => φ a * φ (a + ∑ k, (I' - I) k • B k)]
  simp only [Law.ex_const_mul, second, Law.ex_mul_const]

end

/-! ## The decoder -/

/-- A seed for strings whose bits are numbered by `ι`. -/
abbrev Seed (ι : Type) (h : ℕ) : Type := (ι → ZMod 2) × (Fin h → ι → ZMod 2)

/-- A seed, and an answer for each bit and each combination. -/
abbrev Poll (ι : Type) (h : ℕ) : Type := Seed ι h × (ι × (Fin h → ZMod 2) → ZMod 2)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} (P : (ι → ZMod 2) → Law (ZMod 2)) (w : ι → ZMod 2)

/-- The probability that `P` predicts a random parity of `w`. -/
def agreement : ℝ := (unif (ι → ZMod 2)).ex fun ζ => (P ζ).pr (· = ζ ⬝ᵥ w)

/-- A question about the bit `l` is a combination of the seed, with this bit flipped. -/
def question (seed : Seed ι h) (l : ι) (I : Fin h → ZMod 2) : ι → ZMod 2 := combine seed I + Pi.single l 1

variable (h) in
/-- Draw a seed, and ask `P` all the questions. -/
def poll : Law (Poll ι h) :=
  (unif (Seed ι h)).bind fun seed => (Law.pi fun p : ι × (Fin h → ZMod 2) => P (question seed p.1 p.2)).map (seed, ·)

variable (h) in
/-- Guess the parities of the seed. Then each answer is a vote on one bit. -/
def decode : Law (ι → ZMod 2) :=
  (poll h P).bind fun answers => (unif (ZMod 2 × (Fin h → ZMod 2))).map fun guess l =>
    majority fun I => answers.2 (l, I) - combine guess I

/-! ## Its success -/

/-- At most half of the answers about the bit `l` are right. -/
def Outvoted (l : ι) (a : Poll ι h) : Prop := 2 * #{I | a.2 (l, I) = question a.1 l I ⬝ᵥ w} ≤ 2 ^ h

omit [DecidableEq ι] in
theorem agreement_le_one : agreement P w ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one ..

/-- Each question is uniform. -/
theorem pr_right (l : ι) (I : Fin h → ZMod 2) :
    ((poll h P).pr fun a => a.2 (l, I) = question a.1 l I ⬝ᵥ w) = agreement P w := by
  simp only [poll, Law.pr_bind, Law.pr_map]
  refine Eq.trans (Law.ex_congr _ fun seed => ?_)
    ((ex_combine I (Pi.single l 1) fun ζ _ => (P ζ).pr (· = ζ ⬝ᵥ w)).trans (by simp [agreement]))
  exact Law.pr_pi_apply (fun p : ι × (Fin h → ZMod 2) => P (question seed p.1 p.2)) (l, I) (· = _)

/-- Two questions about the same bit are independent. -/
theorem pr_both_right (l : ι) (I I' : Fin h → ZMod 2) (ne : I ≠ I') :
    ((poll h P).pr fun a => a.2 (l, I) = question a.1 l I ⬝ᵥ w ∧ a.2 (l, I') = question a.1 l I' ⬝ᵥ w) =
      agreement P w * agreement P w := by
  simp only [poll, Law.pr_bind, Law.pr_map]
  refine Eq.trans (Law.ex_congr _ fun seed => ?_) (ex_combine_pair ne (Pi.single l 1) fun ζ => (P ζ).pr (· = ζ ⬝ᵥ w))
  exact pr_pi_and (fun p : ι × (Fin h → ZMod 2) => P (question seed p.1 p.2))
    (i := (l, I)) (j := (l, I')) (by simpa using ne) (· = _) (· = _)

/-- So by Chebyshev's inequality, most of the answers about one bit are likely to be right. -/
theorem pr_outvoted_le {ε : ℝ} (hε : 0 < ε) (good : 1 / 2 + ε ≤ agreement P w) (l : ι) :
    (poll h P).pr (Outvoted w l) ≤ 1 / (2 ^ h * ε ^ 2) := by
  have count := pr_count_le (poll h P) (fun I a => a.2 (l, I) = question a.1 l I ⬝ᵥ w) (t := 2 ^ h * ε)
    (pr_right P w l) (pr_both_right P w l) (by positivity)
  rw [show (Fintype.card (Fin h → ZMod 2) : ℝ) = 2 ^ h by simp] at count
  refine le_trans (Law.pr_mono _ fun a (few : _ ≤ _) => ?_) (count.trans ?_)
  · have few : 2 * (#{I | a.2 (l, I) = question a.1 l I ⬝ᵥ w} : ℝ) ≤ 2 ^ h := by exact_mod_cast few
    linarith [mul_le_mul_of_nonneg_left good (show (0 : ℝ) ≤ 2 ^ h by positivity)]
  · have := agreement_le_one P w
    calc _ ≤ (2 : ℝ) ^ h * 1 / (2 ^ h * ε) ^ 2 := by gcongr
      _ = _ := by field_simp

/-- With the right guess, every right answer is a right vote. -/
theorem majority_votes {a : Poll ι h} {l : ι} (most : ¬ Outvoted w l a) :
    (majority fun I => a.2 (l, I) - combine (a.1.1 ⬝ᵥ w, fun k => a.1.2 k ⬝ᵥ w) I) = w l := by
  have parity (I : Fin h → ZMod 2) : question a.1 l I ⬝ᵥ w = w l + combine (a.1.1 ⬝ᵥ w, fun k => a.1.2 k ⬝ᵥ w) I := by
    simp only [question, combine, add_dotProduct, sum_dotProduct, smul_dotProduct, single_dotProduct, one_mul]
    exact add_comm ..
  apply majority_eq
  simpa [Outvoted, parity, sub_eq_iff_eq_add] using most

/-- The decoder finds `w` if no bit is outvoted and if it makes the right one of `2 ^ (h + 1)` guesses. -/
theorem pr_not_outvoted_le :
    ((poll h P).pr fun a => ¬ ∃ l, Outvoted w l a) ≤ 2 ^ (h + 1) * (decode h P).pr (· = w) := by
  rw [decode, Law.pr_bind, ← Law.ex_const_mul]
  refine Law.pr_le_ex _ (fun _ => mul_nonneg (by positivity) (Law.pr_nonneg ..)) fun a most => ?_
  calc (1 : ℝ) = 2 ^ (h + 1) * (unif (ZMod 2 × (Fin h → ZMod 2))).mass (a.1.1 ⬝ᵥ w, fun k => a.1.2 k ⬝ᵥ w) := by
        have card : (Fintype.card (ZMod 2 × (Fin h → ZMod 2)) : ℝ) = 2 ^ (h + 1) := by simp [pow_succ']
        rw [mass_unif, card]
        field_simp
    _ ≤ _ := by
        rw [Law.pr_map]
        refine mul_le_mul_of_nonneg_left (Law.mass_le_pr _ ?_) (by positivity)
        exact funext fun l => majority_votes w fun few => most ⟨l, few⟩

variable (h) in
/-- **Goldreich and Levin.** The bound is linear in the agreement, so it can be averaged over `w`. -/
theorem goldreich_levin {ε : ℝ} (hε : 0 < ε) (enough : 2 * Fintype.card ι ≤ 2 ^ h * ε ^ 2) :
    agreement P w - (1 / 2 + ε) ≤ 2 ^ (h + 1) * (decode h P).pr (· = w) := by
  rcases le_total (agreement P w) (1 / 2 + ε) with bad | good
  · exact (sub_nonpos.2 bad).trans (mul_nonneg (by positivity) (Law.pr_nonneg ..))
  have rare : ((poll h P).pr fun a => ∃ l, Outvoted w l a) ≤ 1 / 2 := by
    refine (Law.pr_exists_le_card_mul_const _ (pr_outvoted_le P w hε good)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have guessed := pr_not_outvoted_le (h := h) P w
  rw [Law.pr_not] at guessed
  linarith [agreement_le_one P w]

end MerklePuzzles.Merkle
