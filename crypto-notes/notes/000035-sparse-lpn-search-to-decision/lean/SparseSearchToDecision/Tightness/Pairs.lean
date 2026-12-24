import SparseSearchToDecision.Background.Probability

/-!
# A lower bound in the birthday problem

Among `m` independent samples there are about `m² / 2` pairs. As long as a related pair is unlikely, two of them are
much less likely still. So the union bound is tight up to a constant factor.
-/

noncomputable section
namespace SparseSearchToDecision.Tightness
open Finset Function

variable {κ Z : Type} {m : ℕ} {p q : ℝ}

/-- Bonferroni's inequality, for events of which each has probability at most `q` given any other. -/
theorem le_pr_exists_mem (μ : Law Z) (s : Finset κ) (E : κ → Z → Prop) (nonneg : 0 ≤ q)
    (pairwise : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → (μ.pr fun z => E i z ∧ E j z) ≤ q * μ.pr (E i)) :
    (1 - #s * q) * ∑ i ∈ s, μ.pr (E i) ≤ μ.pr fun z => ∃ i ∈ s, E i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s new ih =>
    have rest := ih fun i hi l hl => pairwise i (mem_insert_of_mem hi) l (mem_insert_of_mem hl)
    have both : (μ.pr fun z => E j z ∧ ∃ i ∈ s, E i z) ≤ #s * (q * μ.pr (E j)) :=
      calc _ ≤ μ.pr fun z => ∃ i ∈ s, E j z ∧ E i z := μ.pr_mono fun z ⟨hj, i, mem, hi⟩ => ⟨i, mem, hj, hi⟩
        _ ≤ _ := μ.pr_exists_mem_le_card_mul s fun i hi =>
          pairwise j (mem_insert_self j s) i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi new)
    have either := μ.pr_or_add_pr_and (E j) fun z => ∃ i ∈ s, E i z
    have slack := mul_nonneg nonneg (sum_nonneg fun i (_ : i ∈ insert j s) => μ.pr_nonneg (E i))
    simp only [exists_mem_insert, card_insert_of_notMem new, sum_insert new, Nat.cast_succ] at slack ⊢
    linarith

variable {μ : Law Z} {R : Z → Z → Prop}

/-- Given that one pair is related, a pair with a new member `l` is related with probability at most `q`. -/
theorem pr_two_pairs_le (rarely : ∀ a, μ.pr (R a) ≤ q) {i j l l' : Fin m} (hi : i ≠ l) (hj : j ≠ l) (hl : l' ≠ l) :
    ((μ.iid (Fin m)).pr fun A => R (A i) (A j) ∧ R (A l') (A l)) ≤ q * (μ.iid (Fin m)).pr fun A => R (A i) (A j) := by
  refine (Law.pr_pi_update _ l _).trans_le ?_
  rw [← ex_ind, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun A => ?_
  by_cases related : R (A i) (A j)
  · simpa [hi, hj, hl, related] using rarely (A l')
  · simp [hi, hj, related]

/-- If a sample is related to another with probability between `p` and `q`, and `m² q ≤ 1`, then `m` samples contain a
related pair with probability `Ω(m² p)`. -/
theorem le_pr_exists_pair (symmetric : ∀ a b, R a b ↔ R b a) (often : ∀ a ∈ μ.support, p ≤ μ.pr (R a))
    (rarely : ∀ a, μ.pr (R a) ≤ q) (p_nonneg : 0 ≤ p) (two : 2 ≤ m) (sparse : m ^ 2 * q ≤ 1) :
    m ^ 2 * p / 8 ≤ (μ.iid (Fin m)).pr fun A => ∃ i j, i ≠ j ∧ R (A i) (A j) := by
  have q_nonneg : 0 ≤ q := μ.nonempty.elim fun a => (μ.pr_nonneg _).trans (rarely a)
  obtain ⟨pairs, ordered, count⟩ : ∃ pairs : Finset ((_ : Fin m) × Fin m),
      (∀ c ∈ pairs, c.2 < c.1) ∧ #pairs * 2 = m * (m - 1) :=
    ⟨univ.sigma Iio, by simp, by simp [← sum_range_id_mul_two, sum_range]⟩
  have count : (#pairs : ℝ) * 2 = m * (m - 1) := by
    rw [← Nat.cast_pred (by omega)]
    exact_mod_cast count
  have many : (m : ℝ) ^ 2 / 4 ≤ #pairs := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ m from mod_cast two) m.cast_nonneg]
  have few : #pairs * q ≤ m ^ 2 / 2 * q := mul_le_mul_of_nonneg_right (by linarith [m.cast_nonneg (α := ℝ)]) q_nonneg
  have each (c : (_ : Fin m) × Fin m) (hc : c ∈ pairs) : p ≤ (μ.iid (Fin m)).pr fun A => R (A c.2) (A c.1) := by
    rw [Law.pr_pi_update _ c.1]
    refine Law.const_le_ex_support _ fun A possible => ?_
    simpa [(ordered c hc).ne] using often _ (Law.mem_support_pi.1 possible c.2)
  have bonferroni := le_pr_exists_mem (μ.iid (Fin m)) pairs (fun c A => R (A c.2) (A c.1)) q_nonneg (by
    rintro ⟨j, i⟩ first ⟨j', i'⟩ second different
    have lt : i < j := ordered _ first
    have lt' : i' < j' := ordered _ second
    have different : ¬(i = i' ∧ j = j') := fun ⟨hi, hj⟩ => different (by rw [hi, hj])
    obtain ⟨hi, hj⟩ | ⟨hi, hj⟩ : i ≠ j' ∧ j ≠ j' ∨ i ≠ i' ∧ j ≠ i' := by omega
    · exact pr_two_pairs_le rarely hi hj lt'.ne
    · exact (Law.pr_mono _ fun A h => ⟨h.1, (symmetric _ _).1 h.2⟩).trans (pr_two_pairs_le rarely hi hj lt'.ne'))
  calc m ^ 2 * p / 8 = 1 / 2 * (m ^ 2 / 4 * p) := by ring
    _ ≤ (1 - #pairs * q) * ∑ c ∈ pairs, (μ.iid (Fin m)).pr fun A => R (A c.2) (A c.1) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact (mul_le_mul_of_nonneg_right many p_nonneg).trans (by simpa using sum_le_sum each)
    _ ≤ _ := bonferroni.trans (Law.pr_mono _ fun A ⟨c, hc, related⟩ => ⟨c.2, c.1, (ordered c hc).ne, related⟩)

end SparseSearchToDecision.Tightness
