import ManyRounds.Hint.Plenty.Probes

/-! # There are plenty of plaintexts, and enough of them are covered

This is Section 9.2 of the paper. It needs no assumption, only random S-boxes and a wide array.

* The plaintexts that are alive in a round are **equidistributed** on any few columns (`Plenty.Regular`). Fixing the
  special columns and keeping only listed inputs leaves a dense set, and a round of random S-boxes makes a dense set
  equidistributed again (`Plenty.round_equidistributes`). So every request has its share of candidates.
* Two rounds later, no input of any S-box is popular among these candidates (`Plenty.spread_two_rounds_later`).
* A short random list **covers** a fair share of any such set (`Plenty.exists_covering_list`). This one lemma provides both
  the inputs that are kept and the probes.

The paper first counts without the lists and brings them in by McDiarmid's inequality. We choose each list in its own
round, and use second moments with repetition. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

open Plenty

variable {D u R : ℕ}

/-- Lemma 9.3(a)–(c). With suitable short lists, and for almost every key, every request has many candidates, and a fair
share of them are covered. -/
theorem exists_kept_and_probes (large : Large R D u) (C : Design D u) :
    ∃ (kept : ℕ → Finset (Word C.K)) (probes : ℕ → Finset (Word C.K × Word C.K)),
      (∀ j, #(kept j) ≤ listLength R D u j) ∧ (∀ j, #(probes j) ≤ listLength R D u j) ∧
      (unif (C.Key R)).pr (fun key => ¬(Plentiful kept key ∧ OftenCovered kept probes key)) ≤ 1 / seedLength R D u := by
  obtain ⟨kept, short_kept, regular⟩ := exists_kept large C R le_rfl
  have diffuses := pr_not_diffuses_le large (kept := kept)
  obtain ⟨probes, short_probes, covered⟩ := exists_probes large kept
  refine ⟨kept, probes, short_kept, short_probes,
    le_trans (Law.pr_mono _ fun key bad => ?_) ((pr_or_le regular (pr_or_le diffuses covered)).trans ?_)⟩
  · by_contra good
    simp only [not_or, not_and, not_not] at good
    have regular (j) (stage : j < R) := good.1 j stage.le
    exact bad ⟨plentiful_of_regular large regular, good.2.2 regular good.2.1⟩
  · have order := ordered large
    have pos := seedLength_pos R D u
    have few : 3 * R + 1 ≤ seedLength R D u ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide) _)
    calc _ = (3 * R + 1) / (seedLength R D u : ℝ) ^ 3 := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ]
        exact_mod_cast Nat.mul_le_mul_right (seedLength R D u) few

end ManyRounds
