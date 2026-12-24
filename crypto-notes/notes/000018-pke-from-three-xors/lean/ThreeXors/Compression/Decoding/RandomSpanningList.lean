import ThreeXors.Compression.Decoding.ShortEncodingsFromTables
import ThreeXors.Compression.Decoding.SpanOfRandomPoints

/-! # Most lists of points are good

Lemma 13.7, with another bound on the length of the list. The length does not depend on the number of seeds. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.SeededTables

/-- **Lemma 13.7.** All but a fraction 2^-z of the long enough lists span. For each seed few lists are bad, so by
Markov's inequality few lists are bad for many seeds. -/
theorem pr_not_spans {W I Ω K K' A R : Type} {d M D z : ℕ} [Finite W] [Nonempty W] [Finite I] [Nonempty I] [Finite K]
    [Nonempty K] (X : SeededTables W I Ω K K' A R d) (hD : 0 < D) (hM : 4 * D * (d + z + D) ≤ M) :
    ((unif (Fin M → W × I)).pr fun J => ¬X.Spans J (1 / D)) ≤ 1 / 2 ^ z := by
  classical
  have := Fintype.ofFinite (W × I)
  -- `miss k J` is the fraction of the points that the list `J` misses for the seed `k`, and `bad J` is the fraction of
  -- the seeds for which it misses more than 1/(2D).
  let miss (k : K) (J : Fin M → W × I) : ℝ :=
    (unif (W × I)).pr fun x => X.vector k x ∉ Submodule.span F2 (Set.range fun j => X.vector k (J j))
  let bad (J : Fin M → W × I) : ℝ := (unif K).pr fun k => 1 / (2 * D : ℕ) < miss k J
  -- For each seed few lists miss that many, so `bad` is small on average.
  have mean : (unif _).ex bad ≤ 1 / 2 ^ (z + D) := (Law.ex_comm ..).trans_le ((unif K).ex_le_const fun k =>
    Keys.W.random_list_spans (X.vector k) (d := d) (by omega) (by simp) (by rwa [← mul_assoc, ← add_assoc]))
  have pos : (0 : ℝ) < 1 / (2 * D : ℕ) := by positivity
  -- A list that does not span is bad for at least a fraction 1/(2D) of the seeds.
  have many (J) (h : ¬X.Spans J (1 / D)) : 1 / (2 * D : ℕ) ≤ bad J := by
    have split : (unif K).ex (miss · J) ≤ 1 / (2 * D : ℕ) + bad J := by
      simp only [bad, Law.pr_eq (unif K)]
      rw [← (unif K).ex_const (1 / (2 * D : ℕ)), ← Law.ex_add, (unif K).ex_const]
      refine Law.ex_mono _ fun k => ?_
      split_ifs with lt
      · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_left pos.le)
      · simpa using not_lt.1 lt
    rw [Spans, pr_unif_prod, not_le] at h
    have half : (1 : ℝ) / D = 1 / (2 * D : ℕ) + 1 / (2 * D : ℕ) := by push_cast; ring
    linarith
  -- Markov's inequality loses a factor 2D, which is at most 2^D.
  refine ((Law.pr_mono _ many).trans (Law.pr_ge_le _ (fun J => Law.pr_nonneg ..) pos)).trans ?_
  have double : ((2 * D : ℕ) : ℝ) ≤ 2 ^ D := by exact_mod_cast Nat.mul_le_pow (by decide) D
  rw [div_div_eq_mul_div, div_one]
  calc _ ≤ 1 / 2 ^ (z + D) * (2 : ℝ) ^ D := by gcongr
    _ = _ := by rw [pow_add]; field_simp

end Pke.IndependentFactors.SeededTables
