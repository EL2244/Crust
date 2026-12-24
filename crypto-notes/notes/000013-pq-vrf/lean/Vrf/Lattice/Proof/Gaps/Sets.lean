import Vrf.Lattice.Proof.Gaps.Split
import Vrf.Lattice.Proof.Unclear.Main
import Vrf.Lattice.Proof.Unpred.Main
import Vrf.Lattice.Proof.Rate.Sets
/-! # Theorem 3, from Lemma 8 -/
namespace Vrf.Lattice.Gaps
theorem rates (h : Lemma8) : Each Succeeds 0.174 0.282 0.175 0.152 :=
  ⟨Rate.rate1 h.1, Rate.rate3 h.2.1, Rate.rate5 h.2.2.1, Rate.rateTight h.2.2.2⟩
theorem adds (h : Lemma8) : Adds cat1 134.5 132.5 132 ∧ Adds cat3 128.1 194.5 128 ∧ Adds cat5 131 258.5 130 ∧ Adds tight 134.5 156.5 134 :=
  have c := Unpred.Main.lemma7; have u := Unclear.unclear; have s := rates h
  ⟨adds_cat1 (by norm_num) (by norm_num) s.1 u.1 c.1.2, adds_cat3 (by norm_num) (by norm_num) s.2.1 u.2.1 c.2.1.2,
    adds_cat5 (by norm_num) (by norm_num) s.2.2.1 u.2.2.1 c.2.2.1.2, adds_tight (by norm_num) (by norm_num) s.2.2.2 u.2.2.2 c.2.2.2.2⟩
theorem theorem3_of (h : Lemma8) : Theorem3 :=
  have u := Unclear.unclear; have v := Unclear.unclearAt; have a := adds h
  ⟨⟨allSized, Correct.Main.decodes, Correct.Main.correct, Correct.Main.noFalseProof⟩, ⟨Walk.Main.attempt, Walk.Main.survival, rates h⟩,
    ⟨⟨u.1, v.1⟩, ⟨u.2.1, v.2.1⟩, ⟨u.2.2.1, v.2.2.1⟩, u.2.2.2, v.2.2.2⟩, a.1.both, a.2.1.both, a.2.2.1.both, a.2.2.2.both⟩
theorem failures_of (h : Lemma8) : Failures := by
  obtain ⟨c₁, c₃, c₅, c⟩ := Unpred.Main.lemma7; obtain ⟨p₁, p₃, p₅, p⟩ := Walk.Main.precision
  obtain ⟨s₁, s₃, s₅, s⟩ := rates h; obtain ⟨a₁, a₃, a₅, a⟩ := adds h
  have e₁ : (0.174 : ℝ) = (0.174 : ℚ) := by norm_num
  have e₃ : (0.282 : ℝ) = (0.282 : ℚ) := by norm_num
  have e₅ : (0.175 : ℝ) = (0.175 : ℚ) := by norm_num
  have e : (0.152 : ℝ) = (0.152 : ℚ) := by norm_num
  rw [Failures, e₁, e₃, e₅, e]
  exact ⟨exhausted_of a₁ (e₁ ▸ s₁) c₁.2 p₁ (by norm_num) (by decide +kernel), exhausted_of a₃ (e₃ ▸ s₃) c₃.2 p₃ (by norm_num) (by decide +kernel),
    exhausted_of a₅ (e₅ ▸ s₅) c₅.2 p₅ (by norm_num) (by decide +kernel), exhausted_of a (e ▸ s) c.2 p (by norm_num) (by decide +kernel)⟩
theorem gapsSplit_of (h : Lemma8) : GapsSplit := by
  obtain ⟨c₁, c₃, c₅, c⟩ := Unpred.Main.lemma7; obtain ⟨p₁, p₃, p₅, p⟩ := Walk.Main.precision
  obtain ⟨s₁, s₃, s₅, s⟩ := rates h; obtain ⟨a₁, a₃, a₅, a⟩ := adds h; obtain ⟨u₁, u₃, u₅, u⟩ := Unclear.unclearAt
  have short : (2⁻¹ : ℝ) ^ (134.5 : ℝ) + 2⁻¹ ^ 169 ≤ 2⁻¹ ^ (134.4 : ℝ) :=
    tenth_of 269 2 169 1344 (0.7072 / 2 ^ 134) (by norm_num) (by norm_num) (by decide +kernel)
  exact ⟨split_of a₁.1 u₁ s₁ c₁.2 p₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) short
      (tenth_of 265 2 299 1324 (0.7072 / 2 ^ 132) (by norm_num) (by norm_num) (by decide +kernel)),
    split_of a₃.1 u₃ s₃ c₃.2 p₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (tenth_of 1281 10 169 1280 (0.934 / 2 ^ 128) (by norm_num) (by norm_num) (by decide +kernel))
      (tenth_of 389 2 299 1944 (0.7072 / 2 ^ 194) (by norm_num) (by norm_num) (by decide +kernel)),
    split_of a₅.1 u₅ s₅ c₅.2 p₅ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (tenth_of 131 1 169 1309 (1 / 2 ^ 131) (by norm_num) (by norm_num) (by decide +kernel))
      (tenth_of 517 2 299 2584 (0.7072 / 2 ^ 258) (by norm_num) (by norm_num) (by decide +kernel)),
    split_of a.1 u s c.2 p (by norm_num) (by norm_num) (by norm_num) (by norm_num) short
      (tenth_of 313 2 299 1564 (0.7072 / 2 ^ 156) (by norm_num) (by norm_num) (by decide +kernel))⟩
end Vrf.Lattice.Gaps
