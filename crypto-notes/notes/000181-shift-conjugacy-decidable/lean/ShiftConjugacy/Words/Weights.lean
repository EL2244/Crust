import ShiftConjugacy.Words.Sequences
/-!
# The weight of a word

The weight of a word over 𝒮 is the sum of the norms of the limits of its letters. A word of small weight stays near I.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The value of a word over 𝒮 of at most this weight. -/
inductive WeightLE : Matrix ι ι 𝒮 → ℝ → Prop
  | one {w : ℝ} : 0 ≤ w → WeightLE 1 w
  | step {i j : ι} {a : 𝒮} {P : Matrix ι ι 𝒮} {u v w : ℝ} :
      i ≠ j → NormLE (𝒮.lim a) u → WeightLE P v → u + v ≤ w → WeightLE (𝐞 i j a * P) w

variable {P Q : Matrix ι ι 𝒮} {u v w : ℝ} {i j : ι}

theorem WeightLE.nonneg (h : WeightLE P w) : 0 ≤ w := by
  induction h with
  | one h => exact h
  | step _ ha _ _ _ => linarith [ha.nonneg]

theorem WeightLE.mono (h : WeightLE P u) (huv : u ≤ v) : WeightLE P v := by
  cases h with
  | one h => exact .one (h.trans huv)
  | step h1 h2 h3 h4 => exact .step h1 h2 h3 (h4.trans huv)

theorem WeightLE.letter {a : 𝒮} (h : i ≠ j) (ha : NormLE (𝒮.lim a) u) : WeightLE (𝐞 i j a) u := by
  simpa only [mul_one] using WeightLE.step h ha (.one le_rfl) (add_zero u).le

theorem WeightLE.mul (h : WeightLE P u) (h' : WeightLE Q v) : WeightLE (P * Q) (u + v) := by
  induction h with
  | one h => rw [one_mul]; exact WeightLE.mono h' (by linarith)
  | step h1 h2 _ h4 ih => rw [mul_assoc]; exact .step h1 h2 ih (by linarith)

theorem WeightLE.word (h : WeightLE P u) : Word ⊤ P := by
  induction h with
  | one _ => exact .one
  | step h1 _ _ _ ih => exact ih.step h1 trivial

theorem WeightLE.inv (h : WeightLE P u) : WeightLE P⁻¹ u := by
  induction h with
  | one h => rw [inv_one]; exact .one h
  | step h1 h2 _ h4 ih =>
    rw [Matrix.mul_inv_rev, letter_inv h1]
    exact WeightLE.mono (WeightLE.mul ih (WeightLE.letter h1 (h2.neg.cast (map_neg _ _) le_rfl))) (by linarith)

/-- A word of small weight is near I, and so is its inverse. -/
theorem WeightLE.near (h : WeightLE P w) (hw : 2 * w ≤ 1) (k m : ι) :
    NormLE (P.map 𝒮.lim k m - (1 : SeriesMatrix ι) k m) (2 * w) ∧
    NormLE ((P.map 𝒮.lim)⁻¹ k m - (1 : SeriesMatrix ι) k m) (2 * w) := by
  induction h generalizing k m with
  | one h => rw [map_one_matrix, inv_one, sub_self, and_self]; exact normLE_zero (by linarith)
  | @step i j a P u v w hij ha hP h ih =>
    have hu := ha.nonneg
    have ih := ih (by linarith)
    -- A row or column operation adds z y to the entry x, where |z| ≤ u and |y| ≤ 2.
    have operation {x y z : Series} {i j : ι} (p : Prop) [Decidable p] (hz : NormLE z u)
        (hx : NormLE (x - (1 : SeriesMatrix ι) k m) (2 * v)) (hy : NormLE (y - (1 : SeriesMatrix ι) i j) (2 * v)) :
        NormLE ((x + if p then z * y else 0) - (1 : SeriesMatrix ι) k m) (2 * w) := by
      have one : NormLE ((1 : SeriesMatrix ι) i j) 1 := by
        rw [Matrix.one_apply]; split_ifs; exacts [normLE_one, normLE_zero zero_le_one]
      have two : NormLE y 2 := (hy.add one).cast (by ring) (by linarith)
      split_ifs
      · exact (hx.add (hz.mul two)).cast (by ring) (by linarith)
      · exact hx.cast (by ring) (by linarith)
    rw [Matrix.map_mul, letter_map, Matrix.mul_inv_rev, letter_inv hij, letter_mul_apply, mul_letter_apply]
    exact ⟨operation _ ha (ih _ _).1 (ih _ _).1, operation _ ha.neg (ih _ _).2 (ih _ _).2⟩

/-- `∀ᶠ P in light, …` says "for all words of small enough weight". -/
def light : Filter (Matrix ι ι 𝒮) where
  sets := {s | ∃ ε : ℝ, 0 < ε ∧ ∀ P, WeightLE P ε → P ∈ s}
  univ_sets := ⟨1, one_pos, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨ε, hε, h⟩ hs => ⟨ε, hε, fun P hP => hs (h P hP)⟩
  inter_sets := fun ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩ =>
    ⟨min ε δ, lt_min hε hδ, fun P hP =>
      ⟨h P (WeightLE.mono hP (min_le_left _ _)), h' P (WeightLE.mono hP (min_le_right _ _))⟩⟩

end
end ShiftConjugacy
