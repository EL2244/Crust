import ShiftConjugacy.ClosedWords.Openness
/-!
# From a walk of limits to a word over 𝒮

Let Y be a property that safe steps keep. A safe walk between matrices over 𝒪 uses infinite series. If they are cut off
late enough, the steps are still safe, so any lift of the walk to 𝒮 keeps Y. This takes the place of Lemma 9.4.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter WordGroups
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι 𝒮} {U U' U'' W : SeriesMatrix ι} {c : ℝ}
  {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {i j : ι} {a : 𝒮}

/-- Y holds on all but finitely many terms. -/
def OnTerms (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) (P Q : Matrix ι ι 𝒮) : Prop :=
  ∀ᶠ n in atTop, Y (P.map (𝒮.term n)) (Q.map (𝒮.term n))

theorem word_term (h : InEL P) (n : ℕ) : Word polys (P.map (𝒮.term n)) := h.map _ fun a _ => a.term_mem n

/-- The word P leads from the limit U to the limit U'. It keeps Y, by whatever word `g` the limit U was reached from
the frame W. -/
structure Preserves (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) (W U U' : SeriesMatrix ι)
    (P : Matrix ι ι 𝒮) : Prop where
  word : InEL P
  eq : P.map 𝒮.lim * U = U'
  keep : ∀ g : Matrix ι ι 𝒮, InEL g → g.map 𝒮.lim * W = U → (OnTerms Y (P * g) 1 ↔ OnTerms Y g 1)

theorem Preserves.one : Preserves Y W U U 1 := ⟨.one, by rw [map_one_matrix, one_mul], fun _ _ _ => by rw [one_mul]⟩

theorem Preserves.mul (h : Preserves Y W U' U'' P) (h' : Preserves Y W U U' Q) : Preserves Y W U U'' (P * Q) :=
  ⟨h.word.mul h'.word, by rw [Matrix.map_mul, mul_assoc, h'.eq, h.eq], fun g hg e => by
    rw [mul_assoc, h.keep _ (h'.word.mul hg) (by rw [Matrix.map_mul, mul_assoc, e, h'.eq]), h'.keep g hg e]⟩

theorem Preserves.inv (h : Preserves Y W U U' P) : Preserves Y W U' U P⁻¹ := by
  have back : P⁻¹.map 𝒮.lim * U' = U := by
    rw [← h.eq, ← mul_assoc, ← Matrix.map_mul, h.word.inv_mul, map_one_matrix, one_mul]
  refine ⟨h.word.inv, back, fun g hg e => ?_⟩
  rw [← h.keep _ (h.word.inv.mul hg) (by rw [Matrix.map_mul, mul_assoc, e, back]), ← mul_assoc, h.word.mul_inv, one_mul]

variable (hY : KeptBySafeSteps c W Y) (hW : Frame W)
include hY hW

/-- **A letter over 𝒮 whose limit is a safe step keeps Y**, because safety is an open condition. -/
theorem safe_letter_preserves (hs : SafeStep c i j (𝒮.lim a) U U') : Preserves Y W U U' (𝐞 i j a) := by
  refine ⟨inEL_letter hs.ne, by rw [letter_map, hs.eq], fun g hg e => ?_⟩
  have before := (convergesWithInverse_word hg).mul (convergesWithInverse_frame hW)
  have after := (convergesWithInverse_word (inEL_letter (a := a) hs.ne)).mul before
  have terms := before.safe (c := c) after a.conv (by rw [e, letter_map, ← hs.eq]; exact hs.safe)
  refine eventually_congr (terms.mono fun n safe => ?_)
  rw [letter_map] at safe
  rw [Matrix.map_mul, letter_map, map_one_matrix]
  exact hY.row _ _ _ _ _ (word_term hg n) .one hs.ne (a.term_mem n) (by rwa [mul_one])

theorem safe_step_lifts {x : Series} (hs : SafeStep c i j x U U') :
    ∃ a, 𝒮.lim a = x ∧ Preserves Y W U U' (𝐞 i j a) := by
  obtain ⟨a, rfl⟩ := 𝒮.exists_lift hs.mem
  exact ⟨a, rfl, safe_letter_preserves hY hW hs⟩

/-- **A safe walk lifts to a word that keeps Y.** -/
theorem safe_walk_lifts (h : SafeWalk c U U') : ∃ P, Preserves Y W U U' P := by
  induction h with
  | refl => exact ⟨1, .one⟩
  | tail _ hs ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨i, j, z, hs⟩ := hs
    obtain ⟨a, -, ha⟩ := safe_step_lifts hY hW hs
    exact ⟨_, ha.mul hP⟩

end
end ShiftConjugacy
