import ShiftConjugacy.CommonLimit.Walk.ShortOrbits
import ShiftConjugacy.Words.Rounding.SmallWords
/-!
# The two walks meet

As more and more loops are cut off two graphs, what is left at the old vertices tends to I on both sides. The two
remainders have the same determinant, so at a late stage a word of small weight takes one to the other. The word is safe
however many new vertices there are by then, because it does not touch them and they have no negative edges.
-/
namespace ShiftConjugacy.Walks
open PowerSeries Matrix Finset Filter
open Rounding (LimitOfWeight)
variable [Radius] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {c δ η B : ℝ}
  {x x₀ x₀' : ι → Series} {W W' : SeriesMatrix ι} {P : Matrix ι ι 𝒮}

/-! ## Small words are safe -/

theorem normLE_of_small_word (small : δ ≤ 1 / 8) (hP : WeightLE P δ) (i j : ι) : NormLE (P.map 𝒮.lim i j) 2 := by
  have one : NormLE ((1 : SeriesMatrix ι) i j) 1 := by
    rw [Matrix.one_apply]; split_ifs; exacts [normLE_one, normLE_zero zero_le_one]
  exact ((hP.near (by linarith) i j).1.add one).cast (by ring) (by linarith)

/-- A small word times a small diagonal graph is near I, and has a bounded inverse. -/
theorem small_word_bounds (small : δ ≤ 1 / 8) (hx : ∀ i, NormLE (x i) δ) (hP : WeightLE P δ) :
    (∀ i j, NormLE ((P.map 𝒮.lim * diagonalGraph x - 1) i j) (4 * δ)) ∧
      ∃ V : SeriesMatrix ι, P.map 𝒮.lim * diagonalGraph x * V = 1 ∧ ∀ i j, NormLE (V i j) 4 := by
  have const (i) : constantCoeff (x i) = 0 := (hx i).const (by linarith)
  refine ⟨fun i j => ?_, diagonal (fun i => geomSeries (x i)) * P⁻¹.map 𝒮.lim, ?_, fun i j => ?_⟩
  · exact ((hP.near (by linarith) i j).1.sub ((normLE_of_small_word small hP i j).mul (hx j))).cast
      (by rw [Matrix.sub_apply, diagonalGraph, mul_diagonal]; ring) (by linarith)
  · rw [mul_assoc, ← mul_assoc (diagonalGraph x), diagonalGraph_mul const, one_mul, ← Matrix.map_mul,
      (WeightLE.word hP).mul_inv, map_one_matrix]
  · have paths := ((hx i).mono small).geomSeries (const i) (by norm_num)
    rw [diagonal_mul]
    exact (paths.mul (normLE_of_small_word small (WeightLE.inv hP) i j)).mono (by norm_num)

/-- Beside such a matrix, the new vertices add nothing to the coefficients of the wrong sign. -/
theorem nearlyNonneg_with_new_vertices {V : SeriesMatrix ι} {y : κ → Series} (near : ∀ i j, NormLE ((W - 1) i j) δ)
    (lt_one : δ < 1) (small : δ ≤ η * η) (inverse : W * V = 1) (bound : ∀ i j, NormLE (V i j) B)
    (tame : ∀ j, Tame (y j)) (nonneg : 0 ≤ B) (large : 1 / (1 - r) ≤ B) :
    NearlyNonneg B (Sum.elim (fun _ => η) fun _ => 0) (fromBlocks W 0 0 (diagonalGraph y)) where
  acyclic := acyclic_of_const <| by
    rw [one_sub_blocks, neg_zero, neg_zero, ← neg_sub]
    rintro (i | i) (j | j)
    · exact (near i j).neg.const lt_one
    · exact map_zero _
    · exact map_zero _
    · rw [fromBlocks_apply₂₂, one_sub_diagonalGraph]; split_ifs; exacts [(tame i).1.const, map_zero _]
  inv := by
    rw [inv_eq_right_inv (B := fromBlocks V 0 0 (diagonal fun j => geomSeries (y j)))
      (by rw [fromBlocks_multiply, inverse, diagonalGraph_mul fun j => (tame j).1.const]; simp)]
    rintro (i | i) (j | j)
    · exact bound i j
    · exact normLE_zero nonneg
    · exact normLE_zero nonneg
    · rw [fromBlocks_apply₂₂, diagonal_apply]; split_ifs; exacts [(tame i).2.mono large, normLE_zero nonneg]
  positivePart := by
    rw [← fromBlocks_one, blocks_sub, sub_zero, sub_zero]
    rintro (i | i) (j | j)
    · exact (near i j).positivePart.mono small
    · exact positivePart_of_nonpos le_rfl (by simp)
    · exact positivePart_of_nonpos le_rfl (by simp)
    · exact (frame_diagonalGraph fun j => (tame j).loop).nonneg.positivePart i j (by simp)

/-- **A word of small weight on the old vertices is a safe walk**, whatever the number of new vertices. -/
theorem small_word_walk (ι : Type) [Fintype ι] [DecidableEq ι] (hc : 0 < c) :
    ∃ δ, 0 < δ ∧ ∀ (s : ℕ) (y : Fin s → Series) (x : ι → Series) (A : SeriesMatrix ι),
      (∀ j, Tame (y j)) → (∀ i, NormLE (x i) δ) → LimitOfWeight A δ →
      SafeWalk c (fromBlocks (diagonalGraph x) 0 0 (diagonalGraph y))
        (fromBlocks (A * diagonalGraph x) 0 0 (diagonalGraph y)) := by
  obtain ⟨B, four, large⟩ : ∃ B : ℝ, 4 ≤ B ∧ 1 / (1 - r) ≤ B := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨η, hη, room⟩ := safe_room (c := c) (B := B) (ω := fun _ : ι => 0) (by simpa using hc)
  obtain ⟨δ, hδ, small, smaller⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ η * η / 4 :=
    ⟨_, lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, hδ, ?_⟩
  rintro s y x _ tame hx ⟨P, hP, rfl⟩
  have nearlyNonneg {P : Matrix ι ι 𝒮} (hP : WeightLE P δ) : NearlyNonneg (B + η) (Sum.elim (fun _ => η) fun _ => 0)
      (fromBlocks (P.map 𝒮.lim * diagonalGraph x) 0 0 (diagonalGraph y)) := by
    obtain ⟨near, V, inverse, bound⟩ := small_word_bounds small hx hP
    exact nearlyNonneg_with_new_vertices near (by linarith) (by linarith) inverse
      (fun i j => (bound i j).mono (by linarith)) tame (by linarith) (by linarith)
  -- The partial products of the word are small too.
  obtain ⟨w, le, weight⟩ : ∃ w, w ≤ δ ∧ WeightLE P w := ⟨δ, le_rfl, hP⟩
  induction weight with
  | one _ => rw [map_one_matrix, one_mul]; exact .refl
  | @step i j a P u v w hij letter rest sum ih =>
    have le' : v ≤ δ := by linarith [letter.nonneg]
    refine (ih (WeightLE.mono rest le') le').step (z := 𝒮.lim a)
      ⟨(Function.Embedding.inl : ι ↪ ι ⊕ Fin s).injective.ne hij, ?_, B + η, _, by linarith, ?_, ?_,
        letter.mono (by linarith [rest.nonneg]), nearlyNonneg (WeightLE.mono rest le'), nearlyNonneg hP⟩
    · rw [← pad_letter, pad_inl, Matrix.map_mul, letter_map]; simp [fromBlocks_multiply, mul_assoc]
    · rintro (i | i); exacts [hη.le, le_rfl]
    · simpa [Fintype.sum_sum_type] using room

/-! ## The remainders are small -/

/-- What is left tends to I, since its loops are among the long paths of one convergent graph. -/
theorem remainder_converges {n : ℕ → ℕ} {y : ℕ → ℕ → Series} {x : ℕ → ι → Series}
    (h : ∀ k, CutStage c W x₀ (k + 1) (n k) (y k) (x k)) (h₀ : ∀ i, Loop (x₀ i)) (i : ι) :
    Converges atTop (fun k => 1 - x k i) 1 := by
  refine ⟨one_mem _, fun ε hε => ((h₀ i).star.choose_spec.tail hε).mono fun k tail => ?_⟩
  have pos := ((h k).loop i).pos
  refine (tail.of_le pos.nonneg fun m => ?_).neg.cast (by ring) le_rfl
  rw [coeff_sub_truncate]; split_ifs with hm
  · exact (X_pow_dvd_iff.1 ((h k).long i) m (by omega)).le
  · exact le_iff_coeff.1 ((le_geomSeries pos.nonneg pos.const).trans ((h k).fewer_paths i)) m

/-- **If the same loops of every length can be cut off two graphs, safe steps join the graphs.** -/
theorem walks_meet (hc : 0 < c) (o : ι) (h₀ : ∀ i, Loop (x₀ i)) (h₀' : ∀ i, Loop (x₀' i)) {p : ℕ → Series}
    (h : ∀ k, CutFromBoth c W W' x₀ x₀' (k + 1) (p k)) :
    ∀ᶠ s in atTop, SafeWalk c (pad (.inl : ι ↪ ι ⊕ Fin s) W) (pad .inl W') := by
  choose n y x x' stage stage' _ _ det using h
  obtain ⟨δ, hδ, safe⟩ := small_word_walk ι hc
  -- The quotient of the two remainders is diagonal, has determinant 1, and tends to I.
  choose v limit inverse using fun i => Rounding.converges_inverse (remainder_converges stage h₀ i)
  replace inverse := eventually_all.2 inverse
  have vanishes := Rounding.weightVanishes_diagonal o (d := fun k i => (1 - x' k i) * v i k)
    (fun i => by simpa using (remainder_converges stage' h₀' i).mul (limit i))
    (inverse.mono fun k hk => by rw [prod_mul_distrib, det, ← prod_mul_distrib]; exact prod_eq_one fun i _ => hk i)
  -- Go to a late stage on one side, cross by the small word, and go back on the other side.
  obtain ⟨k, inverse, word, near⟩ := (inverse.and <| (vanishes δ hδ).and <|
    eventually_all.2 fun i => (remainder_converges stage h₀ i).near δ hδ).exists
  have quotient : diagonalGraph (x' k) = diagonal (fun i => (1 - x' k i) * v i k) * diagonalGraph (x k) := by
    rw [diagonalGraph, diagonalGraph, diagonal_mul_diagonal]
    congr 1; funext i; linear_combination (x' k i - 1) * inverse i
  filter_upwards [eventually_ge_atTop (n k)] with s hs
  refine ((stage k).walk s hs).trans (SafeWalk.trans ?_ ((stage' k).walk s hs).symm)
  rw [diagonalGraph_elim, diagonalGraph_elim, quotient]
  exact safe s _ _ _ (fun j => (stage k).tame j) (fun i => (near i).neg.cast (by ring) le_rfl) word

end ShiftConjugacy.Walks
