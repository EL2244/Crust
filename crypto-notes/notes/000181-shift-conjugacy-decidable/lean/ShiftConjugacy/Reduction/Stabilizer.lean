import ShiftConjugacy.ClosedWords
/-!
# Removing the word that acts on the right

A pair (I + WT, (I + TW)⁻¹) fixes W exactly and keeps the class, as in (5.2). A frame W is invertible over 𝒪, so in the
limit TW is arbitrary, and every word is nearly the second member of such a pair (`stabilizer`). The error is a word in
letters that tend to I, which are safe. This takes the place of Lemma 5.5 and of Step 3 of Proposition 10.2.
-/
namespace ShiftConjugacy.WordGroups
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {P Q P' Q' : Matrix ι ι 𝒮} {W : SeriesMatrix ι}
  {c : ℝ} {Y : SeriesMatrix ι → SeriesMatrix ι → Prop} {i j z : ι} {a : 𝒮}

/-- A polynomial word is a constant word over 𝒮. -/
theorem word_const {P : SeriesMatrix ι} (h : Word polys P) :
    ∃ P' : Matrix ι ι 𝒮, InEL P' ∧ P'.map 𝒮.lim = P ∧ ∀ n, P'.map (𝒮.term n) = P := by
  induction h with
  | one => exact ⟨1, .one, map_one_matrix _, fun _ => map_one_matrix _⟩
  | step hij ha _ ih =>
    obtain ⟨P', word, limit, terms⟩ := ih
    obtain ⟨a, limit', terms'⟩ := 𝒮.exists_const ha
    exact ⟨_, word.step (a := a) hij trivial, by rw [Matrix.map_mul, letter_map, limit, limit'],
      fun n => by rw [Matrix.map_mul, letter_map, terms, terms']⟩

/-- No edge of the graph I - W meets the vertex `z`. -/
def IsolatedVertex (W : SeriesMatrix ι) (z : ι) : Prop :=
  ∀ i, W z i = (1 : SeriesMatrix ι) z i ∧ W i z = (1 : SeriesMatrix ι) i z

/-- V is the constant sequence W, and its vertex `z` is isolated. -/
structure ConstantLift (V : Matrix ι ι 𝒮) (W : SeriesMatrix ι) (z : ι) : Prop where
  lim : V.map 𝒮.lim = W
  term : ∀ n, V.map (𝒮.term n) = W
  row : ∀ i, V z i = if z = i then 1 else 0
  col : ∀ i, V i z = if i = z then 1 else 0

theorem exists_constantLift (hp : MatrixIn polys W) (hz : IsolatedVertex W z) : ∃ V, ConstantLift V W z := by
  obtain ⟨V, limit, terms⟩ : ∃ V : Matrix ι ι 𝒮, V.map 𝒮.lim = W ∧ ∀ n, V.map (𝒮.term n) = W := by
    choose V limit terms using fun i j => 𝒮.exists_const (hp i j)
    exact ⟨V, Matrix.ext limit, fun n => Matrix.ext fun i j => terms i j n⟩
  have entry (i j) (h : W i j = (1 : SeriesMatrix ι) i j) : V i j = if i = j then 1 else 0 := by
    have image (f : 𝒮 →+* Series) (e : V.map f = W) : f (V i j) = f (if i = j then 1 else 0) :=
      (congrFun₂ e i j).trans (h.trans (congrFun₂ (map_one_matrix f) i j).symm)
    exact 𝒮.ext (fun n => image _ (terms n)) (image _ limit)
  exact ⟨V, limit, terms, fun i => entry z i (hz i).1, fun i => entry i z (hz i).2⟩

/-- The pair fixes W and keeps Y. -/
structure FixingPair (Y : SeriesMatrix ι → SeriesMatrix ι → Prop) (W : SeriesMatrix ι) (P Q : Matrix ι ι 𝒮) : Prop where
  left : InEL P
  right : InEL Q
  eq : P.map 𝒮.lim * W * Q.map 𝒮.lim = W
  keep : ∀ g h : Matrix ι ι 𝒮, InEL g → InEL h → (OnTerms Y (g * P) (Q * h) ↔ OnTerms Y g h)

theorem FixingPair.one : FixingPair Y W 1 1 :=
  ⟨.one, .one, by rw [map_one_matrix, one_mul, mul_one], fun _ _ _ _ => by rw [one_mul, mul_one]⟩

theorem FixingPair.mul (h : FixingPair Y W P Q) (h' : FixingPair Y W P' Q') : FixingPair Y W (P' * P) (Q * Q') := by
  refine ⟨h'.left.mul h.left, h.right.mul h'.right, ?_, fun g k hg hk => ?_⟩
  · calc _ = P'.map 𝒮.lim * (P.map 𝒮.lim * W * Q.map 𝒮.lim) * Q'.map 𝒮.lim := by simp only [Matrix.map_mul, mul_assoc]
      _ = W := by rw [h.eq, h'.eq]
  · rw [← mul_assoc, mul_assoc Q, h.keep _ _ (hg.mul h'.left) (h'.right.mul hk), h'.keep _ _ hg hk]

section
variable (hY : KeptBySafeSteps c W Y)
include hY

/-- The pair (I + WT, (I + TW)⁻¹) for T = v w. The conditions on supports make both members words. -/
theorem fixingPair_shear {V : Matrix ι ι 𝒮} (hV : ConstantLift V W z) (v w : ι → 𝒮)
    (left : ∀ i, (V *ᵥ v) i = 0 ∨ w i = 0) (right : ∀ i, v i = 0 ∨ (w ᵥ* V) i = 0) :
    FixingPair Y W (shear (V *ᵥ v) w) (shear v (-(w ᵥ* V))) := by
  have first : shear (V *ᵥ v) w = 1 + V * vecMulVec v w := by rw [mul_vecMulVec, shear]
  have second : (1 + vecMulVec v w * V) * shear v (-(w ᵥ* V)) = 1 := by
    rw [vecMulVec_mul]; exact shear_mul_neg (dot_of_disjoint right)
  have pass : shear (V *ᵥ v) w * V = V * (1 + vecMulVec v w * V) := by
    rw [first, add_mul, mul_add, one_mul, mul_one, mul_assoc]
  refine ⟨shear_word left fun _ _ => trivial,
    shear_word (fun i => (right i).imp id neg_eq_zero.2) fun _ _ => trivial,
    by rw [← hV.lim, ← Matrix.map_mul, ← Matrix.map_mul, pass, mul_assoc, second, mul_one],
    fun g h hg hh => eventually_congr (.of_forall fun n => ?_)⟩
  have polynomial (A : Matrix ι ι 𝒮) : MatrixIn polys (A.map (𝒮.term n)) := fun i j => (A i j).term_mem n
  have inverse := congrArg (·.map (𝒮.term n)) second
  simp only [first, Matrix.map_mul, Matrix.map_add _ (map_add (𝒮.term n)), map_one_matrix, hV.term] at inverse ⊢
  exact hY.fix _ _ _ _ (word_term hg n) (word_term hh n) (polynomial _) (polynomial _) (mul_eq_one_comm.1 inverse)

/-- A letter in the column of the isolated vertex is the second member of a fixing pair. -/
theorem fixingPair_column {V : Matrix ι ι 𝒮} (hV : ConstantLift V W z) (hi : i ≠ z) (a : 𝒮) :
    ∃ P₀, FixingPair Y W P₀ (𝐞 i z a) := by
  have row : Pi.single z (-a) ᵥ* V = -Pi.single z a := by ext k; rw [vecMul, single_dotProduct, hV.row]; entries
  have pair := fixingPair_shear hY hV (Pi.single i 1) (Pi.single z (-a))
    (fun k => by by_cases hk : k = z <;> simp [hk, hV.row, hi.symm]) fun k => by rw [row]; entries
  rw [row, neg_neg, ← letter_eq_shear] at pair
  exact ⟨_, pair⟩

variable (hW : Frame W)
include hW

/-- So is a letter in its row, up to letters that tend to I. Here T has a row `y` that tends to -a e_j W⁻¹. -/
theorem fixingPair_row {V : Matrix ι ι 𝒮} (hV : ConstantLift V W z) (hz : IsolatedVertex W z) (hj : z ≠ j) (a : 𝒮) :
    ∃ P₀ N, NullWord N ∧ FixingPair Y W P₀ (𝐞 z j a * N) := by
  have no_path : W⁻¹ j z = 0 := by
    simpa [Matrix.mul_apply, fun i => (hz i).2, Matrix.one_apply, hj.symm] using congrFun₂ hW.acyclic.inv_mul j z
  have lift (k) : ∃ y : 𝒮, 𝒮.lim y = -𝒮.lim a * W⁻¹ j k ∧ (k = z → y = 0) := by
    by_cases hk : k = z
    · exact ⟨0, by simp [hk, no_path], fun _ => rfl⟩
    · exact (𝒮.exists_lift (mul_mem (neg_mem a.lim_mem) (hW.inv j k))).imp fun y h => ⟨h, fun e => absurd e hk⟩
  choose y hy zero using lift
  have corner : (y ᵥ* V) z = 0 := by simp [vecMul, dotProduct, hV.col, zero z rfl]
  have limit (k) : 𝒮.lim ((y ᵥ* V) k) = -𝒮.lim a * (1 : SeriesMatrix ι) j k := by
    rw [RingHom.map_vecMul, hV.lim, ← hW.acyclic.inv_mul]
    simp only [vecMul, dotProduct, Function.comp, hy, Matrix.mul_apply, mul_sum, mul_assoc]
  have error : NullWord (shear (Pi.single z 1) (-(y ᵥ* V) - Pi.single j a)) :=
    shear_word (fun k => by by_cases hk : k = z <;> simp [hk, corner, hj]) fun i k => by
      by_cases hk : k = j
      · simp [limit, hk]
      · simp [limit, hk, Ne.symm hk]
  have pair := fixingPair_shear hY hV (Pi.single z 1) y
    (fun k => by by_cases hk : k = z <;> simp [hk, hV.col, zero z rfl])
    fun k => by by_cases hk : k = z <;> simp [hk, corner]
  rw [← add_sub_cancel (Pi.single j a) (-(y ᵥ* V)), shear_add_right (by simp [hj]), ← letter_eq_shear] at pair
  exact ⟨_, _, error, pair⟩

/-- **Every word is undone by the second member of a pair that fixes W**, up to letters that tend to I. The letters in
the row and the column of the isolated vertex generate EL. -/
theorem stabilizer [ThreeIndices ι] (hp : MatrixIn polys W) (hz : IsolatedVertex W z) (hQ : InEL Q) :
    ∃ P₀ Q₀, FixingPair Y W P₀ Q₀ ∧ NullWord (Q₀ * Q) := by
  obtain ⟨V, hV⟩ := exists_constantLift hp hz
  obtain ⟨G, _, φ, hφ, ker⟩ := (null_words_normal (ι := ι)).exists_quotient
  let Second (g : G) : Prop := ∃ P₀ Q₀, FixingPair Y W P₀ Q₀ ∧ φ Q₀ = g
  have mul {g h} : Second g → Second h → Second (g * h) := fun ⟨_, _, h, e⟩ ⟨_, _, h', e'⟩ =>
    ⟨_, _, h.mul h', by rw [hφ.mul h.right h'.right, e, e']⟩
  have column {i} (hi : i ≠ z) (a) : Second (φ (𝐞 i z a)) :=
    let ⟨_, pair⟩ := fixingPair_column hY hV hi a; ⟨_, _, pair, rfl⟩
  have row {j} (hj : z ≠ j) (a) : Second (φ (𝐞 z j a)) :=
    let ⟨_, _, null, pair⟩ := fixingPair_row hY hW hV hz hj a
    ⟨_, _, pair, by rw [hφ.mul (inEL_letter hj) (inEL_of null), (ker (inEL_of null)).2 null, mul_one]⟩
  have letter {i j} (hij : i ≠ j) (a) : Second (φ (𝐞 i j a)) := by
    by_cases hi : i = z
    · rw [hi] at hij ⊢; exact row hij a
    by_cases hj : z = j
    · rw [← hj]; exact column hi a
    have commutator := mul (mul (mul (column hi a) (row hj 1)) (column hi (-a))) (row hj (-1))
    rw [hφ.steinberg hi hj hij, hφ.neg hi, hφ.neg hj] at commutator
    simpa only [← mul_assoc, mul_inv_cancel_right, mul_one] using commutator
  have all {Q} (h : InEL Q) : Second (φ Q) := by
    induction h with
    | one => exact ⟨1, 1, .one, rfl⟩
    | step hij _ hQ ih => rw [hφ.mul (inEL_letter hij) hQ]; exact mul (letter hij _) ih
  obtain ⟨P₀, Q₀, pair, e⟩ := all hQ.inv
  exact ⟨P₀, Q₀, pair, (ker (pair.right.mul hQ)).1 (by rw [hφ.mul pair.right hQ, e, hφ.inv hQ, inv_mul_cancel])⟩

/-- At a frame, letters that tend to I are safe. -/
theorem null_words_on_right (hc : 0 < c) (hP : InEL P) (hF : Frame (P.map 𝒮.lim * W)) (hQ : NullWord Q)
    (hQ' : NullWord Q') : OnTerms Y P (Q' * Q) ↔ OnTerms Y P Q' := by
  induction hQ generalizing Q' with
  | one => rw [mul_one]
  | @step i j a Q hij ha _ ih =>
    rw [← mul_assoc, ih (hQ'.mul (.letter hij ha))]
    have before := ((convergesWithInverse_word hP).mul (convergesWithInverse_frame hW)).mul
      (convergesWithInverse_word (inEL_of hQ'))
    have after := before.mul (convergesWithInverse_word (inEL_letter (a := a) hij))
    have terms := before.safe (c := c) after a.conv
      (by rw [null_lim hQ', letter_map, ha, transvection_zero, mul_one, mul_one]; exact hF.safe hF (zero_mem _) hc)
    refine eventually_congr (terms.mono fun n safe => ?_)
    rw [letter_map] at safe
    rw [Matrix.map_mul, letter_map]
    exact hY.col _ _ _ _ _ (word_term hP n) (word_term (inEL_of hQ') n) hij (a.term_mem n) safe

end

end
end ShiftConjugacy.WordGroups
