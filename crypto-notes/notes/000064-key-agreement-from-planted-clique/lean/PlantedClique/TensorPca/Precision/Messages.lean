import PlantedClique.TensorPca.Precision.Errors

/-!
# A coarser grid wipes out the errors

In each step of the protocol the errors grow by a factor of at most `Λ ^ 97`, and the mesh by `2 ^ w ≥ Λ ^ 100`. So each
entry of the next message is rounded as the exact entry would be, except with probability `1 / Λ ^ 3`. There are at most
`Λ ^ 2` entries, so nearly always all of them are (`NearMatrix.send`). The same gap keeps the secret vectors accurate,
and gives the right signs at the end.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {Λ y y' : ℝ} {L L' S w k : ℕ}

/-- Giving up `w` places makes up for the errors of any one step of the protocol. -/
structure Ample (Λ : ℝ) (w : ℕ) : Prop where
  large : 24 ≤ Λ
  places : Λ ^ 100 ≤ 2 ^ w

theorem Ample.room (ample : Ample Λ w) (few : k ≤ 100) (enough : w ≤ L) : Λ ^ k ≤ 2 ^ L :=
  (room_of_le ample.large ample.places few).trans (pow_le_pow_right₀ one_le_two enough)

/-- After `w` places have been given up, the error is far below the new mesh. -/
theorem Near.error_le (h : Near Λ L k y y') (ample : Ample Λ w) (coarser : L' + w ≤ L) (few : k ≤ 97) :
    |y' - y| ≤ 1 / Λ ^ 3 / 2 ^ L' := by
  have large := ample.large
  have finer : Λ ^ 100 * 2 ^ L' ≤ 2 ^ L := by
    grw [ample.places, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  calc |y' - y| ≤ Λ ^ 97 / 2 ^ L := (h.mono few large (ample.room (by omega) (by omega))).2
    _ ≤ Λ ^ 97 / (Λ ^ 100 * 2 ^ L') := by gcongr
    _ = 1 / Λ ^ 3 / 2 ^ L' := by field_simp

/-- So at `w` places fewer, a vector of length at most 1 starts again from the exponent 0. -/
theorem NearVector.coarsen {u u' : I → ℝ} (h : NearVector Λ L k u u') (short : l2Norm u ≤ 1) (ample : Ample Λ w)
    (coarser : L' + w ≤ L) (few : k ≤ 97 := by norm_num) : NearVector Λ L' 0 u u' := by
  refine ⟨h.few, fun i large _ => ⟨?_, ?_⟩⟩
  · grw [abs_apply_le_l2Norm u i, short, pow_zero]
  · grw [(h.entry i).error_le ample coarser few, pow_zero, ← show 1 ≤ Λ by linarith, one_pow, div_one]

/-! ## Sending a matrix -/

namespace NearMatrix

variable {A A' : Matrix I J ℝ}

/-- At `w` places fewer, a computed matrix has nearly the same rounding as the exact one. So in comparing what follows
we may suppose that both runs have sent the same message, a rounding of the exact matrix. -/
theorem send {X : Type} {δ : ℝ} {f g : Digits L' (I × J) → Law X} (h : NearMatrix Λ L k A A') (ample : Ample Λ w)
    (coarser : L' + w ≤ L) (rest : ∀ d ∈ (roundedMatrix L' A).support, Close δ (f d) (g d))
    (few : k ≤ 97 := by norm_num) : Close (δ + Λ⁻¹) ((roundedMatrix L' A).bind f) ((roundedMatrix L' A').bind g) := by
  have large := ample.large
  have message : Close Λ⁻¹ (roundedMatrix L' A) (roundedMatrix L' A') := by
    refine (close_rounded fun q : I × J => (h.entry q.1 q.2).error_le ample coarser few).mono ?_
    calc _ ≤ Λ * Λ * (2 ^ L' * (1 / Λ ^ 3 / 2 ^ L')) := by
          grw [Fintype.card_prod, Nat.cast_mul, h.rows, h.columns]
      _ = Λ⁻¹ := by field_simp
  exact (Close.bind_support _ rest).trans (message.bind_left g)

/-- If the exact matrix is rounded, then the result is near it, at the precision of the rounding. -/
theorem of_rounded (rows : Fintype.card I ≤ Λ) (columns : Fintype.card J ≤ Λ) (bounded : ∀ i j, |A i j| ≤ Λ ^ k)
    {d : Digits L (I × J)} (mem : d ∈ (roundedMatrix L A).support) : NearMatrix Λ L (k + 1) A (mat (entries d)) :=
  ⟨rows, columns, fun i j => Near.rounded (i := (i, j))
    (fun large _ => ⟨bounded i j, by rw [sub_self, abs_zero]; positivity⟩) mem le_rfl⟩

/-- A message, as the other party reads it. The hypothesis `h` serves only to bound the size of the exact matrix. -/
theorem heard (h : NearMatrix Λ L k A A') (ample : Ample Λ w) (coarser : L' + w ≤ L) {d : Digits L' (I × J)}
    (sent : d ∈ (roundedMatrix L' A).support) (few : k ≤ 97 := by norm_num) :
    NearMatrix Λ L' (k + 1) A (mat (entries d)) :=
  of_rounded h.rows h.columns (fun i j => (h.entry i j ample.large (ample.room (by omega) (by omega))).1) sent

end NearMatrix

/-! ## Taking a sign -/

theorem Rounded.sign_of_nonpos (h : y ≤ 0) : Rounded.sign S y = .pure false := by
  have below : 2 ^ S * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  rw [Rounded.sign, coin_eq_clamp, max_eq_left (min_le_of_right_le below), coin_zero]

theorem Rounded.sign_of_one_le (h : 1 ≤ 2 ^ S * y) : Rounded.sign S y = .pure true := by
  rw [Rounded.sign, coin_eq_clamp, min_eq_left h, max_eq_right zero_le_one, coin_one]

/-- The sign of a number that is not too small comes out right. -/
theorem Near.sign (h : Near Λ L k y y') (far : Λ⁻¹ ≤ |y|) (ample : Ample Λ w) (enough : w ≤ L) (fine : L ≤ S)
    (few : k ≤ 97 := by norm_num) : Rounded.sign S y' = .pure (decide (0 ≤ y)) := by
  have large := ample.large
  have pos : 0 < 1 / Λ ^ 3 := by positivity
  -- The error is at most half of `|y|`.
  have error : |y' - y| ≤ 1 / Λ ^ 3 := by simpa only [pow_zero, div_one] using h.error_le (L' := 0) ample (by omega) few
  have gap : 2 * (1 / Λ ^ 3) ≤ Λ⁻¹ := calc
    _ ≤ Λ ^ 2 * (1 / Λ ^ 3) := by gcongr; nlinarith only [large]
    _ = _ := by field_simp
  obtain ⟨low, high⟩ := abs_le.1 error
  obtain neg | nonneg := lt_or_ge y 0
  · rw [decide_eq_false neg.not_ge]
    exact Rounded.sign_of_nonpos (by linarith [abs_of_neg neg])
  · rw [decide_eq_true nonneg]
    refine Rounded.sign_of_one_le ?_
    calc (1 : ℝ) = Λ ^ 3 * (1 / Λ ^ 3) := by field_simp
      _ ≤ 2 ^ S * y' :=
          mul_le_mul (ample.room (by omega) (by omega)) (by linarith [abs_of_nonneg nonneg]) pos.le (by positivity)

end PlantedClique.Pca
