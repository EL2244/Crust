import PlantedClique.TensorPca.Precision.Run

/-!
# How rounding errors grow

Every formula of the protocol is Lipschitz where it is used. We need only crude bounds, so one large number `Λ` stands
for all constants, dimensions and sizes of entries, and each operation multiplies the errors by a power of it. This file
has a rule for each operation. The exponents are whatever the rules give, and it matters only that they are bounded.
-/

noncomputable section

namespace PlantedClique.Pca

open Finset Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {Λ c c' x x' y y' : ℝ} {L S j k : ℕ}

/-- The number `x'` has been computed from data with `L` correct places, and should be `x`. Both the true value and the
growth of the error are at most `Λ ^ k`. To spare the rules two side conditions, nothing is claimed if `Λ` is below 24,
which covers all their constants, or if no correct place is left. -/
def Near (Λ : ℝ) (L k : ℕ) (x x' : ℝ) : Prop := 24 ≤ Λ → Λ ^ k ≤ 2 ^ L → |x| ≤ Λ ^ k ∧ |x' - x| ≤ Λ ^ k / 2 ^ L

/-- The same for all entries of a vector, of which there are at most `Λ`. -/
structure NearVector (Λ : ℝ) (L k : ℕ) (v v' : I → ℝ) : Prop where
  few : Fintype.card I ≤ Λ
  entry : ∀ i, Near Λ L k (v i) (v' i)

/-- The same for a matrix. -/
structure NearMatrix (Λ : ℝ) (L k : ℕ) (A A' : Matrix I J ℝ) : Prop where
  rows : Fintype.card I ≤ Λ
  columns : Fintype.card J ≤ Λ
  entry : ∀ i j, Near Λ L k (A i j) (A' i j)

/-- If an exponent leaves a correct place, then so does a smaller one. -/
theorem room_of_le (large : 24 ≤ Λ) (room : Λ ^ k ≤ 2 ^ L) (le : j ≤ k := by omega) : Λ ^ j ≤ 2 ^ L :=
  (pow_le_pow_right₀ (by linarith) le).trans room

/-! ## Numbers -/

namespace Near

/-- A constant of the protocol. -/
theorem refl (h : |c| ≤ Λ) : Near Λ L 1 c c := fun large _ =>
  ⟨by rwa [pow_one], by rw [sub_self, abs_zero]; positivity⟩

theorem of_abs_le_one (h : |c| ≤ 1) : Near Λ L 1 c c := fun large => refl (by linarith) large

protected theorem sqrt (h : c ≤ Λ) : Near Λ L 1 √c √c := fun large =>
  refl ((abs_of_nonneg (Real.sqrt_nonneg c)).trans_le (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)) large

theorem mono (h : Near Λ L j x x') (le : j ≤ k) : Near Λ L k x x' := fun large room =>
  have grows : Λ ^ j ≤ Λ ^ k := pow_le_pow_right₀ (by linarith) le
  (h large (grows.trans room)).imp (·.trans grows) (·.trans (by gcongr))

theorem add (hx : Near Λ L j x x') (hy : Near Λ L k y y') : Near Λ L (max j k + 1) (x + y) (x' + y') := by
  intro large room
  obtain ⟨size, error⟩ := hx.mono (le_max_left j k) large (room_of_le large room)
  obtain ⟨size', error'⟩ := hy.mono (le_max_right j k) large (room_of_le large room)
  have twice : Λ ^ max j k + Λ ^ max j k ≤ Λ ^ (max j k + 1) := by rw [← mul_two, pow_succ]; gcongr; linarith
  constructor
  · grw [abs_add_le, size, size', twice]
  · grw [add_sub_add_comm, abs_add_le, error, error', ← add_div, twice]

theorem sub (hx : Near Λ L j x x') (hy : Near Λ L k y y') : Near Λ L (max j k + 1) (x - y) (x' - y') := by
  simp only [sub_eq_add_neg]
  exact hx.add (by simpa only [Near, abs_neg, ← neg_sub'] using hy)

theorem mul (hx : Near Λ L j x x') (hy : Near Λ L k y y') : Near Λ L (j + k + 1) (x * y) (x' * y') := by
  intro large room
  obtain ⟨size, error⟩ := hx large (room_of_le large room)
  obtain ⟨size', error'⟩ := hy large (room_of_le large room)
  have computed : |y'| ≤ 2 * Λ ^ k := by
    linarith [abs_sub_abs_le_abs_sub y' y, div_le_self (a := Λ ^ k) (by positivity) (one_le_pow₀ (n := L) one_le_two)]
  constructor
  · grw [abs_mul, size, size', ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · calc |x' * y' - x * y| = |(x' - x) * y' + x * (y' - y)| := congrArg _ (by ring)
      _ ≤ Λ ^ j / 2 ^ L * (2 * Λ ^ k) + Λ ^ j * (Λ ^ k / 2 ^ L) := by
          grw [abs_add_le, abs_mul, abs_mul, error, computed, size, error']
      _ = Λ ^ (j + k) * 3 / 2 ^ L := by ring
      _ ≤ _ := by rw [pow_succ]; gcongr; linarith

/-- The reciprocal of a number that is not too small, as `Rounded.unit` computes it. -/
theorem inv (h : Near Λ L k y y') (far : Λ⁻¹ ≤ y) (fine : L ≤ S) :
    Near Λ L (k + 3) y⁻¹ (2 ^ S / max 1 (2 ^ S * y')) := by
  intro large room
  have error := (h large (room_of_le large room)).2
  have pos : 0 < y := lt_of_lt_of_le (by positivity) far
  -- The computed number is not too small either.
  have small : Λ ^ k / 2 ^ L ≤ (Λ ^ 2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact room_of_le large room
  have gap : 2 * (Λ ^ 2)⁻¹ ≤ Λ⁻¹ := calc
    _ ≤ Λ * (Λ ^ 2)⁻¹ := by gcongr; linarith
    _ = _ := by field_simp
  have far' : (Λ ^ 2)⁻¹ ≤ y' := by linarith [(abs_le.1 error).1]
  have pos' : 0 < y' := lt_of_lt_of_le (by positivity) far'
  have size : y⁻¹ ≤ Λ := inv_le_of_inv_le₀ (by positivity) far
  have size' : y'⁻¹ ≤ Λ ^ 2 := inv_le_of_inv_le₀ (by positivity) far'
  -- So the maximum changes nothing, and we compare two reciprocals.
  have above : 1 ≤ 2 ^ S * y' := (inv_le_iff_one_le_mul₀ pos').1 <|
    (size'.trans (room_of_le large room)).trans (pow_le_pow_right₀ one_le_two fine)
  rw [max_eq_right above, div_mul_cancel_left₀ (by positivity), abs_of_pos (inv_pos.2 pos)]
  refine ⟨size.trans (le_self_pow₀ (by linarith) (by omega)), ?_⟩
  calc |y'⁻¹ - y⁻¹| = |y' - y| * (y'⁻¹ * y⁻¹) := by
        rw [inv_sub_inv pos'.ne' pos.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos pos' pos)]; ring
    _ ≤ Λ ^ k / 2 ^ L * (Λ ^ 2 * Λ) := by gcongr
    _ = _ := by ring

/-- Rounding to at least `L` places. -/
theorem rounded {v' : I → ℝ} {i : I} (h : Near Λ L k x (v' i)) {d : Digits S I} (mem : d ∈ (rounded S v').support)
    (fine : L ≤ S) : Near Λ L (k + 1) x (entries d i) := by
  intro large room
  obtain ⟨size, error⟩ := h large (room_of_le large room)
  have one : 1 ≤ Λ ^ k := one_le_pow₀ (by linarith)
  have grows : Λ ^ k * 24 ≤ Λ ^ (k + 1) := by rw [pow_succ]; gcongr
  have finer : (2 : ℝ) ^ L ≤ 2 ^ S := pow_le_pow_right₀ one_le_two fine
  have small : Λ ^ k / 2 ^ L ≤ 1 := div_le_one_of_le₀ (room_of_le large room) (by positivity)
  have mesh : |entries d i - v' i| ≤ 1 / 2 ^ S := abs_entries_sub_le mem (by linarith [abs_sub_abs_le_abs_sub (v' i) x])
  refine ⟨by linarith, ?_⟩
  calc _ ≤ 1 / 2 ^ L + Λ ^ k / 2 ^ L := by grw [abs_sub_le _ (v' i), mesh, error, ← finer]
    _ ≤ _ := by rw [← add_div]; gcongr; linarith

end Near

/-! ## Vectors -/

namespace NearVector

variable {u u' : I → ℝ} {v v' : J → ℝ}

theorem mono (h : NearVector Λ L j u u') (le : j ≤ k := by norm_num) : NearVector Λ L k u u' :=
  ⟨h.few, fun i => (h.entry i).mono le⟩

/-- Adding up the entries, or their errors, costs one more factor `Λ`. -/
private theorem total (h : NearVector Λ L k u u') (large : 24 ≤ Λ) (room : Λ ^ (k + 1) ≤ 2 ^ L) :
    ∑ i, |u i| ≤ Λ ^ (k + 1) ∧ ∑ i, |u' i - u i| ≤ Λ ^ (k + 1) / 2 ^ L := by
  have add {f : I → ℝ} {b : ℝ} (each : ∀ i, f i ≤ b) (nonneg : 0 ≤ b) : ∑ i, f i ≤ Λ * b := by
    grw [each, sum_const, card_univ, nsmul_eq_mul, h.few]
  rw [pow_succ', mul_div_assoc]
  exact ⟨add (fun i => (h.entry i large (room_of_le large room)).1) (by positivity),
    add (fun i => (h.entry i large (room_of_le large room)).2) (by positivity)⟩

protected theorem sum (h : NearVector Λ L k u u') : Near Λ L (k + 1) (∑ i, u i) (∑ i, u' i) := fun large room =>
  sum_sub_distrib u' u ▸ (h.total large room).imp (abs_sum_le_sum_abs _ _).trans (abs_sum_le_sum_abs _ _).trans

protected theorem l2Norm (h : NearVector Λ L k u u') : Near Λ L (k + 1) (l2Norm u) (l2Norm u') := fun large room =>
  (h.total large room).imp ((abs_of_nonneg (l2Norm_nonneg u)).trans_le (l2Norm_le_sum_norm u)).trans
    ((abs_l2Norm_sub_l2Norm_le u' u).trans (l2Norm_le_sum_norm _)).trans

protected theorem smul (hc : Near Λ L j c c') (h : NearVector Λ L k u u') :
    NearVector Λ L (j + k + 1) (c • u) (c' • u') :=
  ⟨h.few, fun i => hc.mul (h.entry i)⟩

/-- The direction of a vector that is not too short. -/
protected theorem unit (h : NearVector Λ L k u u') (long : Λ⁻¹ ≤ l2Norm u) (fine : L ≤ S) :
    NearVector Λ L (2 * k + 5) (unit u) (Rounded.unit S u') :=
  (h.smul (h.l2Norm.inv long fine)).mono (by omega)

protected theorem rounded (h : NearVector Λ L k u u') {d : Digits S I} (mem : d ∈ (rounded S u').support)
    (fine : L ≤ S) : NearVector Λ L (k + 1) u (entries d) :=
  ⟨h.few, fun i => (h.entry i).rounded mem fine⟩

protected theorem vecMulVec (hu : NearVector Λ L j u u') (hv : NearVector Λ L k v v') :
    NearMatrix Λ L (j + k + 1) (vecMulVec u v) (vecMulVec u' v') :=
  ⟨hu.few, hv.few, fun i j => (hu.entry i).mul (hv.entry j)⟩

end NearVector

/-! ## Matrices -/

/-- The stable operation is the true one on matrices with nearly orthonormal columns. -/
theorem Rounded.whitening_eq [DecidableEq J] {Z : Matrix I J ℝ} (h : NearlyOrthonormal (1 / 4) Z) :
    Rounded.whitening Z = whitening Z := by
  have gram := isHermitian_gram Z
  have linear : 1 - Zᵀ * Z = cfc (fun x : ℝ => 1 - x) (Zᵀ * Z) := by rw [gram.cfc_sub, gram.cfc_one, gram.cfc_id]
  rw [Rounded.whitening, shrink_eq_self ((opNorm_sub_comm _ _).trans_le h), linear, gram.cfc_cfc]
  simp only [sub_sub_cancel, whitening]

/-- So it gives the true polar factor near a well-conditioned matrix, and that is Lipschitz there. -/
theorem Rounded.opNorm_polar_sub_le [Nonempty I] [DecidableEq J] {A A' : Matrix I J ℝ} {ε : ℝ}
    (conditioned : NearlyOrthonormal (1 / 8) ((√(Fintype.card I))⁻¹ • A)) (near : (A' - A).opNorm ≤ ε)
    (small : 24 * ε ≤ 1) : (Rounded.polar A' - polar A).opNorm ≤ 24 * ε := by
  have root : 1 ≤ √(Fintype.card I) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have scaled : ((√(Fintype.card I))⁻¹ • A' - (√(Fintype.card I))⁻¹ • A).opNorm ≤ ε := by
    grw [← smul_sub, opNorm_real_smul, abs_of_nonneg (by positivity), ← root, near, inv_one, one_mul]
  have conditioned' : NearlyOrthonormal (1 / 4) ((√(Fintype.card I))⁻¹ • A') :=
    (conditioned.perturb scaled (by linarith)).mono (by linarith)
  have error := (conditioned'.mono (by norm_num)).polar_sub_le (conditioned.mono (by norm_num))
  rw [polar_smul (inv_pos.2 (one_pos.trans_le root)) A, polar, ← Rounded.whitening_eq conditioned'] at error
  exact error.trans (by linarith [(opNorm_nonneg _).trans scaled])

namespace NearMatrix

variable {A A' B B' : Matrix I J ℝ} {C C' : Matrix J K ℝ} {v v' : J → ℝ}

protected theorem transpose (h : NearMatrix Λ L k A A') : NearMatrix Λ L k Aᵀ A'ᵀ :=
  ⟨h.columns, h.rows, fun j i => h.entry i j⟩

protected theorem add (hA : NearMatrix Λ L j A A') (hB : NearMatrix Λ L k B B') :
    NearMatrix Λ L (max j k + 1) (A + B) (A' + B') :=
  ⟨hA.rows, hA.columns, fun i j => (hA.entry i j).add (hB.entry i j)⟩

protected theorem smul (hc : Near Λ L j c c') (h : NearMatrix Λ L k A A') :
    NearMatrix Λ L (j + k + 1) (c • A) (c' • A') :=
  ⟨h.rows, h.columns, fun i j => hc.mul (h.entry i j)⟩

protected theorem mulVec (hA : NearMatrix Λ L j A A') (hv : NearVector Λ L k v v') :
    NearVector Λ L (j + k + 2) (A *ᵥ v) (A' *ᵥ v') :=
  ⟨hA.rows, fun i => NearVector.sum ⟨hv.few, fun j => (hA.entry i j).mul (hv.entry j)⟩⟩

protected theorem mul (hA : NearMatrix Λ L j A A') (hC : NearMatrix Λ L k C C') :
    NearMatrix Λ L (j + k + 2) (A * C) (A' * C') :=
  ⟨hA.rows, hC.columns, fun i l => (hA.mulVec ⟨hC.rows, (hC.entry · l)⟩).entry i⟩

protected theorem across [DecidableEq J] (h : NearVector Λ L k v v') :
    NearMatrix Λ L (2 * k + 2) (across v) (across v') :=
  have identity (i j) : |(1 : Matrix J J ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  ⟨h.few, h.few, fun i j => ((Near.of_abs_le_one (identity i j)).sub ((h.vecMulVec h).entry i j)).mono (by omega)⟩

private theorem opNorm_error_le (h : NearMatrix Λ L k A A') (large : 24 ≤ Λ) (room : Λ ^ (k + 1) ≤ 2 ^ L) :
    (A' - A).opNorm ≤ Λ ^ (k + 1) / 2 ^ L :=
  opNorm_le_of_row_col_sums (by positivity) (fun i => (NearVector.total ⟨h.columns, h.entry i⟩ large room).2)
    fun j => (NearVector.total ⟨h.rows, (h.entry · j)⟩ large room).2

/-- The polar factor of a well-conditioned matrix. -/
protected theorem polar [DecidableEq J] (h : NearMatrix Λ L k A A')
    (conditioned : NearlyOrthonormal (1 / 8) ((√(Fintype.card I))⁻¹ • A)) :
    NearMatrix Λ L (k + 2) (polar A) (Rounded.polar A') := by
  refine ⟨h.rows, h.columns, fun i j large room => ⟨?_, ?_⟩⟩
  · exact ((norm_apply_le_opNorm _ i j).trans (opNorm_polar_le A)).trans (one_le_pow₀ (by linarith))
  have : Nonempty I := ⟨i⟩
  have grows : 24 * (Λ ^ (k + 1) / 2 ^ L) ≤ Λ ^ (k + 2) / 2 ^ L := by rw [pow_succ' Λ (k + 1), mul_div_assoc]; gcongr
  calc _ ≤ (Rounded.polar A' - polar A).opNorm := norm_apply_le_opNorm (Rounded.polar A' - polar A) i j
    _ ≤ 24 * (Λ ^ (k + 1) / 2 ^ L) := Rounded.opNorm_polar_sub_le conditioned
        (h.opNorm_error_le large (room_of_le large room)) (grows.trans (div_le_one_of_le₀ room (by positivity)))
    _ ≤ Λ ^ (k + 2) / 2 ^ L := grows

end NearMatrix

/-- The matrix Z whose polar factor a speaker sends. -/
protected theorem NearVector.spanning [DecidableEq I] [DecidableEq J] {v v' : I → ℝ} {o o' : J → ℝ} {l : ℕ}
    {G G' : Matrix I J ℝ} (hv : NearVector Λ L j v v') (ho : NearVector Λ L k o o') (hG : NearMatrix Λ L l G G') :
    NearMatrix Λ L (2 * j + 2 * k + l + 9) (spanning v o G) (spanning v' o' G') :=
  have sum := ((hv.vecMulVec ho).smul (.sqrt hv.few)).add (((NearMatrix.across hv).mul hG).mul (.across ho))
  ⟨sum.rows, sum.columns, fun i j => (sum.entry i j).mono (by omega)⟩

end PlantedClique.Pca
