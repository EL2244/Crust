import AddingPhases.LowerBound.Cells

/-!
# What each evaluation adds to the derivative

A change of the bias rotates the cells. We bound its effect on the mean of an observable `M` by going through the algorithm from
the end. At each point there are the state `ψ`, the vector `χ = M ψ`, which is the end of the run weighted by its result and
brought back to this point, and the set `V` of cells that have not been read classically.

* A measurement adds nothing.
* A superposition evaluation adds a constant, and disturbs at most one more cell.
* A classical evaluation adds two terms, which are small unless the cell is disturbed in `ψ` or in `χ`. In that case it uses up
  the disturbance, of which there is no more than the superposition evaluations have made.

The parameters `α` and `β` stand for two uses of the Cauchy–Schwarz inequality, and are chosen at the very end.
-/

noncomputable section
namespace AddingPhases.LowerBound
open Complexity Matrix Finset Function Shared.Quantum

/-! ## Measurements -/

section Kraus
variable {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι] {K : I → Op ι} (complete : ∑ i, (K i)ᴴ * K i = 1)
include complete

theorem sum_normSq_kraus (ψ : Ket ι) : ∑ i, normSq (K i *ᵥ ψ) = normSq ψ := by
  simp only [normSq_eq_re, braket_mulVec_left, mulVec_mulVec]
  rw [← Complex.re_sum, ← braket_sum_right, ← sum_mulVec, complete, one_mulVec]

theorem normSq_sum_kraus_le (χ : I → Ket ι) : normSq (∑ i, (K i)ᴴ *ᵥ χ i) ≤ ∑ i, normSq (χ i) := by
  have cross (φ : Ket ι) : ∑ i, (braket (K i *ᵥ φ) (χ i)).re = (braket φ (∑ i, (K i)ᴴ *ᵥ χ i)).re := by
    simp only [braket_sum_right, Complex.re_sum, braket_mulVec_left]
  have := sum_nonneg (s := univ) fun i _ => normSq_nonneg (K i *ᵥ (∑ i, (K i)ᴴ *ᵥ χ i) - χ i)
  simp only [normSq_sub, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, cross, sum_normSq_kraus complete,
    ← normSq_eq_re] at this
  linarith

end Kraus

/-! ## The three quantities that are followed -/

variable {X S I : Type} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype I]

/-- The generator `J` of the rotation of a cell. -/
def generator : Op F2 := of fun b b' => if b = b' then 0 else if b = 1 then 1 else -1

/-- The derivative of `⟨ψ, M ψ⟩` when the cells `V` are rotated, where `χ = M ψ`. -/
def response (V : S → Finset X) (ψ χ : Ket (Joint X S)) : ℝ := 2 * (braket (onCells V generator *ᵥ ψ) χ).re

/-- The mean of `w N` in `ψ`, where `N` is the number of disturbed cells among `V`. -/
def weighted (w : ℕ → ℕ) (V : S → Finset X) (ψ : Ket (Joint X S)) : ℝ := ∑ z, w (disturbed V z) * ‖ψ z‖ ^ 2

/-- At most `L` of the cells `V` are disturbed in `ψ`. -/
def FewDisturbed (L : ℕ) (V : S → Finset X) (ψ : Ket (Joint X S)) : Prop := ∀ z, ψ z ≠ 0 → disturbed V z ≤ L

variable {V : S → Finset X} {L c q : ℕ} {α β : ℝ} {ψ χ : Ket (Joint X S)}

theorem response_smul_self (g : ℝ) : response V ψ ((g : ℂ) • ψ) = 0 := by
  have skew : generatorᴴ = -generator := by
    ext b b'
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one b' with rfl | rfl <;> simp [generator]
  have neg : onCells V (-generator) *ᵥ ψ = -(onCells V generator *ᵥ ψ) := by ext z; simp [onCells_mulVec, neg_mulVec]
  have := congrArg Complex.re (braket_mulVec_left (onCells V generator) ψ ψ)
  rw [conjTranspose_onCells, skew, neg, braket_neg_right, Complex.neg_re, re_braket_comm ψ] at this
  rw [response, braket_smul_right, Complex.re_ofReal_mul, show (braket _ ψ).re = 0 by linarith, mul_zero, mul_zero]

/-! ### Operations that spare the cells -/

theorem Spares.response_eq {K : Op (Joint X S)} (h : Spares K V) : response V ψ (Kᴴ *ᵥ χ) = response V (K *ᵥ ψ) χ := by
  rw [response, ← braket_mulVec_left, mulVec_mulVec, (h _).eq, ← mulVec_mulVec, response]

theorem Spares.fewDisturbed {K : Op (Joint X S)} (h : Spares K V) (few : FewDisturbed L V ψ) : FewDisturbed L V (K *ᵥ ψ) := by
  intro z ne
  obtain ⟨z', -, term⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact h.disturbed_eq (left_ne_zero_of_mul term) ▸ few z' (right_ne_zero_of_mul term)

theorem weighted_eq_normSq (w : ℕ → ℕ) :
    weighted w V ψ = normSq (diagonal (fun z => ((√(w (disturbed V z) : ℝ) : ℝ) : ℂ)) *ᵥ ψ) := by
  simp [weighted, normSq, mulVec_diagonal, mul_pow]

section Kraus
variable {K : I → Op (Joint X S)} (complete : ∑ i, (K i)ᴴ * K i = 1) (spares : ∀ i, Spares (K i) V)
include complete spares

theorem sum_weighted_kraus (w : ℕ → ℕ) (ψ : Ket (Joint X S)) : ∑ i, weighted w V (K i *ᵥ ψ) = weighted w V ψ := by
  simp only [weighted_eq_normSq]
  rw [← sum_normSq_kraus complete (_ *ᵥ ψ)]
  exact sum_congr rfl fun i _ => by rw [mulVec_mulVec, mulVec_mulVec, (spares i).commute fun N => ((√(w N : ℝ) : ℝ) : ℂ)]

theorem weighted_sum_kraus_le (w : ℕ → ℕ) (χ : I → Ket (Joint X S)) :
    weighted w V (∑ i, (K i)ᴴ *ᵥ χ i) ≤ ∑ i, weighted w V (χ i) := by
  simp only [weighted_eq_normSq]
  refine le_of_eq_of_le (congrArg normSq ?_) (normSq_sum_kraus_le complete _)
  rw [mulVec_sum]
  exact sum_congr rfl fun i _ => by
    rw [mulVec_mulVec, mulVec_mulVec, (spares i).conjTranspose.commute fun N => ((√(w N : ℝ) : ℝ) : ℂ)]

end Kraus

/-! ### The share of one cell -/

/-- Flips the cell that the memory names. -/
def flipCell (x : S → X) : Equiv.Perm (Joint X S) :=
  Involutive.toPerm (fun z => (update z.1 (x z.2) (z.1 (x z.2) + 1), z.2)) fun z => by simp [CharTwo.add_cancel_right]

/-- The share of a cell in the derivative pairs each amplitude of `χ` with one amplitude of `ψ`. -/
theorem abs_response_sub_le (V : S → Finset X) (x : S → X) (ψ χ : Ket (Joint X S)) :
    |response V ψ χ - response (fun s => (V s).erase (x s)) ψ χ| ≤
      ∑ z, if x z.2 ∈ V z.2 then 2 * (‖ψ (flipCell x z)‖ * ‖χ z‖) else 0 := by
  have one (v : Ket F2) (b : F2) : ‖(generator *ᵥ v) b‖ = ‖v (b + 1)‖ := by
    rw [mulVec, dotProduct, F2.sum_univ]
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [generator, (by decide : (1 + 1 : F2) = 0)]
  rw [response, response, ← mul_sub, ← Complex.sub_re, ← braket_sub_left, braket_def, Complex.re_sum, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [Pi.sub_apply, onCells_mulVec, onCells_mulVec]
  split_ifs with h
  · rw [← add_sum_erase _ _ h, add_sub_cancel_right, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) zero_le_two
    rw [norm_mul, norm_star, one]; rfl
  · simp [erase_eq_of_notMem h]

/-- The share of a cell is bounded. -/
theorem abs_response_sub_le_normSq (V : S → Finset X) (x : S → X) (ψ χ : Ket (Joint X S)) :
    |response V ψ χ - response (fun s => (V s).erase (x s)) ψ χ| ≤ normSq ψ + normSq χ := by
  rw [normSq, normSq, ← Equiv.sum_comp (flipCell x) fun z => ‖ψ z‖ ^ 2, ← sum_add_distrib]
  refine (abs_response_sub_le V x ψ χ).trans (sum_le_sum fun z _ => ?_)
  split_ifs
  · exact (mul_assoc ..).ge.trans (two_mul_le_add_sq _ _)
  · positivity

/-- The share of a cell can be charged to its disturbance in `ψ` and in `χ`. -/
theorem response_sub_le_disturbance (hα : 0 < α) (hβ : 0 < β) (few : FewDisturbed L V ψ) (x : S → X) :
    let V' := fun s => (V s).erase (x s)
    response V ψ χ - response V' ψ χ ≤ (β * normSq ψ + α * (weighted id V ψ - weighted id V' ψ)) +
      (α⁻¹ * normSq χ + β⁻¹ * (weighted (L + 1 - ·) V' χ - weighted (L + 1 - ·) V χ)) := by
  intro V'
  refine (le_abs_self _).trans ((abs_response_sub_le V x ψ χ).trans ?_)
  simp only [normSq, weighted, ← sum_sub_distrib, Finset.mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib, ← Equiv.sum_comp (flipCell x) fun z => β * ‖ψ z‖ ^ 2 + _, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have same : disturbed V' (flipCell x z) = disturbed V' z :=
    sum_congr rfl fun y hy => by rw [show (flipCell x z).1 y = z.1 y from update_of_ne (ne_of_mem_erase hy) _ _]
  have flipped : (flipCell x z).1 (x z.2) = 1 ↔ ¬z.1 (x z.2) = 1 := by
    rw [show (flipCell x z).1 (x z.2) = z.1 (x z.2) + 1 from update_self ..]
    exact F2.add_one_eq_one_iff
  have here : disturbed V z = disturbed V' z + _ := disturbed_erase V x z
  have there : disturbed V (flipCell x z) = disturbed V' (flipCell x z) +
    if x z.2 ∈ V z.2 ∧ (flipCell x z).1 (x z.2) = 1 then 1 else 0 := disturbed_erase V x _
  have few := few (flipCell x z)
  simp only [there, here, same, flipped] at few ⊢
  have spare₁ : 0 ≤ β * ‖ψ (flipCell x z)‖ ^ 2 := by positivity
  have spare₂ : 0 ≤ α⁻¹ * ‖χ z‖ ^ 2 := by positivity
  by_cases unread : x z.2 ∈ V z.2
  swap
  · simp only [unread, false_and, ite_false, add_zero]; linarith
  by_cases up : z.1 (x z.2) = 1
  · -- The cell is disturbed in `χ`. This counts only where `ψ` has an amplitude, so only below `L`.
    simp only [unread, up, not_true, and_true, and_false, ite_true, ite_false, add_zero] at few ⊢
    by_cases low : disturbed V' z ≤ L
    · rw [show L + 1 - disturbed V' z = L + 1 - (disturbed V' z + 1) + 1 by omega, Nat.cast_succ]
      linarith [two_mul_le_add_mul_sq (a := ‖ψ (flipCell x z)‖) (b := ‖χ z‖) hβ]
    · rw [show L + 1 - disturbed V' z = L + 1 - (disturbed V' z + 1) by omega, not_not.1 (mt few low), norm_zero]
      linarith
  · -- The cell is disturbed in `ψ`.
    simp only [unread, up, not_false_iff, and_true, and_false, ite_true, ite_false, add_zero, id, Nat.cast_succ]
    linarith [two_mul_le_add_mul_sq (a := ‖ψ (flipCell x z)‖) (b := ‖χ z‖) hα]

/-! ## The invariant -/

/-- The invariant at a point where `L` superposition evaluations have been made, and at most `c` classical and `q` superposition
evaluations are to come. The observables `M` and `M₂` give the means of the result and of its square. -/
structure Insensitive (α β : ℝ) (V : S → Finset X) (L c q : ℕ) (M M₂ : Op (Joint X S)) : Prop where
  normSq_le : ∀ ψ, normSq (M *ᵥ ψ) ≤ (braket ψ (M₂ *ᵥ ψ)).re
  response_le : ∀ ψ, FewDisturbed L V ψ →
    response V ψ (M *ᵥ ψ) + β⁻¹ * weighted (L + 1 - ·) V (M *ᵥ ψ) ≤
      (2 * q + β * c + α * q) * normSq ψ + α * weighted id V ψ +
        (2 * q + α⁻¹ * c + β⁻¹ * (L + q + 1)) * (braket ψ (M₂ *ᵥ ψ)).re

variable {M M₂ : Op (Joint X S)}

/-- The algorithm stops with the result `g`. -/
theorem Insensitive.output (hα : 0 < α) (hβ : 0 < β) (g : ℝ) :
    Insensitive α β V L c q ((g : ℂ) • 1) (((g ^ 2 : ℝ) : ℂ) • 1) := by
  have square (ψ : Ket (Joint X S)) : (braket ψ (((g ^ 2 : ℝ) : ℂ) • ψ)).re = normSq ((g : ℂ) • ψ) := by
    rw [braket_smul_right, Complex.re_ofReal_mul, ← normSq_eq_re, normSq_smul]; simp
  refine ⟨fun ψ => ?_, fun ψ _ => ?_⟩ <;> simp only [smul_mulVec, one_mulVec, square, le_refl, response_smul_self, zero_add]
  generalize (g : ℂ) • ψ = χ
  have room : weighted (L + 1 - ·) V χ ≤ (L + 1) * normSq χ := by
    rw [normSq, Finset.mul_sum]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (sq_nonneg _)
  have := normSq_nonneg ψ
  have := normSq_nonneg χ
  have : 0 ≤ weighted id V ψ := weighted_eq_normSq (ψ := ψ) id ▸ normSq_nonneg _
  have : 0 ≤ (2 * q + β * c + α * q) * normSq ψ + α * weighted id V ψ + (2 * q + α⁻¹ * c + β⁻¹ * q) * normSq χ := by positivity
  linarith [mul_le_mul_of_nonneg_left room (inv_pos.2 hβ).le]

/-- A measurement that spares the unread cells is free. -/
theorem Insensitive.measure (hβ : 0 < β) {K M M₂ : I → Op (Joint X S)} (complete : ∑ i, (K i)ᴴ * K i = 1)
    (spares : ∀ i, Spares (K i) V) (h : ∀ i, Insensitive α β V L c q (M i) (M₂ i)) :
    Insensitive α β V L c q (∑ i, (K i)ᴴ * M i * K i) (∑ i, (K i)ᴴ * M₂ i * K i) := by
  refine ⟨fun ψ => ?_, fun ψ few => ?_⟩ <;>
    simp only [sum_mulVec, ← mulVec_mulVec, braket_sum_right, Complex.re_sum, ← braket_mulVec_left]
  · exact (normSq_sum_kraus_le complete _).trans (sum_le_sum fun i _ => (h i).normSq_le _)
  have split (χ : I → Ket (Joint X S)) : response V ψ (∑ i, (K i)ᴴ *ᵥ χ i) = ∑ i, response V (K i *ᵥ ψ) (χ i) := by
    rw [response, braket_sum_right, Complex.re_sum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => (spares i).response_eq
  have branches := sum_le_sum (s := univ) fun i _ => (h i).response_le _ ((spares i).fewDisturbed few)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_normSq_kraus complete, sum_weighted_kraus complete spares] at branches
  have room := weighted_sum_kraus_le complete spares (L + 1 - ·) fun i => M i *ᵥ K i *ᵥ ψ
  rw [split]
  linarith [mul_le_mul_of_nonneg_left room (inv_pos.2 hβ).le]

/-- Giving up a cell, as a classical evaluation must, takes one unit of `c`. -/
theorem Insensitive.read (hα : 0 < α) (hβ : 0 < β) (x : X) (h : Insensitive α β (fun s => (V s).erase x) L c q M M₂) :
    Insensitive α β V L (c + 1) q M M₂ := by
  refine ⟨h.normSq_le, fun ψ few => ?_⟩
  have rest := h.response_le ψ fun z ne => by have := few z ne; have := disturbed_erase V (fun _ => x) z; omega
  have share := response_sub_le_disturbance (χ := M *ᵥ ψ) hα hβ few fun _ => x
  push_cast
  linarith [mul_le_mul_of_nonneg_left (h.normSq_le ψ) (inv_pos.2 hα).le]

/-- A unitary that touches only the cell that the memory names takes one unit of `q`. -/
theorem Insensitive.query (hα : 0 < α) (hβ : 0 < β) {O : Op (Joint X S)} (unitary : IsUnitary O) (x : S → X)
    (spares : Spares O fun s => (V s).erase (x s)) (h : Insensitive α β V (L + 1) c q M M₂) :
    Insensitive α β V L c (q + 1) (Oᴴ * M * O) (Oᴴ * M₂ * O) := by
  refine ⟨fun ψ => ?_, fun ψ few => ?_⟩ <;> simp only [← mulVec_mulVec, ← braket_mulVec_left]
  · exact (unitary.conjTranspose.normSq_mulVec _).trans_le (h.normSq_le _)
  have before := abs_le.1 (abs_response_sub_le_normSq V x ψ (Oᴴ *ᵥ M *ᵥ O *ᵥ ψ))
  have after := abs_le.1 (abs_response_sub_le_normSq V x (O *ᵥ ψ) (M *ᵥ O *ᵥ ψ))
  rw [spares.response_eq, unitary.conjTranspose.normSq_mulVec] at before
  rw [unitary.normSq_mulVec] at after
  have near (z : Joint X S) := disturbed_erase V x z
  generalize (fun s => (V s).erase (x s)) = V' at spares near before after
  replace near (z : Joint X S) : disturbed V' z ≤ disturbed V z ∧ disturbed V z ≤ disturbed V' z + 1 := by
    rw [near]; split_ifs <;> omega
  have mono {w w' : ℕ → ℕ} {V V' : S → Finset X} (φ : Ket (Joint X S)) (le : ∀ z, w (disturbed V z) ≤ w' (disturbed V' z)) :
      weighted w V φ ≤ weighted w' V' φ :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le z)) (sq_nonneg _)
  have kept {O : Op (Joint X S)} (unitary : IsUnitary O) (spares : Spares O V') (w φ) :
      weighted w V' (O *ᵥ φ) = weighted w V' φ := by
    simpa using sum_weighted_kraus (K := fun _ : Unit => O) (by simpa using unitary.conjTranspose_mul) (fun _ => spares) w φ
  have rest := h.response_le (O *ᵥ ψ) fun z ne =>
    (near z).2.trans (Nat.succ_le_succ (spares.fewDisturbed (fun z ne => (near z).1.trans (few z ne)) z ne))
  have forwards : weighted id V (O *ᵥ ψ) ≤ weighted id V ψ + normSq ψ :=
    calc weighted id V (O *ᵥ ψ) ≤ weighted (· + 1) V' (O *ᵥ ψ) := mono _ fun z => (near z).2
      _ ≤ weighted (· + 1) V ψ := (kept unitary spares _ _).trans_le (mono _ fun z => Nat.succ_le_succ (near z).1)
      _ = weighted id V ψ + normSq ψ := by simp [weighted, normSq, add_mul, sum_add_distrib]
  have backwards (χ : Ket (Joint X S)) : weighted (L + 1 - ·) V (Oᴴ *ᵥ χ) ≤ weighted (L + 1 + 1 - ·) V χ :=
    calc weighted (L + 1 - ·) V (Oᴴ *ᵥ χ) ≤ weighted (L + 1 - ·) V' (Oᴴ *ᵥ χ) := mono _ fun z => by have := near z; omega
      _ = weighted (L + 1 - ·) V' χ := kept unitary.conjTranspose spares.conjTranspose _ _
      _ ≤ weighted (L + 1 + 1 - ·) V χ := mono _ fun z => by have := near z; omega
  rw [unitary.normSq_mulVec] at rest
  push_cast at rest ⊢
  linarith [mul_le_mul_of_nonneg_left forwards hα.le, mul_le_mul_of_nonneg_left (backwards (M *ᵥ O *ᵥ ψ)) (inv_pos.2 hβ).le,
    h.normSq_le (O *ᵥ ψ), before.2, after.1]

end AddingPhases.LowerBound
