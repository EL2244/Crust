import DelsarteLimit.Program.Basic
import Shared.Probability.Duality.Farkas

/-! # Erase the short distances, then repair the damage (Section 2.1, and Proposition 9.1, Step 4)

We start from the binomial sequence of size `M`. The dual entry `B_j` loses a fraction `ε_j` of its value, and as a
result the entry `A_w` loses a fraction `ε'_w`. We need `ε'_w = 1` at the low weights, and no fraction may exceed `1`.

The paper constructs the fractions with Hörmander's theorem. We get them from Farkas' lemma: they exist unless some
polynomial is concentrated on the low weights. -/

noncomputable section

open Finset Matrix Code

namespace DelsarteLimit

/-! ## Linear algebra -/

/-- Farkas' lemma for two-sided bounds. The linear forms `b i` can be brought within `s i` of the targets `t i`,
unless a linear relation between the forms forbids it. -/
theorem exists_abs_sub_le {κ ι : Type} [Fintype κ] [Fintype ι] (b : κ → ι → ℝ) (t s : κ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (h : ∀ y : κ → ℝ, (∀ j, ∑ i, y i * b i j = 0) → 0 ≤ ∑ i, (|y i| * s i - y i * t i)) :
    ∃ ε : ι → ℝ, ∀ i, |∑ j, b i j * ε j - t i| ≤ s i := by
  rcases farkas_le (Matrix.of (Sum.elim b fun i j => -b i j)) (Sum.elim (fun i => s i + t i) fun i => s i - t i)
    with ⟨ε, hε⟩ | ⟨y, nonneg, relation, negative⟩
  · refine ⟨ε, fun i => ?_⟩
    have upper : ∑ j, b i j * ε j ≤ s i + t i := hε (.inl i)
    have lower : ∑ j, -b i j * ε j ≤ s i - t i := hε (.inr i)
    simp only [neg_mul, sum_neg_distrib] at lower
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (not_le.2 negative ((h (fun i => y (.inr i) - y (.inl i)) fun j => ?_).trans ?_)).elim
    · have : ∑ i, y (.inl i) * b i j + ∑ i, y (.inr i) * -b i j = 0 :=
        (Fintype.sum_sum_type fun i => y i * Sum.elim b (fun i j => -b i j) i j).symm.trans (congrFun relation j)
      simp only [sub_mul, sum_sub_distrib, mul_neg, sum_neg_distrib] at this ⊢
      linarith
    · rw [dotProduct, Fintype.sum_sum_type, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have left : 0 ≤ y (.inl i) := nonneg _
      have right : 0 ≤ y (.inr i) := nonneg _
      have : |y (.inr i) - y (.inl i)| ≤ y (.inr i) + y (.inl i) := abs_le.2 ⟨by linarith, by linarith⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith [mul_le_mul_of_nonneg_right this (hs i)]

/-- The fractions `ε_j` and `ε'_w = ∑ a_wj ε_j` exist if no vector `d` is concentrated on the low indices. -/
theorem exists_fractions {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ι → ℝ) (zero : ι) (low : ι → Prop)
    [DecidablePred low] {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) (h : ∀ d : ι → ℝ,
      2 * |∑ w, d w * a w zero| + 2 * ∑ w with low w, |d w| ≤ ∑ j, |∑ w, d w * a w j| + γ * ∑ w, |d w|) :
    ∃ ε : ι → ℝ, ε zero = 1 ∧ (∀ j, ε j ≤ 1) ∧
      ∀ w, (low w → ∑ j, a w j * ε j = 1) ∧ (¬low w → |∑ j, a w j * ε j| ≤ γ) := by
  obtain ⟨ε, hε⟩ := exists_abs_sub_le (Sum.elim (fun i j : ι => if i = j then 1 else 0) a)
    (Sum.elim (fun j => if j = zero then 1 else 0) fun w => if low w then 1 else 0)
    (Sum.elim (fun j => if j = zero then 0 else 1) fun w => if low w then 0 else γ)
    (by rintro (j | w) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> linarith [hγ.1])
    fun y relation => by
      -- A relation between the fractions is a vector `d` together with its image.
      have image (j : ι) : |∑ w, y (.inr w) * a w j| = |y (.inl j)| := by
        have : y (.inl j) + ∑ w, y (.inr w) * a w j = 0 := by simpa [Fintype.sum_sum_type] using relation j
        rw [eq_neg_of_add_eq_zero_right this, abs_neg]
      have spread := h fun w => y (.inr w)
      simp only [image] at spread
      calc (0 : ℝ) ≤ ∑ j, (|y (.inl j)| - 2 * if j = zero then |y (.inl j)| else 0) +
            ∑ w, (γ * |y (.inr w)| - 2 * if low w then |y (.inr w)| else 0) := by
            rw [sum_filter] at spread
            simp only [sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq', mem_univ, ite_true]
            linarith
        _ ≤ _ := by
            rw [Fintype.sum_sum_type]
            refine add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun w _ => ?_) <;>
              simp only [Sum.elim_inl, Sum.elim_inr]
            · split_ifs <;> linarith [le_abs_self (y (.inl j))]
            · split_ifs <;> linarith [le_abs_self (y (.inr w)), mul_le_of_le_one_left (abs_nonneg (y (.inr w))) hγ.2]
  have first : ε zero = 1 := by simpa [sub_eq_zero] using hε (.inl zero)
  refine ⟨ε, first, fun j => ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · by_cases hj : j = zero
    · rw [hj, first]
    · exact (le_abs_self _).trans (by simpa [hj] using hε (.inl j))
  · simpa [hw, sub_eq_zero] using hε (.inr w)
  · simpa [hw] using hε (.inr w)

/-! ## The repaired sequence -/

variable {N : ℕ} {M D η γ : ℝ}

/-- No polynomial has more than a fraction `η` of its mass on the weights below `D`. Here `d` lists its coefficients in
the basis `(1 + q)^(N - w) (1 - q)^w`, and its mass also includes its ordinary coefficients, divided by `M`. -/
def Unconcentrated (N : ℕ) (M D η : ℝ) : Prop :=
  ∀ d : Fin (N + 1) → ℝ, ∑ w : Fin (N + 1) with Fin.val w < D, |d w| ≤
    η * ((∑ j : Fin (N + 1), |∑ w, d w * krawtchouk N j w|) / M + ∑ w, |d w|)

/-- The fraction `ε'_w` that the entry `A_w` loses when the dual entries lose the fractions `ε`. -/
def loss (M : ℝ) (ε : Fin (N + 1) → ℝ) (w : ℕ) : ℝ := ∑ j : Fin (N + 1), krawtchouk N j w / M * ε j

/-- The binomial sequence of size `M` after these losses, with one word added at weight zero. -/
def repaired (M : ℝ) (ε : Fin (N + 1) → ℝ) (w : ℕ) : ℝ :=
  (if w = 0 then 1 else 0) + M * N.choose w / 2 ^ N * (1 - loss M ε w)

/-- Its MacWilliams transform has lost the fractions `ε`, by the orthogonality of the Krawtchouk polynomials. -/
theorem sum_repaired_mul_krawtchouk (hM : 0 < M) (ε : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    ∑ w ∈ range (N + 1), repaired M ε w * krawtchouk N j w =
      (if (j : ℕ) = 0 then M else 0) + N.choose j * (1 - ε j) := by
  have expand (w : ℕ) : repaired M ε w * krawtchouk N j w = (if w = 0 then krawtchouk N j w else 0) +
      (M / 2 ^ N * (N.choose w * (krawtchouk N j w * krawtchouk N 0 w)) -
        ∑ i : Fin (N + 1), ε i / 2 ^ N * (N.choose w * (krawtchouk N j w * krawtchouk N i w))) := by
    rw [repaired, loss, add_mul, ite_mul, one_mul, zero_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
      krawtchouk_zero_left]
    congr 2
    · ring
    · exact sum_congr rfl fun i _ => by field_simp
  simp only [expand, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm]
  simp only [← Finset.mul_sum, sum_choose_mul_krawtchouk_mul, Fin.val_inj, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq',
    mem_univ, mem_range, Nat.zero_lt_succ, ite_true, krawtchouk_zero_right]
  split_ifs with hj
  · rw [hj, Nat.choose_zero_right]
    field_simp
    ring
  · field_simp
    ring

/-- If no polynomial is concentrated on the low weights, then those weights can be made to lose everything, while the
other weights lose almost nothing. The value `ε 0 = 1` keeps the size at exactly `M`. -/
theorem Unconcentrated.exists_losses (h : Unconcentrated N M D η) (hM : 0 < M) (hη : 0 ≤ η)
    (hγ : γ ∈ Set.Icc (2 * η + 2 / M) 1) : ∃ ε : Fin (N + 1) → ℝ, ε 0 = 1 ∧ (∀ j, ε j ≤ 1) ∧
      ∀ w : Fin (N + 1), ((w : ℕ) < D → loss M ε w = 1) ∧ (¬(w : ℕ) < D → |loss M ε w| ≤ γ) := by
  have pos := div_pos two_pos hM
  refine exists_fractions (fun w j : Fin (N + 1) => krawtchouk N j w / M) 0 (fun w => (w : ℕ) < D)
    ⟨by linarith [hγ.1], hγ.2⟩ fun d => ?_
  simp only [← mul_div_assoc (d _), ← sum_div, abs_div, abs_of_pos hM, Fin.val_zero, krawtchouk_zero_left, mul_one]
  have mass : 0 ≤ ∑ w, |d w| := sum_nonneg fun _ _ => abs_nonneg _
  have mass' : 0 ≤ (∑ j : Fin (N + 1), |∑ w, d w * krawtchouk N j w|) / M :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hM.le
  have constant : 2 * (|∑ w, d w| / M) ≤ 2 / M * ∑ w, |d w| :=
    le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs d univ) pos.le)
  linarith [h d, mul_le_mul_of_nonneg_right hγ.1 mass,
    mul_le_of_le_one_left mass' (show 2 * η ≤ 1 by linarith [hγ.1, hγ.2])]

/-- So the low weights can be erased, and the other entries stay within a fraction `γ` of the binomial ones. -/
theorem Unconcentrated.erase (h : Unconcentrated N M D η) (hM : 0 < M) (hD : 0 < D) (hη : 0 ≤ η)
    (hγ : γ ∈ Set.Icc (2 * η + 2 / M) 1) : ∃ A, Feasible N A ∧ HasDistance A D ∧ size N A = M ∧
      ∀ w : ℕ, D ≤ w → |A w - binomialEntry N A w| ≤ γ * binomialEntry N A w := by
  obtain ⟨ε, first, le_one, losses⟩ := h.exists_losses hM hη hγ
  have total : size N (repaired M ε) = M := by
    simpa [size, krawtchouk_zero_left, first] using sum_repaired_mul_krawtchouk hM ε 0
  -- An entry is either erased or nearly binomial.
  have low (w : ℕ) (hw : w < D) : repaired M ε w = if w = 0 then 1 else 0 := by
    rcases lt_or_ge w (N + 1) with le | gt
    · rw [repaired, (losses ⟨w, le⟩).1 hw, sub_self, mul_zero, add_zero]
    · simp [repaired, Nat.choose_eq_zero_of_lt gt]
  have binomial (w : ℕ) : 0 ≤ M * N.choose w / 2 ^ N := by positivity
  have high (w : ℕ) (hw : D ≤ w) : |repaired M ε w - M * N.choose w / 2 ^ N| ≤ γ * (M * N.choose w / 2 ^ N) := by
    rw [repaired, ite_eq_right (by rintro rfl; exact hD.not_ge (by simpa using hw)), zero_add, mul_one_sub,
      sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (binomial w), mul_comm]
    rcases lt_or_ge w (N + 1) with le | gt
    · exact mul_le_mul_of_nonneg_right ((losses ⟨w, le⟩).2 hw.not_gt) (binomial w)
    · simp [Nat.choose_eq_zero_of_lt gt]
  refine ⟨repaired M ε, ⟨low 0 (by simpa), fun w => ?_, fun j => ?_⟩, fun w pos hw => ?_, total, fun w hw => ?_⟩
  · rcases lt_or_ge (w : ℝ) D with hw | hw
    · rw [low w hw]
      split_ifs <;> norm_num
    · linarith [(abs_le.1 (high w hw)).1, mul_le_of_le_one_left (binomial w) hγ.2]
  · rcases lt_or_ge j (N + 1) with hj | hj
    · rw [dual_eq, total, sum_repaired_mul_krawtchouk hM ε ⟨j, hj⟩]
      refine div_nonneg (add_nonneg (by split_ifs <;> linarith) ?_) hM.le
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (le_one _))
    · rw [dual_eq_zero hj]
  · rw [low w hw, ite_eq_right pos.ne']
  · rw [binomialEntry, total]
    exact high w hw

end DelsarteLimit
