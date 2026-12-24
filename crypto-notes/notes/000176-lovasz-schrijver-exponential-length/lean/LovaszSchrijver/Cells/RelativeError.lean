import LovaszSchrijver.Cells.System

/-!
# From an additive error to a relative one (Lemma 4.7)

Cut a nonnegative function into layers, on each of which it lies between `2ʲ` and `2ʲ⁺¹`, and expand each layer in a
conical junta. The layers are disjoint, so however many there are, the chances that their expansions fail have a small
sum. The errors of the low layers form a geometric series. The high layers hardly matter if the function is flat.
-/

noncomputable section

namespace LSLowerBound
open Finset
variable {ι Ω Y : Type}

/-- Distinct powers of two that are at most `B` add up to at most `2 B`. -/
theorem sum_two_zpow_le (s : Finset ℤ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ j ∈ s, 2 ^ j ≤ B) : ∑ j ∈ s, (2 : ℝ) ^ j ≤ 2 * B := by
  induction s using Finset.induction_on_max generalizing B with
  | empty => simpa using hB
  | insert i s lt ih =>
    have top := h i (mem_insert_self i s)
    have rest := ih (B := B / 2) (by positivity) fun j hj => by
      have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := zpow_le_zpow_right₀ one_le_two (lt j hj)
      rw [zpow_add_one₀ two_ne_zero] at this
      linarith
    rw [sum_insert fun hi => lt_irrefl i (lt i hi)]
    linarith

/-- `v` is the sum of the layers `j ∈ levels`. Each has values about `2ʲ`, and after scaling them down we still have a
bounded sum of squares, because they are disjoint. -/
structure Layers (v : Y → ℝ) (levels : Finset ℤ) (layer : ℤ → Y → ℝ) : Prop where
  nonneg : ∀ j y, 0 ≤ layer j y
  sum_eq : ∀ y, ∑ j ∈ levels, layer j y = v y
  eq_zero : ∀ j y, v y < 2 ^ j → layer j y = 0
  sum_sq_le : ∀ y, ∑ j ∈ levels, (layer j y / 2 ^ j) ^ 2 ≤ 4

theorem exists_layers [Finite Y] {v : Y → ℝ} (hv : ∀ y, 0 ≤ v y) : ∃ levels layer, Layers v levels layer := by
  have := Fintype.ofFinite Y
  have (y : Y) : ∃ j : ℤ, (v y < 2 ^ j → v y = 0) ∧ v y / 2 ^ j ≤ 2 := by
    rcases (hv y).eq_or_lt with zero | pos
    · exact ⟨0, by simp [← zero]⟩
    obtain ⟨j, lower, upper⟩ := exists_mem_Ico_zpow pos one_lt_two
    rw [zpow_add_one₀ two_ne_zero] at upper
    exact ⟨j, fun h => absurd h lower.not_gt, (div_le_iff₀' (by positivity)).2 upper.le⟩
  choose level lower upper using this
  refine ⟨univ.image level, fun j y => if level y = j then v y else 0, fun j y => ?_, fun y => by simp,
    fun j y low => ite_eq_right_iff.2 fun e => lower y (e ▸ low), fun y => ?_⟩
  · split_ifs <;> simp [hv y]
  · rw [sum_eq_single (level y) (fun j _ ne => by simp [ne.symm]) (by simp), ite_eq_left rfl]
    have : 0 ≤ v y / 2 ^ level y := div_nonneg (hv y) (by positivity)
    nlinarith [upper y]

/-- If each layer is approximated up to `w` times its height, then only spikes can make the total error large. -/
theorem Layers.error_le {v : Y → ℝ} {levels : Finset ℤ} {layer : ℤ → Y → ℝ} (h : Layers v levels layer) (C : Law Y)
    {J : ℤ → ℝ} {w T : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T * C.ex v) (hJ : ∀ j, 0 ≤ J j)
    (close : ∀ j ∈ levels, C.ex (layer j) - J j ≤ w * 2 ^ j) :
    C.ex v - ∑ j ∈ levels, J j ≤ w * (2 * (T * C.ex v)) + spikes C v T := by
  have total : C.ex v - ∑ j ∈ levels, J j = ∑ j ∈ levels, (C.ex (layer j) - J j) := by
    simp only [sum_sub_distrib, ← C.ex_sum, h.sum_eq]
  rw [total, ← sum_filter_add_sum_filter_not levels (2 ^ · ≤ T * C.ex v)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun j hj => close j (mem_filter.1 hj).1).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_two_zpow_le _ hT fun j hj => (mem_filter.1 hj).2) hw
  · refine (sum_le_sum fun j _ => sub_le_self _ (hJ j)).trans ?_
    rw [← C.ex_sum]
    refine C.ex_mono fun y => ?_
    split_ifs with spike
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => h.nonneg j y).trans (h.sum_eq y).le
    · exact (sum_eq_zero fun j hj => h.eq_zero j y ((not_lt.1 spike).trans_lt (not_le.1 (mem_filter.1 hj).2))).le

variable [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y] {cell : Ω → (ι → Bool) → Law Y} {k : ℕ} {ε : ℝ}

theorem ExpandsInJuntas.mono (h : ExpandsInJuntas cell k ε) {ε' : ℝ} (le : ε ≤ ε') : ExpandsInJuntas cell k ε' :=
  fun f hf => (h f hf).imp fun _ ⟨junta, below, error⟩ => ⟨junta, below, fun σ =>
    (error σ).trans (mul_le_mul_of_nonneg_right le (Law.ex_nonneg _ _ fun _ => sq_nonneg _))⟩

/-- On almost every cell, the error is small compared with the mean, apart from the spikes. -/
theorem ExpandsInJuntas.up_to_spikes (h : ExpandsInJuntas cell k ε) (hε : 0 ≤ ε) {v : Y → ℝ} (hv : ∀ y, 0 ≤ v y)
    {w T : ℝ} (hw : 0 < w) (hT : 0 ≤ T) :
    ∃ J : Ω → (ι → Bool) → ℝ, (∀ ω, ConicalJunta k (J ω)) ∧ (∀ ω σ, J ω σ ≤ (cell ω σ).ex v) ∧ ∀ σ,
      ((unif Ω).pr fun ω => w * (2 * (T * (cell ω σ).ex v)) + spikes (cell ω σ) v T < (cell ω σ).ex v - J ω σ) ≤
        ε * 4 / w ^ 2 := by
  obtain ⟨levels, layer, layers⟩ := exists_layers hv
  choose J junta below error using fun j => h (layer j) (layers.nonneg j)
  refine ⟨fun ω σ => ∑ j ∈ levels, J j ω σ, fun ω => .sum _ fun j _ => junta j ω, fun ω σ => ?_, fun σ => ?_⟩
  · simpa only [← Law.ex_sum, layers.sum_eq] using sum_le_sum fun j (_ : j ∈ levels) => below j ω σ
  let scaled (j : ℤ) (ω : Ω) := ((cell ω σ).ex (layer j) - J j ω σ) / 2 ^ j
  have mean : ((unif Ω).ex fun ω => ∑ j ∈ levels, scaled j ω ^ 2) ≤ ε * 4 :=
    calc _ ≤ ε * (unif Y).ex fun y => ∑ j ∈ levels, (layer j y / 2 ^ j) ^ 2 := by
          simp only [scaled, Law.ex_sum, div_pow, Law.ex_div_const, mul_sum, ← mul_div_assoc]
          exact sum_le_sum fun j _ => div_le_div_of_nonneg_right (error j σ) (sq_nonneg _)
      _ ≤ ε * 4 := mul_le_mul_of_nonneg_left (Law.ex_le_const _ layers.sum_sq_le) hε
  refine le_trans (Law.pr_mono _ fun ω bad => ?_) ((Law.pr_gt_le _ (fun ω => sum_nonneg fun j _ => sq_nonneg _)
    (pow_pos hw 2)).trans (div_le_div_of_nonneg_right mean (sq_nonneg w)))
  refine lt_of_not_ge fun small => bad.not_ge <| layers.error_le _ hw.le (mul_nonneg hT (Law.ex_nonneg _ v hv))
    (fun j => (junta j ω).nonneg σ) fun j hj => (div_le_iff₀ (by positivity)).1 ?_
  exact le_of_pow_le_pow_left₀ two_ne_zero hw.le
    ((single_le_sum (f := (scaled · ω ^ 2)) (fun _ _ => sq_nonneg _) hj).trans small)

/-- **Relative error.** On almost every cell on which a function is flat, its average is a conical junta up to a factor
`1 + 4 / M`. -/
theorem ExpandsInJuntas.relative_error (h : ExpandsInJuntas cell k ε) {M : ℝ} (hM : 100 ≤ M) (hε : ε ≤ 1 / M ^ 100)
    {v : Y → ℝ} (hv : ∀ y, 0 ≤ v y) :
    ∃ J : Ω → (ι → Bool) → ℝ, (∀ ω, ConicalJunta k (J ω)) ∧ (∀ ω σ, J ω σ ≤ (cell ω σ).ex v) ∧
      ∀ σ, ((unif Ω).pr fun ω => Flat M (cell ω σ) v ∧ ¬(cell ω σ).ex v ≤ (1 + 4 / M) * J ω σ) ≤ 1 / M := by
  have pos : 0 < M := by linarith
  obtain ⟨J, junta, below, error⟩ :=
    (h.mono hε).up_to_spikes (by positivity) hv (w := 1 / (2 * M ^ 46)) (T := M ^ 45) (by positivity) (by positivity)
  refine ⟨J, junta, below, fun σ => le_trans (Law.pr_mono _ fun ω => ?_) ((error σ).trans ?_)⟩
  · rintro ⟨flat, far⟩
    have low : 1 / (2 * M ^ 46) * (2 * (M ^ 45 * (cell ω σ).ex v)) = (cell ω σ).ex v / M := by field_simp
    have inv : M⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hM
    have piece := mul_nonneg (inv_pos.2 pos).le ((junta ω).nonneg σ)
    rw [low]
    simp only [Flat, not_le, div_eq_mul_inv] at flat far ⊢
    nlinarith [mul_pos (sub_pos.2 far) (show 0 < 1 - 2 * M⁻¹ by linarith), mul_le_mul_of_nonneg_left inv piece]
  · have large : 16 ≤ M ^ 7 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc _ = 16 / M ^ 8 := by field_simp; norm_num
      _ ≤ M ^ 7 / M ^ 8 := by gcongr
      _ = 1 / M := by field_simp

end LSLowerBound
