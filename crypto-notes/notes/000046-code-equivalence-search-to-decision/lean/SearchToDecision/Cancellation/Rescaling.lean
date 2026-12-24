import SearchToDecision.Cancellation.LevelInequality

/-!
# Rescaling columns at the end of a step

Take a step `(d, v)` from `Y` to `Z`, and a short list of frequencies `(m, w)`. A column `c` *matches* the step if
`(m Y) c = m ⬝ d` and `w c = w ⬝ v` for all of them. We can rescale the matching columns of `Z`, and adjust `Y` and the step, so
that nothing changes that the frequencies can see. The scalars only have to satisfy one linear equation, which random scalars do
with constant probability.

This symmetry takes the place of the argument with translations in the paper's proof of Lemma 11.10.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

/-- The monomial map that multiplies the column `c` by `t c`. -/
def scaling (t : ι → Fˣ) : MonomialMap F ι := ⟨1, t⟩

theorem mul_scaling_apply (Z : Matrix ρ ι F) (t : ι → Fˣ) (r : ρ) (c : ι) : (Z * (scaling t).matrix) r c = Z r c * t c :=
  MonomialMap.mul_matrix_apply ..

/-- The step that takes the place of `s` when its end `Z` is rescaled by `t`. -/
def rescaledStep (t : ι → Fˣ) (Z : Matrix ρ ι F) (s : Step F ρ ι) : Step F ρ ι :=
  (s.1 + Z *ᵥ fun c => (t c : F) - 1, s.2 + fun c => ((t c : F) - 1) * (s.2 c + 1))

/-- The start that takes the place of `Y` when the end of the step `s` from `Y` is rescaled by `t`. -/
def rescaledStart (t : ι → Fˣ) (Y : Matrix ρ ι F) (s : Step F ρ ι) : Matrix ρ ι F :=
  (Y + rankOne s) * (scaling t).matrix - rankOne (rescaledStep t (Y + rankOne s) s)

/-- The linear equation that the scalars have to satisfy. -/
def Balanced (t : ι → Fˣ) (s : Step F ρ ι) : Prop := ∑ c, ((t c : F) - 1) * (s.2 c + 1) = 0

variable (t : ι → Fˣ) (Y Z : Matrix ρ ι F) (s : Step F ρ ι)

theorem rescaledStart_add :
    rescaledStart t Y s + rankOne (rescaledStep t (Y + rankOne s) s) = (Y + rankOne s) * (scaling t).matrix :=
  sub_add_cancel _ _

/-! ## The inverse scalars undo the rescaling -/

theorem scaling_inv : Z * (scaling t).matrix * (scaling t⁻¹).matrix = Z := Matrix.ext fun r c => by
  rw [mul_scaling_apply, mul_scaling_apply, Pi.inv_apply, Units.mul_inv_cancel_right]

omit [DecidableEq ι] in
theorem rescaledStep_change_inv (c : ι) :
    ((t⁻¹ c : F) - 1) * ((rescaledStep t Z s).2 c + 1) = -(((t c : F) - 1) * (s.2 c + 1)) := by
  have unit : (t⁻¹ c : F) * t c = 1 := (t c).inv_mul
  simp only [rescaledStep, Pi.add_apply]
  linear_combination (s.2 c + 1) * unit

theorem rescaledStep_inv : rescaledStep t⁻¹ (Z * (scaling t).matrix) (rescaledStep t Z s) = s := by
  refine Prod.ext (funext fun r => ?_) (funext fun c => ?_)
  · have cancel (c) : Z r c * ((t c : F) - 1) + Z r c * t c * ((t⁻¹ c : F) - 1) = 0 := by
      have unit : (t⁻¹ c : F) * t c = 1 := (t c).inv_mul
      linear_combination Z r c * unit
    simp only [rescaledStep, Pi.add_apply, mulVec, dotProduct, mul_scaling_apply, add_assoc, ← Finset.sum_add_distrib, cancel,
      Finset.sum_const_zero, add_zero]
  · exact (congrArg ((rescaledStep t Z s).2 c + ·) (rescaledStep_change_inv t Z s c)).trans (add_neg_cancel_right (s.2 c) _)

variable {t Y s}

omit [DecidableEq ι] in
theorem Balanced.inv (balanced : Balanced t s) : Balanced t⁻¹ (rescaledStep t Z s) := by
  simp only [Balanced, rescaledStep_change_inv, Finset.sum_neg_distrib, neg_eq_zero]
  exact balanced

/-! ## The frequencies see no change -/

variable [Fintype ρ]

/-- The column `c` of `Y` matches the step `s`, as far as the frequency `b` can tell. -/
def Matches (b : Step F ρ ι) (Y : Matrix ρ ι F) (s : Step F ρ ι) (c : ι) : Prop :=
  (b.1 ᵥ* Y) c = b.1 ⬝ᵥ s.1 ∧ b.2 c = b.2 ⬝ᵥ s.2

variable {b : Step F ρ ι}

/-- Neither `m ⬝ d` nor the word `m Y` changes. -/
theorem rescaled_left (balanced : Balanced t s) (matching : ∀ c, t c = 1 ∨ Matches b Y s c) :
    b.1 ⬝ᵥ (rescaledStep t (Y + rankOne s) s).1 = b.1 ⬝ᵥ s.1 ∧ b.1 ᵥ* rescaledStart t Y s = b.1 ᵥ* Y := by
  have word (c) : (b.1 ᵥ* (Y + rankOne s)) c = (b.1 ᵥ* Y) c + (b.1 ⬝ᵥ s.1) * s.2 c := by
    rw [vecMul_add, Pi.add_apply, vecMul_rankOne]
  have change (c) : (b.1 ᵥ* (Y + rankOne s)) c * ((t c : F) - 1) = (b.1 ⬝ᵥ s.1) * (((t c : F) - 1) * (s.2 c + 1)) := by
    rcases matching c with one | ⟨same, -⟩
    · simp [one]
    · rw [word, same]
      ring
  have first : b.1 ⬝ᵥ (rescaledStep t (Y + rankOne s) s).1 = b.1 ⬝ᵥ s.1 := by
    rw [rescaledStep, dotProduct_add, dotProduct_mulVec, add_eq_left]
    exact (Finset.sum_congr rfl fun c _ => change c).trans (by rw [← Finset.mul_sum, balanced, mul_zero])
  refine ⟨first, funext fun c => ?_⟩
  rw [rescaledStart, vecMul_sub, Pi.sub_apply, vecMul_rankOne, first, ← vecMul_vecMul, MonomialMap.vecMul_matrix_apply]
  show (b.1 ᵥ* (Y + rankOne s)) c * t c - _ * (s.2 c + ((t c : F) - 1) * (s.2 c + 1)) = _
  linear_combination change c + word c

/-- Neither `w ⬝ v` nor the combination `Y w` changes. -/
theorem rescaled_right (balanced : Balanced t s) (matching : ∀ c, t c = 1 ∨ Matches b Y s c) :
    b.2 ⬝ᵥ (rescaledStep t (Y + rankOne s) s).2 = b.2 ⬝ᵥ s.2 ∧ rescaledStart t Y s *ᵥ b.2 = Y *ᵥ b.2 := by
  have change (c) : b.2 c * ((t c : F) - 1) = (b.2 ⬝ᵥ s.2) * ((t c : F) - 1) := by
    rcases matching c with one | ⟨-, same⟩
    · simp [one]
    · rw [same]
  have first : b.2 ⬝ᵥ (rescaledStep t (Y + rankOne s) s).2 = b.2 ⬝ᵥ s.2 := by
    rw [rescaledStep, dotProduct_add, add_eq_left, ← mul_zero (b.2 ⬝ᵥ s.2), ← balanced, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, change, mul_assoc]
  refine ⟨first, funext fun r => ?_⟩
  have scaled (Z : Matrix ρ ι F) :
      ((Z * (scaling t).matrix) *ᵥ b.2) r = (Z *ᵥ b.2) r + (Z *ᵥ fun c => (t c : F) - 1) r * (b.2 ⬝ᵥ s.2) := by
    generalize b.2 ⬝ᵥ s.2 = a at change
    simp only [mulVec, dotProduct, mul_scaling_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by linear_combination Z r c * change c
  rw [rescaledStart, sub_mulVec, Pi.sub_apply, rankOne_mulVec, first, scaled, add_mulVec Y _ b.2, Pi.add_apply, rankOne_mulVec]
  simp only [rescaledStep, Pi.add_apply]
  ring

/-! ## Random scalars are often balanced -/

variable [Fintype F]

/-- Any scalars can be made to satisfy the equation by changing two of them. -/
theorem exists_balanced_near [Nonempty ι] (hq : 3 ≤ card F) (a : ι → F) :
    ∃ i j, ∀ t : ι → Fˣ, ∃ t' : ι → Fˣ, (∀ c, c ≠ i → c ≠ j → t' c = t c) ∧ ∑ c, ((t' c : F) - 1) * a c = 0 := by
  classical
  by_cases! single : ∃ i, ∀ c ≠ i, a c = 0
  · obtain ⟨i, hi⟩ := single
    refine ⟨i, i, fun t => ⟨Function.update t i 1, fun c hc _ => by simp [hc], Finset.sum_eq_zero fun c _ => ?_⟩⟩
    by_cases same : c = i <;> simp [same, hi]
  obtain ⟨i, -, hi⟩ := single (Classical.arbitrary ι)
  obtain ⟨j, ne, hj⟩ := single i
  let total (t : ι → Fˣ) := ∑ c, ((t c : F) - 1) * a c
  have update (t i) (x : Fˣ) : total (Function.update t i x) = total t + (x - t i) * a i := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single i fun c hc => by simp [hc], Function.update_self]
    ring
  refine ⟨i, j, fun t => ?_⟩
  let r := t i * a i + t j * a j - total t
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, r / a i}) (t := Finset.univ)
    (Finset.card_le_two.trans_lt hq)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hy : (r - x * a i) / a j ≠ 0 := div_ne_zero (fun zero => hx.2 (eq_div_of_mul_eq hi (sub_eq_zero.1 zero).symm)) hj
  refine ⟨Function.update (Function.update t i (.mk0 x hx.1)) j (.mk0 _ hy), fun c ci cj => by simp [ci, cj], ?_⟩
  show total _ = 0
  rw [update, update, Function.update_of_ne ne, Units.val_mk0, Units.val_mk0, sub_mul _ _ (a j), div_mul_cancel₀ _ hj]
  simp only [r]
  ring

theorem le_pr_balanced [Nonempty ι] (hq : 3 ≤ card F) (a : ι → F) :
    1 ≤ (card F : ℝ) ^ 2 * ℙ[t : ι → Fˣ, ∑ c, ((t c : F) - 1) * a c = 0] := by
  classical
  obtain ⟨i, j, near⟩ := exists_balanced_near hq a
  let E (t : ι → Fˣ) := ∑ c, ((t c : F) - 1) * a c = 0
  let δ (x : Fˣ × Fˣ) (c : ι) := if c = i then x.1 else if c = j then x.2 else 1
  have cover (t : ι → Fˣ) : ∃ x, E (t * δ x) := by
    obtain ⟨t', agree, holds⟩ := near t
    refine ⟨((t i)⁻¹ * t' i, (t j)⁻¹ * t' j), (congrArg E (funext fun c => ?_)).mpr holds⟩
    simp only [Pi.mul_apply, δ]
    split_ifs with ci cj
    · rw [ci, mul_inv_cancel_left]
    · rw [cj, mul_inv_cancel_left]
    · rw [mul_one, agree c ci cj]
  calc 1 = ℙ[t : ι → Fˣ, ∃ x, E (t * δ x)] := (Law.pr_eq_one _ cover).symm
    _ ≤ card (Fˣ × Fˣ) * ℙ[t, E t] := Law.pr_exists_le_card_mul_const _ fun x => (pr_unif_comp (law_mul_right (δ x)) E).le
    _ ≤ _ := by grw [Fintype.card_prod, card_units_lt F, Nat.cast_mul, sq]

end SearchToDecision.Cancellation
