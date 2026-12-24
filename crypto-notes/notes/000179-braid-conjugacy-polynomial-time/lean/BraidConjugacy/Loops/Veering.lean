import BraidConjugacy.Loops.Invariance

/-!
# Positive braids move all loops the same way

A half twist turns every loop to the same side, if it moves the loop at all. The effects of several half twists
therefore cannot cancel, and a product of them fixes exactly the loops that all the factors fix.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- The braid moves no loop upwards in the order. -/
def Veering (β : Braid) : Prop := ∀ x : F, β • x ≤ x

variable {β γ : Braid} {h x : F}

/-- A fixed prefix does not change the side to which a loop moves. -/
theorem Braid.smul_mul_le_of_fixed (fixed : β • h = h) (hx : β • x ≤ x) : β • (h * x) ≤ h * x := by
  by_contra! lt
  have pos : 1 < h * x := (one_le_loop _).lt_of_ne fun e => by simp [← e] at lt
  have cyc := cyc_mul_left h⁻¹ (.inl ⟨pos, lt⟩)
  have below := β.smul_lt_smul (x := x) (y := h⁻¹)
  simp only [smul_mul', smul_inv', fixed, inv_mul_cancel_left, mul_one, cyc_def, hx.not_gt, and_false, false_and,
    false_or] at cyc below
  exact (below.1 cyc.1).not_gt cyc.2

/-- **A half twist moves no loop upwards.** We remove fixed prefixes until the first two letters decide. -/
theorem veering_σ (i : ℕ) : Veering (σ i) := by
  have pair : σ i • (of i * of (i + 1) : F) = of i * of (i + 1) := by simp [smul_mul', σ_smul_of]
  have alone (y : F) (h : dir y ≠ 2 * i + 2) (h' : dir y ≠ 2 * i + 3) : σ i • (of i * y) ≤ of i * y := by
    have first := (dir_of_mul i y).2 h
    have := dir_σ_smul i (of i * y)
    exact (lt_of_second_dir (i := i) (by omega) (by rw [inv_mul_cancel_left]; simp only [cyc_def]; omega) first).le
  have shorter {l : Letter} {y : F} (h : dir y ≠ side (opposite l)) : y.norm < (mk [l] * y).norm := by
    simp [FreeGroup.norm, toWord_letter_mul h]
  intro x
  induction hk : x.norm using Nat.strong_induction_on generalizing x with | _ k ih => ?_
  subst hk
  replace ih := fun y h => ih _ h y rfl
  by_cases one : x = 1
  · simp [one]
  by_cases middle : dir x = 2 * i + 2 ∨ dir x = 2 * i + 3
  · have := dir_σ_smul i x
    exact (lt_of_dir_lt (by omega)).le
  obtain ⟨l, hl⟩ := exists_side (dir_eq_zero.not.2 one)
  obtain ⟨y, hy, rfl⟩ := dir_eq_side.1 hl.symm
  -- The loop around both pegs is fixed, and so is every letter of another peg.
  by_cases first : l = (i, true)
  · subst first
    by_cases second : dir y = side (i + 1, true)
    · obtain ⟨z, hz, rfl⟩ := dir_eq_side.1 second
      rw [← mul_assoc]
      exact Braid.smul_mul_le_of_fixed pair (ih z ((shorter hz).trans (shorter hy)))
    · exact alone y hy second
  by_cases last : l = (i + 1, false)
  · subst last
    have key : σ i • (of i * y) ≤ of i * y := by
      by_cases second : dir y = side (i, false)
      · obtain ⟨z, hz, rfl⟩ := dir_eq_side.1 second
        have := ih z ((shorter hz).trans (shorter hy))
        rwa [show of i * (mk [(i, false)] * z) = z from mul_inv_cancel_left (of i) z]
      · exact alone y second hy
    have := Braid.smul_mul_le_of_fixed (h := (of i * of (i + 1))⁻¹) (by rw [smul_inv', pair]) key
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  refine Braid.smul_mul_le_of_fixed ?_ (ih y (shorter hy))
  rw [← hl] at middle
  rw [← side_inj] at first last
  obtain ⟨j, _ | _⟩ := l <;> simp only [side_true, side_false] at middle first last
  · show σ i • (of j : F)⁻¹ = (of j)⁻¹
    rw [smul_inv', σ_smul_of, ite_eq_right (by omega), ite_eq_right (by omega)]
  · show σ i • (of j : F) = of j
    rw [σ_smul_of, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem veering_one : Veering 1 := fun x => (one_smul _ x).le

theorem Veering.mul (hβ : Veering β) (hγ : Veering γ) : Veering (β * γ) := fun x => by
  rw [mul_smul]
  exact (hβ _).trans (hγ x)

theorem Veering.conj (hβ : Veering β) (γ : Braid) : Veering (γ * β * γ⁻¹) := fun x => by
  simpa only [mul_smul, smul_inv_smul] using γ.smul_le_smul.2 (hβ (γ⁻¹ • x))

theorem Veering.mul_smul_eq_iff (hβ : Veering β) (hγ : Veering γ) : (β * γ) • x = x ↔ β • x = x ∧ γ • x = x := by
  rw [mul_smul]
  refine ⟨fun e => ?_, fun e => by rw [e.2, e.1]⟩
  have : γ • x = x := (hγ x).antisymm (e.ge.trans (hβ _))
  exact ⟨by rwa [this] at e, this⟩

theorem veering_prod {l : List Braid} (h : ∀ β ∈ l, Veering β) : Veering l.prod :=
  List.prod_induction _ (fun _ _ => Veering.mul) veering_one h

/-- **A product of veering braids fixes exactly the loops that all the factors fix.** -/
theorem prod_smul_eq_iff_of_veering {l : List Braid} (h : ∀ β ∈ l, Veering β) :
    l.prod • x = x ↔ ∀ β ∈ l, β • x = x := by
  induction l with
  | nil => simp
  | cons β l ih =>
    rw [List.forall_mem_cons] at h ⊢
    rw [List.prod_cons, h.1.mul_smul_eq_iff (veering_prod h.2), ih h.2]

end BraidConjugacy
