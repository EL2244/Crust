import OptimalRounds.LowMC.Components
import OptimalRounds.LowMC.Functionals

/-!
# One S-box (Lemma 10.6)

Feed three independent uniform functions from a space `C` into an S-box, and let `W` be the sum over a set of points.
How likely is it that all three outputs sum to zero? If some function in `C` has a non-zero sum, the answer is exactly
1/8. If only a product of two such functions does, it is at most `β`. The four points of a plane, for which the S-box of
LowMC gives 22/64, are the worst case.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Matrix
open scoped fwdDiff

variable {Ω : Type} [Finite Ω] {C : Space Ω} {W : Functional Ω}

/-- The function `f` applied pointwise to the functions `a j`. -/
def pointwise {κ : Type} (f : (κ → ZMod 2) → ZMod 2) (a : κ → Ω → ZMod 2) : Ω → ZMod 2 := fun p => f fun j => a j p

variable (C W) in
/-- The bias of `W (f a)` for three uniform functions `a`. -/
def outputBias (f : Word 3 → ZMod 2) : ℝ := (unif (Fin 3 → C)).ex fun a => bitSign (W (pointwise f fun j => a j))

/-- Shift the inputs in the direction `d` by a uniform function `φ`. That adds `φ` times the derivative to the output,
which leaves no bias unless `W` annihilates all such products. -/
theorem abs_outputBias_le (f : Word 3 → ZMod 2) (d : Word 3) : |outputBias C W f| ≤
    (unif (Fin 3 → C)).pr fun a => Annihilates (weighted W (pointwise (Δ_[d] f) fun j => a j)) C := by
  classical
  have shifted (a : Fin 3 → C) (φ : C) : (pointwise f fun j => (a j + d j • φ : C)) =
      (pointwise f fun j => a j) + (pointwise (Δ_[d] f) fun j => a j) * φ.1 := by
    funext p
    rcases zero_or_one (φ.1 p) with h | h <;> simp [pointwise, fwdDiff, h, Pi.add_def]
  have same (φ : C) : outputBias C W f = (unif (Fin 3 → C)).ex fun a =>
      bitSign (W (pointwise f fun j => a j)) * bitSign (weighted W (pointwise (Δ_[d] f) fun j => a j) φ) := by
    rw [outputBias, ← ex_unif_comp (law_add_right fun j => d j • φ)]
    simp only [Pi.add_apply, shifted, map_add, bitSign_add, weighted_apply]
  rw [← (unif C).ex_const (outputBias C W f), Law.ex_congr _ same, Law.ex_comm, Law.pr_eq]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun a => ?_)
  rw [Law.ex_const_mul, ex_bitSign_apply, abs_mul, abs_bitSign]
  split_ifs <;> simp

theorem outputBias_eq_zero (π : Perm (Word 3)) {w : Word 3} (hw : w ≠ 0) (h : ¬Annihilates W C) :
    outputBias C W (component π w) = 0 := by
  obtain ⟨d, constant⟩ := (derivatives_of_component π hw).1
  refine abs_nonpos_iff.1 ((abs_outputBias_le _ d).trans_eq (Law.pr_eq_zero _ fun a all => h fun φ hφ => ?_))
  have one : (pointwise (Δ_[d] (component π w)) fun j => (a j).1) = 1 := funext fun _ => constant _
  simpa [one] using all.eq_zero hφ

/-- The form `W (φ ψ)` is alternating, as `φ φ = φ`. So if it is not zero, its rank is at least two. -/
theorem pr_radical_le (linear : Annihilates W C) (quadratic : ¬Annihilates W (square C)) :
    ((unif C).pr fun φ => Annihilates (weighted W φ) C) ≤ 1 / 4 := by
  obtain ⟨a, ha, b, hb, pairing⟩ := exists_of_not_annihilates_square quadratic
  have idem (φ : Ω → ZMod 2) : φ * φ = φ := funext fun p => by rcases zero_or_one (φ p) with h | h <;> simp [h]
  let test : C →+ ZMod 2 × ZMod 2 := ((weighted W a).prod (weighted W b) ∘ₗ C.subtype).toAddMonoidHom
  have test_apply (φ : C) : test φ = (W (a * φ.1), W (b * φ.1)) := rfl
  have onto : Function.Surjective test := fun c =>
    ⟨c.1 • ⟨b, hb⟩ + c.2 • ⟨a, ha⟩, by
      simp [test_apply, mul_add, idem, linear.eq_zero ha, linear.eq_zero hb, mul_comm b a, pairing]⟩
  calc (unif C).pr fun φ => Annihilates (weighted W φ) C
    _ ≤ (unif C).pr fun φ => test φ = 0 := Law.pr_mono _ fun φ h => by
      rw [test_apply, mul_comm a, mul_comm b]
      exact Prod.ext (h.eq_zero ha) (h.eq_zero hb)
    _ = 1 / 4 := by rw [pr_eq_of_unif (law_of_surjective test onto)]; norm_num

theorem outputBias_le_quarter (π : Perm (Word 3)) {w : Word 3} (hw : w ∉ affineMasks π) (linear : Annihilates W C)
    (quadratic : ¬Annihilates W (square C)) : outputBias C W (component π w) ≤ 1 / 4 := by
  obtain ⟨d, e, l, nonzero, affine⟩ := (derivatives_of_component π (w := w) fun h => hw (h ▸ zero_mem _)).2 hw
  -- Up to a constant, the derivative is a non-trivial sum of the inputs, and so it is uniform in `C`.
  let combine : (Fin 3 → C) →+ C := .mk' (fun a => ∑ j, l j • a j) fun a b => by simp [sum_add_distrib]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 nonzero
  have onto : Function.Surjective combine := fun φ =>
    ⟨fun i => if i = j then φ else 0, by simp [combine, (zero_or_one (l j)).resolve_left hj]⟩
  refine (le_abs_self _).trans ((abs_outputBias_le _ d).trans (le_trans ?_ (pr_radical_le linear quadratic)))
  rw [← pr_unif_comp (law_of_surjective combine onto)]
  refine Law.pr_mono _ fun a all φ hφ => ?_
  have product : (pointwise (Δ_[d] (component π w)) fun j => (a j).1) * φ = (combine a).1 * φ + e • φ := by
    funext p
    simp [pointwise, affine, combine, dotProduct, add_mul, mul_assoc, Fin.sum_univ_three]
  simpa [product, linear.eq_zero hφ] using all.eq_zero hφ

variable (W) in
/-- `W` annihilates the three outputs of the S-box `π` on the inputs `a`. -/
def PassesBox (π : Perm (Word 3)) (a : Fin 3 → C) : Prop := ∀ i, W (pointwise (π · i) fun j => a j) = 0

/-- The probability of passing is the mean of the biases of the eight components. -/
theorem pr_passesBox_eq (π : Perm (Word 3)) :
    (unif (Fin 3 → C)).pr (PassesBox W π) = (∑ w, outputBias C W (component π w)) / 8 := by
  classical
  simp only [outputBias]
  rw [← Law.ex_sum, ← Law.ex_div_const, Law.pr_eq]
  refine Law.ex_congr _ fun a => ?_
  have expand (w : Word 3) :
      W (pointwise (component π w) fun j => a j) = (fun i => W (pointwise (π · i) fun j => a j)) ⬝ᵥ w := by
    have : (pointwise (component π w) fun j => (a j).1) = ∑ i, w i • pointwise (π · i) fun j => (a j).1 := by
      funext p
      simp [pointwise, component, dotProduct]
    simp [this, dotProduct, mul_comm]
  simp only [expand, Cube.sum_bitSign_dotProduct, ite_div]
  exact if_congr ⟨fun passes => funext passes, congrFun⟩ (by norm_num) (by norm_num)

/-- The constant `β` of an S-box. -/
def passRate (π : Perm (Word 3)) : ℝ := (11 + 3 * affineComponents π) / 32

theorem passRate_pos (π : Perm (Word 3)) : 0 < passRate π := by unfold passRate; positivity

theorem passRate_inv (π : Perm (Word 3)) : passRate π⁻¹ = passRate π := by rw [passRate, affineComponents_inv, passRate]

/-- **Lemma 10.6**, first case. -/
theorem pr_passesBox_of_linear (π : Perm (Word 3)) (h : ¬Annihilates W C) :
    (unif (Fin 3 → C)).pr (PassesBox W π) = 1 / 8 := by
  have zero (a : Fin 3 → Ω → ZMod 2) : pointwise (component π 0) a = 0 := by funext p; simp [pointwise, component]
  rw [pr_passesBox_eq, Fintype.sum_eq_single 0 fun w hw => outputBias_eq_zero π hw h]
  simp [outputBias, zero]

/-- **Lemma 10.6**, second case. -/
theorem pr_passesBox_of_quadratic (π : Perm (Word 3)) (linear : Annihilates W C)
    (quadratic : ¬Annihilates W (square C)) : (unif (Fin 3 → C)).pr (PassesBox W π) ≤ passRate π := by
  classical
  have each (w : Word 3) : outputBias C W (component π w) ≤ 1 / 4 + 3 / 4 * if w ∈ affineMasks π then 1 else 0 := by
    split_ifs with hw
    · exact Law.ex_le_const _ fun _ => (le_abs_self _).trans (by norm_num)
    · simpa using outputBias_le_quarter π hw linear quadratic
  have count : #{w | w ∈ affineMasks π} = affineComponents π + 1 := by
    rw [← card_affineMasks, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have total := sum_le_sum fun w (_ : w ∈ univ) => each w
  rw [sum_add_distrib, ← mul_sum, sum_boole, count, sum_const, show #(univ : Finset (Word 3)) = 8 by simp] at total
  rw [pr_passesBox_eq, passRate]
  norm_num at total
  linarith

end OptimalRounds.LowMC
