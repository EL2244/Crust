import EkexMemory.Run.Stories
import EKEX.Run.Signs

/-! # Forms and coordinates

The forms are orthogonal, so the parties' scripts act on each form separately. Negating some of them permutes the coordinates
within their pairs, and changes the signs of whole pairs. -/

noncomputable section
namespace EkexMemory
open Matrix EKEX EKEX.Run
variable {last : ℕ}

theorem forms_withForms (x : Values) : forms 8 *ᵥ withForms x = x := by
  have square : forms 8 * forms 8 = (2 : 𝔽) • 1 := by decide +kernel
  rw [withForms, mulVec_smul, mulVec_mulVec, square, smul_mulVec, one_mulVec, inv_smul_smul₀ two_ne_zero]

theorem withForms_add (x y : Values) : withForms (x + y) = withForms x + withForms y := by
  simp only [withForms, mulVec_add, smul_add]

/-- The product of the reflections in the forms `i` with `s i`. -/
def reflections (s : Fin 8 → Bool) : Matrix (Fin 8) (Fin 8) 𝔽 := (2⁻¹ : 𝔽) • (forms 8 * diagonal (fun i => sign (s i)) * forms 8)

theorem reflections_mulVec (s : Fin 8 → Bool) (v : Fin 8 → 𝔽) :
    reflections s *ᵥ v = withForms fun i => sign (s i) * (forms 8 *ᵥ v) i := by
  rw [reflections, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact congrArg withForms (funext (mulVec_diagonal _ _))

/-- Bob's script changes the forms as his story says. -/
theorem Story.turn_withForms (s : Story last) (r : ℕ) (x : Values) :
    s.bob.script.turn r *ᵥ withForms x + s.bob.script.shift r = withForms (s.change r x) := by
  refine (congrArg (· + _) (reflections_mulVec _ _)).trans ((withForms_add ..).symm.trans (congrArg _ (funext fun i => ?_)))
  simp only [forms_withForms, Pi.add_apply, change, answer, bob, BobSecrets.knows]
  by_cases zero : (form (last + 1) i).T - r = 0 <;> by_cases h : ((form (last + 1) i).T - r).bodd = s.b i <;> simp [zero, h]

/-- The eight coordinates, as four pairs. -/
def inPair : Fin 4 × Bool ≃ Fin 8 := ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

theorem forms_mulVec (v : Fin 8 → 𝔽) (k : Fin 4) (c : Bool) :
    (forms 8 *ᵥ v) (inPair (k, c)) = v (inPair (k, false)) + sign c * v (inPair (k, true)) := by
  have row : ∀ k c i, forms 8 (inPair (k, c)) i =
    (if i = inPair (k, false) then 1 else 0) + if i = inPair (k, true) then sign c else 0 := by decide +kernel
  simp only [mulVec, dotProduct, row, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The reflections as a signed permutation. A pair is exchanged if exactly one of its forms is negated. -/
def turning (s : Fin 8 → Bool) : Signed (Fin 8) :=
  let exchange (k : Fin 4 × Bool) := (k.1, k.2 ^^ (s (inPair (k.1, false)) ^^ s (inPair (k.1, true))))
  have twice : exchange.Involutive := fun _ => Prod.ext rfl (Bool.bne_self_right ..)
  (inPair.permCongr twice.toPerm, fun i => s (inPair ((inPair.symm i).1, false)))

theorem reflections_eq_signed (s : Fin 8 → Bool) (v : Fin 8 → 𝔽) : reflections s *ᵥ v = signed (turning s) v := by
  funext i
  obtain ⟨⟨k, c⟩, rfl⟩ := inPair.surjective i
  rw [reflections_mulVec, withForms, Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ two_ne_zero, forms_mulVec]
  simp only [forms_mulVec, signed_apply, turning, Equiv.permCongr_apply, Equiv.symm_apply_apply, Function.Involutive.toPerm, Equiv.coe_fn_mk]
  cases s (inPair (k, false)) <;> cases s (inPair (k, true)) <;> cases c <;> simp <;> ring

/-! ## Blocks -/

theorem append_dot {m n : ℕ} (x x' : Fin m → 𝔽) (y y' : Fin n → 𝔽) : Fin.append x y ⬝ᵥ Fin.append x' y' = x ⬝ᵥ x' + y ⬝ᵥ y' := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem threeBlocks_dot (j : Bool) (x z : Fin 4 → 𝔽) (m : Bool → Fin 4 → 𝔽) :
    threeBlocks j x 0 z ⬝ᵥ threeBlocks false (m false) (m true) 0 = x ⬝ᵥ m j := by
  refine (append_dot (m := 4 + 4) (n := 4) ..).trans ?_
  cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true, append_dot, dotProduct_zero, zero_dotProduct, add_zero, zero_add]

/-- A combination of the vectors gᵢ of one block reads the same combination of its forms. -/
theorem block_dot_forms (j : Bool) (x : Values) (u : Fin 4 → 𝔽) : block j (withForms x) ⬝ᵥ forms 4 *ᵥ u = block j x ⬝ᵥ u := by
  have same (v : Fin 8 → 𝔽) : block j v ᵥ* forms 4 = block j (forms 8 *ᵥ v) := by
    have row : ∀ (j : Bool) (i k : Fin 4), block j (forms 8) i (k.castAdd 4) = (if j then 0 else forms 4 k i) ∧
      block j (forms 8) i (k.natAdd 4) = if j then forms 4 k i else 0 := by decide +kernel
    funext i
    refine Eq.trans ?_ (Fin.sum_univ_add (a := 4) (b := 4) fun k => block j (forms 8) i k * v k).symm
    simp only [row]
    cases j <;> simp [vecMul, dotProduct, block, mul_comm]
  rw [dotProduct_mulVec, same, forms_withForms]

end EkexMemory
