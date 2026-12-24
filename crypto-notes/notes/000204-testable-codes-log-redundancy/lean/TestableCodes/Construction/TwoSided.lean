import Shared.Probability.Part
import TestableCodes.TannerCode.Code

/-!
# Constraints on both sides (Section 4.1)

The code `ℬ` has a word of a local code on every left `H`-coset and on every right `H`-coset. Its words have few zeros
on a line, so by expansion they have few zeros on `G`.
-/

noncomputable section

namespace TestableCodes

variable {F : Type} [Field F] [Fintype F] {r ν : ℕ} {δ : ℝ}

/-- The relative Hamming distance between two functions on `G`. -/
def relDist (f f' : G F ν → F) : ℝ := (unif (G F ν)).pr fun g => f g ≠ f' g

/-- `f` is **`ρ`-close** to the code `C`. -/
def IsClose (ρ : ℝ) (f : G F ν → F) (C : LinearCode F (G F ν)) : Prop := ∃ f' ∈ C, relDist f f' ≤ ρ

/-- Any two directions lie in a common `Hₖ`. -/
theorem exists_ne_ne : ∀ i j : ZMod 3, ∃ k, i ≠ k ∧ j ≠ k := by decide

namespace LocalCodes
variable [Alphabet F] (Λ : LocalCodes F r δ) {i j k k' : ZMod 3} {f f' : G F ν → F}

variable (ν) in
/-- The code `𝒜ₖ'` is the mirror image of `𝒜ₖ`. Its constraints lie on the right cosets of `Hₖ`. -/
def right (k : ZMod 3) : LinearCode F (G F ν) := (Λ.left ν k).comap (LinearMap.funLeft F F (·⁻¹))

variable (ν) in
/-- **The code `ℬ`.** -/
def twoSided : LinearCode F (G F ν) := ⨅ k, Λ.left ν k ⊓ Λ.right ν k

theorem mem_right : f ∈ Λ.right ν k ↔ (fun g => f g⁻¹) ∈ Λ.left ν k := Iff.rfl

theorem mem_twoSided : f ∈ Λ.twoSided ν ↔ ∀ k, f ∈ Λ.left ν k ∧ f ∈ Λ.right ν k := by
  simp only [twoSided, Submodule.mem_iInf, Submodule.mem_inf]

theorem inv_mem_twoSided (hf : f ∈ Λ.twoSided ν) : (fun g => f g⁻¹) ∈ Λ.twoSided ν := by
  simpa only [mem_twoSided, mem_right, inv_inv, and_comm] using hf

theorem one_mem_twoSided : (fun _ => 1) ∈ Λ.twoSided ν :=
  Λ.mem_twoSided.2 fun _ => ⟨fun _ => Λ.one_mem, fun _ => Λ.one_mem⟩

/-- A line stays inside one left `H`-coset even when it is shifted by a step. So along it, a codeword is a word of the
local code. We regard a function on the line as a function on `F³` that reads only the first coordinate. -/
theorem line_mem (hf : f ∈ Λ.left ν k) (hi : i ≠ k) (hj : j ≠ k) (g : G F ν) (b : F) :
    (fun x : Fin 3 → F => f (g * u i (x 0) * u j b)) ∈ Λ.code k := by
  obtain ⟨v, hv⟩ := exists_u_eq_heis (F := F) (ν := ν) hi
  obtain ⟨w, hw⟩ := exists_u_eq_heis (F := F) (ν := ν) hj
  have linear (c : F) : HasDegreeLE (fun x : Fin 3 → F => x 0 * c) 1 := (hasDegreeLE_apply 0).mul_const c
  simp only [hv, hw, mul_assoc, heis_mul]
  refine Λ.comp_mem (hf g) fun p => ?_
  fin_cases p
  · exact (linear (v 0)).add (.const _)
  · exact (linear (v 1)).add (.const _)
  · exact ((linear (v 2)).add (.const _)).add ((linear (v 0)).mul_const _)

/-- In particular a codeword vanishes on all of a line, or on at most a fraction `δ` of it. -/
theorem few_zeros_on_line (hf : f ∈ Λ.left ν k) (hi : i ≠ k) {g : G F ν} {x₀ : F} (nonzero : f (g * u i x₀) ≠ 0) :
    ((unif F).pr fun x => f (g * u i x) = 0) ≤ δ := by
  have few := Λ.few_zeros (Λ.line_mem hf hi hi g 0) (x₀ := fun _ => x₀) (by simpa using nonzero)
  rw [← pr_unif_comp (law_apply (K := fun _ : Fin 3 => F) 0)]
  simpa using few

/-- Every line lies in a left coset of `Hₖ` or of `Hₖ'`. So the support of a word that satisfies the constraints for
both `k` and `k'` is saturated. -/
theorem saturated_support (ne : k ≠ k') (hk : f ∈ Λ.left ν k) (hk' : f ∈ Λ.left ν k') : Saturated δ {g | f g ≠ 0} := by
  intro g hg i
  have nonzero : f (g * u i 0) ≠ 0 := by simpa using hg
  obtain rfl | hi := eq_or_ne i k
  · simpa using Λ.few_zeros_on_line hk' ne nonzero
  · simpa using Λ.few_zeros_on_line hk hi nonzero

/-- **The code `ℬ` has relative distance at least `1 - 4 δ`.** -/
theorem few_agreements [NeZero ν] (hf : f ∈ Λ.twoSided ν) (hf' : f' ∈ Λ.twoSided ν) (ne : f ≠ f') :
    ((unif (G F ν)).pr fun g => f g = f' g) ≤ 4 * δ := by
  have difference := Λ.mem_twoSided.1 (sub_mem hf hf')
  simpa [sub_eq_zero] using (Λ.saturated_support (by decide) (difference 0).1 (difference 1).1).large
    (Function.ne_iff.1 (sub_ne_zero.2 ne))

end LocalCodes

end TestableCodes
