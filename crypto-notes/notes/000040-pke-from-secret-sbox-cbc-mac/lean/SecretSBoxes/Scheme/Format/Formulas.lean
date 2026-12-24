import Shared.Complexity.Circuit.Boolean

/-!
# Arithmetic formulas

*Three XORs* asks for a function that is both a branching program and a circuit of few quadratic layers. A formula is both.
-/

namespace SecretSBoxes.Scheme
open Complexity Finset

variable {X Y ι : Type} [Bits X] [Bits Y] {s d : ℕ}

/-- `HasFormula f s d`: the function `f` is a formula in sums and products of input bits and constants, with at most `s`
leaves and at most `d` nested products. -/
inductive HasFormula : (X → F2) → ℕ → ℕ → Prop
  | input {f} : f ∈ inputs X → HasFormula f 1 0
  | add {f g s t d} : HasFormula f s d → HasFormula g t d → HasFormula (fun x => f x + g x) (s + t) d
  | mul {f g s t d} : HasFormula f s d → HasFormula g t d → HasFormula (fun x => f x * g x) (s + t) (d + 1)
  | mono {f s t d e} : HasFormula f s d → s ≤ t → d ≤ e → HasFormula f t e

namespace HasFormula

theorem congr {f g : X → F2} (h : HasFormula f s d) (eq : ∀ x, g x = f x) : HasFormula g s d := funext eq ▸ h

theorem proj {f : X → F2} (h : IsProj f) : HasFormula f 1 d := (input (h ())).mono le_rfl d.zero_le

theorem sum (T : Finset ι) {f : ι → X → F2} (h : ∀ i ∈ T, HasFormula (f i) s d) :
    HasFormula (fun x => ∑ i ∈ T, f i x) (T.card * s + 1) d := by
  classical
  induction T using Finset.induction with
  | empty => simpa using proj (IsProj.const (α := X) (0 : F2))
  | insert i T new ih =>
    refine (((h i (mem_insert_self i T)).add (ih fun j hj => h j (mem_insert_of_mem hj))).congr
      fun x => sum_insert new).mono ?_ le_rfl
    rw [card_insert_of_notMem new]
    linarith

/-- A product of at most `2 ^ e` factors is a balanced tree. -/
theorem prod (e : ℕ) (T : Finset ι) {f : ι → X → F2} (few : T.card ≤ 2 ^ e) (pos : 0 < s)
    (h : ∀ i ∈ T, HasFormula (f i) s d) : HasFormula (fun x => ∏ i ∈ T, f i x) (2 ^ e * s) (d + e) := by
  classical
  induction e generalizing T with
  | zero =>
    obtain rfl | nonempty := T.eq_empty_or_nonempty
    · exact ((proj (d := d) (IsProj.const (α := X) (1 : F2))).congr fun _ => prod_empty).mono (by omega) le_rfl
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm few nonempty.card_pos)
      simpa using h i (mem_singleton_self i)
  | succ e ih =>
    obtain ⟨U, sub, half⟩ := exists_subset_card_eq (s := T) (n := T.card / 2) (by omega)
    have rest := card_sdiff_add_card_eq_card sub
    exact (((ih (T \ U) (by omega) fun i hi => h i (mem_sdiff.1 hi).1).mul (ih U (by omega) fun i hi => h i (sub hi))).congr
      fun x => (prod_sdiff sub).symm).mono (le_of_eq (by ring)) le_rfl

/-- Formulas can be substituted for the inputs of a formula. -/
theorem comp {g : Y → F2} {f : X → Y} {t e : ℕ} (hg : HasFormula g s d) (pos : 0 < t)
    (hf : ∀ j, HasFormula (fun x => bit j (f x)) t e) : HasFormula (fun x => g (f x)) (s * t) (e + d) := by
  induction hg with
  | input mem =>
    rcases mem with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · simpa using hf j
    · exact (proj (d := e) (IsProj.const c)).mono (by omega) le_rfl
  | add _ _ first second => exact (first.add second).mono (add_mul ..).ge le_rfl
  | mul _ _ first second => exact (first.mul second).mono (add_mul ..).ge le_rfl
  | mono _ larger _ ih => exact ih.mono (Nat.mul_le_mul_right t larger) (by omega)

end HasFormula
end SecretSBoxes.Scheme
