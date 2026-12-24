import Choiceless.Transfer.Admissible
/-! The image of an object (Definition 7.6 and Lemma 7.7). -/
namespace Choiceless
open Finset HF
noncomputable section

variable {p m : ℕ} [Fact (1 < p)] {A : Type} [GridAtoms p m A] {δ : C₀ p m} {B : Finset (Face m)} {φ ψ ρ ζ : C₁ p m}
  {x y : HF A}

open Classical in
/-- **Definition 7.6.** The image `x^ψ` is the translate of `x` by `ψ`, except that the twist dodges each element `w`
before it is translated. There is no best route for that, so we take all the routes `π` in the planes of `x`. -/
def imageOf (δ : C₀ p m) (x : HF A) (ψ : C₁ p m) : HF A :=
  if x.IsAtom then T ψ • x else
    .set <| x.elems.attach.biUnion fun w =>
      (univ.filter fun π => π ∈ chainsIn p (K (M x)) ∧ Admissible δ (M w.1 ∪ M x) (ψ + π)).image
        fun π => imageOf δ w.1 (ψ + π)
termination_by x
decreasing_by exact w.2

@[simp] theorem imageOf_atom (a : A) : imageOf δ (atom a) ψ = atom (T ψ • a) := by
  rw [imageOf, ite_eq_left (isAtom_atom a), smul_atom]

@[simp] theorem isAtom_imageOf : (imageOf δ x ψ).IsAtom ↔ x.IsAtom := by
  rw [imageOf]; split <;> simp [*]

theorem mem_imageOf : y ∈ (imageOf δ x ψ).elems ↔
    ∃ w ∈ x.elems, ∃ π ∈ chainsIn p (K (M x)), Admissible δ (M w ∪ M x) (ψ + π) ∧ imageOf δ w (ψ + π) = y := by
  by_cases h : x.IsAtom
  · obtain ⟨a, rfl⟩ := h; simp
  · rw [imageOf, ite_eq_right h]; simp [and_assoc]

/-- **Lemma 7.7(a).** Moving the twist within the planes of `x` does not change the image. -/
theorem imageOf_move (sub : M x ⊆ B) (inside : ρ ∈ chainsIn p (K B)) : imageOf δ x (ψ + ρ) = imageOf δ x ψ := by
  replace inside := chainsIn_mono (K_anti sub) inside
  by_cases h : x.IsAtom
  · obtain ⟨a, rfl⟩ := h
    rw [imageOf_atom, imageOf_atom, T.map_add_eq_mul, mul_smul, chain_fixes_atom inside]
  refine set_ext (by simpa) (by simpa) fun y => ?_
  simp only [mem_imageOf]
  refine exists_congr fun w => and_congr_right fun _ => ⟨fun ⟨π, hπ, h⟩ => ?_, fun ⟨π, hπ, h⟩ => ?_⟩
  · exact ⟨ρ + π, add_mem inside hπ, by rwa [← add_assoc]⟩
  · exact ⟨π - ρ, sub_mem hπ inside, by rwa [add_assoc, add_sub_cancel]⟩

/-- **Lemma 7.7(b).** A detour around a cycle has the same effect as translating `x`. -/
theorem imageOf_cycle (cycle : ∂₁ ζ = 0) : imageOf δ x (ψ + ζ) = imageOf δ (T ζ • x) ψ := by
  induction x generalizing ψ with
  | atom a => simp [T.map_add_eq_mul, mul_smul]
  | set s ih =>
    refine set_ext (by simp) (by simp) fun y => ?_
    simp only [mem_imageOf, mem_elems_smul, exists_exists_and_eq_and, M_translate, elems_set, add_right_comm ψ ζ,
      admissible_add_cycle cycle]
    exact exists_congr fun w => and_congr_right fun hw => by simp only [ih w hw]

/-- So the image along one admissible chain is the image of a translate along any other. -/
theorem imageOf_change (hφ : Admissible δ B φ) (hψ : Admissible δ B ψ) (few : 2 * B.card ≤ m) (sub : M x ⊆ B) :
    ∃ π ∈ chainsIn p (K B), ∂₁ (φ + π - ψ) = 0 ∧ imageOf δ x φ = imageOf δ (T (φ + π - ψ) • x) ψ := by
  obtain ⟨π, inside, cycle⟩ := hφ.compare hψ few
  exact ⟨π, inside, cycle, by rw [← imageOf_cycle cycle, add_sub_cancel, imageOf_move sub inside]⟩

/-- The image of an element is an element of the image, if the twist need not move. -/
theorem imageOf_mem (h : Admissible δ (M y ∪ M x) ψ) (mem : y ∈ x.elems) : imageOf δ y ψ ∈ (imageOf δ x ψ).elems :=
  mem_imageOf.2 ⟨y, mem, 0, zero_mem _, by simpa using h⟩

end
end Choiceless
