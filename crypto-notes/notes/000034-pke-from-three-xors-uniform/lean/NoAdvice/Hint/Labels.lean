import NoAdvice.Method.XorLemma
import Foundations.Prob.Plant

/-! # Puzzles

A puzzle has a public string ρ and hidden bits c. It shows two labels for each hidden bit v. The label that `c v`
selects is a known function `φ (ρ, c) v`, and the other differs from it by a uniform string. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke

variable {I J R Ω : Type}

/-- The selected labels are G, and the others are G + D. -/
def labels (G : I → J → F2) (c : I → F2) (D : I → J → F2) : I → F2 → J → F2 := fun v b t => G v t + (b + c v) * D v t

/-- What the puzzle with the coins ω shows. -/
def puzzle (φ : R × (I → F2) → I → J → F2) (draw : Ω → R × (I → F2)) (ω : Ω × (I → J → F2)) : R × (I → F2 → J → F2) :=
  ((draw ω.1).1, labels (φ (draw ω.1)) (draw ω.1).2 ω.2)

theorem labels_eq_ite (G : I → J → F2) (c : I → F2) (D : I → J → F2) :
    labels G c D = fun v b => if b = c v then G v else G v + D v := by
  funext v b t
  by_cases h : b = c v
  · simp [labels, h, CharTwo.add_self_eq_zero]
  · simp [labels, h, (by decide : ∀ b c : F2, b ≠ c → b + c = 1) _ _ h]

@[simp] theorem labels_selected (G : I → J → F2) (c : I → F2) (D : I → J → F2) (v : I) :
    labels G c D v (c v) = G v := by
  simp [labels_eq_ite]

variable [Finite I] [Finite J]

/-- This is the hint problem of Three XORs. -/
theorem law_plant_eq_labels (G : I → J → F2) (c : I → F2) : law (plant₂ G c) = law (labels G c) := by
  refine Eq.trans (law_congr fun Z => ?_) (law_comp (law_pi_unif fun v =>
    (law_comp (law_apply (K := fun _ : F2 => J → F2) (c v + 1)) fun z => -G v + z).trans (law_add_left _)) _)
  rw [labels_eq_ite]
  funext v b
  by_cases h : b = c v
  · simp [plant₂, h]
  · simp only [plant₂, h, ite_false, add_neg_cancel_left, ← (by decide : ∀ b c : F2, b ≠ c → b = c + 1) _ _ h]

/-- Two independent uniform families, sorted by any bits, are uniform. -/
theorem law_sorted {X : Type} [Finite X] [Nonempty X] (c : I → F2) :
    (law fun (p : (I → X) × (I → X)) v (b : F2) => if b = c v then p.1 v else p.2 v) = unif (I → F2 → X) := by
  have other : ∀ b c : F2, ¬b = c ↔ b = c + 1 := by decide
  refine law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun Y => (fun v => Y v (c v), fun v => Y v (c v + 1)),
    fun p => by simp, fun Y => funext₂ fun v b => ?_⟩)
  dsimp only
  split_ifs with h
  exacts [h ▸ rfl, (other _ _).1 h ▸ rfl]

/-- If the selected labels are uniform too, the labels say nothing. -/
theorem law_labels (c : I → F2) : (law fun p : (I → J → F2) × (I → J → F2) => labels p.1 c p.2) = unif _ := by
  simp only [labels_eq_ite]
  exact (law_comp_snd (fun G : I → J → F2 => law_add_left G) fun p v (b : F2) => if b = c v then p.1 v else p.2 v).trans
    (law_sorted c)

end NoAdvice
