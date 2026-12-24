import TriangleKeys.Protocol.Ideal
import TriangleKeys.Reduction.Masking

/-!
# A simulated transcript (Theorem 8.9, Step 1)

The reduction plays both parties. As Alice it lists values that it knows, with `θ` among them, and as Bob it points to `θ`.
The common index of this conversation is the index of the solution, although the reduction cannot name it. So when Eve
guesses the key, she guesses a parity of that index.

The paper renames the indices after masking, by shifting the selected bits. Here all positions are shifted beforehand.
-/

noncomputable section
namespace TriangleKeys
open Complexity

/-- Swapping a uniform index into the place `π` does not change the distribution of a party's indices. -/
theorem distinctIndices_swap {ℓ : ℕ} (π : Place ℓ) :
    (((distinctIndices ℓ).prod (unif (Str ℓ))).map fun s => Equiv.swap (s.1 π) s.2 ∘ s.1) = distinctIndices ℓ := by
  let exchange (s : (Place ℓ → Str ℓ) × Str ℓ) := (Equiv.swap (s.1 π) s.2 ∘ s.1, s.1 π)
  have twice : Function.Involutive exchange := fun s => by simp [exchange, Equiv.swap_comm s.2, Function.comp_def]
  have mass (σ : Equiv.Perm (Str ℓ)) (s) : (distinctIndices ℓ).mass (σ ∘ s) = (distinctIndices ℓ).mass s := by
    rw [← Law.mass_map_of_injective _ σ.injective.comp_left s, distinctIndices_map_perm]
  have invariant := Law.eq_map_of_mass_equiv twice.toPerm (μ := (distinctIndices ℓ).prod (unif _))
    (ν := (distinctIndices ℓ).prod (unif _)) fun s => by simp [exchange, Law.mass_prod, mass, mass_unif]
  exact (congrArg (Law.map · Prod.fst) invariant).symm.trans (Law.prod_map_fst ..)

namespace Layout
variable {P : Pattern} (Λ : Layout P)

/-! ## Renaming -/

/-- Add `y` to all positions. This adds `d = Λ.index y` to all indices. -/
def rename (e : Λ.Input F2) (y : ∀ p, Λ.Position p) : Λ.Input F2 := fun f v => e f fun p => ((v p).1, (v p).2 + y p)

theorem OnlySolution.rename {Λ : Layout P} {e : Λ.Input F2} {b x} (only : Λ.OnlySolution e b x) (y : ∀ p, Λ.Position p) :
    Λ.OnlySolution (Λ.rename e y) b (x + y) := fun v =>
  (only fun p => ((v p).1, (v p).2 + y p)).trans <| forall_congr' fun p => by
    rw [Prod.ext_iff, Prod.ext_iff, ← add_left_inj (y p), add_add_cancel_right]
    rfl

theorem law_index : law Λ.index = unif (Str Λ.indexBits) :=
  law_of_surjective (.mk' Λ.index fun _ _ => rfl) fun d =>
    ⟨fun p t => Function.extend Λ.selected d 0 ⟨p, t⟩, funext (Λ.selected_injective.extend_apply d 0)⟩

/-! ## One pass -/

/-- The conversation about the blocks `b`. The list has `θ` at the place `π`, and elements `θ + λ_i` elsewhere. -/
def conversation (e : Λ.Input F2) (disguise : Λ.Disguise) (indices : Place Λ.indexBits → Str Λ.indexBits)
    (π : Place Λ.indexBits) (r : Str Λ.indexBits) (b : ∀ p, Λ.Block p) : Transcript (∀ f, Λ.Table f) Λ.indexBits :=
  let (_, θ, scalar) := disguise
  ((Λ.hide e disguise b, fun j => if j = π then θ else θ + scalar (indices j)), some (π, r))

/-- The random choices of a pass: a place, a sequence of indices, a renaming and a disguise. -/
abbrev Choices : Type := Place Λ.indexBits × (Place Λ.indexBits → Str Λ.indexBits) × (∀ p, Λ.Position p) × Λ.Disguise

def choices : Law Λ.Choices := (unif _).prod ((distinctIndices _).prod ((unif _).prod (unif _)))

/-- A *pass* disguises the input once, and runs Eve on the conversation about each tuple of blocks. For the blocks of the
solution, the result is a guess at the inner product of `r` with the solution's index. -/
def pass (eve : Transcript (∀ f, Λ.Table f) Λ.indexBits → Law F2) (e : Λ.Input F2) (r : Str Λ.indexBits) :
    Law ((∀ p, Λ.Block p) → F2) := do
  let (π, indices, y, disguise) ← Λ.choices
  let answers ← Law.pi fun b => eve (Λ.conversation (Λ.rename e y) disguise indices π r b)
  return fun b => answers b + r ⬝ᵥ Λ.index y

/-- What Eve sees in a pass for the blocks `b`, together with the bit that we want her to guess about the positions `x`. -/
def simulatedSession (e : Λ.Input F2) (b : ∀ p, Λ.Block p) (x : ∀ p, Λ.Position p) :
    Law (Transcript (∀ f, Λ.Table f) Λ.indexBits × F2) := do
  let r ← unif (Str Λ.indexBits)
  let (π, indices, y, disguise) ← Λ.choices
  return (Λ.conversation (Λ.rename e y) disguise indices π r b, r ⬝ᵥ Λ.index (x + y))

/-- An ideal transcript and its key, when only the instance remains to be drawn. -/
private def idealGiven (r : Str Λ.indexBits) (π : Place Λ.indexBits) (indices : Place Λ.indexBits → Str Λ.indexBits) :
    Law (Transcript (∀ f, Λ.Table f) Λ.indexBits × F2) :=
  law fun I => (((I, fun j => value Λ.sum I (indices j)), some (π, r)), r ⬝ᵥ indices π)

private theorem idealSession_eq : idealSession Λ.sum =
    (unif _).bind fun r => (unif _).bind fun π => (distinctIndices Λ.indexBits).bind (Λ.idealGiven r π) := by
  refine Law.ext' fun φ => ?_
  rw [idealSession, Law.ex_map, Law.ex_prod', Law.ex_prod', ← unif_prod_unif (Ξ := Place _), Law.ex_prod']
  rfl

variable {Λ} {e : Λ.Input F2} {b : ∀ p, Λ.Block p} {x : ∀ p, Λ.Position p}

/-- If the indices avoid that of the solution, the conversation is an ideal one with that index at the place `π`. -/
private theorem OnlySolution.law_conversation (only : Λ.OnlySolution e b x) (r π) {indices : Place Λ.indexBits → _}
    (distinct : Function.Injective indices) (avoid : ∀ j, indices j ≠ Λ.index x) :
    (law fun disguise => (Λ.conversation e disguise indices π r b, r ⬝ᵥ Λ.index x)) =
      Λ.idealGiven r π (Equiv.swap (indices π) (Λ.index x) ∘ indices) := by
  rw [idealGiven, ← law_comp only.law_hide]
  refine law_congr fun (U, θ, scalar) => ?_
  have list (j) : value Λ.sum (Λ.hide e (U, θ, scalar) b) (Equiv.swap (indices π) (Λ.index x) (indices j)) =
      if j = π then θ else θ + scalar (indices j) := by
    rw [only.value_hide]
    by_cases same : j = π
    · simp [same]
    · rw [Equiv.swap_apply_of_ne_of_ne (distinct.ne same) (avoid j), ite_eq_right (avoid j).symm, ite_eq_right same]
  simp only [conversation, Function.comp_apply, list, Equiv.swap_apply_left]

/-- The indices meet that of the solution with probability at most `m / L`. -/
theorem OnlySolution.close_idealSession (only : Λ.OnlySolution e b x) (large : 4 ≤ Λ.indexBits) :
    Close (listLength Λ.indexBits / 2 ^ Λ.indexBits) (Λ.simulatedSession e b x) (idealSession Λ.sum) := by
  simp only [idealSession_eq, simulatedSession, choices, Law.bind_eq, Law.prod_bind]
  refine Close.bind _ fun r => Close.bind _ fun π => ?_
  let draws := (distinctIndices Λ.indexBits).prod (unif (∀ p, Λ.Position p))
  have ideal : (distinctIndices Λ.indexBits).bind (Λ.idealGiven r π) =
      draws.bind fun s => Λ.idealGiven r π (Equiv.swap (s.1 π) (Λ.index (x + s.2)) ∘ s.1) := by
    rw [← distinctIndices_swap π, ← Λ.law_index, ← law_comp (law_add_left x)]
    rfl
  rw [ideal]
  refine (Close.of_bad draws (bad := fun s => Function.Injective s.1 → ∃ j, s.1 j = Λ.index (x + s.2)) fun s good =>
    (only.rename s.2).law_conversation r π (Classical.not_imp.1 good).1 (not_exists.1 (Classical.not_imp.1 good).2)).mono ?_
  rw [Law.pr_prod']
  refine Law.ex_le_const _ fun y => ?_
  have each (j) : ((distinctIndices Λ.indexBits).pr fun s => s j = Λ.index (x + y)) = 1 / 2 ^ Λ.indexBits := by
    simpa [pr_unif_eq] using congrArg (Law.pr · (· = Λ.index (x + y))) (distinctIndices_map_apply j)
  calc _ ≤ (distinctIndices Λ.indexBits).pr fun s => ∃ j, s j = Λ.index (x + y) :=
        Law.pr_mono_support _ fun s mem bad => bad (injective_of_mem_distinctIndices large mem)
    _ ≤ _ := Law.pr_exists_le ..
    _ = _ := by simp [each, div_eq_mul_inv]

/-- **Step 1.** A pass guesses the parities of the solution's index about as well as Eve guesses the key. -/
theorem OnlySolution.pass_guesses (only : Λ.OnlySolution e b x) (large : 4 ≤ Λ.indexBits) (eve) :
    |((unif (Str Λ.indexBits)).ex fun r => (Λ.pass eve e r).pr fun guesses => guesses b = r ⬝ᵥ Λ.index x) - 1 / 2 -
      Λ.protocol.advantage eve| ≤ listLength Λ.indexBits / 2 ^ Λ.indexBits + slack Λ.indexBits := by
  have close := (only.close_idealSession large).trans (TriangleKeys.close_idealSession Λ.sum large).symm
  have success : ((unif (Str Λ.indexBits)).ex fun r => (Λ.pass eve e r).pr fun guesses => guesses b = r ⬝ᵥ Λ.index x) =
      (Λ.simulatedSession e b x).ex fun s => (eve s.1).pr (· = s.2) := by
    have right (a r y) : a + r ⬝ᵥ Λ.index y = r ⬝ᵥ Λ.index x ↔ a = r ⬝ᵥ Λ.index (x + y) := by
      rw [← add_left_inj (r ⬝ᵥ Λ.index y), add_add_cancel_right, ← dotProduct_add]
      rfl
    simp only [pass, simulatedSession, Law.bind_eq, Law.pure_eq, Law.bind_pure_comp, Law.pr_bind, Law.pr_map, Law.ex_bind,
      Law.ex_map, right, fun μ (key : F2) => Law.pr_pi_apply (A := fun _ => F2) μ b (· = key)]
  rw [success, Protocol.advantage, sub_sub_sub_cancel_right]
  exact close.abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..

end Layout
end TriangleKeys
