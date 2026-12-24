import EKEM.Definitions.Scheme

/-! # The parameters, and subspaces written as spans

The parameters are opaque, so that Lean never expands a sum over 12 628 positions. These lemmas give their values. -/

noncomputable section
namespace EKEM

theorem w_eq : w = 1600 := w_def
theorem half_eq : half = 6314 := half_def
theorem κ_eq : κ = 99 := κ_def
theorem G_eq : G = 3200 := by rw [G, w_eq]
theorem n_eq : n = 12628 := by rw [n, half_eq]
theorem R_eq : R = 9514 := by rw [R, half_eq, w_eq]

theorem card_F : Fintype.card F = 37 := ZMod.card 37

/-! ## Solutions -/

section Solution
variable {α : Type} {P : α → Prop} {a : α}

theorem solution_eq_none : solution P = none ↔ ∀ a, ¬ P a := by simp [solution]

theorem solution_spec (h : solution P = some a) : P a := by
  unfold solution at h
  split_ifs at h with hP
  exact Option.some.inj h ▸ hP.choose_spec

theorem solution_eq_some (ha : P a) (unique : ∀ b, P b → b = a) : solution P = some a := by
  cases h : solution P with
  | none => exact absurd ha (solution_eq_none.1 h a)
  | some b => rw [unique b (solution_spec h)]

end Solution

/-! ## Spans and images -/

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The span of a subspace is that subspace. -/
theorem mem_span_of_closed {S : Set V} (zero : 0 ∈ S) (add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (smul : ∀ c : F, ∀ x ∈ S, c • x ∈ S) {v : V} : v ∈ Submodule.span F S ↔ v ∈ S := by
  let C : Submodule F V :=
    { carrier := S, zero_mem' := zero, add_mem' := fun hx hy => add _ hx _ hy, smul_mem' := smul }
  exact SetLike.ext_iff.1 (Submodule.span_eq C) v

theorem image_eq_map (f : V →ₗ[F] W) (C : Submodule F V) : image f C = C.map f :=
  Submodule.span_eq (C.map f)

theorem mem_image {f : V → W} (hf : IsLinearMap F f) {C : Submodule F V} {y : W} : y ∈ image f C ↔ ∃ x ∈ C, f x = y :=
  SetLike.ext_iff.1 (image_eq_map (hf.mk' f) C) y

end EKEM
