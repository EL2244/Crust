import BeyondAlekhnovich.Conventions.Sums

/-!
# Pads (Section 10)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {κ κ' V W : Type} [Fintype κ] [Fintype κ'] [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]

/-- A list `G`, a secret `ψ` and noise `E`. -/
abbrev PadData (κ V : Type) : Type := (κ → V) × (κ → F2) × V

namespace PadData

/-- What is seen of a pad: `G` and `G(ψ) + E`. -/
def view (x : PadData κ V) : (κ → V) × V := (x.1, combine x.1 x.2.1 + x.2.2)

/-- The sum of two pads. -/
def join (x : PadData κ V) (y : PadData κ' V) : PadData (κ ⊕ κ') V :=
  (Sum.elim x.1 y.1, Sum.elim x.2.1 y.2.1, x.2.2 + y.2.2)

theorem view_join (x : PadData κ V) (y : PadData κ' V) :
    view (join x y) = (Sum.elim (view x).1 (view y).1, (view x).2 + (view y).2) := by
  simp only [view, join, combine, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [add_add_add_comm]

/-- The image of a pad under a linear map. -/
def image (Λ : V →ₗ[F2] W) (x : PadData κ V) : PadData κ W := (fun i => Λ (x.1 i), x.2.1, Λ x.2.2)

theorem view_image (Λ : V →ₗ[F2] W) (x : PadData κ V) : view (image Λ x) = (fun i => Λ ((view x).1 i), Λ (view x).2) := by
  simp [view, image, combine]

variable (κ V) in
/-- A list and its secret can be padded with zeros. -/
theorem exists_padding {k : ℕ} (h : Fintype.card κ ≤ k) :
    ∃ p : ((κ → V) →ₗ[F2] Fin k → V) × ((κ → F2) → Str k), ∀ G ψ, combine (p.1 G) (p.2 ψ) = combine G ψ := by
  obtain ⟨f⟩ : Nonempty (κ ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨(F2.linearMap (Function.ExtendByZero.hom V f), fun ψ => Function.extend f ψ 0), fun G ψ =>
    (Fintype.sum_of_injective f f.injective _ _ (fun j new => ?_) fun i => ?_).symm⟩
  · simp [Function.extend_apply' _ _ _ new]
  · simp [f.injective.extend_apply]

end PadData

end

/-- There is an **input pad** with a secret of `k` bits whose noise has the law `noise`: a joint law of a list `G`, a
secret `ψ` and noise `E` such that `G(ψ) + E` is pseudorandom given `G`. -/
def HasPad {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)]
    (k : ℕ → ℕ) (noise : ∀ n, Law (V n)) : Prop :=
  ∃ pad : ∀ n, Law (PadData (Fin (k n)) (V n)), (∀ n, (pad n).map (·.2.2) = noise n) ∧
    LooksUniformGiven fun n => (pad n).map fun x => (x.1, combine x.1 x.2.1 + x.2.2)

end BeyondAlekhnovich
