import AffineExtractors.Time

/-!
# The field of candidates

The field `𝕂` with `2 ^ χ` elements and a generator `θ` of its multiplicative group are found by exhaustive search, in
time polynomial in `2 ^ χ`.
-/

noncomputable section

namespace AffineExtractors

open Complexity

theorem exists_smallFields : ∃ (𝕂 : ∀ χ, BinaryField (max χ 1)) (θ : ∀ χ, 𝕂 χ),
    (∀ χ, ∀ i < 2 ^ χ - 1, ∀ j < 2 ^ χ - 1, θ χ ^ i = θ χ ^ j → i = j) ∧
      PField (fun χ : ℕ => enc (2 ^ χ)) (fun χ => 𝕂 χ) ∧ PTime (fun χ : ℕ => enc (2 ^ χ)) θ := by
  have size : PTime (fun χ : ℕ => enc (2 ^ χ)) fun χ => 2 ^ χ := PTree.self
  generalize (fun χ : ℕ => enc (2 ^ χ)) = e at size
  have hχ : PTime e fun χ => χ := ((PTime.const 2).log size).congr fun χ => (Nat.log_pow one_lt_two χ).symm
  have small : PBound e fun χ => Fintype.card 𝔽₂ ^ max χ 1 :=
    (show PTime e fun χ => 2 ^ χ * 2 by ptime).pbound.of_le fun χ =>
      Nat.pow_le_pow_right two_pos (show max χ 1 ≤ χ + 1 by omega)
  obtain ⟨F⟩ := ComputedExtension.of_small (e := e) (K := fun _ => 𝔽₂) (n := fun χ => max χ 1)
    (by polytime) (by polytime) (by polytime) (by omega) small
  obtain ⟨𝕂, arithmetic⟩ := exists_binaryField F
  have listed : Listed e fun χ => 𝕂 χ := .of_surjective (f := fun χ => (𝕂 χ).ofBits)
    (.pi (by polytime) (by polytime) (small.of_le fun _ => by simp))
    (PTime.var.congr (g := fun p : Σ χ, BitString (max χ 1) => (𝕂 p.1).ofBits.symm ((𝕂 p.1).ofBits p.2)) (by simp))
    fun χ => (𝕂 χ).ofBits.surjective
  have := arithmetic.mul
  obtain ⟨θ, time, order⟩ := PDec.exists_ptime
    (p := fun χ (θ : 𝕂 χ) => ∀ i < 2 ^ χ - 1, ∀ j < 2 ^ χ - 1, θ ^ i = θ ^ j → i = j)
    listed (by polytime) fun χ => by
      obtain ⟨θ, primitive, -⟩ := FiniteField.exists_generator (𝕂 χ)
      have : 2 ^ χ ≤ Fintype.card (𝕂 χ) := (𝕂 χ).card_eq ▸ Nat.pow_le_pow_right two_pos (le_max_left χ 1)
      exact ⟨θ, fun i hi j hj => primitive.pow_inj (by omega) (by omega)⟩
  exact ⟨𝕂, θ, order, arithmetic, time⟩

/-- The field with `2 ^ χ` elements, for `χ ≥ 1`. -/
def smallField : ∀ χ, BinaryField (max χ 1) := exists_smallFields.choose

/-- A generator of its multiplicative group. -/
def generator : ∀ χ, smallField χ := exists_smallFields.choose_spec.choose

theorem generator_pow_inj {χ i j : ℕ} (hi : i + 1 < 2 ^ χ) (hj : j + 1 < 2 ^ χ) :
    generator χ ^ i = generator χ ^ j → i = j :=
  exists_smallFields.choose_spec.choose_spec.1 χ i (by omega) j (by omega)

variable {α : Type*} {e : α → Tree} {χ : α → ℕ}

theorem pfield_smallField (size : PTime e fun a => 2 ^ χ a) : PField e fun a => smallField (χ a) :=
  exists_smallFields.choose_spec.choose_spec.2.1.pull χ size

theorem ptime_generator (size : PTime e fun a => 2 ^ χ a) : PTime e fun a => generator (χ a) :=
  exists_smallFields.choose_spec.choose_spec.2.2.pull χ size

end AffineExtractors
