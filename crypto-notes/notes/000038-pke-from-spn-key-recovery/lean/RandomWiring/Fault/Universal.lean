import RandomWiring.Trees

/-!
# A universal formula (Steps 1 and 3 of Proposition 11.5)

One formula of depth `O(e)` evaluates any function of depth `e`, given a description of the function and its input. The
length of the description does not matter, so we let it contain every bit that depends only on the function.
-/

noncomputable section
namespace RandomWiring
open Complexity

/-- An element of `Z`, written out so that every Boolean function of it is one of its bits. -/
structure Description (Z : Type) where
  val : Z

variable {F Z X : Type} [Words F] [Finite Z] [Bits X]

instance : Bits (Description Z) := ⟨Z → F2, fun f z => f z.val⟩

/-- A family of functions of depth `e` on at most `2 ^ k` bits is evaluated by one formula of depth `O(k + e)`. -/
theorem hasDepth_universal {k : ℕ} (short : len X ≤ 2 ^ k) (e : ℕ) (ψ : Z → X → F2) (depth : ∀ z, HasDepth e (ψ z)) :
    HasDepth (k + 2 + 4 * e) fun w : Description Z × X => ψ w.1.val w.2 := by
  have known {d : ℕ} (f : Z → F2) : HasDepth d fun w : Description Z × X => f w.1.val :=
    HasDepth.bit (X := Description Z × X) (Sum.inl f)
  induction e generalizing ψ with
  | zero =>
    -- A variable or a constant is an affine form with known coefficients.
    have affine (z) : ∃ (c : F2) (weight : Idx X → F2), ∀ x, ψ z x = c + ∑ i, weight i * bit i x := by
      classical
      obtain ⟨i, variable_eq⟩ | ⟨c, constant_eq⟩ := (depth z).mem_inputs
      · exact ⟨0, fun i' => if i' = i then 1 else 0, fun x => by simp [← variable_eq]⟩
      · exact ⟨c, fun _ => 0, fun x => by simp [← constant_eq]⟩
    choose c weight affine using affine
    have sum : HasDepth (1 + k) fun w : Description Z × X => ∑ i, weight w.1.val i * bit i w.2 :=
      HasDepth.sum _ (fun i _ => (known (weight · i)).mul (HasDepth.bit (X := Description Z × X) (Sum.inr i)))
        (by rwa [Finset.card_univ, card_idx])
    exact (((known c).add sum).congr fun w => affine ..).mono (by omega)
  | succ e ih =>
    -- A gate is a polynomial in its two inputs with known coefficients.
    choose op f g hf hg gate using fun z => (depth z).eq_gate
    have polynomial (z) : ∃ c₀ c₁ c₂ c₃, ∀ x y, op z x y = c₀ + c₁ * x + (c₂ + c₃ * x) * y :=
      ⟨op z 0 0, op z 0 0 + op z 1 0, op z 0 0 + op z 0 1, op z 0 0 + op z 0 1 + (op z 1 0 + op z 1 1), fun x y => by
        rw [F2.apply_eq (op z x) y, F2.apply_eq (fun x => op z x 0 + op z x 1) x, F2.apply_eq (op z · 0) x]⟩
    choose c₀ c₁ c₂ c₃ polynomial using polynomial
    have left (c c' : Z → F2) := (known c).add ((known c').mul (ih f hf))
    have product := (left c₂ c₃).mul ((ih g hg).mono (by omega))
    exact (((left c₀ c₁).mono (Nat.le_succ _)).add product).congr fun w => by rw [gate]; exact polynomial ..

/-- A word that depends only on a sum of two bits is a function of the first half of the input plus a function of the
second. -/
theorem OnTwoBits.split {Y : Type} [Bits Y] {σ : Y × X → F} (twoBits : OnTwoBits σ) (y y₀ : Y) (x x₀ : X) :
    σ (y, x) = σ (y₀, x) + σ (y, x₀) + σ (y₀, x₀) := by
  obtain ⟨f, hf, g, hg, determined⟩ := twoBits
  obtain ⟨φ, rfl⟩ := (Function.factorsThrough_iff σ).1 determined
  have input {f : Y × X → F2} (hf : f ∈ inputs (Y × X)) : f (y, x) = f (y₀, x) + f (y, x₀) + f (y₀, x₀) := by
    rcases hf with ⟨i | i, rfl⟩ | ⟨c, rfl⟩
    · exact (LinearBits.add_add_cancel_middle (bit i y₀) (bit i y)).symm
    · exact (CharTwo.add_cancel_right (bit i x) (bit i x₀)).symm
    · exact (CharTwo.add_cancel_right c c).symm
  simp only [Function.comp_apply, ← apply_add_add]
  exact congrArg φ (by rw [input hf, input hg]; ring)

end RandomWiring
