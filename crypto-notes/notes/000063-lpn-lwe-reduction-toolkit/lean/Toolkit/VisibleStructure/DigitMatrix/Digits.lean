import Mathlib
/-! A residue modulo `β ^ ℓ` is the same thing as its `ℓ` digits in base `β`. -/
namespace Toolkit.DigitMatrix
variable {q β ℓ : ℕ} [NeZero q] [NeZero β]

variable (β ℓ) in
/-- The `ℓ` lowest digits of a residue, in base `β`. -/
def digits (a : ZMod q) (i : Fin ℓ) : Fin β := ⟨a.val / β ^ i.val % β, Nat.mod_lt _ (NeZero.pos β)⟩

/-- The digits add up to the residue. -/
theorem sum_digits (hq : q = β ^ ℓ) (a : ZMod q) : ∑ i, ((digits β ℓ a i : ℕ) : ZMod q) * (β : ZMod q) ^ i.val = a := by
  have inNat : ∑ i, (digits β ℓ a i : ℕ) * β ^ i.val = a.val :=
    congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply ⟨a.val, (ZMod.val_lt a).trans_eq hq⟩)
  simpa using congrArg (Nat.cast : ℕ → ZMod q) inNat

theorem digits_bijective (hq : q = β ^ ℓ) : Function.Bijective (digits β ℓ : ZMod q → Fin ℓ → Fin β) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b same => ?_, by rw [ZMod.card, hq]; simp⟩
  rw [← sum_digits hq a, same, sum_digits hq b]

variable (β ℓ) in
/-- The digits of all the entries of a row, one entry after another. -/
def rowDigits {n : ℕ} (a : Fin n → ZMod q) (k : Fin (n * ℓ)) : Fin β :=
  digits β ℓ (a (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

theorem rowDigits_bijective {n : ℕ} (hq : q = β ^ ℓ) : Function.Bijective (rowDigits β ℓ : (Fin n → ZMod q) → _) := by
  refine ⟨fun a b same => funext fun j => (digits_bijective hq).1 (funext fun i => ?_), fun v => ?_⟩
  · simpa only [rowDigits, Equiv.symm_apply_apply] using congrFun same (finProdFinEquiv (j, i))
  · choose a ha using fun j : Fin n => (digits_bijective hq).2 fun i => v (finProdFinEquiv (j, i))
    exact ⟨a, funext fun k => by simp only [rowDigits, ha, Prod.mk.eta, Equiv.apply_symm_apply]⟩

end Toolkit.DigitMatrix
