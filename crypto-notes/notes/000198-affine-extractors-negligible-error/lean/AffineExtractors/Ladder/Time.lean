import AffineExtractors.Ladder.FormulaTime
import AffineExtractors.Ladder.Rung

/-!
# Every rung is explicit

The conjugates are found by repeated squaring, and the pattern is a formula of polynomial size in them. The time is
polynomial in the length of the input and in `m`, `T` and `R`, and includes the construction of the field.
-/

namespace AffineExtractors

open Complexity

variable {α : Type*} {e : α → Tree} {l m n T R : α → ℕ}

theorem ptime_P {𝕃 : α → Type} [∀ a, Coded (𝕃 a)] [∀ a, Field (𝕃 a)] {x : ∀ a, 𝕃 a} (field : PField e 𝕃)
    (hn : PTime e n) (hT : PTime e T) (hR : PTime e R) (hx : PTime e x) :
    PTime e fun a => P (n a) (T a) (R a) (x a) := by
  have ⟨add, mul, _, _⟩ := field
  have conjugates : PTime (ext e fun _ => ℕ) fun p => x p.1 ^ 2 ^ p.2 :=
    .recurrence (σ := fun p i => x p.1 ^ 2 ^ i) (f := fun _ _ y => y * y) (add.bounded.pull _ ptree_ext)
      (fun _ _ _ => by rw [pow_succ, pow_mul, sq]) .var (by simp only [pow_zero, pow_one]; polytime) (by polytime)
  have pattern {y : ∀ a, ℕ → 𝕃 a} (hy : PTime (ext e fun _ => ℕ) fun p => y p.1 p.2) :
      PTime e fun a => Φ (T a) (R a) (n a / (R a + 12)) (y a) :=
    .mul mul (by polytime) (ptime_Ψ add mul hR (by unfold alternatives; polytime))
  exact pattern conjugates

@[ptime] theorem ptime_rung {y : ∀ a, BitString (l a)} (hm : PTime e m) (hT : PTime e T) (hR : PTime e R)
    (hy : PTime e y) : PTime e fun a => rung (m a) (T a) (R a) (y a) := by
  have hl := PTime.of_listed_fin hy.listed
  -- An element of the field is written as its bits, so passing between the two costs nothing.
  have element : PTime e fun a => (primeField (l a)).ofBits (resize _ (y a)) :=
    (ptime_resize (ptime_nextPrime hl) hy).congr fun a => (primeField (l a)).ofBits.symm_apply_apply _
  exact ptime_resize hm (ptime_P (pfield_primeField hl) (ptime_nextPrime hl) hT hR element)

end AffineExtractors
