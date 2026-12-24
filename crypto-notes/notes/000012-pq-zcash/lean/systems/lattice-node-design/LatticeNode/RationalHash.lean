import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Rat.Denumerable
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import LatticeNode.Evidence
/-! An injective hash over the rationals, for the example of FreeSighash.lean. -/
namespace LatticeNode
open Polynomial
deriving instance Countable for Tag
theorem exH : ∃ h : Tag × List ℚ → ℕ, Function.Injective h := Countable.exists_injective_nat _
noncomputable def h (t : Tag) (l : List ℚ) : ℚ := (exH.choose (t, l) : ℚ) + 1
theorem h_inj {t l t' l'} (e : h t l = h t' l') : t = t' ∧ l = l' := by
  have : exH.choose (t, l) = exH.choose (t', l') := by unfold h at e; exact_mod_cast add_right_cancel e
  exact Prod.mk.inj (exH.choose_spec this)
theorem h_ne (t l) : h t l ≠ 0 := by unfold h; positivity
end LatticeNode
