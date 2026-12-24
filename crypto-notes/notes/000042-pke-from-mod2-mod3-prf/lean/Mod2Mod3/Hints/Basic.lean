import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses

/-! # Circular security

As in the paper, circular security means that the hint problem is hard. `Generic.HintIsHard y L`, from the project for Three
XORs, says that no circuit of size 2^L solves it with 2^y hidden bits (Definition 10.1(b)). -/

namespace Mod2Mod3
open Pke Filter Pke.WeakPrfs.Lin ThreeXors.Bridge

/-- For all large y, the hint problem with 2^y hidden bits needs circuits of size 2^(y^γ). -/
def CircularSecurity (γ : ℝ) : Prop := ∀ᶠ y : ℕ in atTop, Generic.HintIsHard y ⌊(y : ℝ) ^ γ⌋₊

variable {γ γ' : ℝ}

/-- The same in terms of `HintHardAt`, the equivalent notion that the proofs of Three XORs work with. -/
theorem CircularSecurity.hintHardAt (h : CircularSecurity γ) :
    ∀ᶠ y : ℕ in atTop, ∀ L : ℕ, L ≤ (y : ℝ) ^ γ → HintHardAt y L :=
  Eventually.mono h fun _ hard _ le => HintHardAt.mono (fun solved => hard (hintSolved solved)) (Nat.le_floor le)

theorem CircularSecurity.mono (h : CircularSecurity γ) (le : γ' ≤ γ) : CircularSecurity γ' := by
  filter_upwards [h.hintHardAt, eventually_ge_atTop 1] with y hard one solved
  exact hard _ ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) le))
    (LongLabels.hintSolved_back' solved)

end Mod2Mod3
