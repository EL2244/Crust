import ShallowCiphers.Definitions
import Shared.Complexity.Bits.Renaming
import Shared.Complexity.Bits.Strings
import Shared.Complexity.Math.Log2
import Shared.Cryptography.Pseudorandom.Basic
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Triangular

/-! # Small facts about sizes and probabilities

Rates of growth are compared by the library's tactic `growth`, which proves inequalities "for all large n". A *projection*
(`IsProj`) is a map whose output bits are input bits or constants. It costs neither gates nor depth. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

theorem expSize_pos (s : ℝ) (n : ℕ) : 0 < expSize s n := Nat.two_pow_pos _

theorem expSize_mono {s s' : ℝ} {n : ℕ} (pos : 1 ≤ n) (le : s ≤ s') : expSize s n ≤ expSize s' n :=
  Nat.pow_le_pow_right two_pos (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) le))

theorem expSize_mono_length {s : ℝ} {n n' : ℕ} (nonneg : 0 ≤ s) (le : n ≤ n') : expSize s n ≤ expSize s n' := by
  unfold expSize
  gcongr

theorem tendsto_log2 : Tendsto Nat.log2 atTop atTop := by growth

/-- A formula of logarithmic depth has polynomially many leaves. -/
theorem two_pow_mul_log2_le {n : ℕ} (pos : n ≠ 0) (c : ℕ) : 2 ^ (c * n.log2) ≤ n ^ c := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.log2_self_le pos) c

theorem DecidedInSize.mono {α : Type} [Bits α] {P : α → Prop} {Z Z' : ℕ} (h : DecidedInSize P Z) (le : Z ≤ Z') :
    DecidedInSize P Z' :=
  let ⟨A, size, decides⟩ := h
  ⟨A, size.mono le, decides⟩

theorem CanLookRandom.mono {μ Z Z' : ℕ} {ε ε' : ℝ} {P P' : Table μ → Prop} (h : CanLookRandom μ P Z ε)
    (weaker : ∀ f, P f → P' f) (size : Z' ≤ Z) (advantage : ε ≤ ε') : CanLookRandom μ P' Z' ε' :=
  let ⟨D, sure, secure⟩ := h
  ⟨D, fun f drawn => weaker f (sure f drawn), Indist.mono secure size advantage⟩

/-- Few things have a short description. -/
theorem pr_described_le {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Y) :
    ((unif Y).pr fun y => ∃ x, y = f x) ≤ Fintype.card X / Fintype.card Y :=
  ((unif Y).pr_exists_le_card_mul_const fun x => (pr_unif_eq (f x)).le).trans_eq (mul_one_div ..)

end ShallowCiphers
