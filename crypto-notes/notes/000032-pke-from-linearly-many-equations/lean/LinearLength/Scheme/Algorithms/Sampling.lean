import LinearLength.Definitions
import Shared.Cryptography.Approximate.Permutations

/-!
# Drawing coefficients and noise with fair coins

A uniform nonzero coefficient, or a coin with a rational bias, is a function of one roll of a fixed die. Fair coins
imitate such a die to any precision.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Finset

variable {α : Type} {e : α → Tree}

/-- A fixed die can be rolled to any precision. -/
theorem papprox_die {Ω X : Type} [Finite Ω] [Nonempty Ω] [Coded X] (face : Ω → X) : PApprox e fun _ => law face := by
  obtain ⟨_ | k, ⟨number⟩⟩ := Finite.exists_equiv_fin Ω
  · exact (number (Classical.arbitrary Ω)).elim0
  · refine (PApprox.law (f := fun _ => face ∘ number.symm) (.fin (.const k)) (.of_finite _)).congr fun _ => ?_
    exact congrArg (Law.map · face) (law_bijective number.symm.bijective).symm

/-- A coin with bias `a / b` shows whether a die with `b` faces falls below `a`. -/
theorem coin_eq_die {a b : ℕ} [NeZero b] (le : a ≤ b) : coin (a / b) = law fun i : Fin b => decide (i < a) := by
  refine ((Law.map_eq_coin ..).trans ?_).symm
  simp only [pr_unif, decide_eq_true_eq, Fin.card_filter_val_lt, min_eq_right le, Fintype.card_fin]

theorem papprox_coin {η : ℚ} (nonneg : 0 ≤ η) (le_one : η ≤ 1) : PApprox e fun _ => coin η := by
  have : NeZero η.den := ⟨η.den_nz⟩
  have fraction : (η.num.toNat / η.den : ℝ) = η := by
    rw [← Int.cast_natCast η.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 nonneg), Rat.cast_def]
  have proper : η.num.toNat ≤ η.den :=
    Nat.cast_le.1 ((div_le_one (Nat.cast_pos.2 η.den_pos)).1 (fraction.trans_le (by exact_mod_cast le_one)))
  rw [← fraction, coin_eq_die proper]
  exact papprox_die _

variable {K : Type} [Field K] [Finite K] [Coded K]

@[ptime] theorem papprox_nonzero : PApprox e fun _ => nonzero K := papprox_die Units.val

variable (K) in
theorem puniform_field : PUniform e fun _ => K :=
  ⟨inferInstance, inferInstance, (papprox_die id).congr fun _ => (Law.map_id _).symm⟩

/-- Noise can be added to a computed value. -/
@[ptime] theorem papprox_corrupt {η : ℝ} {y : α → K} (toss : PApprox e fun _ => coin η) (value : PTime e y) :
    PApprox e fun a => corrupt η (y a) := by
  have uniform := puniform_field K (e := e)
  simp only [corrupt, bind, pure]
  ptime

end LinearLength
