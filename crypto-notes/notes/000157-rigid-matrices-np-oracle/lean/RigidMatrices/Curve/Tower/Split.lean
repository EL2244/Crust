import RigidMatrices.Curve.Degree
import RigidMatrices.Curve.Tower.Equation

/-!
# The pole of `v` splits completely

If `x` has a simple pole, then the equation of the tower has `ℓ + 1` solutions `y` in Laurent series, one for each root
of unity as leading coefficient. So level `j` has `n = (ℓ + 1) ^ j` rational points above the pole of `v`. The digits of
the number of a point say which root was taken at each step.

The leading coefficients tell the points apart. So they generate all of `Kⁿ`.
-/

noncomputable section

namespace RigidMatrices.Curve

open Finset Laurent
open scoped LaurentSeries

variable {K : Type} [Field K] [Fintype K] {ℓ n j : ℕ}

/-- The coordinates of the tower, expanded at `n` points. -/
structure Tower (K : Type) [Field K] [Fintype K] (ℓ n : ℕ) where
  square : SquareOrder K ℓ
  x : ℕ → (Fin n → K)⸨X⸩
  x_zero : x 0 = v
  step : ∀ i, FermatStep ℓ (x i) (x (i + 1))
  ζ : K
  primitive : IsPrimitiveRoot ζ (ℓ + 1)
  leading : ∀ i, Leading 1 (fun P : Fin n => ζ ^ (P.val / (ℓ + 1) ^ i % (ℓ + 1))) (x (i + 1))

/-- The equation of the tower can be solved with any roots of unity `β` as leading coefficients. -/
private theorem exists_next (hK : SquareOrder K ℓ) {x : (Fin n → K)⸨X⸩} {β : Fin n → K}
    (pole : ∃ α, α ^ (ℓ + 1) = 1 ∧ Leading 1 α x) (hβ : β ^ (ℓ + 1) = 1) : ∃ y, FermatStep ℓ x y ∧ Leading 1 β y := by
  obtain ⟨α, hα, pole⟩ := pole
  have one : DegreeLE 0 (1 : (Fin n → K)⸨X⸩) := by simpa using degreeLE_v_pow (𝔸 := Fin n → K) 0
  have right := ((pole.add_lower one one_pos).pow (ℓ + 1)).add_lower one.neg (by omega)
  rw [hα, mul_one] at right
  obtain ⟨y, leading, root⟩ := right.exists_root (funext fun _ => hK.cast_eq_zero)
  have constant : Leading 0 β (ofSeries (PowerSeries.C β)) := leading_iff.2 ⟨PowerSeries.C β, by simp, by simp⟩
  refine ⟨ofSeries (PowerSeries.C β) * y, ?_, by simpa using constant.mul leading⟩
  rw [FermatStep, mul_pow, ← map_pow, ← map_pow, hβ, root, map_one, map_one]
  ring

/-- So all the coordinates have expansions. -/
theorem exists_tower (hK : SquareOrder K ℓ) (n : ℕ) : Nonempty (Tower K ℓ n) := by
  obtain ⟨ζ, primitive⟩ := FiniteField.exists_isPrimitiveRoot K (Dvd.intro_left _ hK.card_sub_one.symm)
  have roots (i : ℕ) : (fun P : Fin n => ζ ^ (P.val / (ℓ + 1) ^ i % (ℓ + 1))) ^ (ℓ + 1) = 1 := funext fun P => by
    rw [Pi.pow_apply, pow_right_comm, primitive.pow_eq_one, one_pow, Pi.one_apply]
  choose! next step leading using fun i x pole => exists_next hK (x := x) pole (roots i)
  let x : ℕ → (Fin n → K)⸨X⸩ := Nat.rec v next
  have pole (i : ℕ) : ∃ α, α ^ (ℓ + 1) = 1 ∧ Leading 1 α (x i) := by
    induction i with
    | zero => exact ⟨1, one_pow _, leading_v⟩
    | succ i ih => exact ⟨_, roots i, leading i _ ih⟩
  exact ⟨hK, x, rfl, fun i => step i _ (pole i), ζ, primitive, fun i => leading i _ (pole i)⟩

namespace Tower

/-- The coordinate ring `K[x₀, …, xⱼ]` of level `j`. -/
def ring (T : Tower K ℓ n) (j : ℕ) : Subalgebra K (Fin n → K)⸨X⸩ := Algebra.adjoin K (T.x '' {i | i ≤ j})

theorem x_mem (T : Tower K ℓ n) {i : ℕ} (le : i ≤ j) : T.x i ∈ T.ring j := Algebra.subset_adjoin ⟨i, le, rfl⟩

theorem v_mem (T : Tower K ℓ n) : v ∈ T.ring j := T.x_zero ▸ T.x_mem j.zero_le

/-- `δ` of a coordinate is an invertible series. -/
theorem isUnit_branch (T : Tower K ℓ n) (i : ℕ) : IsUnit (branch K (T.x i)) := by
  obtain ⟨α, unit, pole⟩ : ∃ α, IsUnit α ∧ Leading 1 α (T.x i) := by
    cases i with
    | zero => exact ⟨1, isUnit_one, T.x_zero ▸ leading_v⟩
    | succ i => exact ⟨_, Pi.isUnit_iff.2 fun _ => (T.primitive.isUnit ℓ.succ_ne_zero).pow _, T.leading i⟩
  have := Fintype.one_lt_card (α := K)
  rw [branch, sub_eq_add_neg]
  exact ((pole.pow _).add_lower pole.1.neg (by omega)).isUnit (unit.pow _)

/-- Every tuple is the leading coefficient of a polynomial in the coordinates, of some degree. -/
theorem exists_leading (T : Tower K ℓ ((ℓ + 1) ^ j)) (α : Fin ((ℓ + 1) ^ j) → K) :
    ∃ d : ℕ, ∃ f ∈ T.ring j, Leading d α f := by
  let leads : Subalgebra K (Fin ((ℓ + 1) ^ j) → K) :=
    { carrier := {α | ∃ d : ℕ, ∃ f ∈ T.ring j, Leading d α f}
      mul_mem' := fun ⟨d, f, hf, lf⟩ ⟨e, g, hg, lg⟩ => ⟨d + e, f * g, mul_mem hf hg, lf.mul lg⟩
      add_mem' := fun ⟨d, f, hf, lf⟩ ⟨e, g, hg, lg⟩ => ⟨d + e, f * v ^ e + v ^ d * g,
        add_mem (mul_mem hf (pow_mem T.v_mem _)) (mul_mem (pow_mem T.v_mem _) hg),
        by simpa using (lf.mul (leading_v_pow e)).add ((leading_v_pow d).mul lg)⟩
      algebraMap_mem' := fun a => ⟨0, _, Subalgebra.algebraMap_mem _ a, leading_algebraMap a⟩ }
  have separate (P P' : Fin ((ℓ + 1) ^ j)) : ∃ β ∈ leads, β P = 1 ∧ (P ≠ P' → β P' = 0) := by
    by_cases same : ∀ β ∈ leads, β P = β P'
    · have digits (i : ℕ) (le : i ≤ j) : P.val % (ℓ + 1) ^ i = P'.val % (ℓ + 1) ^ i := by
        induction i with
        | zero => simp [Nat.mod_one]
        | succ i ih =>
          rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), T.primitive.pow_inj (Nat.mod_lt _ ℓ.succ_pos)
            (Nat.mod_lt _ ℓ.succ_pos) (same _ ⟨1, _, T.x_mem le, T.leading i⟩)]
      exact ⟨1, one_mem _, rfl, fun ne => absurd (Fin.ext (by simpa [Nat.mod_eq_of_lt] using digits j le_rfl)) ne⟩
    · obtain ⟨β, mem, differ⟩ : ∃ β ∈ leads, β P ≠ β P' := by simpa using same
      exact ⟨(β P - β P')⁻¹ • (β - β P' • 1), leads.smul_mem (sub_mem mem (leads.smul_mem (one_mem _) _)) _,
        by simp [sub_ne_zero.2 differ], by simp⟩
  choose β mem one zero using separate
  have : α = ∑ P, α P • ∏ P', β P P' := funext fun P' => by
    rw [Finset.sum_apply, sum_eq_single P' (fun P _ ne => ?_) (by simp)]
    · simp [Finset.prod_apply, one]
    · rw [Pi.smul_apply, Finset.prod_apply, prod_eq_zero (f := (β P · P')) (mem_univ P') (zero P P' ne), smul_zero]
  exact show α ∈ leads from this ▸ leads.sum_mem fun P _ => leads.smul_mem (leads.prod_mem fun P' _ => mem P P') _

end Tower

end RigidMatrices.Curve
