import PermutedCodes.Statements
import PermutedCodes.Explicit
import PermutedCodes.Tower.Construction
import PermutedCodes.Tower.Generator
import PermutedCodes.FunctionField.DualDistance
import Shared.LinearAlgebra.Logb

/-!
# The codes of the tower (Proposition 7.1)

With `J = ℓ ^ r`, level `r` has `(ℓ ^ 2 - ℓ) J` split points and genus at most `ℓ J`. The code lists the values there of the
functions whose only pole is at infinity and has order at most `D = (2 ℓ + 1) J`. Its dual distance exceeds `D` minus twice
the genus, which is at least `J`. (Our levels start at 0, and the paper's at 1.)
-/

noncomputable section

namespace PermutedCodes

open Complexity

namespace Tower

variable {K : Type} [Field K] [Fintype K] {ℓ r N : ℕ}

/-- The degree `D` of the code of level `r`. -/
def codeDegree (ℓ r : ℕ) : ℕ := (2 * ℓ + 1) * ℓ ^ r

/-- The code of level `r`, with its positions numbered by `a`. -/
def code (a : Fin N ≃ Point K ℓ r) : LinearCode K (Fin N) := .ofGenerator (generator ℓ (codeDegree ℓ r) fun i => (a i).1)

namespace Level

variable (X : Level K ℓ r) (hK : IsSquareField K ℓ) (a : Fin N ≃ Point K ℓ r)

/-- The split points, and `D` times the place at infinity. -/
abbrev curve : Curve K N where
  F := X.F
  P i := X.placeAt (a i)
  distinct i j h := a.injective (Subtype.ext (X.placeAt_injOn (a i).2.2 (a j).2.2 h))
  rational i := X.degree_placeAt hK (a i)
  G := Finsupp.single X.infinity (codeDegree ℓ r)
  disjoint i := by classical simp [Finsupp.single_apply, (X.placeAt_ne_infinity hK (a i)).symm]

theorem deg_curve : deg (X.curve hK a).G = (2 * ℓ + 1) * (ℓ ^ r : ℕ) := by
  rw [deg_single]
  simp [X.degree_infinity, codeDegree]

theorem curve_effective : 0 ≤ (X.curve hK a).G := Finsupp.single_nonneg.2 (Int.natCast_nonneg _)

theorem code_eq : (code a : Set (Fin N → K)) = (X.curve hK a).code := Set.ext (X.mem_ofGenerator_iff hK a)

include X hK in
theorem lt_dualDistance : (ℓ ^ r : ℕ) < dualDistance (code a) := by
  refine (X.curve hK a).lt_dualDistance (X.code_eq hK a) X.genus X.degree_infinity
    (fun i => X.placeAt_ne_infinity hK (a i)) rfl ?_
  have pos (k : ℕ) : (1 : ℤ) ≤ ℓ ^ k := one_le_pow₀ (by have := hK.two_le; omega)
  have product : (ℓ : ℤ) ^ (r / 2 + 1) * ℓ ^ ((r + 1) / 2) = ℓ ^ r * ℓ := by
    rw [← pow_add, ← pow_succ, show r / 2 + 1 + (r + 1) / 2 = r + 1 by omega]
  push_cast [codeDegree]
  linarith [pos (r / 2 + 1), pos ((r + 1) / 2)]

include X hK in
theorem code_ne_top : code a ≠ ⊤ := by
  have hℓ := hK.eight_le
  have length : N = (ℓ ^ 2 - ℓ) * ℓ ^ r := by rw [← card_point hK, ← Nat.card_congr a]; simp
  have long : (2 * ℓ + 1) * ℓ ^ r + 2 * ℓ ^ r ≤ N := by
    rw [length, ← add_mul, sq]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right ℓ hℓ; omega)
  have pos : 0 < ℓ ^ r := Nat.pow_pos (by omega)
  refine (X.curve hK a).code_ne_top (X.code_eq hK a).subset (by omega) ?_
  rw [deg_curve]
  exact_mod_cast (by omega : (2 * ℓ + 1) * ℓ ^ r + 1 < N)

end Level

/-- The least level `r ≥ 1` with `ℓ ^ r ≥ n`. -/
def level (ℓ n : ℕ) : ℕ := max 1 (Nat.clog ℓ n)

/-- The lower bound in (7.1). -/
theorem le_pow_level (hℓ : 2 ≤ ℓ) (n : ℕ) : n ≤ ℓ ^ level ℓ n :=
  (Nat.le_pow_clog hℓ n).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

/-- The upper bound in (7.1). -/
theorem pow_level_le (hℓ : 2 ≤ ℓ) (n : ℕ) : ℓ ^ level ℓ n ≤ ℓ * max n 1 := by
  obtain first | later := le_or_gt (Nat.clog ℓ n) 1
  · rw [level, max_eq_left first, pow_one]
    exact Nat.le_mul_of_pos_right ℓ (by omega)
  · have pos : 0 < n := Nat.pos_of_ne_zero fun zero => by simp [zero] at later
    rw [level, max_eq_right later.le]
    exact (Nat.pow_clog_lt_mul hℓ pos).le.trans (Nat.mul_le_mul_left ℓ (le_max_left n 1))

/-- The family `Cₙ` of the paper. -/
abbrev family (hK : IsSquareField K ℓ) (a : ∀ n, Fin ((ℓ ^ 2 - ℓ) * ℓ ^ level ℓ n) ≃ Point K ℓ (level ℓ n)) :
    CodeFamily K where
  N n := (ℓ ^ 2 - ℓ) * ℓ ^ level ℓ n
  N_ne_zero n := by
    have := hK.two_le
    have := Nat.mul_le_mul_right ℓ this
    exact mul_ne_zero (by rw [sq]; omega) (pow_ne_zero _ (by omega))
  code n := code (a n)

/-- The points can be numbered in polynomial time, by going through all of `K ^ (r + 1)`. Then the family is explicit. -/
theorem exists_explicit [Coded K] (hK : IsSquareField K ℓ) : ∃ a, (family hK a).Explicit := by
  have hr : PTime enc (level ℓ) := by polytime
  have hJ : PTime enc fun n : ℕ => ℓ ^ level ℓ n :=
    .powNat (.const ℓ) hr (.of_le (by polytime) (pow_level_le hK.two_le))
  have hN : PTime enc fun n : ℕ => (ℓ ^ 2 - ℓ) * ℓ ^ level ℓ n := by polytime
  have words : Listed enc fun n : ℕ => Fin (level ℓ n + 1) → K :=
    .words hr.succ <| (hJ.pbound.mul (.const 2)).of_le fun n => Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hK.two_le _)
  have points : Listed enc fun n : ℕ => Point K ℓ (level ℓ n) := words.subtype (by polytime)
  obtain ⟨a, ha⟩ := (Listed.fin hN).exists_equiv points fun n => by rw [card_point hK]; simp
  exact ⟨a, (family hK a).explicit_of_spanning hN
    (ptime_generator (a := fun n i => (a n i).1) (D := fun n => codeDegree ℓ (level ℓ n)) hr hJ (by polytime) hN
      (by polytime)).rows fun _ => rfl⟩

end Tower

open Tower

/-- **Proposition 7.1.** -/
theorem tower_codes : TowerCodes := fun K _ _ _ ℓ pow card => by
  have hK : IsSquareField K ℓ := ⟨pow, card⟩
  obtain ⟨a, explicit⟩ := exists_explicit hK
  refine ⟨family hK a, explicit, fun n => ?_⟩
  obtain ⟨X⟩ := exists_level hK (level ℓ n)
  exact ⟨rfl, X.code_ne_top hK (a n), X.lt_dualDistance hK (a n),
    X.curve hK (a n), X.curve_effective hK (a n), X.deg_curve hK (a n), X.code_eq hK (a n)⟩

/-! ## The form in which the counterexamples use these codes -/

variable {K : Type} [Field K] [Fintype K] {ℓ N : ℕ}

/-- `C` is one of the codes of Proposition 7.1. -/
def IsTowerCode (ℓ : ℕ) (C : LinearCode K (Fin N)) : Prop :=
  IsSquareField K ℓ ∧ ∃ r ≥ 1, ∃ a : Fin N ≃ Point K ℓ r, C = code a

theorem IsTowerCode.exists_curve {C : LinearCode K (Fin N)} (h : IsTowerCode ℓ C) : ∃ (J : ℕ) (X : Curve K N),
    N = (ℓ ^ 2 - ℓ) * J ∧ 0 ≤ X.G ∧ deg X.G = (2 * ℓ + 1) * J ∧ (C : Set (Fin N → K)) = X.code := by
  obtain ⟨hK, r, -, a, rfl⟩ := h
  obtain ⟨X⟩ := exists_level hK r
  exact ⟨ℓ ^ r, X.curve hK a, by rw [← card_point hK, ← Nat.card_congr a]; simp,
    X.curve_effective hK a, X.deg_curve hK a, X.code_eq hK a⟩

/-- The family `Cₙ`, with the bounds (7.1). -/
theorem Tower.exists_family [Coded K] (hK : IsSquareField K ℓ) :
    ∃ C : CodeFamily K, C.Explicit ∧ (∀ n, IsTowerCode ℓ (C.code n)) ∧
      ∀ n, ∃ J : ℕ, n ≤ J ∧ J ≤ ℓ * max n 1 ∧ C.N n = (ℓ ^ 2 - ℓ) * J ∧ J < dualDistance (C.code n) := by
  obtain ⟨a, explicit⟩ := exists_explicit hK
  refine ⟨family hK a, explicit, fun n => ⟨hK, level ℓ n, le_max_left .., a n, rfl⟩, fun n => ?_⟩
  obtain ⟨X⟩ := exists_level hK (level ℓ n)
  exact ⟨_, le_pow_level hK.two_le n, pow_level_le hK.two_le n, rfl, X.lt_dualDistance hK (a n)⟩

end PermutedCodes
