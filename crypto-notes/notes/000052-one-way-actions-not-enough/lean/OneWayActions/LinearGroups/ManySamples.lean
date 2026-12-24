import OneWayActions.LinearGroups.RowTower
import OneWayActions.LinearGroups.Sizes
import OneWayActions.Actions.Separation
import Shared.LinearAlgebra.GrowthTactic

/-!
# Theorem 6.1(c): many samples of the general linear group

The group multiplies encoded invertible matrices. The longest hash shows `nᵉ / 2` vectors of each sample, so
`n ^ (1 - e)` samples show at most `n / 2` vectors in all. By `RowTower`, they then carry no information in the
quotient.
-/

noncomputable section
namespace OneWayActions
open Complexity Filter Shared

namespace LinearGroups
variable (F : Type) [Field F] [Fintype F]

/-- The linear towers on `n × n` matrices, with hashes of up to `u n` dimensions. -/
@[reducible] def rowTowers (u : ℕ → ℕ) : Towers fun n => Matrix (Fin n) (Fin n) F :=
  towersOf (fun n => rowTower F n 0 (u n)) (fun n => Fintype.card F * n * n) (card_matrix_le F) (by dsimp only; fun_prop)

variable {F}

/-- The invertible matrices form one orbit. -/
theorem pr_orbit_invertible {n : ℕ} {Z : Matrix (Fin n) (Fin n) F} (mem : Z ∈ (invertible F n).support) :
    ((invertible F n).pr fun Z' => ∃ g : GL (Fin n) F, g • Z = Z') = 1 := by
  obtain ⟨z, rfl⟩ := mem_support_law.1 mem
  exact Law.pr_eq_one (unif _) fun z' => ⟨z' * z⁻¹, congrArg Units.val (inv_mul_cancel_right z' z)⟩

variable {e : ℝ}

/-- The towers are high enough for the hardness `2 ^ (nᵉ / 300)`. -/
theorem resists_rowTowers (pos : 0 < e) :
    (rowTowers F fun n => ⌊(n : ℝ) ^ e / 2⌋₊).Resists fun n => 2 ^ (1 / 300 * (n : ℝ) ^ e) where
  superpolynomial c := by growth
  high := by
    have exponent : ∀ᶠ n : ℕ in atTop, 1 / 300 * (n : ℝ) ^ e * 101 ≤ ⌊(n : ℝ) ^ e / 2⌋₊ := by growth
    have bits (u : ℕ) : (u : ℝ) ≤ Nat.log 2 (Fintype.card F ^ u) :=
      Nat.cast_le.2 (Nat.le_log_of_pow_le one_lt_two (Nat.pow_le_pow_left Fintype.one_lt_card u))
    filter_upwards [exponent] with n exponent
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (exponent.trans (bits _))

/-- All the samples together show at most `n / 2` vectors. -/
theorem two_mul_vectors_le (n : ℕ) : 2 * (⌊(n : ℝ) ^ (1 - e)⌋₊ * ⌊(n : ℝ) ^ e / 2⌋₊) ≤ n := by
  have product : (n : ℝ) ^ (1 - e) * n ^ e = n := by
    rw [← Real.rpow_add' (Nat.cast_nonneg n) (by simp), sub_add_cancel, Real.rpow_one]
  have floors := mul_le_mul (Nat.floor_le (a := (n : ℝ) ^ (1 - e)) (by positivity))
    (Nat.floor_le (a := (n : ℝ) ^ e / 2) (by positivity)) (Nat.cast_nonneg _) (by positivity)
  rw [← mul_div_assoc, product, le_div_iff₀' two_pos] at floors
  exact_mod_cast floors

variable [Coded F] [Bits F] (faithful : (bitsOf : F → _).Injective)

/-- **The action.** The whole group multiplies a uniform invertible matrix, so nothing has to be induced. -/
@[reducible] def multiplication (e : ℝ) :
    Blueprints (rowTowers F fun n => ⌊(n : ℝ) ^ e / 2⌋₊) (fun n => GL (Fin n) F) fun n => GL (Fin n) F where
  nth n :=
    { embed := MonoidHom.id _
      injective := Function.injective_id
      start := invertible F n
      invariant g := law_comp (law_mul_left g) Units.val
      free Z mem g fixed := by
        obtain ⟨z, rfl⟩ := mem_support_law.1 mem
        exact mul_eq_right.1 (Units.ext fixed : g * z = z) }
  invariant _ := invariant_rowTower
  short := short_generalLinear faithful

/-- One hash shows fewer than `n / 4` vectors, so the action is one-way. -/
theorem eventually_oneWay_multiplication (pos : 0 < e) (lt : e < 1) : ∀ᶠ w in Hashing.worlds _, ∀ᶠ n : ℕ in atTop,
    ((multiplication faithful e).action w n).OneWay w.oracle (2 ^ (1 / 300 * (n : ℝ) ^ e)) := by
  have narrow : ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ e / 2⌋₊ < n / 4 := by growth
  have hides : ∀ᶠ n : ℕ in atTop, 2 * 2 ^ (1 / 300 * (n : ℝ) ^ e) ≤ (2 : ℝ) ^ (n / 4) := by growth
  refine (multiplication faithful e).eventually_oneWay (resists_rowTowers pos) ?_
  filter_upwards [narrow, hides] with n narrow hides
  exact hasLargeClasses_rowTower (by omega) hides

/-- All the hashes together leave `n / 4` dimensions to spare, so it is pseudorandom on `n ^ (1 - e)` samples. -/
theorem eventually_pseudorandomOn_multiplication (pos : 0 < e) (lt : e < 1) : ∀ᶠ w in Hashing.worlds _, ∀ᶠ n : ℕ in atTop,
    ((multiplication faithful e).action w n).PseudorandomOn w.oracle (2 ^ (1 / 300 * (n : ℝ) ^ e))
      ⌊(n : ℝ) ^ (1 - e)⌋₊ := by
  have narrow : ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ e / 2⌋₊ < n / 4 := by growth
  have rare : ∀ᶠ n : ℕ in atTop,
      (2 * ⌊(n : ℝ) ^ (1 - e)⌋₊ + 3 : ℝ) * (2 * 2 ^ (1 / 300 * (n : ℝ) ^ e)) ≤ 2 ^ (n / 4) := by growth
  have few : PolyBounded fun n => ⌊(n : ℝ) ^ (1 - e)⌋₊ := polyBounded_iff_eventually.2 ⟨1, by growth⟩
  refine (multiplication faithful e).eventually_pseudorandomOn (resists_rowTowers pos) few
    (fun _ => .inr Function.surjective_id) ?_
  filter_upwards [narrow, rare] with n narrow rare
  have vectors := two_mul_vectors_le (e := e) n
  refine mergesOrbits_rowTower (g := n / 4) (by omega) ?_
  rwa [div_le_div_iff₀ (by positivity) (by positivity), one_mul]

/-- Its points are uniform on one orbit. -/
theorem exists_points_eq_law (w : (rowTowers F fun n => ⌊(n : ℝ) ^ e / 2⌋₊).hashing.World) (n : ℕ) :
    let A := (multiplication faithful e).action w n
    ∃ x, A.points = law fun g => A.act g x := by
  obtain ⟨x, mem⟩ := ((multiplication faithful e).action w n).points.support_nonempty
  obtain ⟨z, start, mass⟩ := (multiplication faithful e).orbitMass_eq w n mem
  exact ⟨x, Action.points_eq_law (mass.trans (pr_orbit_invertible start))⟩

end LinearGroups

open LinearGroups in
/-- **Theorem 6.1(c).** -/
theorem many_samples : Statements.ManySamples := by
  intro F _ _ _ _ faithful e pos lt
  refine ⟨1 / 300, by norm_num, (multiplication faithful e).separation ?_⟩
  filter_upwards [eventually_oneWay_multiplication faithful pos lt, eventually_pseudorandomOn_multiplication faithful pos lt]
    with w oneWay pseudorandom
  filter_upwards [oneWay, pseudorandom] with n oneWay pseudorandom
  exact ⟨(multiplication faithful e).free w n, exists_points_eq_law faithful w n, oneWay, pseudorandom⟩

end OneWayActions
