import OneWayActions.LinearGroups.Parameters
import OneWayActions.LinearGroups.Sizes
import OneWayActions.Actions.Transporter
import OneWayActions.Actions.Separation
import Shared.LinearAlgebra.GrowthTactic

/-!
# Theorem 6.1(b): linear groups whose solvable subgroups are easy

The special linear group multiplies encoded invertible matrices, and the votes see them through the two-sided hash
(`TwoSidedHash`). Its classes are the cosets of a random subgroup `K`, and everything follows from three facts about
`K`.

* It is exponentially large, so a class hides the secret, and the action is one-way.
* It usually has every determinant, so the orbits merge in the quotient, and the action is pseudorandom.
* It usually misses any given coset of an easy subgroup (`Thin`, `EasySubgroups`), so a vote inverts the action there.

The actions of larger groups are induced from this one. The plan is that of Section 8, but the third fact is needed only
with probability 3/4 (see `Thin`).
-/

noncomputable section
namespace OneWayActions
open Complexity Filter MatrixGroups Statements
open Matrix.SpecialLinearGroup (toGL toGL_injective)
open Fintype (card)

namespace LinearGroups

/-- The towers for `SLₘ(E)`, where `m = n / e`. -/
@[reducible] def twoSidedTowers (E : Type) [Field E] [Fintype E] (e : ℕ) : Towers fun n => GL (Fin (n / e)) E :=
  towersOf (fun n => twoSidedTower E (n / e) (kernelDim n)) (fun n => card E * (n / e) * (n / e))
    (fun _ => (Nat.card_le_card_of_injective _ Units.val_injective).trans (card_matrix_le E _)) (by dsimp only; fun_prop)

variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] [Algebra F E] {e : ℕ}

theorem hardness_superpolynomial (c : ℕ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ hardness F n := by
  have two : (2 : ℝ) ≤ card F := by exact_mod_cast Fintype.one_lt_card
  have binary : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ 2 ^ (n / 2000000 : ℝ) := by growth
  exact binary.mono fun n le => le.trans (Real.rpow_le_rpow two_pos.le two (by positivity))

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)]

variable (F G) in
/-- Each group `G n` contains `SLₙ(F)`, and its elements have polynomial length. -/
structure Overgroups where
  short : HasShortElements G
  incl : ∀ n, SL(n, F) →* G n
  injective : ∀ n, Function.Injective (incl n)

/-- Some homomorphism, which is the identity on `SLₙ(F)`, takes `H` to an easy group of matrices. -/
def Overgroups.HasEasyImage (I : Overgroups F G) {n : ℕ} (H : Subgroup (G n)) : Prop :=
  ∃ p : G n →* GL (Fin n) F, (∀ g, p (I.incl n g) = g) ∧ IsEasy (H.map p)

namespace SpecialCopies
variable (C : SpecialCopies E F e) (I : Overgroups F G)

/-- **The actions.** `SLₘ(E)` multiplies a uniform invertible matrix, and lies in `SLₙ(F)`, which lies in `G n`. -/
@[reducible] def blueprints : Blueprints (twoSidedTowers E e) (fun n => SL(n / e, E)) G where
  nth n :=
    { embed := (I.incl n).comp (C.embed n)
      injective := (I.injective n).comp (C.embed_injective n)
      start := unif _
      invariant g := law_mul_left (toGL g)
      free _ _ _ fixed := (map_eq_one_iff toGL toGL_injective).1 (mul_eq_right.1 fixed) }
  invariant _ := invariant_twoSidedTower
  short := I.short

include C in
theorem resists : (twoSidedTowers E e).Resists (hardness F) :=
  ⟨hardness_superpolynomial, (eventually_ge_atTop 2000000).mono fun _ => hardness_le_height C.degree C.card_eq⟩

include C in
/-- For large `n` the kernels fit into `Eᵐ`, and they are large enough for the hardness. -/
theorem eventually_kernelDim : ∀ᶠ n in atTop,
    0 < kernelDim n ∧ 2 * kernelDim n ≤ n / e ∧ 2 * hardness F n ≤ card E ^ (kernelDim n - 1) := by
  filter_upwards [eventually_ge_atTop 2000000] with n large
  refine ⟨by unfold kernelDim; omega, ?_, ?_⟩
  · unfold kernelDim
    rcases C.degree with rfl | rfl <;> omega
  · simpa only [pow_one] using hardness_le C.degree C.card_eq large (k := 1) (by norm_num)

/-- `K` is large, so the action is one-way. -/
theorem eventually_oneWay : ∀ᶠ w in (twoSidedTowers E e).hashing.worlds, ∀ᶠ n in atTop,
    ((C.blueprints I).action w n).OneWay w.oracle (hardness F n) :=
  (C.blueprints I).eventually_oneWay C.resists <| C.eventually_kernelDim.mono fun _ ⟨pos, room, large⟩ =>
    hasLargeClasses_twoSidedTower pos room large

/-- `K` has every determinant, so the action is pseudorandom. -/
theorem eventually_pseudorandom : ∀ᶠ w in (twoSidedTowers E e).hashing.worlds, ∀ᶠ n in atTop,
    ((C.blueprints I).action w n).Pseudorandom w.oracle (hardness F n) :=
  (C.blueprints I).eventually_pseudorandom C.resists <| C.eventually_kernelDim.mono fun _ ⟨pos, room, large⟩ =>
    mergesOrbits_twoSidedTower pos room (mul_pos two_pos hardness_pos) large

/-- `K` misses the easy subgroups, so the action is inverted within them. -/
theorem eventually_invertsWithin {Easy : ∀ n, Subgroup (G n) → Prop} (image : ∀ n H, Easy n H → I.HasEasyImage H) :
    ∀ᶠ w in (twoSidedTowers E e).hashing.worlds, Action.InvertsWithin w.oracle ((C.blueprints I).action w) Easy := by
  refine (C.blueprints I).eventually_invertsWithin fun n H easy t H' conjugate => ?_
  obtain ⟨p, identity, easy⟩ := image n H easy
  -- To conjugate by `t` is to use another copy of `Eᵐ`.
  refine misses_of_isEasy C.degree C.card_eq ((C.copy n).conj (p t)) easy fun g mem => ⟨_, conjugate g mem, ?_⟩
  rw [Copy.embed_conj, map_mul, map_mul, map_inv]
  exact congrArg (p t * · * (p t)⁻¹) ((identity _).trans (C.toGL_embed g))

/-- There are several determinants, so there are several orbits. -/
theorem orbitMass_le_half (w : (twoSidedTowers E e).hashing.World) :
    ∀ᶠ n in atTop, ∀ x, ((C.blueprints I).action w n).orbitMass x ≤ 1 / 2 := by
  refine C.eventually_kernelDim.mono fun n ⟨pos, room, _⟩ => Action.orbitMass_le (by norm_num) fun x mem => ?_
  obtain ⟨z, -, mass⟩ := (C.blueprints I).orbitMass_eq w n mem
  exact mass.trans_le (pr_orbit_le_half C.three_le (by omega) z)

end SpecialCopies

/-- **The separation, for any groups that contain `SLₙ(F)`.** -/
theorem Overgroups.separation (I : Overgroups F G) {Easy : ∀ n, Subgroup (G n) → Prop}
    (image : ∀ n H, Easy n H → I.HasEasyImage H) : SeparationWithEasySubgroups G (hardness F) Easy := by
  obtain ⟨E, _, _, _, e, ⟨C⟩⟩ := exists_specialCopies F
  refine (C.blueprints I).separation ?_
  filter_upwards [C.eventually_invertsWithin I image, C.eventually_oneWay I, C.eventually_pseudorandom I]
    with w inverts oneWay pseudorandom
  exact ⟨inverts, oneWay.and (pseudorandom.and (C.orbitMass_le_half I w))⟩

end LinearGroups

open LinearGroups in
/-- **Theorem 6.1(b).** In `GLₙ(F)³` the special linear group lies on the diagonal. -/
theorem linear_groups : Statements.LinearGroups := by
  refine ⟨2000000, by norm_num, fun F _ _ _ _ faithful => ⟨?_, ?_, ?_⟩⟩
  · exact Overgroups.separation ⟨short_specialLinear faithful, fun _ => MonoidHom.id _, fun _ => Function.injective_id⟩
      fun _ _ easy => ⟨toGL, fun _ => rfl, easy⟩
  · exact Overgroups.separation ⟨short_generalLinear faithful, fun _ => toGL, fun _ => toGL_injective⟩
      fun _ H easy => ⟨MonoidHom.id _, fun _ => rfl, by rwa [H.map_id]⟩
  · let diagonal (n : ℕ) := (Pi.constMonoidHom (Fin 3) (GL (Fin n) F)).comp toGL
    exact Overgroups.separation ⟨short_triples faithful, diagonal, fun _ _ _ eq => toGL_injective (congrFun eq 0)⟩
      fun _ _ ⟨j, easy⟩ => ⟨Pi.evalMonoidHom _ j, fun _ => rfl, easy⟩

end OneWayActions
