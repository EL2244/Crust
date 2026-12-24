import OneWayActions.Statements
import OneWayActions.Vectors.Hardness
import OneWayActions.Actions.OneWay
import OneWayActions.Actions.Pseudorandom
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Spaces

/-!
# From vectors to permutations

Put the `n` letters in pairs, and let the swap of the `i`-th pair flip the `i`-th bit of an encoded vector. This extends to
an action of all permutations (Section 2.5), which is as hard as the action on vectors.
-/

noncomputable section
namespace OneWayActions.Vectors
open Complexity Cryptography Equiv Filter Shared

/-- The letters in pairs, with at most one left over. -/
def pairing (n : ℕ) : Fin (n / 2) × F2 ⊕ Fin (n % 2) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)

/-- A secret swaps the pairs at which it has a 1. -/
def swapPairs (n : ℕ) : Secret n →* Perm (Fin n) :=
  .mk' (fun k => (pairing n).permCongr (sumCongr (prodCongrRight fun i => Equiv.addLeft (k.toAdd i)) (.refl _)))
    fun k k' => by
      rw [← permCongr_mul]
      exact congrArg _ (Equiv.ext fun | .inl (i, b) => by simp [add_assoc] | .inr _ => rfl)

theorem swapPairs_injective (n : ℕ) : Function.Injective (swapPairs n) := fun k k' eq =>
  Multiplicative.toAdd.injective <| funext fun i => by
    simpa using Equiv.congr_fun ((pairing n).permCongr.injective eq) (.inl (i, 0))

theorem hasShortElements_perm : HasShortElements fun n => Perm (Fin n) where
  code := by ptime
  bits := (show PolyBounded fun n => n * n by fun_prop).mono fun n => by
    rw [show len (Perm (Fin n)) = len (Fin n → Fin n) from rfl, len_fun, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Nat.card_fin _).trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le))
  faithful n := ⟨(Faithful.inj (α := Fin n → Fin n)).comp Equiv.coe_fn_injective⟩

/-- **The action of the symmetric group,** with `2 ^ r n` orbits. -/
def symmetric (r : ℕ → ℕ) : Blueprints towers Secret fun n => Perm (Fin n) where
  nth n :=
    { embed := swapPairs n
      injective := swapPairs_injective n
      start := start n (r n)
      invariant := start_map_smul (r n)
      free := fun z _ k fixed => Multiplicative.toAdd.injective (pad_injective (by simpa [smul_def] using fixed)) }
  invariant _ := invariant
  short := hasShortElements_perm

theorem orbitMass_symmetric {r : ℕ → ℕ} {n : ℕ} (fits : 2 * r n ≤ n) (w : towers.hashing.World) :
    ∀ x ∈ ((symmetric r).action w n).points.support, ((symmetric r).action w n).orbitMass x = 1 / 2 ^ r n := fun _ mem =>
  let ⟨_, possible, eq⟩ := (symmetric r).orbitMass_eq w n mem
  eq.trans (pr_orbit fits possible)

/-- In almost all worlds the action is one-way. -/
theorem eventually_oneWay (r : ℕ → ℕ) :
    ∀ᶠ w in towers.hashing.worlds, ∀ᶠ n in atTop, ((symmetric r).action w n).OneWay w.oracle (hardness n) :=
  (symmetric r).eventually_oneWay resists (eventually_two_mul_hardness_le.mono fun _ => hasLargeClasses _)

/-- In almost all worlds the action is pseudorandom. -/
theorem eventually_pseudorandom (r : ℕ → ℕ) :
    ∀ᶠ w in towers.hashing.worlds, ∀ᶠ n in atTop, ((symmetric r).action w n).Pseudorandom w.oracle (hardness n) :=
  (symmetric r).eventually_pseudorandom resists <| eventually_two_mul_hardness_le.mono fun n le =>
    mergesOrbits _ (one_div_le_one_div_of_le (mul_pos two_pos (hardness_pos n)) le)

/-- With `2 ^ (n / 10)` orbits, each of them is small. -/
theorem eventually_orbitMass_le (w : towers.hashing.World) :
    ∀ᶠ n in atTop, ∀ x, ((symmetric (· / 10)).action w n).orbitMass x ≤ 1 / hardness n := by
  filter_upwards [eventually_two_mul_hardness_le] with n le
  have pos := hardness_pos n
  exact Action.orbitMass_le (by positivity) fun x mem =>
    (orbitMass_symmetric (by omega) w x mem).trans_le (one_div_le_one_div_of_le pos (by linarith))

/-- **Theorem 1.1(a).** -/
theorem eventually_hasHardAction : ∀ᶠ w in towers.hashing.worlds, w.oracle.HasHardAction hardness := by
  filter_upwards [(symmetric (· / 10)).eventually_efficient, eventually_oneWay (· / 10), eventually_pseudorandom (· / 10)]
    with w efficient oneWay pseudorandom
  exact ⟨_, efficient, oneWay.and (pseudorandom.and (eventually_orbitMass_le w))⟩

end OneWayActions.Vectors
