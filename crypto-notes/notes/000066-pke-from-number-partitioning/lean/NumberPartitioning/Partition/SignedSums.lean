import NumberPartitioning.Background.Calls
import NumberPartitioning.Background.Comparison
import Shared.Probability.Part

/-!
# Signed sums of points of a grid

The reals are truncated to `t` binary digits and scaled by `G = 2 ^ t`. A number then becomes an element of `ZMod G`, so that
it can be shifted modulo 1, and signed sums become integers.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset
variable {X ι : Type} [Bits X] [Fintype ι] {G q m s : ℕ} [NeZero G] [NeZero q]

/-- The sum of the numbers `A` with the signs `x`, in the integers. -/
def signedSum (x : ι → Coeff 1) (A : ι → ZMod G) : ℤ := ∑ i, (x i).val * (A i).val

/-- The absolute value of `y` is within `u` of `τ`. -/
def IsAbout (τ u : ℕ) (y : ℤ) : Prop := τ ≤ y.natAbs + u ∧ y.natAbs ≤ τ + u

/-- Uniform numbers, with the signs that `F` gives them. -/
def experiment (F : (ι → ZMod G) → Law (ι → Coeff 1)) : Law ((ι → ZMod G) × (ι → Coeff 1)) :=
  (unif (ι → ZMod G)).bind fun A => (F A).map (Prod.mk A)

/-- Given uniform numbers indexed by `ι`, a circuit of size `s` finds a signed sum of size about `τ`, with probability
`p`. -/
def FindsSum (G : ℕ) [NeZero G] (ι : Type) [Fintype ι] (τ u : ℕ) (p : ℝ) (s : ℕ) : Prop :=
  ∃ F : (ι → ZMod G) → Law (ι → Coeff 1), HasQuantumCirc F s ∧ p ≤ (experiment F).pr fun v => IsAbout τ u (signedSum v.2 v.1)

/-- Circuits that are run on disjoint blocks of a uniform list perform independent experiments. -/
theorem experiments_on_blocks {J κ : Type} [Fintype J] [Fintype κ] {place : J × κ → ι} (apart : place.Injective)
    (F : J → (κ → ZMod G) → Law (κ → Coeff 1)) :
    ((unif (ι → ZMod G)).bind fun A => (Law.pi fun j => F j fun k => A (place (j, k))).map
      fun x j => (fun k => A (place (j, k)), x j)) = Law.pi fun j => experiment (F j) := by
  have blocks : (law fun (A : ι → ZMod G) j k => A (place (j, k))) = unif (J → κ → ZMod G) :=
    (law_comp (law_restrict apart) fun (A : J × κ → ZMod G) j k => A (j, k)).trans
      (law_bijective (Equiv.curry _ _ _).bijective)
  simp only [experiment, Law.pi_bind, Law.pi_map]
  rw [← unif_pi, ← blocks]
  rfl

theorem natAbs_signedSum_le (x : ι → Coeff 1) (A : ι → ZMod G) : (signedSum x A).natAbs ≤ Fintype.card ι * G :=
  natAbs_sum_signs_le x fun i => (A i).val_lt.le

/-! ## Circuits -/

theorem hasCirc_natCast_val {f : X → ZMod G} (hq : q ≤ 2 ^ m) (hG : G ≤ 2 ^ m) (hf : HasCirc f s) :
    HasCirc (fun x => ((f x).val : ZMod q)) (s + opCost m) :=
  (hasCirc_rescale hG hq Nat.one_le_two_pow (Nat.zero_le _) Nat.one_le_two_pow hf).congr fun x => by
    rw [mul_one, add_zero, Nat.div_one]

omit [NeZero G] [NeZero q] in
theorem cast_signedSum (x : ι → Coeff 1) (A : ι → ZMod G) :
    (signedSum x A : ZMod q) = ∑ i, ((x i).val : ZMod q) * ((A i).val : ZMod q) := by
  simp only [signedSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

theorem hasTest_isAbout {y : X → ℤ} {τ u : ℕ} (hq : q ≤ 2 ^ m) (small : ∀ x, 2 * (y x).natAbs < q)
    (hy : HasCirc (fun x => (y x : ZMod q)) s) : HasTest (fun x => IsAbout τ u (y x)) (9 * (s + opCost m + m + 1)) := by
  have above (c : ℤ) := (hasTest_le_valMinAbs (c := c) hq hy).congr (p' := fun x => c ≤ y x) fun x => by
    rw [valMinAbs_intCast (small x)]
  refine ((((above (τ - u)).or (above (u - τ + 1)).not).and ((above (-τ - u)).and (above (τ + u + 1)).not)).mono
    (by omega)).congr fun x => ?_
  rw [IsAbout]
  omega

end NumberPartitioning
