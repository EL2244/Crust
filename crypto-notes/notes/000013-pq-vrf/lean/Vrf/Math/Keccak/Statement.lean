import Mathlib
import Standards.Fips202.Fast
/-! # Keccak's rounds as polynomials

The steps are written over any commutative ring K, which is meant to have characteristic 2. Their tables are those of FIPS 202
in note 000014, and on bits they are its rounds. -/
namespace Vrf.Keccak
variable {K : Type} [CommRing K]

/-- `A x y z` is A[x, y, z]. -/
abbrev State (K : Type) := Fin 5 → Fin 5 → Fin 64 → K
def lane (x y : Fin 5) : ℕ := x + 5 * y
def bitOf (w : ℕ) (z : Fin 64) : K := if w.testBit z then 1 else 0
/-- The offsets of ρ, and the 24 round constants as numbers. -/
def RHO (x y : Fin 5) : Fin 64 := .ofNat 64 (Standards.Fips202.offset x y)
def RC : List ℕ := (List.range 24).map fun r : ℕ => Standards.natOfBitsLsb ((List.range 64).map (Standards.Fips202.RC 1600 r))
def theta (A : State K) : State K := fun x y z => A x y z + ∑ y', A (x - 1) y' z + ∑ y', A (x + 1) y' (z - 1)
def rhoStep (A : State K) : State K := fun x y z => A x y (z - RHO x y)
def piStep (A : State K) : State K := fun x y z => A (x + 3 * y) x z
def chi (A : State K) : State K := fun x y z => A x y z + (A (x + 1) y z + 1) * A (x + 2) y z
def iota (c : ℕ) (A : State K) : State K := fun x y z => A x y z + if x = 0 ∧ y = 0 then bitOf c z else 0
def round (r : ℕ) (A : State K) : State K := iota (RC.getD r 0) (chi (piStep (rhoStep (theta A))))
/-- The rounds a, …, a + n − 1 of the 24. -/
def fwd (a : ℕ) : ℕ → State K → State K
  | 0, A => A
  | n + 1, A => round (a + n) (fwd a n A)
/-- Bit 64(x + 5y) + z of the state string. -/
def bit (A : State K) (i : ℕ) : K := A (.ofNat 5 (i / 64)) (.ofNat 5 (i / 320)) (.ofNat 64 i)

/-- A state of bits as the string of FIPS 202. -/
def string (A : State (ZMod 2)) : Vector Bool 1600 := .ofFn fun i => bit A i = 1
open Standards.Fips202 in
/-- On bits, round r is Rnd, and the last n rounds are KECCAK-p[1600, n]. Every string is that of one state. -/
def Standard : Prop := string.Bijective ∧ ∀ A, (∀ r < 24, toStateArray (string (round r A)) = Rnd (toStateArray (string A)) r) ∧
  ∀ n ≤ 24, string (fwd (24 - n) n A) = KECCAK_p 1600 n (string A)
end Vrf.Keccak
