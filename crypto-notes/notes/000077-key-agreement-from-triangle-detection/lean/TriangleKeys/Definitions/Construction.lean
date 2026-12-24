import TriangleKeys.Definitions.Security
import Shared.Algebra.Fields.Cyclotomic
import Shared.Algebra.Fields.Existence

/-!
# The protocol (Constructions 2.1 and 8.4)

An *index* is a string of `ℓ` bits, so there are `L = 2 ^ ℓ` of them. Public tables assign a value to each index. Each party
computes the values of about `√L` secret indices, and an index that they have in common is the source of their bit.
-/

noncomputable section
namespace TriangleKeys

/-! ## The field of the values -/

section
open Polynomial

/-- Half of `κ`, where `κ` is the least number of the form `2 · 3 ^ j` with `κ ≥ ℓ ^ 2`. -/
def halfDegree (ℓ : ℕ) : ℕ := 3 ^ Nat.clog 3 ((ℓ ^ 2 + 1) / 2)

/-- The polynomial `z ^ κ + z ^ (κ / 2) + 1`. -/
def modulus (ℓ : ℕ) : F2[X] := X ^ (2 * halfDegree ℓ) + X ^ halfDegree ℓ + 1

theorem monic_modulus (ℓ : ℕ) : (modulus ℓ).Monic := monic_trinomial (Nat.pow_pos three_pos)

instance (ℓ : ℕ) : Fact (Irreducible (modulus ℓ)) := ⟨irreducible_trinomial_two _⟩

/-- The field with `2 ^ κ` elements. -/
def 𝕂 (ℓ : ℕ) : Type := AdjoinRoot (modulus ℓ)

variable {ℓ : ℕ}

instance : Field (𝕂 ℓ) := inferInstanceAs (Field (AdjoinRoot (modulus ℓ)))
instance : Finite (𝕂 ℓ) := AdjoinRoot.finite_of_ne_zero (monic_modulus ℓ).ne_zero

/-- The `κ` coefficients of an element. -/
def 𝕂.coefficients (x : 𝕂 ℓ) : Str (2 * halfDegree ℓ) := fun k => (AdjoinRoot.modByMonicHom (monic_modulus ℓ) x).coeff k

instance : Written (𝕂 ℓ) := .via 𝕂.coefficients

end

/-! ## Merkle's protocol with a sum over public tables in place of the oracle -/

/-- The number `m = ⌈√L log L⌉` of indices that a party draws. (The maximum matters only for `ℓ = 0`.) -/
def listLength (ℓ : ℕ) : ℕ := max 1 ⌈√(2 ^ ℓ) * ℓ⌉₊

/-- The places in a party's list. -/
abbrev Place (ℓ : ℕ) : Type := Fin (listLength ℓ)

/-- A uniform sequence of `m` distinct indices. (There is one, except for `ℓ = 3`.) -/
def distinctIndices (ℓ : ℕ) : Law (Place ℓ → Str ℓ) := (unif (Place ℓ → Str ℓ)).cond Function.Injective

/-- An *instance* consists of the tables and a vector `u` with an entry for each index. -/
abbrev Instance (Tables : Type) (ℓ : ℕ) : Type := Tables × (Str ℓ → 𝕂 ℓ)

/-- Alice sends an instance and a list of values. Bob answers with a place and a string, or says that no value matches. -/
abbrev Transcript (Tables : Type) (ℓ : ℕ) : Type := (Instance Tables ℓ × (Place ℓ → 𝕂 ℓ)) × Option (Place ℓ × Str ℓ)

open Classical in
/-- The first `j` such that `mine j` is in the list, together with the first place of this value in the list. -/
def firstMatch {N : ℕ} {V : Type} (mine list : Fin N → V) : Option (Fin N × Fin N) :=
  Fin.findSome? fun j => (Fin.find? fun π => list π = mine j).map fun π => (j, π)

section
variable {ℓ : ℕ} {Tables : Type} [Finite Tables] [Nonempty Tables] (sum : Tables → Str ℓ → 𝕂 ℓ)

/-- The *value* `F(i)` of an index. -/
def value (I : Instance Tables ℓ) (i : Str ℓ) : 𝕂 ℓ := I.2 i + sum I.1 i

/-- **Construction 8.4.** Alice sends a uniform instance and the values of her indices. Bob points to a value that one of
his own indices has, and sends a uniform string `r`. Each outputs the inner product of `r` with its index of that value. -/
def merkle : Protocol (Instance Tables ℓ × (Place ℓ → 𝕂 ℓ)) (Place ℓ → Str ℓ) (Option (Place ℓ × Str ℓ)) where
  alice := ((unif (Instance Tables ℓ)).prod (distinctIndices ℓ)).map fun (I, indices) =>
    ((I, fun π => value sum I (indices π)), indices)
  bob := fun (I, list) => ((distinctIndices ℓ).prod (unif (Str ℓ))).map fun (indices, r) =>
    match firstMatch (fun j => value sum I (indices j)) list with
    | some (j, π) => (some (π, r), r ⬝ᵥ indices j)
    | none => (none, 0)
  aliceBit
    | (indices, some (π, r)) => r ⬝ᵥ indices π
    | (_, none) => 0

/-- An *inverter* receives a uniform instance and the value of a uniform index. This is the probability that it outputs an
index with that value. -/
def inversion (inverter : Instance Tables ℓ × 𝕂 ℓ → Law (Str ℓ)) : ℝ :=
  (unif (Instance Tables ℓ × Str ℓ)).ex fun (I, i) => (inverter (I, value sum I i)).pr (value sum I · = value sum I i)

end

/-- Inverters of cost `n ^ σ` succeed with a polynomially small probability, at the given sizes. -/
def OneWay (m : Model) (sizes : Sizes) {ℓ : ℕ → ℕ} {Tables : ℕ → Type} [∀ n, Written (Tables n)] [∀ n, Finite (Tables n)]
    [∀ n, Nonempty (Tables n)] (sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)) (σ : ℝ) : Prop :=
  ∃ ξ > (0 : ℝ), ∀ inverter : ∀ n, Instance (Tables n) (ℓ n) × 𝕂 (ℓ n) → Law (Str (ℓ n)), HasCost m (· ^ σ) inverter →
    sizes.Satisfy fun n => inversion (sum n) (inverter n) < (n : ℝ) ^ (-ξ)

/-! ## Three square matrices -/

abbrev Square (ℓ : ℕ) : Type := Matrix (Str ℓ) (Str ℓ) (𝕂 ℓ)
abbrev Matrices (ℓ : ℕ) : Type := Square ℓ × Square ℓ × Square ℓ

/-- The diagonal of `XYZ`, for matrices of side `s`. A side that is not a power of two is rounded up. -/
def triangleSum (s : ℕ) : Matrices (Nat.clog 2 s) → Str (Nat.clog 2 s) → 𝕂 (Nat.clog 2 s) :=
  fun (X, Y, Z) i => (X * Y * Z) i i

/-- **Construction 2.1.** -/
def triangleProtocol (s : ℕ) := merkle (triangleSum s)

end TriangleKeys
