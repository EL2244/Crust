import ShannonKEM.Hashing.Dependence
/-!
# What the runs have in common

Runs can share a table only if they agree on what is in it. So the solver has one hash function `H₀` as a
constant, of which it stores a few values, and each run completes these by a random function `R` of its
own. The stored values are the rows, the stream and the masks of one point `x₀`, and the chain sum and
the pre-key of every challenge.

The chains themselves are too long to store. Instead the run makes the shares along the chain of a
challenge telescope to the stored sum.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Params
variable {P : Params} {S : ℕ} (seed : Seed) (xs : Fin S → P.Point) (x₀ : P.Point)

/-! ## Chains with given sums -/

/-- The block that has the share `u`, and zeros elsewhere. -/
def asShare (u : Bits (Fin 256)) : Bits (Fin 1088) :=
  fun o => if 208 ≤ o.1 ∧ o.1 < 416 then bitAt u (o.1 - 208) else 0

/-- The input asks for a step of the chain of a challenge, with any link. -/
def IsChainStep (q : Bits P.HashInput) : Prop :=
  useOf q = 6 ∧ seedOf q = seed ∧ blockOf q < P.κ ∧ ∃ s, xs s = pointOf q

/-- The value of `R` that holds the link with which the chain of `x` reaches step `j`, and the sum of
the shares so far. For `j = 0` it is the value for the end of the chain. -/
def stepBefore (R : P.Hash) (x : P.Point) (j : ℕ) : Bits (Fin 1088) :=
  R (hashInput 6 (if j = 0 then P.κ - 1 else j - 1) seed 0 x)

/-- `R`, changed so that the chain of each challenge `x` has the sum `sums x`. -/
def withSums (sums : P.Point → Bits (Fin 256)) (R : P.Hash) : P.Hash := fun q =>
  if IsChainStep seed xs q then
    let before := stepBefore seed R (pointOf q) (blockOf q)
    R (hashInput 6 (blockOf q) seed (linkOf q + if blockOf q = 0 then 0 else piece 0 before) (pointOf q)) +
      asShare (piece 208 before + if blockOf q = 0 then sums (pointOf q) else 0)
  else R q

/-! ## The stored blocks -/

/-- The input asks for a block of the matrix or of a slot string. -/
def IsRowInput (q : Bits P.HashInput) : Prop :=
  (useOf q = 1 ∧ seedOf q = seed ∧ linkOf q = 0 ∧ pointOf q = 0) ∧
    blockOf q % 2 ^ 32 < P.k + P.slots ∧ 1088 * (blockOf q / 2 ^ 32) < P.k + P.ℓA

/-- The input for a block of the sender's randomness at the point `x`. -/
def coinsInput (H : P.Hash) (x : P.Point) (block : ℕ) : Bits P.HashInput :=
  hashInput 5 block seed (chainSum H seed x) x

variable (P) in
/-- The input for a block of the masks, if the tag begins with `start`. -/
def masksInput (start : Bits (Fin 640)) (block : ℕ) : Bits P.HashInput :=
  hashInput 2 block (slice (bitAt start) 0) 0 (slice (bitAt start) 320 ⧺ slice (bitAt start) 576)

/-- The part of the tag of `x` from which its masks are hashed. -/
def tagStart (H : P.Hash) (x : P.Point) : Bits (Fin 640) := slice (bitAt (H (coinsInput seed H x 0))) 320

/-- The input asks for a block of the stream of `x₀`, other than the end of its tag, or of its masks. -/
def IsStreamInput (H₀ : P.Hash) (q : Bits P.HashInput) : Prop :=
  ∃ block < 2 ^ 16,
    block ≠ 1 ∧ q = coinsInput seed H₀ x₀ block ∨ q = masksInput P (tagStart seed H₀ x₀) block

/-- Bit `o` of the answer to `q` is the same in all runs. -/
def IsFrozen (H₀ : P.Hash) (q : Bits P.HashInput) (o : Fin 1088) : Prop :=
  IsRowInput seed q ∨ IsStreamInput seed x₀ H₀ q ∨ o.1 < 320 ∧ ∃ s, q = coinsInput seed H₀ (xs s) 0

/-- **The hash function of a run**, before the change of the tags. -/
def freeze (H₀ R : P.Hash) : P.Hash := fun q o =>
  if IsFrozen seed xs x₀ H₀ q o then H₀ q o else withSums seed xs (chainSum H₀ seed) R q o

end ShannonKEM.KEM.Simulation
