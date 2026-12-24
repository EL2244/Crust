import ShannonKEM.Definitions.MessageCode
/-!
# The message decoder

The paper's Algorithm 2, with any rule for ties. For each polynomial it ranks the symbols of every
inner block, sorts the blocks by their reliability, interpolates a polynomial for each allowed test
pattern, and keeps the nearest.
-/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Finset
variable {n : ℕ}

/-- A test pattern erases some inner blocks, and names the rank of a symbol in each of the
others. -/
abbrev TestPattern (n : ℕ) : Type := Fin n → Option ℕ

/-- The decoder tries the pattern `I`, if block `i` is number `place i` in its order of the
blocks. -/
def Level.Allows (L : Level) (place : Fin n → ℕ) (I : TestPattern n) : Prop :=
  let length i := ((I i).getD 0).size
  let longest := univ.sup length
  let kept := #{i | I i ≠ none}
  let changed := #{i | (I i).getD 0 ≠ 0}
  -- The unaltered blocks after the first altered one, plus those after the second.
  let x := ∑ i with I i = some 0, min 2 #{a | I a ≠ some 0 ∧ place a < place i}
  kept = L.k ∧
    (changed = 0 ∨ longest ≤ L.most ∧ ∑ i, length i + L.eta * longest ≤ L.budget changed x)

/-- Under some rule for ties, the decoder chooses the polynomial `c` for the metrics `s`. -/
def Level.Chooses (L : Level) (s : Fin n → Symbol L.h → ℕ) (pad : Fin n → Symbol L.h)
    (c : Fin L.k → Symbol L.h) : Prop :=
  ∃ place : Fin n ↪ ℕ,
    (∀ i j, place i < place j → reliability L.theta (s j) ≤ reliability L.theta (s i)) ∧
    let interpolated c := ∃ I, L.Allows place I ∧
      ∀ i rank, I i = some rank → symbolRank (s i) (pad i) (L.codeword c i) = rank
    interpolated c ∧
      ∀ c', interpolated c' → ∑ i, s i (L.codeword c i) ≤ ∑ i, s i (L.codeword c' i)

end ShannonKEM.ReedSolomon

namespace ShannonKEM.Slots.MessageCode

/-- Under some rule for ties, the decoder returns the message `μ`. The metrics are those of
`Decodable`. -/
def DecodesTo (C : MessageCode) (W T : ℕ → ℕ → Bit) (y : ℕ → Bit) {m : ℕ} (μ : Fin m → Bit) :
    Prop :=
  C.first.Chooses
    (fun (i : Fin C.n) a =>
      max C.first.lo (min C.first.clip (⨅ e, C.distance W T y i a e)))
    (fun i x => C.blockStream W i (C.second.h + x)) (C.firstPolynomial μ) ∧
  C.second.Chooses
    (fun (i : Fin C.n) e => max C.second.lo
      (min C.second.clip (C.distance W T y i (C.first.codeword (C.firstPolynomial μ) i) e)))
    (fun i x => C.blockStream W i x) (C.secondPolynomial μ)

end ShannonKEM.Slots.MessageCode
