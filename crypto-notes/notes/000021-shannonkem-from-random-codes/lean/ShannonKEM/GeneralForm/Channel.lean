import ShannonKEM.Definitions.Sampler
import ShannonKEM.GeneralForm.Decoding
import ShannonKEM.Specification.Equations
/-!
# The vectors of a key, and the bits that the recipient holds
-/
noncomputable section
namespace ShannonKEM
open Classical Sum

/-- The first of `r + 1` draws that passes the test `ok`, or the last draw if none does. -/
def Scheme.firstPassing {X : Type} (ok : X → Prop) : {r : ℕ} → (Fin (r + 1) → X) → X
  | 0, w => w 0
  | _ + 1, w => if ok (w 0) then w 0 else firstPassing ok fun i => w i.succ

namespace Slots
open Scheme

/-- The random bits for 100 draws of the vectors of a key. -/
abbrev Samples (l t : ℕ) : Type := Fin 100 → Fin (64 * (l * t)) → Bit

/-- The vectors of a key: the first draw that passes the overlap test, or else the last. -/
def sampleKey (k : ℕ) {l t : ℕ} (K : OverlapBounds) (x : Samples l t) :
    Table (Fin l) (Fin k ⊕ Fin k) :=
  firstPassing (PassesOverlapTest K) fun i => sampleVectors k l t (x i)

/-- The bits that the recipient holds: the codewords of the selected slots, plus the noise bits of
the vectors `e` of the key and `f` of the sender. -/
def MessageCode.received (C : MessageCode) (W T : ℕ → ℕ → Bit) {lm k : ℕ}
    (e : Table (Fin C.l) (Fin k ⊕ Fin k)) (f : Table (Fin (C.n * C.G)) (Fin k ⊕ Fin k))
    (μ : Fin lm → Bit) : ℕ → Bit :=
  flat fun j i => T (C.selectedSlot W μ j) i + W (C.selectedSlot W μ j) i +
    ((e i ∘ inl) ⬝ᵥ (f j ∘ inr) + (f j ∘ inl) ⬝ᵥ (e i ∘ inr))

end Slots
end ShannonKEM
