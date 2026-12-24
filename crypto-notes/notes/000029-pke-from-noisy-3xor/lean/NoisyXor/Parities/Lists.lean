import NoisyXor.Notions
import Shared.Cryptography.ExtraGates.Probabilistic

/-! # Lists of candidates for the key -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography

/-- From `m` samples under a uniform key, a probabilistic circuit of size `s` computes a candidate for each element of `ι`.
The key is one of them, except with probability `δ`. -/
def ListsKey (G : GateSet) {k : ℕ} {X : Type} [Bits X] [Finite X] (tuple : Law (Fin k → X)) (P : Predicate k) (ι : Type)
    [Finite ι] (m s : ℕ) (δ : ℝ) : Prop :=
  ∃ R : (Fin m → (Fin k → X) × F2) → Law (ι → X → F2), HasProbCirc G R s ∧
    ((unif (X → F2)).ex fun x => (((sample tuple P x).iid (Fin m)).bind R).pr fun list => ∀ i, list i ≠ x) ≤ δ

end NoisyXor.Parities
