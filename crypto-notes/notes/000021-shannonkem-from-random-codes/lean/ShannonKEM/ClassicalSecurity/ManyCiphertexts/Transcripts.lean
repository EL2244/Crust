import ShannonKEM.Background.MatrixForm
import ShannonKEM.ClassicalSecurity.LocatingErrors.Dimensions
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.RareEvents
import ShannonKEM.Background.CloseMeans
/-!
# Many public keys and ciphertexts, as matrices

The solver puts its instance into one public key or one ciphertext, and makes all the others itself. It
knows the sender's vectors for those, so each bit of a ciphertext is a sum of a few bits of a public key.
-/
noncomputable section
namespace ShannonKEM.Basic
open Classical Sum
variable {P : Shape} {U S : ℕ} {X : Type} {V : Wires X}

/-- The matrix `Â` of a public key. -/
abbrev KeyMatrix (P : Shape) : Type := Table (Row P) (Fin P.k1)

/-- The components of a ciphertext. -/
abbrev CiphertextMatrix (P : Shape) : Type := Table (Fin P.lb) (Row P)

/-- The `S` challenges. Number `s` is for the key `N (dest s)`, with the sender's vectors `f s` and the
encoded message `cd s`. -/
def challengeMatrices (dest : Fin S → Fin U) (cd : Fin S → Cells P) (N : Fin U → KeyMatrix P) (f : Fin S → Noise P) :
    Fin S → CiphertextMatrix P := fun s => enc (N (dest s)) (f s) (cd s)

/-- If one key is on the wires and the others are constants, then a circuit has all keys. -/
theorem hasM_update (N0 : Fin U → KeyMatrix P) (u : Fin U) {N : X → KeyMatrix P} (hN : HasM V N) (u') :
    HasM V fun x => Function.update N0 u (N x) u' := by
  intro i j
  by_cases replaced : u' = u <;> simp only [Function.update_apply, replaced, ite_true, ite_false]
  · exact hN i j
  · exact .const _

/-- For fixed vectors of the sender, a bit of a challenge costs one gate more than their weight. -/
theorem challengeBit_cost (dest : Fin S → Fin U) (cd : Fin S → Cells P) {N : X → Fin U → KeyMatrix P}
    (hN : ∀ u, HasM V fun x => N x u) (f s j i) :
    C1 (P.tb + 1) V fun x => challengeMatrices dest cd (N x) f s j i := by
  refine sparse_dotProduct_cost (hN _ i) _ _ (le_of_le_of_eq ?_ (f s j).2)
  -- One half of a vector has no more ones than the whole.
  exact Nat.card_le_card_of_injective (fun b => ⟨inr b.1, b.2⟩)
    fun _ _ equal => Subtype.ext (inr.inj (congrArg Subtype.val equal))

end ShannonKEM.Basic
