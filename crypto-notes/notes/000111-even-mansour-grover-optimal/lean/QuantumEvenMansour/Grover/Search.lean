import Shared.Quantum.Algorithms.Classical
import QuantumEvenMansour.Definitions
import QuantumEvenMansour.Grover.Rotation

/-! # The queries that Grover's key search makes

The workspace holds a guess of the key. To mark the guesses under which `x` encrypts to `y`, we encrypt `x`, change the sign
if the result is `y`, and erase the intermediate values. That takes two queries for each round. -/

namespace QuantumEvenMansour.Grover
open Equiv Matrix Shared.Quantum
variable {W Key : Type} [Fintype W] [DecidableEq W] [Fintype Key] [DecidableEq Key] {n r : ℕ}

/-- Two queries for each round apply a unitary that depends on the encryption of `x` with the rounds `P (index i)`. -/
theorem implements_on_ciphertext {m : ℕ} (k : Fin (m + 1) → Block n) (index : Fin m → Fin r) (x : Block n)
    {V : Block n → Op W} (unitary : ∀ y, IsUnitary (V y)) :
    QueryImplements oracle (fun P : Fin r → Perm (Block n) => V (cipher k (fun i => P (index i)) x)) (2 * m) := by
  induction m generalizing x with
  | zero =>
    simp only [cipher]
    exact QueryImplements.const (unitary _)
  | succ m ih =>
    simp only [cipher, Perm.mul_apply, coe_addRight]
    exact QueryImplements.on_value (fun (P : Fin r → Perm (Block n)) (x : Fin r × Bool × Block n) => bothWays (P x.1) x.2)
      (index 0, false, x + k 0) (V := fun P y => V (cipher (Fin.tail k) (fun i => P (index i.succ)) y)) (ih _ _)

theorem implements_marking (k : Key → Fin (r + 1) → Block n) (x y : Block n) :
    QueryImplements oracle (fun P => flipSign (proj fun K => cipher (k K) P x = y)) (2 * r) := by
  have sign (z : Block n) : IsUnitary (diagonal fun _ : Unit => if z = y then (-1 : ℂ) else 1) :=
    isUnitary_diagonal fun _ => by split_ifs <;> simp
  refine ((QueryImplements.controlled fun K => implements_on_ciphertext (k K) id x sign).submatrix
    (prodPUnit Key).symm (prodPUnit Key).symm).congr fun P => ?_
  ext K K'
  simp [flipSign_proj, controlled_apply, diagonal_apply]

theorem implements_search [Nonempty Key] (k : Key → Fin (r + 1) → Block n) (j : ℕ) (x y : Block n) :
    QueryImplements oracle (fun P => search (fun K => cipher (k K) P x = y) j) (j * (2 * r)) := by
  have projection : IsStarProjection (ketbra (uniformKet Key) (uniformKet Key)) :=
    ⟨by rw [IsIdempotentElem, mul_ketbra, ketbra_mulVec, isState_uniformKet.braket_self, one_smul], conjTranspose_ketbra _ _⟩
  exact ((implements_marking k x y).const_mul (IsIsometry.neg (isUnitary_flipSign projection))).pow j

end QuantumEvenMansour.Grover
