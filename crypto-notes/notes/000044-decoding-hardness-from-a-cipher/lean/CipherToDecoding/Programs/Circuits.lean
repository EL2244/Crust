import CipherToDecoding.Programs.Defs

/-!
# A circuit can run a program

The size of the circuit is polynomial in the width of the program and the length of its input.
-/

namespace CipherToDecoding
open Complexity

variable {X : Type} [Bits X] {c m : ℕ}

/-- The values of all nodes are computed in the order of their depths. -/
theorem Program.hasCirc_value (P : Program X c m) : HasCirc P.value (m * ((m + 1) * (len X + 3))) := by
  have label (v u) : HasCirc (fun p : X × (P.Node → F2) => P.label v u p.1) (len X + 1) :=
    ((P.affine v u).hasCirc.comp_proj IsProj.id.fst).mono (by rw [len_F2, one_mul])
  have node (u) : HasCirc (fun p : X × (P.Node → F2) => p.2 u) 0 := ((IsProj.apply u).comp IsProj.id.snd).hasCirc
  refine (HasCirc.rank (δ := fun _ => F2) P.depth
    (step := fun v p => P.label v none p.1 + ∑ u, P.label v (some u) p.1 * p.2 u) (fun v => ?_)
    (fun v x w w' same => ?_) P.value_eq).mono (Nat.mul_le_mul_right _ P.card_le)
  · refine ((label v none).op (· + ·) (HasCirc.sum Finset.univ fun u _ => (label v (some u)).mul (node u))).mono ?_
    rw [len_F2, Finset.card_univ]
    linarith [Nat.mul_le_mul_right (len X + 3) P.card_le]
  · refine congrArg (P.label v none x + ·) (Finset.sum_congr rfl fun u _ => ?_)
    rcases lt_or_ge (P.depth u) (P.depth v) with h | h
    · exact congrArg _ (same u h)
    · simp only [P.acyclic v u x h, zero_mul]

end CipherToDecoding
