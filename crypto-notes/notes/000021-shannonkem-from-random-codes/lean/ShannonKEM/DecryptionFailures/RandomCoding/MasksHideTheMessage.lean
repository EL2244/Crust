import ShannonKEM.DecryptionFailures.Steps.BlockModel
import ShannonKEM.Specification.Fields.Linearity
import ShannonKEM.DecryptionFailures.OneBlock.Ranks
/-! This file reduces the distances in an inner block, for any message, to the case in which every
selected slot is 0, by an invertible change of the masks (`raw_eq`). It also proves that the masks,
the tie-breaking values and the 32-bit numbers that the inner blocks read from a uniform table of
bits are jointly uniform (`unif_row`). -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Sum Scheme ReedSolomon
variable {h u n G b l : ℕ}
/-- A string of `l` bits for each slot of each component of an inner block. -/
abbrev Book (G b l : ℕ) : Type := Fin G → Symbol b → Fin l → Bit
/-- This is the Hamming distance from the received strings to the codewords of the slots `p`, when
the slots `p0` were sent and the noise is `z`. -/
def raw (T Y : Book G b l) (z : Table (Fin G) (Fin l)) (p0 p : Fin G → Symbol b) : ℕ := ∑ c, Nat.card {x // T c (p c) x + Y c (p c) x ≠ T c (p0 c) x + Y c (p0 c) x + z c x}
/-- Renumber the slots so that the slots `p0` become 0. -/
def mv (p0 : Fin G → Symbol b) (Y : Book G b l) : Book G b l := fun c a => Y c (a + p0 c)
/-- Replace the mask of each slot other than 0 by the difference between its codeword and the
received string, when slot 0 is sent with the noise `z`. -/
def turn (T : Book G b l) (z : Table (Fin G) (Fin l)) (X : Book G b l) : Book G b l := fun c a x => if a = 0 then X c a x else T c a x + X c a x + (T c 0 x + X c 0 x + z c x)
/-- Renumbering is its own inverse, so it keeps the masks uniform. -/
theorem mv_mv (p0) (Y : Book G b l) : mv p0 (mv p0 Y) = Y := funext fun c => funext fun a => congrArg (Y c) (add_add ..)
/-- So is the change of the masks. -/
theorem turn_turn (T z) (X : Book G b l) : turn T z (turn T z X) = X := funext fun c => funext fun a => funext fun x => by
  simp only [turn, ite_true]; split; rfl
  exact (by decide : ∀ a b c : Bit, a + (a + b + c) + c = b) _ _ _
/-- After these two changes of the masks, the real distances are those of the model with the message
0. -/
theorem raw_eq (σ : Fin G → Num h u → Symbol b) (T Y : Book G b l) (z p0 r) : raw T Y z p0 (fun c => σ c r + p0 c) = dis (fun c => cn fun x => z c x = 1) σ (turn (mv p0 T) z (mv p0 Y)) r :=
  Fintype.sum_congr _ _ fun c => by
    split <;> rename_i q <;> refine cn_congr fun x => ?_
    · simp only [q, zero_add]; exact (by decide : ∀ a b : Bit, a ≠ a + b ↔ b = 1) _ _
    · simp only [turn, mv, ite_eq_right q, zero_add]; exact (by decide : ∀ a b : Bit, a ≠ b ↔ a + b = 1) _ _
attribute [local irreducible] avg
theorem slot_lt (i : Fin n) (c : Fin G) (a : Symbol b) : 2 ^ b * (i * G + c) + val a < 2 ^ b * (n * G) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (num_lt ..) _) (Nat.mul_le_mul_left (2 ^ b) (cell_lt i c))
/-- For a uniform table `g`, the following values of all the inner blocks are jointly uniform: the
masks, the tie-breaking value that starts at bit `u`, and the two 32-bit numbers that start at bits
`o` and `96 - o`. -/
theorem unif_row {o : ℕ} (ok : l ≤ 128 ∧ h + u ≤ 32 ∧ (o = 32 ∨ o = 64)) : Unif fun g : Table (Fin (2 ^ b * (n * G) + n)) (Fin 128) => (fun (i : Fin n) (x : Fin 32) => flat g ((2 ^ b * (n * G) + i) * 128 + (96 - o + x)),
    fun i : Fin n => (fun (c : Fin G) (a : Symbol b) (x : Fin l) => flat g ((2 ^ b * (i * G + c) + val a) * 128 + x), fun x : Fin h => flat g ((2 ^ b * (n * G) + i) * 128 + (u + x)), fun x : Fin 32 => flat g ((2 ^ b * (n * G) + i) * 128 + (o + x)))) := fun f => by
  let at' : Fin n × (Fin 32 ⊕ Fin G × Symbol b × Fin l ⊕ Fin h ⊕ Fin 32) → ℕ := fun
    | (i, inl x) => (2 ^ b * (n * G) + i) * 128 + (96 - o + x) | (i, inr (inl (c, a, x))) => (2 ^ b * (i * G + c) + val a) * 128 + x
    | (i, inr (inr (inl x))) => (2 ^ b * (n * G) + i) * 128 + (u + x) | (i, inr (inr (inr x))) => (2 ^ b * (n * G) + i) * 128 + (o + x)
  have := unif_flat (n := 2 ^ b * (n * G) + n) (m := 128) at' (by
    rintro ⟨i, j | ⟨c, a, j⟩ | j | j⟩ ⟨i', j' | ⟨c', a', j'⟩ | j' | j'⟩ q <;> simp only [at'] at q <;> (try have := slot_lt i c a) <;> (try have := slot_lt i' c' a') <;> first
      | omega
      | (have w := cell_inj (c := ⟨_, num_lt b (bitAt a)⟩) (c' := ⟨_, num_lt b (bitAt a')⟩) (show (i * G + c) * 2 ^ b + val a = (i' * G + c') * 2 ^ b + val a' by rw [Nat.mul_comm, Nat.mul_comm (i' * G + c')]; omega)
         have y := cell_inj w.1
         rw [Fin.ext y.1, y.2, val_inj (a := a) (congrArg Fin.val w.2), show j = j' from Fin.ext (by omega)])
      | (rw [show i = i' from Fin.ext (by omega), show j = j' from Fin.ext (by omega)]))
    (by rintro ⟨i, j | ⟨c, a, j⟩ | j | j⟩ <;> simp only [at'] <;> (try have := slot_lt i c a) <;> omega)
    fun H => f (fun i x => H (i, inl x), fun i => (fun c a x => H (i, inr (inl (c, a, x))), fun x => H (i, inr (inr (inl x))), fun x => H (i, inr (inr (inr x)))))
  exact this.trans (avg_inv _ (fun H p => p.2.elim (H.1 p.1) (Sum.elim (fun q => (H.2 p.1).1 q.1 q.2.1 q.2.2) (Sum.elim (H.2 p.1).2.1 (H.2 p.1).2.2)))
    (fun _ => funext fun | (_, inl _) => rfl | (_, inr (inl _)) => rfl | (_, inr (inr (inl _))) => rfl | (_, inr (inr (inr _))) => rfl) (fun _ => rfl) f)
end ShannonKEM.Slots
