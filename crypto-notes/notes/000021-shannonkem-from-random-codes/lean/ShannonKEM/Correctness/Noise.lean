import ShannonKEM.Bridge.Means
import ShannonKEM.GeneralForm.Channel
import ShannonKEM.Hashing.Inputs
/-!
# What the recipient sees

The map `strip` removes the matrix from a syndrome of the sender, as in Diffie–Hellman. What is left
of a component is the codeword of the selected slot, plus the noise bits. So an exchange fails only
if the message is not decodable.
-/
noncomputable section
namespace ShannonKEM.KEM.Correctness
open Sum Params Bridge
variable {P : Params} (X : P.Implementation) (H : P.Hash) (sk : P.SecretKey)

theorem flat_entry {n m : ℕ} (y : Fin n → Bits (Fin m)) (j : Fin n) (i : Fin m) :
    flat y (j * m + i) = y j i := by
  have row : (j * m + i) / m = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ i.pos, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have column : (j * m + i) % m = i := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
  simp only [flat, row, column, j.2, i.2, and_self, dite_true]

theorem selectedSlot_lt (W : ℕ → ℕ → Bit) (μ : Bits (Fin P.m)) (j : Fin P.ℓB) :
    P.code.selectedSlot W μ j < P.slots := by
  rw [Slots.MessageCode.selectedSlot, Slots.MessageCode.slotNumber, Nat.div_add_mod']
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (toNumber_lt _ _) _) (Nat.mul_le_mul_left _ j.2)

/-- The decoding table: `strip` of every slot string. -/
def decodingTable : ℕ → ℕ → Bit := fun s i =>
  flat (fun s : Fin P.slots => strip sk (row H sk.seed (P.k + s))) (s * P.ℓA + i)

theorem strip_add (y z : Bits (Fin P.k ⊕ Fin P.ℓA)) :
    strip sk (y + z) = strip sk y + strip sk z := by
  funext i
  simp only [strip, dotProduct, Pi.add_apply, Function.comp_apply, add_mul, Finset.sum_add_distrib]
  exact add_add_add_comm ..

/-- Both parties know `wᵀ A v`, so it cancels. -/
theorem strip_syndrome (f : P.SecretVector) (i : Fin P.ℓA) :
    strip sk (syndrome (extendedMatrix H (publicKey H sk)) f) i =
      (sk.vectors i ∘ inl) ⬝ᵥ (f ∘ inr) + (f ∘ inl) ⬝ᵥ (sk.vectors i ∘ inr) := by
  have cancel : ∀ a b c d : Bit, c = d → 0 + (a + c) + (b + d) = a + b := by decide
  simp only [strip, syndrome, extendedMatrix, publicKey, Sum.elim_comp_inl, Matrix.mulVec, dotProduct,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.transpose_apply, Matrix.of_apply,
    Pi.add_apply, Pi.zero_apply, Function.comp_apply, elim_inl, elim_inr, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  refine cancel _ _ _ _ (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..

theorem strip_mask (tag : Bits (Fin 1856)) (s : ℕ) (i : Fin P.ℓA) :
    strip sk (mask H tag s) i = masks H tag s i := by
  simp only [strip, mask, dotProduct, Function.comp_apply, elim_inl, elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, slice, Nat.zero_add]

theorem component_encryptWith (pk : P.PublicKey) (x : P.Point) (c : ℕ → Bit) (j : Fin P.ℓB) :
    component (encryptWith H pk x c) j =
      syndrome (extendedMatrix H pk) (P.sample c 2176 j) +
        (row H (pk ∘ inl) (P.k + P.code.selectedSlot (masks H (slice c 320)) (x ∘ inr) j) +
          mask H (slice c 320) (P.code.selectedSlot (masks H (slice c 320)) (x ∘ inr) j)) := rfl

/-- The recipient finds the message if it is decodable from the codewords plus the noise. -/
theorem decrypt_of_decodable (x : P.Point) (c : ℕ → Bit) (decodable : P.code.Decodable
    (masks H (slice c 320)) (decodingTable H sk) (P.code.received (masks H (slice c 320))
    (decodingTable H sk) sk.vectors (P.sample c 2176) (x ∘ inr)) (x ∘ inr)) :
    X.decrypt H sk (encryptWith H (publicKey H sk) x c) = x ∘ inr := by
  refine Eq.trans ?_ (X.admissible _ _ _ _ decodable)
  refine congrArg (fun y => X.decode (masks H (slice c 320)) (decodingTable H sk)
    (flat y)) ?_
  funext j i
  rw [component_encryptWith, strip_add, strip_add, Pi.add_apply,
    Pi.add_apply, strip_syndrome, strip_mask, add_comm, decodingTable,
    flat_entry _ ⟨_, selectedSlot_lt (masks H (slice c 320)) (x ∘ inr) j⟩]
  rfl

theorem relabel_relabel (pk : P.PublicKey) (ct : P.Ciphertext) :
    X.relabel pk (X.relabel pk ct) = ct :=
  funext fun _ => (by decide : ∀ a b : Bit, a + b + b = a) _ _

theorem decaps_of_decrypt (x : P.Point)
    (h : X.decrypt H sk (encrypt H (publicKey H sk) x) = x ∘ inr) :
    X.decaps H sk (X.encaps H (publicKey H sk) x).1 = (X.encaps H (publicKey H sk) x).2 := by
  have point : (saltOf (encrypt H (publicKey H sk) x) ⧺ x ∘ inr) = x := by
    funext i
    cases i <;> rfl
  simp only [Implementation.decaps, Implementation.encaps, relabel_relabel, Implementation.recover,
    h, point, ite_true, Option.getD_some]

end ShannonKEM.KEM.Correctness
