import Standards.Sp80038aAdd.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Bounds.Defs

/-! What the addendum asserts of the order of the ciphertext bits, and that encryption undoes decryption. -/
namespace Standards.Sp80038aAdd
open Sp80038a

/-- The `n` of step 1 is the smallest integer with `n b ≥ l`. -/
theorem count_least (l b : Nat) [NeZero b] : IsLeast {n | n * b ≥ l} (count l b) :=
  ⟨le_ceilDiv_mul l b, fun _ => ceilDiv_le⟩

/-- From two blocks on, CBC-CS1 is CBC on the plaintext and zeros, without the last `b - d` bits of `C_(n-1)`, and the
inverse cipher of `C_n` ends with these bits. -/
theorem CBC_CS1_Encrypt_steals {b n d : Nat} [NeZero b] (CIPH_K CIPH_K_inv : Block b → Block b) (IV : Block b)
    (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (P : Bits) (hn : 2 ≤ n) (hd : 1 ≤ d ∧ d ≤ b) (l : len(P) = (n - 1) * b + d) :
    have : n * b = (n - 1) * b + b := by rw [← Nat.succ_mul]; congr 1; omega
    have := Nat.le_mul_of_pos_left b (show 0 < n - 1 by omega)
    let C := CBC_Encryption CIPH_K IV (segments n b (P ++ zeros (b - d)))
    (CBC_CS1_Encrypt CIPH_K IV P).toList = (first (n - 2) C.toList).flatten.toList ++ MSB d C⟦n - 1⟧ ++ C⟦n⟧ ∧
      LSB (b - d) (CIPH_K_inv C⟦n⟧) = LSB (b - d) C⟦n - 1⟧ := by
  obtain ⟨rfl, rfl⟩ := count_rest_unique l (by omega)
  intro _ _
  have : segments _ b (P ++ zeros (b - rest len(P) b)) = padded (.ofBits b P) := by
    rw [← segments_flatten (padded _) (by simp)]; congr 1
    simp only [padded, flatten_cast, flatten_push, Vector.toList_cast, Vector.toList_append, ← List.append_assoc]
    rw [← Vector.toList_append, ← Blocks.toBits, toBits_ofBits]
  simp only [this]
  refine ⟨CBC_CS1_Encrypt_eq _ _ _ _ (by omega) .., ?_⟩
  ext i hi
  simp only [getElem_LSB, Vector.getElem_toList, Vector.length_toList, getElem_last _ _ _ inv _ hn _ _ (by omega)]
  rw [dif_no (by omega), Bool.false_xor]

/-- From two blocks on, CBC-CS3 returns the parts of the result of CBC-CS1 with the last two swapped. -/
theorem CBC_CS3_Encrypt_swap {b : Nat} [NeZero b] (CIPH_K : Block b → Block b) (IV : Block b) (P : Bits) (h)
    (two : b < len(P)) : ∃ head Cn₁' Cn : Bits, len(Cn₁') = rest len(P) b ∧ len(Cn) = b ∧
      (CBC_CS1_Encrypt CIPH_K IV P h).toList = head ++ Cn₁' ++ Cn ∧
      (CBC_CS3_Encrypt CIPH_K IV P h).toList = head ++ Cn ++ Cn₁' := by
  have := step1 _ _ h
  refine ⟨_, _, _, ?_, ?_, parts_append (i := (count len(P) b - 2) * b) (j := rest len(P) b) (k := b) _ (by bound), ?_⟩
  · simp
  · simp
  · simp only [CBC_CS3_Encrypt, dif_no (show ¬count len(P) b = 1 by omega), Vector.toList_cast, Vector.toList_append]

/-- CBC-CS3 does not extend CBC, as blocks of one bit and the identity show. -/
theorem CBC_CS3_ne_CBC : (CBC_CS3_Encrypt (b := 1) id #v[0] [0, 1]).toList ≠
    (CBC_Encryption id #v[0] (segments 2 1 [0, 1])).flatten.toList := by decide +kernel

variable {b : Nat} [NeZero b] (CIPH_K CIPH_K_inv : Block b → Block b) (IV : Block b)

/-- On one block, CBC-CS3 is CBC-CS1 and so CBC. -/
theorem CBC_CS3_one (X : Bits) (h) (one : len(X) = b) :
    CBC_CS3_Encrypt CIPH_K IV X h = CBC_CS1_Encrypt CIPH_K IV X h ∧
    CBC_CS3_Decrypt CIPH_K_inv IV X h = CBC_CS1_Decrypt CIPH_K_inv IV X h := by
  have := Nat.pos_of_neZero b
  have := (count_rest_unique (b := b) (l := len(X)) (n := 1) (u := b) (by simpa) (by omega)).1
  simp only [CBC_CS3_Encrypt, CBC_CS3_Decrypt, dif_yes this.symm, and_self]

omit [NeZero b] in
/-- On the finitely many strings of one length, a left inverse is a right inverse. -/
private theorem inverse (f g : (X : Bits) → b ≤ len(X) → Vector Bool len(X))
    (left : ∀ P h h', (g (f P h) h').toList = P) (C : Bits) (h h') : (f (g C h) h').toList = C := by
  have : Finite (Vector Bool len(C)) :=
    .of_injective (fun X (i : Fin len(C)) => X[i]) fun _ _ e => Vector.ext fun i hi => congrFun e ⟨i, hi⟩
  let F (X : Vector Bool len(C)) : Vector Bool len(C) := (f X (by simpa)).cast (by simp)
  have inj : Function.Injective F := fun X Y e => Vector.toList_inj.1 (by
    rw [← left X (by simpa) (by simpa), ← left Y (by simpa) (by simpa)]
    exact congr_string g (congrArg Vector.toList e :) ..)
  obtain ⟨X, e⟩ := Finite.injective_iff_surjective.1 inj (first len(C) C)
  have e : (f X (by simpa)).toList = C := by simpa [F, Vector.toList_cast] using congrArg Vector.toList e
  exact (congr_string f ((congr_string g e.symm _ (by simpa)).trans (left ..)) ..).trans e

variable (inv : ∀ X, CIPH_K_inv (CIPH_K X) = X) (C : Bits)
include inv

theorem CBC_CS1_Encrypt_Decrypt (h h') :
    (CBC_CS1_Encrypt CIPH_K IV (CBC_CS1_Decrypt CIPH_K_inv IV C h) h').toList = C :=
  inverse (CBC_CS1_Encrypt CIPH_K IV · ·) (CBC_CS1_Decrypt CIPH_K_inv IV · ·) (CBC_CS1_Decrypt_Encrypt _ _ _ inv) ..

theorem CBC_CS2_Encrypt_Decrypt (h h') :
    (CBC_CS2_Encrypt CIPH_K IV (CBC_CS2_Decrypt CIPH_K_inv IV C h) h').toList = C :=
  inverse (CBC_CS2_Encrypt CIPH_K IV · ·) (CBC_CS2_Decrypt CIPH_K_inv IV · ·) (CBC_CS2_Decrypt_Encrypt _ _ _ inv) ..

theorem CBC_CS3_Encrypt_Decrypt (h h') :
    (CBC_CS3_Encrypt CIPH_K IV (CBC_CS3_Decrypt CIPH_K_inv IV C h) h').toList = C :=
  inverse (CBC_CS3_Encrypt CIPH_K IV · ·) (CBC_CS3_Decrypt CIPH_K_inv IV · ·) (CBC_CS3_Decrypt_Encrypt _ _ _ inv) ..

end Standards.Sp80038aAdd
