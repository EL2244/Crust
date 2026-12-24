import RandomWiring.RandomMatrix.Cipher

/-!
# The assumption on the cipher with a random matrix

The assumption depends on the later rounds, since without them an attacker finds the key. And an attacker has to do some
work, since a blind guess is almost never right.
-/

namespace RandomWiring.Sanity
open Complexity Cryptography RandomMatrix

variable {F : Type} [Words F] {a : ℕ}

theorem hasCirc_mulBits :
    HasCirc (fun z : BitMatrix F a × (Fin a → F) => mulBits z.1 z.2) (2 * (a * width F) ^ 2) := by
  have row (i : Fin a × Fin (width F)) := hasCirc_dotProduct_of_isProj
    ((IsProj.apply (δ := fun _ => Fin a × Fin (width F) → F2) i).comp
      (IsProj.id (α := BitMatrix F a × (Fin a → F))).fst)
    (IsProj.pi fun j : Fin a × Fin (width F) => ((IsProj.apply j.1).comp IsProj.id.snd).bit j.2)
  have entry (i : Σ _ : Fin a, Fin (width F)) :
      HasCirc (fun z : BitMatrix F a × (Fin a → F) => toBits (mulBits z.1 z.2 i.1) i.2)
        (2 * Fintype.card (Fin a × Fin (width F))) :=
    (row (i.1, i.2)).congr fun _ => congrFun (toBits.apply_symm_apply _) i.2
  refine (HasCirc.of_bits (f := fun z : BitMatrix F a × (Fin a → F) => mulBits z.1 z.2) entry).mono ?_
  simp only [len_fun, len_word, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

/-- With no later rounds, a circuit of polynomial size inverts the matrix and reads the key off one ciphertext. -/
theorem not_hidesKey_without_later_rounds (S : Equiv.Perm F) : ∃ c, ∀ (a : ℕ) (keys : Law (Fin a → F)),
    ¬HidesKey (matrixCipher S fun _ => .refl _) (invertibleMatrix F a) keys (c * (a * width F) ^ 5) := by
  obtain ⟨c, box⟩ : ∃ c, HasCirc S.symm c := ⟨_, HasCirc.table _⟩
  refine ⟨c + 2 + 21, fun a keys hides => ?_⟩
  let attack (z : BitMatrix F a × ((Fin a → F) → Fin a → F)) (j : Fin a) : F :=
    S.symm (mulBits (Noise.generalizedInverse z.1) (z.2 0) j)
  have boxes : HasCirc (fun (x : Fin a → F) j => S.symm (x j)) _ := .pi_const fun j => box.comp_proj (.apply j)
  have size : HasCirc attack _ := boxes.comp <| hasCirc_mulBits.comp₂ (t := 0) (hasCirc_inverse.comp_proj IsProj.id.fst)
    ((IsProj.apply (0 : Fin a → F)).comp IsProj.id.snd).hasCirc
  have finds (α : Mixer F a) (k) : attack (matrixOf α, matrixCipher S (fun _ => .refl _) (matrixOf α) k) = k := by
    funext j
    simp [attack, matrixCipher, inverse_matrixOf, mulBits_matrixOf]
  have rarely := hides attack <| size.mono <| by
    have words := Nat.mul_le_mul_right c
      ((Nat.le_mul_of_pos_right a (width_pos (F := F))).trans (Nat.le_self_pow (n := 5) (by omega) _))
    have square : (a * width F) ^ 2 ≤ (a * width F) ^ 5 := by
      obtain zero | pos := (a * width F).eq_zero_or_pos
      · simp [zero]
      · exact Nat.pow_le_pow_right pos (by omega)
    rw [Fintype.card_fin]
    linarith
  rw [invertibleMatrix_eq, Law.pr_prod] at rarely
  simp only [ex_law, finds, Law.pr_true, Law.ex_const] at rarely
  linarith

/-- A guess that depends only on the matrix is equal to a uniform key with probability `2 ^ (-n)`. -/
theorem pr_blind_guess (guess : BitMatrix F a → Fin a → F) :
    (((invertibleMatrix F a).prod (unif _)).pr fun (A, k) => k = guess A) = 1 / 2 ^ (a * width F) := by
  simp only [Law.pr_prod, pr_unif_eq, Law.ex_const]
  rw [card_eq_two_pow_len]
  simp

end RandomWiring.Sanity
