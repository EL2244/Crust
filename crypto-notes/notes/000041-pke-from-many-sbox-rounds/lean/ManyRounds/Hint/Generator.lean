import Foundations.Math.Growth
import ManyRounds.Cipher.Prediction
import ManyRounds.Hint.Generator.SampledKeys
import ManyRounds.Hint.Generator.Stretching

/-! # A generator from the same cipher with smaller S-boxes

Garbling needs a generator whose seed is much shorter than the key of the cipher. We take the cipher at a smaller word
length, draw its S-boxes from uniform bits, and amplify the hardness of predicting one bit of the ciphertext. -/

noncomputable section
namespace ManyRounds
open Pke Generator Filter Classical

/-- With a sampled key, a bit of the ciphertext can't be predicted with error below 1/16. -/
theorem sampled_cipher_is_hard_to_predict {D u r q Z M : ℕ} {C : Design D u} (secure : PairsLookUniform (C.cipher r) q (Z + 1))
    (enough : M + 1 ≤ q) (entries : r * (D ^ 2 * 4 ^ u) ≤ M + 1)
    (birthday : 200 * (M + 1) ^ 2 ≤ Fintype.card (State D C.K)) (o : Idx (State D C.K)) :
    BlockCiphers.LargeSBoxes.HardToPredict (fun (tags : Tags C r) p => bit o (sampled C tags p)) M 16 Z := by
  intro P small
  have uniformKey := secure.mispredicts enough birthday o small
  have sampledKey := ex_cipher_le_ex_sampled C (r := r) (φ := fun E => predictionError P fun p => bit o (E p))
    ((Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left entries 2)).trans birthday) fun _ => Law.pr_nonneg _ _
  rw [pr_unif_prod]
  show _ ≤ (unif (Tags C r)).ex fun tags => predictionError P fun p => bit o (sampled C tags p)
  push_cast
  linarith

/-- Lemma 9.7. If the cipher with N words resists size 2^O(E), then seeds of N^O(1) bits can be stretched at the security
level E. -/
theorem cipher_gives_generators {r D : ℕ} (rounds : 0 < r) (wide : 300 * r ≤ D) : ∃ c, ∀ᶠ u in atTop,
    ∀ (C : Design D u) (n E : ℕ), (4 ^ u) ^ c ≤ n → u ≤ E → E ≤ 2 ^ u →
      PairsLookUniform (C.cipher r) ((4 ^ u) ^ (5 * D * r)) (2 ^ (c * E)) → HasGenerators n E := by
  obtain ⟨c, stretch⟩ := generators_of_hard_to_predict
  refine ⟨(c + 1) * (48 + 30 * D ^ 2), ?_⟩
  have growth : ∀ᶠ u : ℕ in atTop, r * D ^ 2 * (D ^ 2 * (2 * u)) ≤ 2 ^ u := by growth
  filter_upwards [growth, eventually_ge_atTop 1] with u growth pos C n E hn low high secure
  have four : 4 ^ u = 2 ^ (2 * u) := by rw [pow_mul]; rfl
  have root : 2 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by decide) u
  have two : 2 ≤ 4 ^ u := (Nat.le_self_pow (Nat.ne_of_gt pos) 2).trans root
  have power {a b : ℕ} (h : a ≤ b) : (4 ^ u) ^ a ≤ (4 ^ u) ^ b := Nat.pow_le_pow_right (by omega) h
  have square : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
  -- Keys and plaintexts have at most N² bits, and the size of the cipher is polynomial in the number N^(D²) of states.
  have stateLength : len (State D C.K) = D ^ 2 * (2 * u) := by
    rw [len_fun, len_fun, Design.card_cell, Fintype.card_fin, C.K.len_eq]
  have nonempty : 0 < D ^ 2 * (2 * u) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨o⟩ : Nonempty (Idx (State D C.K)) := Fintype.card_pos_iff.1 (by rwa [card_idx, stateLength])
  have total : r * (D ^ 2 * 4 ^ u) * (D ^ 2 * (2 * u)) ≤ (4 ^ u) ^ 2 :=
    calc _ = 4 ^ u * (r * D ^ 2 * (D ^ 2 * (2 * u))) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (growth.trans root)).trans (sq _).ge
  have entries := (Nat.le_mul_of_pos_right _ nonempty).trans total
  have inputs := (Nat.le_mul_of_pos_left _ (Nat.mul_pos rounds (Nat.mul_pos (by omega) (by omega)))).trans total
  have keys : len (Tags C r) ≤ (4 ^ u) ^ 2 := by
    rwa [len_fun, stateLength, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Design.card_cell, C.card_word]
  have cells : D ^ 2 ≤ (4 ^ u) ^ D ^ 2 := (Nat.lt_pow_self two).le
  have size := (IsProj.id.bit o).comp_circ (sampled_size C (r := r) (B := (4 ^ u) ^ D ^ 2) (by omega) (by omega)
    (Design.card_cell.trans_le cells) (C.card_word.trans_le (Nat.le_self_pow (by omega) _)) C.card_state.le)
  have level : 2 ^ (c * (E + 2 * u * 2 + 2 * u * D ^ 2 * 15)) + 1 ≤ 2 ^ ((c + 1) * (48 + 30 * D ^ 2) * E) := by
    have : E + 2 * u * 2 + 2 * u * D ^ 2 * 15 ≤ (48 + 30 * D ^ 2) * E := by linarith [Nat.mul_le_mul_left (D ^ 2) low]
    have scaled := Nat.mul_le_mul_left c this
    rw [mul_assoc (c + 1), Nat.succ_mul c]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hard := sampled_cipher_is_hard_to_predict (M := ((4 ^ u) ^ 2) ^ 12) (secure.mono le_rfl level)
    (le_trans (by monomial_bound two) (power (a := 25) (le_trans (by omega) (Nat.le_mul_of_pos_right _ rounds))))
    (entries.trans (Nat.le_succ_of_le (Nat.le_self_pow (by decide) _)))
    (le_trans (by monomial_bound two) ((power (a := 60) (by omega)).trans C.card_state.ge)) o
  have := @stretch (Tags C r) (State D C.K) _ _ _ _ _ _ _ _ (fun tags p => bit o (sampled C tags p)) (2 * u * 2)
    (2 * u * D ^ 2 * 15) n E (by omega)
  rw [pow_mul 2 (2 * u) 2, pow_mul 2 _ 15, pow_mul 2 (2 * u) (D ^ 2), ← four] at this
  refine this keys (stateLength ▸ inputs) (high.trans (root.trans (Nat.le_self_pow (by decide) _))) size
    (le_trans ?_ hn) hard
  rw [← pow_mul (4 ^ u), ← pow_mul (4 ^ u), ← pow_add]
  exact power (le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))

end ManyRounds
