import CipherToDecoding.Cipher.Inverse
import Shared.Complexity.Circuit.Bridge
import Shared.Cryptography.Noise.Circuits

/-!
# The cipher has circuits of polynomial size

Encryption is computed from the key, the entries of the matrices and the plaintext. Decryption has the inverses of the
matrices built in, and undoes the last step by formula (2.1).
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Finset Matrix

variable {n c : ℕ}

/-! ## Circuits for the parts -/

section Parts
variable [NeZero n]

/-- A shallow map is in particular one of polynomial size. -/
theorem Shallow.hasCirc {f : Block n → Block n} (h : Shallow c f) : HasCirc f (n ^ c) := by
  obtain ⟨C, gates, size, -, eval⟩ := h
  have round (b : F2) : (if decide (b = 1) = true then 1 else 0) = b := by revert b; decide
  have toBool : IsProj fun (x : Block n) i => decide (x i = 1) := .pi fun i _ => by
    simpa only [bit_bool, round, bit_F2] using IsProj.apply (δ := fun _ : ZMod n => F2) i ()
  have ofBool : IsProj fun (x : ZMod n → Bool) i => if x i then (1 : F2) else 0 :=
    .pi fun i _ => IsProj.apply (δ := fun _ : ZMod n => Bool) i ()
  exact (ofBool.comp_circ ((MapInSize.hasCirc ⟨C, gates, size, eval⟩).comp_proj toBool)).congr fun x => by
    simp only [round]

theorem hasCirc_chi_bit (a b c : ZMod n) : HasCirc (fun u : Block n => u a + (u b + 1) * u c) 2 :=
  ((IsProj.apply (δ := fun _ : ZMod n => F2) a).hasCirc (s := 0)).op (· + ·)
    ((IsProj.apply (δ := fun _ : ZMod n => F2) b).op (fun x y => (x + 1) * y) (.apply c))

theorem hasCirc_block {X : Type} [Bits X] {f : X → Block n} {s : ℕ} (h : ∀ i, HasCirc (fun x => f x i) s) :
    HasCirc f (n * s) := by
  simpa only [ZMod.card] using HasCirc.pi_const h

theorem hasCirc_chi : HasCirc (chi : Block n → Block n) (n * 2) := hasCirc_block fun _ => hasCirc_chi_bit _ _ _

theorem hasCirc_sboxes : HasCirc (sboxes : Block n → Block n) (n * 2) := hasCirc_block fun _ => hasCirc_chi_bit _ _ _

theorem card_positions_le (G : Finset (ZMod n)) : #G ≤ n := G.card_le_univ.trans (ZMod.card n).le

/-- A product of functions of single bits. -/
theorem hasCirc_monom (G : Finset (ZMod n)) (φ : ZMod n → F2 → F2) :
    HasCirc (fun z : Block n => monom G fun p => φ p (z p)) n :=
  (HasCirc.prod_unary G φ fun p _ => (IsProj.apply (δ := fun _ : ZMod n => F2) p).hasCirc (s := 0)).mono
    (by simpa using card_positions_le G)

theorem hasCirc_chiInv : HasCirc (chiInv : Block n → Block n) (n * (n * (n + 2))) :=
  hasCirc_block fun i => (HasCirc.sum (range n) fun l _ => (hasCirc_monom (chain i l) fun _ b => b + 1).mul
    ((IsProj.apply (δ := fun _ : ZMod n => F2) (i + (2 * l : ℕ))).hasCirc (s := 0))).mono (by simp)

theorem len_block : len (Block n) = n := by rw [len_fun, len_F2, ZMod.card, mul_one]

end Parts

/-! ## Circuits for the cipher -/

/-- A bound on the circuit size of encryption and of decryption, for a cipher that is `Bounded c`. -/
def circuitSize (c n : ℕ) : ℕ := (c * n + 2) * (n ^ c + n * (n * (n + 2)) + 3 * n)

namespace Cipher
variable (E : Cipher) (ω : E.Instance)

/-- The state after `i` rounds, for matrices that need not be invertible. -/
def stateOn (K : Block E.n) (L : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) (P : Block E.n) : ℕ → Block E.n
  | 0 => P + E.roundKey 0 K
  | i + 1 =>
    if h : i < E.rounds then L ⟨i, h⟩ *ᵥ sboxes (stateOn K L P i) + E.roundKey ⟨i + 1, by omega⟩ K
    else stateOn K L P i

/-- Encryption, for matrices that need not be invertible. -/
def encryptOn (K : Block E.n) (L : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) (P : Block E.n) : Block E.n :=
  chi (E.stateOn K L P E.rounds) + E.finalKey K

theorem stateOn_succ (K : Block E.n) (L : Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) (P : Block E.n)
    (i : Fin E.rounds) : E.stateOn K L P (i + 1) = L i *ᵥ sboxes (E.stateOn K L P i) + E.roundKey i.succ K :=
  dite_eq_left i.2

theorem stateOn_entries (P : Block E.n) (i : ℕ) : E.stateOn ω.1 (E.entries ω.2) P i = E.state ω P i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [stateOn, state, ih]

theorem encryptOn_entries (P : Block E.n) : E.encryptOn ω.1 (E.entries ω.2) P = E.encrypt ω P := by
  rw [encryptOn, stateOn_entries, encrypt]

variable {E}

/-- `circuitSize` pays for the rounds and two more steps. -/
theorem Bounded.steps_le (h : E.Bounded c) {a : ℕ} (ha : a ≤ E.n ^ c + E.n * (E.n * (E.n + 2)) + 3 * E.n) :
    (E.rounds + 2) * a ≤ circuitSize c E.n :=
  Nat.mul_le_mul (Nat.add_le_add_right (h.rounds.trans (Nat.mul_le_mul_left c (Nat.log_le_self 2 _))) 2) ha

/-- One circuit of polynomial size takes the key, the matrices and the plaintext to the ciphertext. -/
theorem Bounded.hasCirc_encryptOn (h : E.Bounded c) :
    HasCirc (fun x : Block E.n × (Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × Block E.n =>
      E.encryptOn x.1 x.2.1 x.2.2) (circuitSize c E.n) := by
  let X := Block E.n × (Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × Block E.n
  have key {f} (hf : Shallow c f) : HasCirc (fun x : X => f x.1) (E.n ^ c) := hf.hasCirc.comp_proj IsProj.id.fst
  have states (i) (hi : i ≤ E.rounds) :
      HasCirc (fun x : X => E.stateOn x.1 x.2.1 x.2.2 i) ((i + 1) * (E.n ^ c + 2 * E.n * E.n + 3 * E.n)) := by
    induction i with
    | zero => exact ((IsProj.id.snd.snd.hasCirc (s := 0)).add (key (h.roundKey 0).1)).mono (by rw [len_block]; omega)
    | succ i ih =>
      have matrix : HasCirc (fun x : X => x.2.1 ⟨i, hi⟩) 0 := ((IsProj.apply _).comp IsProj.id.snd.fst).hasCirc
      refine (((ringCirc_F2.mulVec matrix (hasCirc_sboxes.comp (ih (by omega)))).add
        (key (h.roundKey (Fin.succ ⟨i, hi⟩)).1)).congr fun x => E.stateOn_succ _ _ _ ⟨i, hi⟩).mono (le_of_eq ?_)
      rw [len_block, ZMod.card]
      ring
  refine ((hasCirc_chi.comp (states _ le_rfl)).add (key h.finalKey.1)).mono
    (le_trans ?_ (h.steps_le (a := E.n ^ c + 2 * E.n * E.n + 3 * E.n) (by linarith [(E.n * E.n * E.n).zero_le])))
  rw [len_block]
  linarith [(E.n * E.n).zero_le]

/-- For given matrices, one circuit of polynomial size takes the key and the ciphertext to the plaintext. -/
theorem Bounded.hasCirc_decrypt_keyed (h : E.Bounded c) (L : E.Matrices) :
    HasCirc (fun x : Block E.n × Block E.n => E.decrypt (x.1, L) x.2) (circuitSize c E.n) := by
  have add_key {v : Block E.n × Block E.n → Block E.n} {f s} (hv : HasCirc v s) (hf : Shallow c f) :
      HasCirc (fun x => v x + f x.1) (s + E.n ^ c + E.n) :=
    (hv.add (hf.hasCirc.comp_proj IsProj.id.fst)).mono (by rw [len_block])
  have states (j i) (hi : i + j = E.rounds) :
      HasCirc (fun x : Block E.n × Block E.n => E.state (x.1, L) (E.decrypt (x.1, L) x.2) i)
        ((j + 1) * (E.n ^ c + E.n * (E.n * (E.n + 2)) + 3 * E.n)) := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i = E.rounds := hi
      exact ((hasCirc_chiInv.comp (add_key (IsProj.id.snd.hasCirc (s := 0)) h.finalKey.1)).congr
        fun x => E.state_decrypt (x.1, L) x.2).mono (by omega)
    | succ j ih =>
      have hi' : i < E.rounds := by omega
      have matrix := (IsAffine.of_additive (mulVec_add (L ⟨i, hi'⟩)⁻¹.val)).hasCirc
      have keyed := add_key (ih (i + 1) (by omega)) (h.roundKey (Fin.succ ⟨i, hi'⟩)).1
      refine ((hasCirc_sboxes.comp (matrix.comp keyed)).congr fun x => E.state_eq_of_succ (x.1, L) _ ⟨i, hi'⟩).mono ?_
      rw [len_block]
      linarith [(E.n * E.n * E.n).zero_le, Nat.le_mul_self E.n]
  refine ((add_key (states E.rounds 0 (zero_add _)) (h.roundKey 0).1).congr fun x => ?_).mono
    (le_trans (by linarith [(E.n * (E.n * (E.n + 2))).zero_le, E.n.zero_le]) (h.steps_le le_rfl))
  rw [state_zero, LinearBits.add_add_cancel_right]

theorem Bounded.hasCirc_decrypt (h : E.Bounded c) (ω : E.Instance) : HasCirc (E.decrypt ω) (circuitSize c E.n) := by
  have fixed := (h.hasCirc_decrypt_keyed ω.2).comp_proj (f := fun C => (ω.1, C)) ((IsProj.const ω.1).prodMk .id)
  exact fixed

end Cipher

end CipherToDecoding
