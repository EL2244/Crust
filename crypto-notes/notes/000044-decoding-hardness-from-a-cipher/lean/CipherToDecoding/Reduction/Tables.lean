import CipherToDecoding.Programs.Cipher
import CipherToDecoding.Programs.Descriptions
import CipherToDecoding.Reduction.Steps
import Shared.Probability.Triangular

/-!
# The cipher encrypts tables of sparse vectors

To encrypt a bit, we publish a fresh plaintext and the sum of this bit with the first bit of its ciphertext
(Section 10.4). A sparse vector is encrypted by encrypting its description, and one small program undoes both steps.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Fintype

namespace Cipher
variable (E : Cipher) {I : Type}

/-- An encrypted string consists of the matrices, a plaintext for each bit, and the padded bits. -/
abbrev Encrypted (I : Type) : Type := ((Fin E.rounds → Matrix (ZMod E.n) (ZMod E.n) F2) × (I → Block E.n)) × (I → F2)

/-- The key recomputes the pad of the bit `i`. -/
def decryptBit (i : I) (z : Block E.n × E.Encrypted I) : F2 := z.2.2 i + E.encryptOn z.1 z.2.1.1 (z.2.1.2 i) 0

variable [Finite I]

/-- The encryption of a string of bits, together with its key. -/
def encryptBits (μ : Law E.Instance) (message : I → F2) : Law (Block E.n × E.Encrypted I) :=
  μ.bind fun ω => law fun P : I → Block E.n => (ω.1, (E.entries ω.2, P), fun i => message i + E.encrypt ω (P i) 0)

variable {E}

theorem decryptBit_eq {μ : Law E.Instance} {message : I → F2} {z} (hz : z ∈ (E.encryptBits μ message).support) (i : I) :
    E.decryptBit i z = message i := by
  obtain ⟨ω, -, hz⟩ := Law.mem_support_bind.1 hz
  obtain ⟨P, rfl⟩ := mem_support_law.1 hz
  simp only [decryptBit, encryptOn_entries, LinearBits.add_add_cancel_right]

theorem Bounded.programSize_decryptBit {c : ℕ} (h : E.Bounded c) (i : I) :
    ProgramSize (E.decryptBit i) (1 + 3 * (1 + cipherProgramSize c E.n)) := by
  have pad := (h.programSize_encryptOn.apply 0).comp_affine
    (f := fun z : Block E.n × E.Encrypted I => (z.1, z.2.1.1, z.2.1.2 i)) (by fun_prop)
  exact (ProgramSize.bit ((IsAffine.apply i).comp IsAffine.id.snd.snd)).add pad

end Cipher

/-- The encryptions of any two strings of feasible length are indistinguishable. -/
theorem Secure.encryptBits_hides (E : Secure) {I : ℕ → Type} [∀ s, Fintype (I s)] [Few I] (a b : ∀ s, I s → F2) :
    (fun s => ((E.cipher s).encryptBits (E.instances s) (a s)).map Prod.snd) ≋
      fun s => ((E.cipher s).encryptBits (E.instances s) (b s)).map Prod.snd := by
  have padded (a : ∀ s, I s → F2) :
      Hidden fun s => ((E.cipher s).encryptBits (E.instances s) (a s)).map Prod.snd := by
    have easy : Easy fun s (C : I s → Block (E.cipher s).n) i => a s i + C i 0 := .affine fun _ => by fun_prop
    have uniform (s) : (law fun (C : I s → Block (E.cipher s).n) i => a s i + C i 0) = unif _ :=
      law_pi_unif (X := fun i (C : Block (E.cipher s).n) => a s i + C 0) fun i =>
        (law_comp (law_apply (K := fun _ : ZMod (E.cipher s).n => F2) 0) (a s i + ·)).trans (law_add_left (a s i))
    have := (E.hidden I).map .id (easy.comp Easy.id.snd) (.of_forall fun s _ => uniform s)
    simpa only [Cipher.encryptBits, Law.bind_map, law_map] using this
  refine (padded a).alike.trans ((padded b).alike.symm.congr (fun s => ?_) fun _ => rfl)
  simp only [Cipher.encryptBits, Law.bind_map, law_map]

/-- A position in a vector of feasible length takes `T = O(s)` bits. -/
theorem Few.exists_position_length (F : ℕ → Type) [∀ s, Fintype (F s)] [hF : Few F] :
    ∃ T : ℕ → ℕ, (∀ s, Fintype.card (F s) < 2 ^ T s) ∧ Feasible (fun s => 2 ^ T s) ∧ Small T := by
  have le (s) : 2 ^ Nat.log 2 (Fintype.card (F s)) ≤ Fintype.card (F s) :=
    have := hF.nonempty s
    Nat.pow_log_le_self 2 card_ne_zero
  obtain ⟨c, hc⟩ := Few.card F
  exact ⟨fun s => Nat.log 2 (Fintype.card (F s)) + 1, fun s => Nat.lt_pow_succ_log_self one_lt_two _,
    ((Few.card F).mono le).mul (.const 2), (((Small.const c).mul .id).of_le
      (hc.mono fun s hc => (Nat.pow_le_pow_iff_right one_lt_two).1 ((le s).trans hc))).succ⟩

/-- **The cipher encrypts** any feasible table of vectors of feasible length and small weight. -/
theorem Secure.tableEncryption (E : Secure) (Name F : ℕ → Type) [∀ s, Fintype (Name s)] [∀ s, Fintype (F s)] [Few Name]
    [Few F] {W : ℕ → ℕ} (small_W : Small W) : Nonempty (TableEncryption E Name F W) := by
  obtain ⟨T, fits, wide, small_T⟩ := Few.exists_position_length F
  choose describe rebuild program sparse correct using fun s => exists_description (W s) (fits s)
  -- the string consists of the bits of all descriptions, and one more so that it is not empty
  have : Few fun s => Option (Name s × Fin (W s) × Fin (T s)) :=
    .of_card (by simp only [card_option, card_prod, card_fin]; feasible)
  refine ⟨{
    Text := fun s => (E.cipher s).Encrypted (Option (Name s × Fin (W s) × Fin (T s)))
    enc := fun s table => (E.cipher s).encryptBits (E.instances s) fun i => i.elim 0 fun i => describe s (table i.1) i.2
    dec := fun s name z => rebuild s fun j => (E.cipher s).decryptBit (some (name, j)) z
    program := ?_
    sparse := fun s _ _ => sparse s _
    correct := fun s table z hz name light => ?_
    hides := fun _ => E.encryptBits_hides _ _ }⟩
  · obtain ⟨c, bounded⟩ := E.bounded
    have small_cipher := Small.of_quasiPoly (quasiPoly_cipherProgramSize c E.poly)
    let read (s) := 1 + (W s * T s + 1) * (1 + 3 * (1 + cipherProgramSize c (E.cipher s).n))
    have small_read : Small read := by simp only [read]; small
    refine ⟨fun s => (1 + (W s + 1) * (2 * T s + 1) + 1) * (read s + 1),
      fun s => (1 + (W s + 1) * (3 * 2 ^ T s) + 1) * (read s + 1), by small, by feasible, .of_forall fun s name => ?_⟩
    exact ((program s).comp_affine IsAffine.id.fst).subst
      (ProgramSize.pi (by simp) fun j => (bounded s).programSize_decryptBit (some (name, j))).hasProgram
  · simp only [Cipher.decryptBit_eq hz, Option.elim]
    exact correct s _ light

end CipherToDecoding
