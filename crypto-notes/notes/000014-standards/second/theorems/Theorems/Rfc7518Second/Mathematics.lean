import Standards.Rfc5116.Lemmas
import Standards.Rfc7518Second
import Standards.Rfc8018.Lemmas
import Theorems.Rfc7516Second.Mathematics

/-! # RFC 7518, second text: formats as partial equivalences, and decryption as the inverse relation -/
namespace Standards.Rfc7518Second
open Rfc7515Second Rfc7516Second Format

/-! ## 2 -/

theorem minimal_bijective : minimal.Bijective := Lawful.exact fun x => by
  refine congrArg some ((number_digits ..).trans (Nat.mod_eq_of_lt ?_))
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))

/-- No shorter string that is not empty has the same value. -/
theorem minimal_le {X : Bytes} (h : X ≠ []) : (minimal.write (number X)).length ≤ X.length := by
  have := List.length_pos_iff.2 h
  have : (number X).log2 < 8 * X.length := if e : number X = 0 then by simp [e, this] else (Nat.log2_lt e).2 (number_lt X)
  simp only [minimal, exact, Vector.length_toList]; omega

theorem unsigned_read {n X x} : (unsigned n).read X = some x ↔ X.length = n ∧ number X = x := by
  simp only [unsigned, comp, length]; split <;> simp_all [List.take_of_length_le]

theorem unsigned_iff {n X x} : (unsigned n).read X = some x ↔ x < 2 ^ (8 * n) ∧ X = (unsigned n).write x := by
  rw [unsigned_read]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨number_lt X, (digits_number X).symm⟩
  · rintro ⟨h, rfl⟩; exact ⟨Vector.length_toList, (number_digits ..).trans (Nat.mod_eq_of_lt h)⟩

/-! ## 3.1 -/

theorem Signature.named_bijective : named.Bijective := by
  have all (a) : a ∈ all := by rcases a with s | s | s | s | _ <;> (try cases s) <;> decide
  have : ∀ a ∈ Signature.all, ∀ b ∈ Signature.all, named.write a = named.write b → a = b := by decide +kernel
  exact among_bijective (fun a b => this a (all a) b (all b)) all

/-! ## 3.4 -/

/-- The number in `2 n` octets is the concatenation. -/
theorem pair_write {n R S : ℕ} (hR : R < 2 ^ (8 * n)) (hS : S < 2 ^ (8 * n)) :
    (pair n).write (R, S) = (unsigned n).write R ++ (unsigned n).write S := by
  have append (X Y : Bytes) : number (X ++ Y) = 2 ^ (8 * Y.length) * number X + number Y := by
    rw [← natOfBitsMsb_bits, bits, List.flatMap_append, natOfBitsMsb_append, ← length_bits]
    exact congrArg₂ _ (congrArg _ (natOfBitsMsb_bits X)) (natOfBitsMsb_bits Y)
  have a := unsigned_read.1 (unsigned_iff.2 ⟨hR, rfl⟩)
  have b := unsigned_read.1 (unsigned_iff.2 ⟨hS, rfl⟩)
  refine (unsigned_iff.1 (unsigned_read.2 ⟨by rw [List.length_append, a.1, b.1, two_mul], ?_⟩)).2.symm
  rw [append, a.2, b.1, b.2, pow_mul]; rfl

theorem pair_read {n X} : (pair n).read X = if X.length = 2 * n then some (number (X.take n), number (X.drop n)) else none := by
  split
  next h =>
    have a : (unsigned n).read (X.take n) = some _ := unsigned_read.2 ⟨by simp; omega, rfl⟩
    have b : (unsigned n).read (X.drop n) = some _ := unsigned_read.2 ⟨by simp; omega, rfl⟩
    rw [unsigned_iff] at a b
    have e := pair_write a.1 b.1
    rw [← a.2, ← b.2, List.take_append_drop] at e
    have lt : _ < 256 ^ n := b.1.trans_eq (pow_mul ..)
    have : (unsigned (2 * n)).read X = some (256 ^ n * number (X.take n) + number (X.drop n)) := unsigned_iff.2 ⟨by
      have := a.1
      rw [pow_mul] at this
      rw [pow_mul, two_mul, pow_add]; norm_num at this ⊢; nlinarith, e.symm⟩
    simp only [pair, comp, this, Option.bind_eq_bind, Option.bind_some]
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lt, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]; rfl
  next h => simp [pair, comp, unsigned, length, h]

/-! ## 4.1 -/

theorem Management.named_bijective : named.Bijective := by
  have all (a) : a ∈ all := by rcases a with _ | _ | _ | s | _ | (_ | s) | s | s <;> (try cases s) <;> decide
  have : ∀ a ∈ Management.all, ∀ b ∈ Management.all, named.write a = named.write b → a = b := by decide +kernel
  exact among_bijective (fun a b => this a (all a) b (all b)) all

/-- No name serves both JWS and JWE. -/
theorem names_disjoint : ∀ a ∈ Signature.all, ∀ b ∈ Management.all, Signature.named.write a ≠ Management.named.write b := by
  decide +kernel

/-- The parameters are those that RFC 7516 counts as defined. -/
theorem parameters_eq : defined = Rfc7516Second.registered ++ (Management.all.flatMap (·.parameters)).eraseDups := by
  decide +kernel

/-! ## 5.1 -/

theorem Encryption.named_bijective : named.Bijective := by
  have all (a) : a ∈ all := by rcases a with s | s <;> cases s <;> decide
  have : ∀ a ∈ Encryption.all, ∀ b ∈ Encryption.all, named.write a = named.write b → a = b := by decide +kernel
  exact among_bijective (fun a b => this a (all a) b (all b)) all

/-! ## 5.2.1 -/

theorem pkcs7_bijective : pkcs7.Bijective := Lawful.exact fun P => by
  obtain ⟨k, hk⟩ : ∃ k, 16 - P.length % 16 = k + 1 := ⟨15 - P.length % 16, by omega⟩
  simp [hk, List.replicate_succ', ← List.append_assoc]
  rw [List.append_assoc, List.take_left' rfl]

theorem CBC_PKCS7_DEC_iff {n} {cipher : Rfc8018.BlockCipher n 16} (inverse : cipher.Inverse) {X IV E P} :
    CBC_PKCS7_DEC cipher X IV E = some P ↔ E = CBC_PKCS7_ENC cipher X IV P := by
  simp only [CBC_PKCS7_DEC, CBC_PKCS7_ENC, Option.dite_none_right_eq_some, pkcs7_bijective _]
  constructor
  · rintro ⟨h, e⟩
    generalize_proofs l
    revert l; rw [← e]
    exact fun _ => (Rfc8018.encryptCBC_decryptCBC inverse ..).symm
  · rintro rfl; exact ⟨by simp [pkcs7, exact]; omega, Rfc8018.decryptCBC_encryptCBC inverse ..⟩

/-! ## 5.2.2.2 -/

/-- Decryption returns the plaintext whose encryption is the input, and refuses if there is none. -/
theorem AES_CBC_HMAC_SHA2.decrypt_iff (X : AES_CBC_HMAC_SHA2) (inverse : X.cipher.Inverse) {K IV A E T P} :
    X.decrypt K IV A E T = .ok P ↔ X.encrypt K IV A P = .ok (E, T) := by
  simp [decrypt, encrypt, eq_ok, Option.bind_eq_some_iff, CBC_PKCS7_DEC_iff inverse]; grind

/-! ## 5.3 -/

theorem GCM.decrypt_iff {s K IV A C T P} : decrypt s K IV A C T = .ok P ↔ encrypt s K IV A P = .ok (C, T) := by
  simp only [decrypt, encrypt, eq_ok, toOption_bind, toOption_ensure, toOption_require, guard_then,
    Option.ite_none_right_eq_some, Rfc5116.decryptGCM_eq_some, toOption_dite, toOption_pure, toOption_throw,
    Option.dite_none_right_eq_some, List.splitAt_eq, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨l, h, e⟩
    have := congrArg List.length e
    simp only [List.length_append, Vector.length_toList] at this
    exact ⟨h.2, by rw [← e, List.take_left' (by omega)], by rw [← e, List.drop_left' (by omega)]⟩
  · rintro ⟨h, rfl, rfl⟩; exact ⟨by simp, ⟨by simp, h⟩, List.take_append_drop ..⟩

/-! ## 6.2.1.1 -/

theorem Crv.named_bijective : named.Bijective :=
  among_bijective (by intro a b; cases a <;> cases b <;> decide +kernel) (by intro a; cases a <;> decide)

/-! ## 6.2.1.2 -/

/-- One length serves for coordinates and for private keys, and it is that of SEC 1, 2.3.5. -/
theorem Crv.lengths (c : Crv) : c.octets = Sec1.mlen c.field ∧ c.octets = ceilDiv (Sec1.clog2 c.domain.n) 8 ∧
    c.domain.n < 2 ^ (8 * c.octets) := by cases c <;> decide +kernel

/-! ## A -/

/-- The identifiers are those of the documents that define the algorithms. -/
theorem oids : Size.all.map (Signature.oid ∘ .HS) =
      [Rfc8018.id_hmacWithSHA256, Rfc8018.id_hmacWithSHA384, Rfc8018.id_hmacWithSHA512].map some ∧
    Size.all.map (Management.oid ∘ .KW) =
      [Rfc3394.id_aes128_wrap, Rfc3394.id_aes192_wrap, Rfc3394.id_aes256_wrap].map some ∧
    Size.all.map (Encryption.oid ∘ .CBC) = [Rfc8018.aes128_CBC_PAD, Rfc8018.aes192_CBC_PAD, Rfc8018.aes256_CBC_PAD] := by
  decide

end Standards.Rfc7518Second
