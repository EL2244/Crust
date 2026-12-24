import Proof.Program.Words
/-! # From the terms of note 000002 to those of note 000014 -/
namespace HashToGroup.Program
open Standards HashToGroup.Code NistP Isa NistP.Shell
open Rfc8017 (OS2IP I2OSP)

variable {p m a b c : ℕ} [NeZero p] (e : m = p)

theorem mask_of {w : W} {P Q : Prop} [Decidable Q] (h : Mask w P) (e : P ↔ Q) : w = mask Q := by
  by_cases q : Q <;> simp only [q, decide_true, decide_false]
  exacts [ones_of (h.1 (e.2 q)), zero_of (h.2 (mt e.1 q))]

theorem beNat_words : ∀ b : Standards.Bytes, beNat (bytes (words b)) = OS2IP b
  | [] => rfl
  | x :: b => by
    have := x.isLt
    rw [Rfc8017.OS2IP_cons, ← beNat_words b]
    simp [words, bytes, beNat_cons, Nat.mod_eq_of_lt this]

theorem from_bytes_of {x : List W} {L n : ℕ} (h : IsBytes (sub x 0 L) → n = beNat (bytes (sub x 0 L))) (b)
    (hb : sub x 0 L = words b) : n = OS2IP b := by
  rw [hb, beNat_words] at h; exact h (isBytes_words b)

theorem to_bytes_of {y : List W} {L n : ℕ} {z} (h : IsBytes (sub y 0 L) ∧ Sel True (bytes (sub y 0 L)) (beBytes L n) z) (b)
    (hb : I2OSP n L = some b) : sub y 0 L = words b.toList := by
  obtain rfl := Rfc8017.I2OSP_eq_some.1 hb
  rw [← words_octets h.1, Rfc8017.OS2IP_inj (X := octets _) (Y := b.toList) (by simp)]
  rw [← beNat_words, words_octets h.1, h.2.1 trivial, beNat_beBytes (by simpa using Rfc8017.OS2IP_lt b.toList)]

theorem mask_top {w : W} (h : w = mask true) : Mask w True := h ▸ Mask.top

include e

theorem gf_eq (h : (a : ZMod m) = b) : GF.ofNat p a = .ofNat p b := by
  subst e; exact GF.toZMod_injective (by simpa using h)
theorem gf_mul (h : (a : ZMod m) = b * c) : GF.ofNat p a = .ofNat p b * .ofNat p c := by
  subst e; exact GF.toZMod_injective (by simpa [GF.toZMod_mul] using h)
theorem gf_sqr (h : (a : ZMod m) = b ^ 2) : GF.ofNat p a = .ofNat p b ^ 2 := by
  subst e; exact GF.toZMod_injective (by simpa [GF.toZMod_pow] using h)
theorem gf_add (h : (a : ZMod m) = b + c) : GF.ofNat p a = .ofNat p b + .ofNat p c := by
  subst e; exact GF.toZMod_injective (by simpa [GF.toZMod_add] using h)
theorem gf_sub (h : (a : ZMod m) = b - c) : GF.ofNat p a = .ofNat p b - .ofNat p c := by
  subst e; exact GF.toZMod_injective (by simpa [GF.toZMod_sub] using h)
theorem gf_zero : (a : ZMod m) = 0 ↔ GF.ofNat p a = 0 := by
  subst e; rw [← GF.toZMod_injective.eq_iff, GF.toZMod_ofNat, show (0 : GF m) = .ofNat m 0 from rfl]; simp

theorem isNum_of {w : List W} {v : GF p} (h : wv w < m) (g : GF.ofNat p (wv w) = v) : IsNum w v := by
  subst e g; exact (Nat.mod_eq_of_lt h).symm

end HashToGroup.Program
