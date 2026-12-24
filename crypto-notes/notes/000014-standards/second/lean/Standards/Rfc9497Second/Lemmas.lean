import Standards.Basic.Lemmas
import Standards.Rfc9380

/-! The functions of RFC 9380 do not abort on tags and messages of the lengths that RFC 9497 gives them. -/
namespace Standards.Rfc9497Second
open Rfc9380 Rfc8017

private theorem I2OSP_eq {x n : Nat} (h : x < 256 ^ n) :
    I2OSP x n = some (bytesBE (.ofNatLT x (by rw [Nat.pow_mul]; exact h))) := dif_no (Nat.not_le.2 h) ..

theorem isSome_xmd {H : Hash} {msg DST : Bytes} {n : Nat} (h₁ : n ≤ 255 * H.L) (h₂ : n ≤ 65535) (h₃ : DST.length ≤ 255)
    (h₄ : H.B + msg.length + DST.length + 4 < H.max) : (expand_message_xmd H msg DST n).isSome := by
  have := H.sizes
  have : NeZero H.L := ⟨by omega⟩
  have ell := ceilDiv_le h₁
  have key (i : {i // 2 ≤ i ∧ i ≤ ceilDiv n H.L}) := I2OSP_eq (x := i.val) (n := 1) (by omega)
  simp only [expand_message_xmd, I2OSP_eq (Nat.pow_pos (a := 256) (by omega)), I2OSP_eq (show DST.length < 256 ^ 1 by omega),
    I2OSP_eq (show n < 256 ^ 2 by omega), I2OSP_eq (show 1 < 256 ^ 1 by omega), key, Option.bind_eq_bind, Option.bind_some]
  rw [if_no (by omega), dif_no (by simp; omega)]
  simp only [List.forIn_pure_yield_eq_foldl]
  rfl

theorem isSome_xof {H : XOF} {msg DST : Bytes} {n : Nat} (h₁ : n ≤ 65535) (h₂ : DST.length ≤ 255) :
    (expand_message_xof H msg DST n).isSome := by
  simp only [expand_message_xof, I2OSP_eq (show DST.length < 256 ^ 1 by omega), I2OSP_eq (show n < 256 ^ 2 by omega)]
  rw [if_no (by omega)]; rfl

theorem isSome_encode {p : Nat} [NeZero p] {Point : Type} {S : Suite (GF p) Point} {msg DST : Bytes}
    (e : S.encoding = .hash_to_curve) (h : (S.expand_message msg DST (2 * 1 * S.L)).isSome) : (S.encode DST msg).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  simp [Suite.encode, e, hash_to_curve, hash_to_field, hu]

end Standards.Rfc9497Second
