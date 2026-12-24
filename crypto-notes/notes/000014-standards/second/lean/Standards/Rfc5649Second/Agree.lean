import Standards.Rfc3394Second.Agree
import Standards.Rfc5649
import Standards.Rfc5649Second

/-! The two texts of RFC 5649 define the same functions, in the sense of `Rfc3394Second.Agree`. -/
namespace Standards.Rfc5649Second.Agree
open Fips197 (Combination)
open Rfc3394Second.Agree
variable {Nk Nr n : Nat} [Combination Nk Nr] (K : Vector Byte (4 * Nk))

theorem constant : Rfc5649.constant = bitsMsb 0xA65959A6#32 := rfl
theorem AIV (m h) : Rfc5649.AIV m h = bitsMsb (AIV m h) := (bitsMsb_append ..).symm

theorem concat (P : Vector (BitVec 64) n) : (P.map bitsMsb).flatten.toList = (bitsMsb (concat P)).toList := by
  induction n with
  | zero => rw [List.eq_nil_of_length_eq_zero (l := Vector.toList _) (by simp)]; rfl
  | succ n ih =>
    obtain ⟨P, x, rfl⟩ : ∃ (Q : Vector _ n) (x : _), P = Q.push x := ⟨P.pop, P[n], by ext1; simp [Vector.getElem_push]; grind⟩
    have := congrArg Vector.toList (bitsMsb_append (Rfc5649Second.concat P) x)
    simp only [Rfc5649Second.concat, Vector.map_push, Vector.flatten_push, Vector.toList_cast, Vector.toList_append, ih,
      Vector.pop_push, Vector.getElem_push_eq] at *
    exact this.symm

theorem bitsMsb_eq {w : Nat} {x y : BitVec w} : bitsMsb x = bitsMsb y ↔ x = y := ⟨bitsMsb_inj, congrArg _⟩

theorem int {w : Nat} (x : BitVec w) : int (bitsMsb x) = x.toNat := by
  simp [Standards.int, natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem zeros (s) : zeros s = bitsMsb 0 := by ext; simp

theorem LSB_eq_zero {w : Nat} (s) (W : BitVec w) (h) : Rfc3394Second.LSB s W h = 0 ↔ W.toNat % 2 ^ s = 0 := by
  simp [Rfc3394Second.LSB, ← BitVec.toNat_inj]

theorem check (A) (P : Vector (BitVec 64) n) :
    Rfc5649.checkAIV (bitsMsb A) (P.map bitsMsb) = check A P := by
  simp only [Rfc5649.checkAIV, Rfc5649Second.check, Rfc5649.constant, concat, Rfc3394Second.Agree.MSB,
    Rfc3394Second.Agree.LSB, int, zeros, ne_eq, bitsMsb_eq, LSB_eq_zero, dite_not, ite_not]
  rfl

theorem r (m) : Rfc5649.r m = if m % 8 ≠ 0 then 8 * (m / 8 + 1) else m := by
  unfold Rfc5649.r; split <;> split <;> omega

theorem octets (Q : Bytes) (i) (h : i < Q.length / 8) : first 64 (bitsOfBytesMsb (block 8 Q ⟨i, h⟩)) =
    bitsMsb (Q[8 * i] ++ Q[8 * i + 1] ++ Q[8 * i + 2] ++ Q[8 * i + 3] ++ Q[8 * i + 4] ++ Q[8 * i + 5] ++ Q[8 * i + 6] ++ Q[8 * i + 7]) := by
  have : (block 8 Q ⟨i, h⟩).toList =
      [Q[8 * i], Q[8 * i + 1], Q[8 * i + 2], Q[8 * i + 3], Q[8 * i + 4], Q[8 * i + 5], Q[8 * i + 6], Q[8 * i + 7]] :=
    List.ext_getElem (by simp; omega) fun k _ hk => by
      simp at hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | simp [block]
  apply Vector.toList_inj.1
  rw [toList_first, this, List.take_of_length_le (by simp)]
  simp only [bitsMsb_append, Vector.toList_append, bitsOfBytesMsb_cons, bitsOfBytesMsb_nil, List.append_nil, List.append_assoc]

/-- What follows the padding in the second text. -/
def wrapPadded (A : BitVec 64) (Q : Bytes) (n : Nat) (h : Q.length = 8 * n ∧ 1 ≤ n) : Vector (BitVec 64) (n + 1) :=
  let P : Vector (BitVec 64) n := .ofFn fun i =>
    let j := 8 * i.val
    Q[j] ++ Q[j + 1] ++ Q[j + 2] ++ Q[j + 3] ++ Q[j + 4] ++ Q[j + 5] ++ Q[j + 6] ++ Q[j + 7]
  if h : Q.length = 8 then
    let C := Rfc3394Second.AES K (A ++ P[0])
    #v[Rfc3394Second.MSB 64 C, Rfc3394Second.LSB 64 C].cast (by omega)
  else Rfc3394Second.wrap K P A

theorem wrap (Q h) : (Rfc5649.extendedWrap K Q h).toList = (wrap K Q h).toList.map bitsMsb := by
  have same (r r' : Nat) (e : r = r') (p p') :
      (wrapPadded K (Rfc5649Second.AIV Q.length) (Q ++ .replicate (r - Q.length) 0) (r / 8) p).toList =
        (wrapPadded K (Rfc5649Second.AIV Q.length) (Q ++ .replicate (r' - Q.length) 0) (r' / 8) p').toList := by
    subst e; rfl
  have p : (Q ++ List.replicate (Rfc5649.r Q.length - Q.length) 0).length = 8 * (Rfc5649.r Q.length / 8) ∧
      1 ≤ Rfc5649.r Q.length / 8 := by simp [r]; split <;> omega
  refine Eq.trans (b := (wrapPadded K (Rfc5649Second.AIV Q.length) _ _ p).toList.map bitsMsb) ?_ ?_
  · simp only [Rfc5649.extendedWrap, wrapPadded, octets, AIV]
    split
    · simp [append, AES, Rfc3394Second.Agree.MSB, Rfc3394Second.Agree.LSB]
    · rw [← Vector.toList_map, ← Rfc3394Second.Agree.wrap, Vector.map_ofFn]; rfl
  · rw [same _ _ (r _) _ (r _ ▸ p)]
    simp only [Rfc5649Second.wrap, wrapPadded]
    rw [apply_dite Vector.toList, apply_dite Vector.toList]; rfl

theorem byte (b : Byte) : Fips197.byte (bitsMsb b) = b := by
  revert b; decide +kernel

theorem unwrap (C : Vector _ (n + 1)) (h) : Rfc5649.extendedUnwrap K (C.map bitsMsb) h = unwrap K C h.1 := by
  simp only [Rfc5649.extendedUnwrap, Rfc5649Second.unwrap]
  split
  · have (x : BitVec 64) (e) : (#v[bitsMsb x].cast e : Vector _ n) = (#v[x].cast e).map bitsMsb := by
      subst e; simp
    simp only [Vector.getElem_map, append, AES', Rfc3394Second.Agree.MSB, Rfc3394Second.Agree.LSB, this, check,
      concat, byte]
  · simp only [registers, plaintext, check, concat, Rfc3394Second.Agree.MSB, Rfc3394Second.Agree.LSB, byte]

theorem id_aes128_wrap_pad : Rfc5649.id_aes128_wrap_pad = id_aes128_wrap_pad := rfl
theorem id_aes192_wrap_pad : Rfc5649.id_aes192_wrap_pad = id_aes192_wrap_pad := rfl
theorem id_aes256_wrap_pad : Rfc5649.id_aes256_wrap_pad = id_aes256_wrap_pad := rfl

end Standards.Rfc5649Second.Agree
