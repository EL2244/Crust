import Theorems.Sec1.Conversions
import Theorems.Sp800186.Generation

/-! Section 3.1.3.1 and SP 800-186, C.3, derive the same number from a seed of the length of a hash value. -/
namespace Standards.Sec1
open Sp800186

/-- A hash function on octet strings, applied to bit strings of the length of its output. -/
def onSeeds (H : Hash) : HASH (8 * H.L) := fun s =>
  octetsToBits (H (bytesOfBitsMsb s) (by have := H.sizes; simp; omega))

private theorem digits (D : ℕ → ℕ) {l : ℕ} (h : ∀ j, D j < 2 ^ l) (w s : ℕ) :
    ((List.range (s + 1)).map fun j => D j * 2 ^ (l * (s - j))).sum % 2 ^ (w + s * l) =
      (List.range s).foldl (fun c i => c * 2 ^ l + D (i + 1)) (D 0 % 2 ^ w) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have : ((List.range (s + 1)).map fun j => D j * 2 ^ (l * (s + 1 - j))).sum =
        2 ^ l * ((List.range (s + 1)).map fun j => D j * 2 ^ (l * (s - j))).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun j hj => ?_)
      rw [show s + 1 - j = s - j + 1 by have := List.mem_range.1 hj; omega]; ring
    rw [List.range_succ, List.map_append, List.sum_append, this, List.range_succ (n := s), List.foldl_append,
      ← List.range_succ, ← ih, show w + (s + 1) * l = l + (w + s * l) by ring, pow_add, Nat.mod_mul]
    simp [Nat.mod_eq_of_lt (h _), Nat.mul_add_div, Nat.div_eq_of_lt (h _)]; ring

private theorem expand (K : Fq) (H : Hash) (S : Vector Byte H.L) (a : K) {v w : ℕ} (hw) (hv : (clog2 K.q - 1) / (8 * H.L) = v)
    (hk : (if K.q % 2 = 0 then clog2 K.q - v * (8 * H.L) else clog2 K.q - v * (8 * H.L) - 1) = w) : selectCurve S K H a =
      (K.ofNat? (bitStringToInteger (expandSeed (onSeeds H) (octetsToBits S) v w hw))).bind (coefficient a) := by
  let D (j : ℕ) := bitStringToInteger (onSeeds H (integerToBitString _ ((octetsToInteger S + j) % 2 ^ (8 * H.L))
    (Nat.mod_lt _ (Nat.two_pow_pos _))))
  have z : bitStringToInteger (octetsToBits S) = octetsToInteger S := by
    rw [octetsToBits_eq]; exact natOfBitsMsb_bitsOfBytesMsb _
  have c := bitStringToInteger_expandSeed (onSeeds H) (octetsToBits S) v w hw
  have D0 : D 0 = bitStringToInteger (onSeeds H (octetsToBits S)) := by
    simp only [D, ← z, Nat.add_zero, Nat.mod_eq_of_lt (bitStringToInteger_lt _), integerToBitString_bitStringToInteger]
  rw [z, ← D0, ← digits D fun _ => bitStringToInteger_lt _] at c
  have step (j l : ℕ) (hl : l = H.L) (h) (k : ℕ) : (do
      let Hj ← hash H (integerToOctets ((octetsToInteger S + j : ℤ) mod 2 ^ (8 * l)) l h)
      pure (octetsToInteger Hj * 2 ^ k : ℤ)) = some ((D j * 2 ^ k : ℕ) : ℤ) := by
    subst hl
    have := H.sizes
    have e : integerToOctets _ _ h = bytesOfBitsMsb (integerToBitString _ ((octetsToInteger S + j) % 2 ^ (8 * H.L))
        (Nat.mod_lt _ (Nat.two_pow_pos _))) := octetsToInteger_injective (by
      rw [octetsToInteger_integerToOctets, ← bitsToOctets_eq, octetsToInteger_bitsToOctets]
      exact .trans (by rw [val_mod]; norm_cast) (bitStringToInteger_integerToBitString ..).symm)
    rw [e, hash, dif_yes (by simp; omega)]
    simp [D, onSeeds, bitStringToInteger, octetsToBits_eq, natOfBitsMsb_bitsOfBytesMsb, octetsToInteger]
  subst hv hk
  simp only [selectCurve, octetsToElement_eq, octetsToInteger_integerToOctets]
  have sum (f : ℕ → ℕ) (s : ℕ) : ((between 0 s).map fun x => (f x.val : ℤ)).sum = ((List.range (s + 1)).map f).sum := by
    rw [Nat.cast_list_sum, List.map_map, between, List.map_map]
    exact congrArg _ (List.ext_getElem (by simp) (by simp))
  clear_value D
  rw [funext fun x : {i // 0 ≤ i ∧ i ≤ (clog2 K.q - 1) / (8 * H.L)} => step x _ Vector.length_toList _ _]
  simp only [← Option.pure_def, List.mapM_pure, pure_bind,
    sum fun j => D j * 2 ^ (8 * H.L * ((clog2 K.q - 1) / (8 * H.L) - j))]
  refine congrArg (K.ofNat? · >>= _) ?_
  erw [val_mod, c, ← Int.natCast_mod, Int.toNat_natCast]

theorem selectCurve_prime {p} [NeZero p] [hp : GF.OddPrime p] (H : Hash) (S : Vector Byte H.L) (a : GF p) :
    selectCurve S (.prime p) H a = coefficient (K := .prime p) a (.ofNat p (primeC p (onSeeds H) (octetsToBits S))) := by
  have odd : p % 2 = 1 := hp.prime.eq_two_or_odd.resolve_left hp.two_lt.ne'
  have m : clog2 p = p.log2 + 1 := by
    have := hp.two_lt
    have h : 2 ^ p.log2 ≠ p := fun e => by
      have := (Nat.le_log2 (by omega)).2 (show 2 ^ 1 ≤ p by omega)
      rw [← Nat.sub_add_cancel this, pow_succ] at e; omega
    have := Nat.log2_self_le (NeZero.ne p); have := @Nat.lt_log2_self p
    rw [clog2, if_no (by omega), (Nat.log2_eq_iff (k := p.log2) (by omega)).2 ⟨by omega, by omega⟩]
  rw [expand (.prime p) H S a ((Nat.sub_le ..).trans (sub_mul_div_le ..)) (by rw [Fq.q, m])
    (by simp only [Fq.q, m, mul_comm _ (8 * H.L)]; exact if_no (by omega) ..)]
  exact .trans (congrArg (Option.bind · _) ((Fq.ofNat?_eq_some (K := .prime p) (a := GF.ofNat p _)).2
    (Nat.mod_eq_of_lt (primeC_lt _)).symm)) rfl

/-- Over a binary field, SEC 1 reads in the polynomial basis the string that C.3.3 reads in a normal basis. -/
theorem selectCurve_binary {m r odd} (H : Hash) (S : Vector Byte H.L) (a : GF2 m r) :
    selectCurve S (.binary m r odd) H a = coefficient (K := .binary m r odd) a
      (BitVec.ofNat m (bitStringToInteger (binaryH m (onSeeds H) (octetsToBits S)))) := by
  have even : 2 ^ m % 2 = 0 := by rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ, Nat.mul_mod_left]
  have lt := bitStringToInteger_lt (binaryH m (onSeeds H) (octetsToBits S))
  rw [expand (.binary m r odd) H S a (sub_mul_div_le m _) (by rw [Fq.q, clog2_two_pow])
    (by simp only [Fq.q, clog2_two_pow, even, mul_comm _ (8 * H.L), ite_true])]
  refine .trans (congrArg (Option.bind · _) ((Fq.ofNat?_eq_some (K := .binary m r odd) (a := BitVec.ofNat m _)).2
    (.trans ?_ (Nat.mod_eq_of_lt lt).symm))) rfl
  rw [binaryH, Vector.toList_cast]

end Standards.Sec1
