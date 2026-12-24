import Words.Keccak
import Standards.Fips202.Fast

/-! SHAKE256 of FIPS 202 from bytes to machine words. -/
namespace Words
open Standards Standards.Fips202 Agree

/-- The first `n` little-endian words of SHAKE256 of the bytes `m`. -/
def shake256 (n : Nat) (m : List UInt8) : List UInt64 :=
  let D := (SHAKE256 (bitsOfBytesLsb (m.map (·.toBitVec))) (8 * (8 * n))).toList
  (List.range n).map fun j => .ofNat (natOfBitsLsb ((D.drop (64 * j)).take 64))

/-- Where the padded message fills the 17 lanes `l`, it is one call of the permutation. -/
theorem shake256_one {n : Nat} (hn : n ≤ 17) {m : List UInt8} {l : List (BitVec 64)} (len : l.length = 17)
    (h : Lanes.bytes l = Keccak.pad 136 0x1f (m.map (·.toBitVec))) :
    (shake256 n m).map (·.toBitVec) = (keccakP 24 (l.getD · 0)).take n := by
  refine List.ext_getElem (by simp [shake256, length_keccakP]; omega) fun j hj _ => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have hj' : j < n := by simpa [shake256] using hj
  have := Lanes.one_block (F := KECCAK_p 1600 24) (r := 136) (by omega) (t := [true, true, true, true]) (by decide) h
    (by omega) (n := 8 * n) (i := 8 * j + z / 8) (j := z % 8) (by omega) (by omega) (by omega)
  simp only [show 8 * (8 * j + z / 8) + z % 8 = 64 * j + z by omega] at this
  simp only [shake256, keccakP, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [getLsbD_lane _ (by omega) hz, string_eq, ← Lanes.lanes, ← this, UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat,
    testBit_natOfBitsLsb]
  simp [hz, show 64 * j + z < 8 * (8 * n) by omega, SHAKE256, KECCAK]

end Words
