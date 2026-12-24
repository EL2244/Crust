import Words.Keccak

/-! The calls of the proof systems that end their 21 lanes with the byte 0x9f. -/
namespace Words
open Standards Standards.Fips202 Agree

/-- Such a call of the permutation is SHAKE128 of the 167 bytes before that byte. -/
theorem shake128_call {l : List (BitVec 64)} (len : l.length = 21) (last : (l.getD 20 0).extractLsb' 56 8 = 0x9f)
    {i : Nat} (hi : i < 1344) :
    (SHAKE128 (bitsOfBytesLsb ((Lanes.bytes l).take 167)) 1344)[i] = (KECCAK_p 1600 24 (string (l.getD · 0)))[i] := by
  have n : (Lanes.bytes l).length = 168 := by rw [Lanes.length_bytes, len]
  have e : Lanes.bytes l = Keccak.pad 168 0x1f ((Lanes.bytes l).take 167) := by
    have : (Lanes.bytes l)[167] = 0x9f := BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [List.getElem_eq_getD 0, Lanes.getD_bytes _ _ hj, ← last]; simp [hj]
    rw [Keccak.pad, List.length_take, n, if_pos (by decide), show (0x1f ||| 0x80 : Byte) = 0x9f by decide, ← this,
      List.take_append_getElem, List.take_of_length_le (by omega)]
  have := Lanes.one_block (F := KECCAK_p 1600 24) (r := 168) (by omega) (t := [true, true, true, true]) (by decide) e
    (by omega) (n := 168) (i := i / 8) (j := i % 8) (by omega) (by omega) (by omega)
  simp only [Nat.div_add_mod] at this
  exact this

end Words
