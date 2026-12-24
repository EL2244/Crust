import Forms.KeccakLanes

/-! KECCAK-p[1600, n] of FIPS 202 on lanes of 64 bits. -/
namespace Words
open Standards Standards.Fips202

/-- The string of 25 lanes: bit `z` of lane `j` is bit `64 j + z`. -/
def string (a : Nat → BitVec 64) : Vector Bool 1600 := .ofFn fun i => (a (i / 64)).getLsbD (i % 64)

/-- Lane `j` of a string. -/
def lane (S : Vector Bool 1600) (j : Nat) : BitVec 64 := .ofNat 64 (natOfBitsLsb ((S.toList.drop (64 * j)).take 64))

/-- The 25 lanes after `n` rounds. -/
def keccakP (n : Nat) (a : Nat → BitVec 64) : List (BitVec 64) :=
  let S := KECCAK_p 1600 n (string a)
  (List.range 25).map (lane S)

theorem getLsbD_lane (S : Vector Bool 1600) {j z : Nat} (hj : j < 25) (hz : z < 64) :
    (lane S j).getLsbD z = S[64 * j + z] := by
  simp [lane, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hz, show 64 * j + z < 1600 by omega,
    -BitVec.getLsbD_eq_getElem]

theorem string_eq (a : Nat → BitVec 64) : string a = Agree.Lanes.str fun j => (a j).getLsbD := rfl

theorem length_keccakP (n a) : (keccakP n a).length = 25 := by simp [keccakP]

/-- How a form on lanes is shown equal to `keccakP`. -/
theorem eq_keccakP {n a} {l : List (BitVec 64)} (hl : l.length = 25)
    (h : Agree.Lanes.lanes l = KECCAK_p 1600 n (string a)) : l = keccakP n a := by
  refine List.ext_getElem (by rw [hl, length_keccakP]) fun j hj _ => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have hj' : j < 25 := hl ▸ hj
  simp only [keccakP, List.getElem_map, List.getElem_range]
  rw [getLsbD_lane _ hj' hz, ← h, Agree.Lanes.lanes, Agree.Lanes.getElem_str, show (64 * j + z) / 64 = j by omega,
    show (64 * j + z) % 64 = z by omega]
  simp [hj]

end Words
