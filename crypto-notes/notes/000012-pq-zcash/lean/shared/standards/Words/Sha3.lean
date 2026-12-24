import Words.Keccak

/-! SHA3-256 of FIPS 202 on sixteen lanes. -/
namespace Words
open Standards Standards.Fips202

/-- SHA3-256 of the 128 bytes of sixteen lanes, as four lanes. -/
def sha3Sixteen (a : Nat → BitVec 64) : List (BitVec 64) :=
  let D := (SHA3_256 ((string a).toList.take 1024)).toList
  (List.range 4).map fun j => .ofNat 64 (natOfBitsLsb ((D.drop (64 * j)).take 64))

theorem word {n j z} (D : Vector Bool n) (h : 64 * j + z < n) (hz : z < 64) :
    (BitVec.ofNat 64 (natOfBitsLsb ((D.toList.drop (64 * j)).take 64))).getLsbD z = D[64 * j + z] := by
  simp [BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hz, h, -BitVec.getLsbD_eq_getElem]

theorem absorb_one {b r} (f : Vector Bool b → Vector Bool b) (hr : r < b) {P : Bits} (h : P.length = r) (r0 : 0 < r) :
    absorb f r hr P = f (.ofFn fun i => P.getD i false) := by
  have : List.finRange (P.length / r) = [⟨0, by rw [h, Nat.div_self r0]; omega⟩] :=
    List.ext_getElem (by simp [h, Nat.div_self r0]) fun i _ a => by simp at a; simp [a]
  rw [absorb, this]
  refine congrArg f (Vector.ext fun i _ => ?_)
  simp [Vector.getElem_append, block]; split <;> simp_all

/-- A message that pads to one block costs one call. -/
theorem sponge_one {b r d} (f : Vector Bool b → Vector Bool b) (hr : 0 < r ∧ r < b) (N : Bits) {P : Bits}
    (e : N ++ @pad10s1 r ⟨by omega⟩ N.length = P) (h : P.length = r) {i} (hi : i < d) (hi' : i < r) :
    (SPONGE f pad10s1 r N d hr)[i] = (f (.ofFn fun i => P.getD i false))[i] := by
  simp only [getElem_SPONGE, e, Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', Nat.repeat, absorb_one f hr.2 h hr.1]

set_option maxRecDepth 4000 in
/-- SHA3-256 of sixteen lanes is one call, on the lanes with the padding. -/
theorem sha3Sixteen_eq (a : Nat → BitVec 64) : sha3Sixteen a =
    (keccakP 24 fun i => if i < 16 then a i else if i = 16 then 0x8000000000000006 else 0).take 4 := by
  unfold sha3Sixteen keccakP
  generalize hM : (string a).toList.take 1024 = M
  have len : M.length = 1024 := by simp [← hM]
  have p : [false, true] ++ @pad10s1 (1600 - 512) ⟨by decide⟩ 1026 =
      (List.range 64).map (0x8000000000000006 : BitVec 64).getLsbD := by decide +kernel
  have e : (.ofFn fun i => (M ++ (List.range 64).map (0x8000000000000006 : BitVec 64).getLsbD).getD i false) =
      string fun i => if i < 16 then a i else if i = 16 then 0x8000000000000006 else 0 := Vector.ext fun i hi => by
    simp only [string, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_append, len]
    by_cases c : i < 1024
    · simp [c, ← hM, string, show i / 64 < 16 by omega, -BitVec.getLsbD_eq_getElem]
    by_cases d : i < 1088
    · simp [c, show i / 64 = 16 by omega, show i - 1024 < 64 by omega, show i % 64 = i - 1024 by omega, -BitVec.getLsbD_eq_getElem]
    · simp [c, show ¬ i / 64 < 16 by omega, show i / 64 ≠ 16 by omega, show ¬ i - 1024 < 64 by omega]
  have h (i : Nat) (lt : i < 256) : (SHA3_256 M)[i] = (KECCAK_p 1600 24
      (.ofFn fun i => (M ++ (List.range 64).map (0x8000000000000006 : BitVec 64).getLsbD).getD i false))[i] := by
    rw [SHA3_256, KECCAK]
    exact sponge_one _ _ _ (by rw [← p, List.length_append, len, List.append_assoc]; rfl) (by simp [len]) lt (by omega)
  rw [e] at h
  generalize SHA3_256 _ = D at *; generalize KECCAK_p 1600 24 _ = S at *
  refine List.ext_getElem (by simp) fun j hj _ => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have hj' : j < 4 := by simpa using hj
  have lt : 64 * j + z < 256 := by omega
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [getLsbD_lane _ (by omega) hz, word _ lt hz, h _ lt]

end Words
