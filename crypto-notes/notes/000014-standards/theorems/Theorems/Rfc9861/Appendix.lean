import Theorems.Rfc9861.TurboSHAKE

/-! RFC 9861, Appendix A: the pseudocode computes the functions of sections 2 and 3. -/
namespace Standards.Rfc9861.A
open Fips202 (StateArray array get_array w)

/-- Bit `z` of a lane. -/
def bit (v : Vector Byte 8) (z : Fin (w 1600)) : Bool :=
  (v[z.val / 8]'(by have := z.isLt; simp [w] at *; omega)).getLsbD (z.val % 8)

private theorem bit_xor (u v z) : bit (u ^^^ v) z = (bit u z ^^ bit v z) := by simp [bit]

private theorem bit_chi (u v z) : bit (~~~u &&& v) z = ((bit u z ^^ 1) && bit v z) := by
  have : z.val % 8 < 8 := by omega
  show bit (Vector.zipWith (· &&& ·) (u.map (~~~ ·)) v) z = _
  simp [bit, this]

private theorem bit_ROL64 (v y z) : bit (ROL64 v y) z = bit v ((z - y) mod w 1600) := by
  have hz : z.val < 64 := z.isLt
  have get (i : Fin (w 1600)) : (BitVec.ofNat (8 * 8) (natOfBytesLE v)).getLsbD i = bit v i := by
    have hi : i.val < 64 := i.isLt
    rw [BitVec.getLsbD_ofNat, ← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]
    simp [bit, hi, show i.val / 8 < 8 by omega]
  rw [← get]
  simp only [bit, ROL64, bytesLE, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb', Nat.div_add_mod,
    BitVec.getLsbD_rotateLeft, val_mod, w, Nat.mod_lt _ (show 0 < 8 by omega), decide_true, Bool.true_and]
  by_cases h : z.val < y % 64
  · simp only [Nat.reduceMul, h, ↓reduceIte]; congr 1; show _ = ((z - y : ℤ) % 64).toNat; omega
  · simp only [Nat.reduceMul, h, hz, ↓reduceIte, decide_true, Bool.true_and]
    congr 1; show _ = ((z - y : ℤ) % 64).toNat; omega

/-- The state array that lanes stand for. -/
def toArray (a : Lanes) : StateArray 1600 := array fun x y z => bit a[x][y] z

/-! The parts of a round are the step mappings that their comments name. -/

theorem toArray_theta (a) : toArray (theta a) = Fips202.θ (toArray a) := Fips202.StateArray.ext fun x y z => by
  have : ((x : ℤ) - 1) mod 5 = (x + 4) mod 5 := by revert x; decide
  simp only [theta_eq, toArray, θ, Fips202.θ, get_array, this]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, bit_xor, bit_ROL64, Nat.cast_one]
  rfl

theorem toArray_rhoPi (a) : toArray (rhoPi a) = Fips202.π (Fips202.ρ (toArray a)) :=
  Fips202.StateArray.ext fun x y z => by
    rw [Fips202.π, get_array, Fips202.get_ρ]
    simp only [rhoPi_eq, toArray, get_array, ρπ]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    split
    next h =>
      obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := h
      exact congrArg _ ((mod_eq_iff ..).2 (by simp; decide)).symm
    next => exact bit_ROL64 ..

theorem toArray_chi (a) : toArray (chi a) = Fips202.χ (toArray a) := Fips202.StateArray.ext fun x y z => by
  simp only [chi_eq, toArray, χ, Fips202.χ, get_array]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, bit_xor, bit_chi]

/-- Round `i` is round `12 + i` of FIPS 202, so the printed constants are those of its Algorithm 6. -/
theorem toArray_Round (a) (i : Fin 12) : toArray (Round a i) = Fips202.Rnd (toArray a) (12 + i) := by
  have hRC : ∀ (i : Fin 12) z, bit RC[i] z = Fips202.RC 1600 (12 + i) z := by decide +kernel
  rw [Fips202.Rnd, ← toArray_theta, ← toArray_rhoPi, ← toArray_chi]
  refine Fips202.StateArray.ext fun x y z => ?_
  rw [Fips202.get_ι]
  simp only [Round, toArray, get_array, get_setLane, ← hRC, ← bit_xor]
  split
  next h => obtain ⟨rfl, rfl⟩ := h; rfl
  next => rfl

/-- A.1 is KECCAK-p[1600, 12], with the bits of FIPS 202 in the order of its B.1. -/
theorem KP_eq : KP = Rfc9861.KP := by
  funext s
  apply bits_injective
  rw [bits_KP, Fips202.KECCAK_p_eq]
  simp only [KP, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have idx : fromTo (12 + 2 * Fips202.l 1600 - (12 : ℕ)) (12 + 2 * Fips202.l 1600 - 1) =
      (List.finRange 12).map fun i => 12 + (i.val : ℤ) := by decide
  have start : Fips202.toStateArray (bits s) = toArray (.ofFn fun x => .ofFn fun y =>
      (slice s (8 * (x + 5 * y)) (8 * (x + 5 * y) + 8)).cast (by omega)) := Fips202.StateArray.ext fun x y z => by
    simp only [Fips202.toStateArray, toArray, get_array]
    simp only [bits, bit, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_cast, slice, getElem_first,
      List.getElem_drop, Vector.getElem_toList]
    congr 1
    · congr 1; show (64 * _ + _) / 8 = _; omega
    · show (64 * _ + _) % 8 = _; omega
  rw [idx, List.foldl_map, start, List.foldl_hom toArray (g₁ := Round) fun a i => (toArray_Round a i).symm]
  generalize List.foldl _ _ _ = a
  ext k hk
  rw [Fips202.getElem_toBitString _ ⟨k / 64 % 5, by omega⟩ ⟨k / 320, by omega⟩ ⟨k % 64, by simp [w]; omega⟩ k
    (by simp [w]; omega), toArray, get_array]
  simp only [bits, bit, Vector.getElem_ofFn, Fin.getElem_fin]
  congr 1
  · refine (Vector.getElem_flatten (xss := .ofFn fun y : Fin 5 => (Vector.ofFn fun x : Fin 5 => a[x][y]).flatten)
      (i := k / 8) (by omega)).trans ?_
    simp only [Vector.getElem_ofFn, Vector.getElem_flatten]
    have : k / 8 / (5 * 8) = k / 320 ∧ k / 8 % (5 * 8) / 8 = k / 64 % 5 ∧ k / 8 % (5 * 8) % 8 = k % 64 / 8 := by omega
    simp only [Fin.getElem_fin, this]
  · omega

theorem TurboSHAKE_eq (r c r' M D L) (hr : r + c = 200 ∧ r' + 1 = r) (hc : 0 < c) :
    TurboSHAKE r c r' M D L hr = Rfc9861.TurboSHAKE r M D L := by
  have : NeZero r := ⟨by omega⟩
  have len := length_pad r M D
  ext1 i hi
  rw [getElem_TurboSHAKE, pad_eq] at *
  simp only [TurboSHAKE, Vector.getElem_cast, getElem_squeeze, List.length_append, length_ending] at *
  rw [absorb_eq _ _ _ _ _ _ _ _ _ (Nat.zero_le _) _
    ⟨Fin.isLt (-(M.length + 1) mod r), by rw [Nat.sub_zero, Nat.add_assoc, len, Nat.mul_mod_right]⟩, KP_eq]
  simp [Nat.add_assoc]

theorem TurboSHAKE128_eq : @TurboSHAKE128 = @Rfc9861.TurboSHAKE128 := by
  funext M D L h; exact TurboSHAKE_eq _ _ _ _ _ _ _ (by omega)

theorem TurboSHAKE256_eq : @TurboSHAKE256 = @Rfc9861.TurboSHAKE256 := by
  funext M D L h; exact TurboSHAKE_eq _ _ _ _ _ _ _ (by omega)

theorem KT_eq : @KT = @Rfc9861.KT := by
  funext T cv M C L h
  have e (m : ℕ) (h : ¬ m ≤ 8192) : ceilDiv (m - 8192) 8192 = (m - 1) / 8192 := by simp only [ceilDiv]; omega
  rw [Rfc9861.KT_eq]
  unfold KT
  extract_lets S₀ S offset numBlock S'
  by_cases hS : S.length ≤ 8192
  · exact (dite_eq_left hS).trans (ite_eq_left hS).symm
  · refine (dite_eq_right hS).trans (Eq.trans ?_ (ite_eq_right hS).symm)
    extract_lets F
    split
    next F' n' hp =>
      obtain ⟨h1, h2⟩ := hop_eq @T cv S F offset numBlock (by omega)
      simp only [hp, offset, numBlock, e _ hS, Nat.zero_add] at h1 h2
      simp only [finalNode, h1, h2, F, toList_slice, List.drop_zero, List.append_assoc _ [(0x03 : Byte)]]
      rfl

theorem KT128_eq : @KT128 = @Rfc9861.KT128 := by
  funext M C L h; rw [KT128, KT_eq, TurboSHAKE128_eq, Rfc9861.KT128]

theorem KT256_eq : @KT256 = @Rfc9861.KT256 := by
  funext M C L h; rw [KT256, KT_eq, TurboSHAKE256_eq, Rfc9861.KT256]

end Standards.Rfc9861.A
