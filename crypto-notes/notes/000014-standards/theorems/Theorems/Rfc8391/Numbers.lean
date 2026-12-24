import Mathlib.Analysis.SpecialFunctions.Log.Base
import Standards.Rfc8391.Lemmas
import Theorems.Basic

/-! RFC 8391: the notation, the checksum, the ranges of the parameters and the tables. -/
namespace Standards.Rfc8391

/-- 2.5: the layout that the three figures show. -/
theorem Address.layout (layer type a b c keyAndMask : BitVec 32) (tree : BitVec 64) (A : Address) :
    let A := ((A.setLayerAddress layer).setTreeAddress tree).setType type
    let bytes := bytesBE (n := 4) layer ++ bytesBE (n := 8) tree ++ bytesBE (n := 4) type ++ bytesBE (n := 4) a ++
      bytesBE (n := 4) b ++ bytesBE (n := 4) c ++ bytesBE (n := 4) keyAndMask
    ((((A.setOTSAddress a).setChainAddress b).setHashAddress c).setKeyAndMask keyAndMask).bytes = bytes ∧
    ((((A.setLTreeAddress a).setTreeHeight b).setTreeIndex c).setKeyAndMask keyAndMask).bytes = bytes := by
  have e : (bytesBE (n := 8) tree).toList =
      (bytesBE (n := 4) (tree.extractLsb' 32 32)).toList ++ (bytesBE (n := 4) (tree.extractLsb' 0 32)).toList := by
    refine bitsOfBytesMsb_inj ?_
    rw [bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE, bitsOfBytesMsb_bytesBE, bitsOfBytesMsb_bytesBE,
      ← Vector.toList_append, ← bitsMsb_append]
    congr 2; ext i hi; simp; grind
  have w (x : Vector (BitVec 32) 8) : x = #v[x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]] := by
    ext1 i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  constructor <;> rw [← Vector.toList_inj, bytes, w (Address.word _)] <;> simp only [Vector.toList_append, e] <;>
    simp [Vector.toList, set, setLayerAddress, setTreeAddress, setType, setKeyAndMask, setOTSAddress, setChainAddress,
      setHashAddress, setLTreeAddress, setTreeHeight, setTreeIndex]

theorem example_base_w : base_w [0x12, 0x34] 16 4 (by decide) = #v[1, 2, 3, 4] ∧
    base_w [0x12, 0x34] 16 3 (by decide) = #v[1, 2, 3] ∧ base_w [0x12, 0x34] 16 2 (by decide) = #v[1, 2] := by
  decide +kernel

theorem lg_real (w : ℕ) [Winternitz w] : (lg w : ℝ) = Real.logb 2 w := by
  conv_rhs => rw [← two_pow_lg w]
  simp [Real.logb_pow]

/-- 3.1.1: the formulas over the real numbers. -/
theorem len_real (n w : ℕ) [Winternitz w] :
    len_1 n w = ⌈8 * n / Real.logb 2 w⌉₊ ∧
    len_2 n w = ⌊Real.logb 2 (len_1 n w * (w - 1)) / Real.logb 2 w⌋₊ + 1 := by
  have : 1 ≤ w := Nat.pos_of_neZero w
  rw [← lg_real, len_2, Nat.floor_div_natCast, Nat.log2_eq_log_two, ← Real.natFloor_logb_natCast]
  refine ⟨?_, by push_cast [this]; rfl⟩
  have e : 8 * n = len_1 n w * lg w := by
    rcases lg_w w with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [len_1, ceilDiv, e] <;> omega
  have : (8 * n : ℝ) = len_1 n w * lg w := by exact_mod_cast e
  rw [this, mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne _), Nat.ceil_natCast]

private theorem le_of_digits {b k x y : ℕ} (hx : x < b ^ k) (h : ∀ i < k, x / b ^ i % b ≤ y / b ^ i % b) :
    x ≤ y := by
  induction k generalizing x y with
  | zero => simp at hx; omega
  | succ k ih =>
    have := ih (x := x / b) (y := y / b) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx)) fun i hi => by
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1) (by omega)
    have := Nat.mul_le_mul_left b this
    have := h 0 (by omega)
    have := Nat.div_add_mod x b; have := Nat.div_add_mod y b
    simp at *; omega

/-- 3.1.5: what the checksum is for. No signature on another message is reached by going on along the chains. -/
theorem baseWithChecksum_antichain [WOTS] {M M' : 𝔹 n}
    (h : ∀ i (hi : i < len), (baseWithChecksum M)[i] ≤ (baseWithChecksum M')[i]) : M = M' := by
  obtain ⟨a, ha, ca⟩ := baseWithChecksum_eq (M := M)
  obtain ⟨b, hb, cb⟩ := baseWithChecksum_eq (M := M')
  simp only [pow_mul, two_pow_lg] at ha hb ca cb
  have le (i : Fin _) : a[i].val ≤ b[i].val := by
    simpa [(ha i i.isLt).1, (hb i i.isLt).1] using h i (Nat.lt_add_right _ i.isLt)
  have sum : checksum a ≤ checksum b := le_of_digits (by simpa [pow_mul, two_pow_lg] using checksum_lt a) fun i hi => by
    have := h (len_1 n w + (len_2 n w - 1 - i)) (Nat.add_lt_add_left (by omega) _)
    rwa [Fin.le_def, ca _ (by omega), cb _ (by omega), show len_2 n w - 1 - (len_2 n w - 1 - i) = i by omega] at this
  rw [checksum_eq, checksum_eq, ← Fin.sum_univ_def, ← Fin.sum_univ_def] at sum
  have anti (i : Fin _) : w - 1 - b[i].val ≤ w - 1 - a[i].val := Nat.sub_le_sub_left (le i) _
  have eq (i : Fin _) : a[i].val = b[i].val := by
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => anti i).1
      (le_antisymm (Finset.sum_le_sum fun i _ => anti i) sum) i (Finset.mem_univ i)
    have := a[i].isLt; have := b[i].isLt; omega
  have lt (X : 𝔹 n) : natOfBytesBE X < w ^ len_1 n w := by
    have : w ^ len_1 n w = 2 ^ (8 * n) := by rw [← len_1_mul, pow_mul, two_pow_lg]
    rw [this, ← toByte_toInt X, natOfBytesBE_toByte]; exact (toInt X).isLt
  have digits (i) (hi : i < len_1 n w) : natOfBytesBE M / w ^ i % w = natOfBytesBE M' / w ^ i % w := by
    have := eq ⟨len_1 n w - 1 - i, by omega⟩
    rwa [Fin.getElem_fin, Fin.getElem_fin, (ha _ _).2, (hb _ _).2,
      show len_1 n w - 1 - (len_1 n w - 1 - i) = i by omega] at this
  rw [← bytesBE_toInt M, ← bytesBE_toInt M', toInt, toInt,
    le_antisymm (le_of_digits (lt M) fun i hi => (digits i hi).le) (le_of_digits (lt M') fun i hi => (digits i hi).ge)]

/-- 3.1.1: the values that `n` can have. -/
theorem WOTS.exists_iff (n w : ℕ) [Winternitz w] : (∃ P : WOTS, P.n = n ∧ P.w = w) ↔
    0 < n ∧ len_1 n w + len_2 n w ≤ 2 ^ 32 ∧ ¬ 8 ∣ len_2 n w * lg w := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨P, hn, hw⟩ => by subst hn hw; exact P.range, fun h => ⟨⟨n, w, fun K _ => K, fun K _ => K, h⟩, rfl, rfl⟩⟩

/-- 3.1.1: the reason for the condition of erratum 8534. With `n = 16` and `w = 4` the shift is by 8 bits, and
a checksum other than 0 does not fit into its one byte. -/
theorem shift_by_eight (csum : ℕ) :
    csum <<< (8 - len_2 16 4 * lg 4 % 8) < 2 ^ (8 * ceilDiv (len_2 16 4 * lg 4) 8) ↔ csum = 0 := by
  show csum <<< 8 < 2 ^ 8 ↔ _
  rw [Nat.shiftLeft_eq]; omega

/-- 3.1.5: 32 bits hold the checksum, also after the shift. -/
theorem checksum_word : ∀ P ∈ WOTS.registry.map (·.2), ∀ msg,
    @checksum P msg <<< (8 - len_2 P.n P.w * lg P.w % 8) < 2 ^ 32 := fun P hP msg =>
  (checksum_fits msg).trans_le (Nat.pow_le_pow_right (by omega) (by clear msg; revert P; decide))

/-- 4.1.2: the values that `n` can have. -/
theorem Functions.exists_iff (W : WOTS) : (∃ P : Functions, P.toWOTS = W) ↔ 8 ≤ W.n :=
  ⟨fun ⟨P, e⟩ => e ▸ P.size, fun h => ⟨@Functions.mk W (fun K _ => K) (fun _ => True) (fun _ _ _ => 0) h, rfl⟩⟩

/-- 4.1.1, 4.2.1: the values that `h` and `d` can have. -/
theorem exists_height_iff (h d : ℕ) : ((∃ P : XMSS, P.h = h) ↔ h ≤ 32) ∧ (Height h ↔ h ≤ 32) ∧
    ((∃ P : XMSSMT, P.h = h ∧ P.d = d) ↔ 0 < h ∧ h ≤ 64 ∧ d ∣ h ∧ h / d ≤ 32) :=
  ⟨⟨fun ⟨P, e⟩ => e ▸ P.height, fun e => ⟨{SHA2_256 with h, OID := 0, height := e}, rfl⟩⟩, ⟨fun ⟨e⟩ => e, fun e => ⟨e⟩⟩,
    fun ⟨P, e, e'⟩ => e ▸ e' ▸ P.layers, fun e => ⟨{SHA2_256 with h, d, OID := 0, layers := e}, rfl, rfl⟩⟩

/-- 4.2.4: the choice of bits as printed leaves `idx_tree` as it is. -/
theorem mostSignificant_all (ℓ : ℕ) (x : BitVec 64) : mostSignificant ℓ ℓ x = x := by simp [mostSignificant]

/-- The two parts of an `ℓ`-bit number. -/
theorem significant_parts (k ℓ : ℕ) (x : BitVec 64) :
    (mostSignificant k ℓ x).toNat * 2 ^ (ℓ - k) + leastSignificant (ℓ - k) x = x.toNat := by
  have : (leastSignificant (ℓ - k) x).val = x.toNat % 2 ^ (ℓ - k) := by
    rw [leastSignificant, val_mod]; norm_cast
  rw [this, mostSignificant, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_add_mod']

/-- 5.1: a message fits if the input of SHA-2 is within the limits of FIPS 180-4, which are in bits. -/
theorem fits_iff (ℓ : ℕ) : (SHA2_256.fits ℓ ↔ 8 * (32 + 3 * 32 + ℓ) < 2 ^ 64) ∧
    (SHA2_512.fits ℓ ↔ 8 * (64 + 3 * 64 + ℓ) < 2 ^ 128) ∧ SHAKE_256.fits ℓ ∧ SHAKE_512.fits ℓ := by
  simp only [fits, and_true]; omega

/-- 5.1: the padding keeps the inputs of the four functions apart. -/
theorem padding_separates {i j y hi hj} {X Y : Bytes} (h : (toByte i y hi).toList ++ X = (toByte j y hj).toList ++ Y) :
    i = j := toByte_inj (Vector.toList_inj.1 (List.append_inj h (by simp)).1)

theorem table1 : WOTS.registry.map (fun (_, P) => (P.n, P.w, @len P)) =
    [(32, 16, 67), (64, 16, 131), (32, 16, 67), (64, 16, 131)] := by decide

theorem table2 : XMSS.registry.map (fun P : XMSS => (n, w, len, P.h)) =
    let n32 := [(32, 16, 67, 10), (32, 16, 67, 16), (32, 16, 67, 20)]
    let n64 := [(64, 16, 131, 10), (64, 16, 131, 16), (64, 16, 131, 20)]
    n32 ++ n64 ++ n32 ++ n64 := by decide

theorem table3 (Sig : ∀ P, @XMSS.Signature P) : XMSS.registry.map (fun P => (Sig P).toList.length) =
    [2500, 2692, 2820, 9092, 9476, 9732, 2500, 2692, 2820, 9092, 9476, 9732] := by
  simp only [Vector.length_toList]; decide

theorem table4 : XMSSMT.registry.map (fun P : XMSSMT => (n, w, len, P.h, P.d)) =
    let hd := [(20, 2), (20, 4), (40, 2), (40, 4), (40, 8), (60, 3), (60, 6), (60, 12)]
    let n32 := hd.map fun x => (32, 16, 67, x)
    let n64 := hd.map fun x => (64, 16, 131, x)
    n32 ++ n64 ++ n32 ++ n64 := by decide

theorem table5 (Sig : ∀ P, @XMSSMT.Signature P) : XMSSMT.registry.map (fun P => (Sig P).toList.length) =
    let n32 := [4963, 9251, 5605, 9893, 18469, 8392, 14824, 27688]
    let n64 := [18115, 34883, 19397, 36165, 69701, 29064, 54216, 104520]
    n32 ++ n64 ++ n32 ++ n64 := by
  simp only [Vector.length_toList]; decide

/-- Table 2, Table 4, B.2: the functions of each parameter set, and its WOTS+ parameter set. -/
theorem families :
    XMSS.registry.map (·.toFunctions) = [SHA2_256, SHA2_512, SHAKE_256, SHAKE_512].flatMap (.replicate 3) ∧
    XMSSMT.registry.map (·.toFunctions) = [SHA2_256, SHA2_512, SHAKE_256, SHAKE_512].flatMap (.replicate 8) ∧
    XMSS.registry.map (·.toWOTS) = WOTS.registry.flatMap (.replicate 3 ·.2) := ⟨rfl, rfl, rfl⟩

/-- Tables 6 to 8, and the enumerations of the appendices. -/
theorem identifiers : WOTS.registry.map (·.1.toNat) = .range' 1 4 ∧ XMSS.registry.map (·.OID.toNat) = .range' 1 12 ∧
    XMSSMT.registry.map (·.OID.toNat) = .range' 1 32 := by decide

/-- C.2: the lengths of the index, of a reduced signature and of the array of these. -/
theorem xdr_lengths : XMSSMT.registry.map (fun P : XMSSMT => (ceilDiv P.h 8, len + P.h / P.d, P.d)) =
    let n32 := [(3, 77, 2), (3, 72, 4), (5, 87, 2), (5, 77, 4), (5, 72, 8), (8, 87, 3), (8, 77, 6), (8, 72, 12)]
    let n64 := [(3, 141, 2), (3, 136, 4), (5, 151, 2), (5, 141, 4), (5, 136, 8), (8, 151, 3), (8, 141, 6), (8, 136, 12)]
    n32 ++ n64 ++ n32 ++ n64 := by decide

end Standards.Rfc8391
