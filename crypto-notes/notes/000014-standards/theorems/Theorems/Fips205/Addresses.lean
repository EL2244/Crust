import Mathlib.Tactic.IntervalCases
import Theorems.Fips205.Numbers

/-! FIPS 205: addresses and the checksum of WOTS⁺. -/
namespace Standards.Fips205

/-! ## Addresses -/

theorem toByte_inj {x y n : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (e : toByte x n = toByte y n) : x = y := by
  rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy, ← toInt_toByte, e, toInt_toByte]

/-- Values that fit their words are determined by the address. -/
theorem address_inj {l t Y x y z l' t' Y' x' y' z' : ℕ} (e : address l t Y x y z = address l' t' Y' x' y' z') :
    l ≡ l' [MOD 256 ^ 4] ∧ t ≡ t' [MOD 256 ^ 12] ∧ Y ≡ Y' [MOD 256 ^ 4] ∧ x ≡ x' [MOD 256 ^ 4] ∧
      y ≡ y' [MOD 256 ^ 4] ∧ z ≡ z' [MOD 256 ^ 4] := by
  have := congrArg Vector.toList e
  simp only [toList_address] at this
  iterate 5 obtain ⟨this, _⟩ := List.append_inj' this (by simp)
  simp only [Nat.ModEq, ← toInt_toByte, Vector.toList_inj] at *
  simp [*]

/-- The tree in layer `j` has an index below `2^((d - 1 - j) h′)`. -/
theorem treeAt_lt [ParameterSet] (idx_tree : Fin (2 ^ (h - h'))) (j : ℕ) (hj : j < d) :
    treeAt idx_tree j < 2 ^ ((d - 1 - j) * h') := by
  have e : h - h' = h' * j + (d - 1 - j) * h' := by
    rw [Nat.mul_comm h', ← Nat.add_mul, Nat.add_sub_cancel' (by omega), Nat.sub_one_mul, sizes.2.2.2.2]
  rw [treeAt, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm, ← e]
  exact idx_tree.isLt

/-- There are few enough layers, trees, keys, chains, steps and nodes for their indices to fit their words. -/
theorem indices_fit [P : Parameters] : d ≤ 256 ^ 4 ∧ 2 ^ (h - h') ≤ 256 ^ 12 ∧ 2 ^ h' ≤ 256 ^ 4 ∧ len ≤ 256 ^ 4 ∧
    w ≤ 256 ^ 4 ∧ k * t ≤ 256 ^ 4 := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5⟩ := P.range
  exact ⟨h1, Nat.pow_le_pow_right (n := 2) (by omega) h2, Nat.pow_le_pow_right (n := 2) (by omega) h3, sizes.2.1,
    Nat.pow_le_pow_right (n := 2) (by omega) h4, h5⟩

/-- So do the heights in the trees. -/
theorem heights_fit [P : Parameters] : h' ≤ 32 ∧ (0 < k → a ≤ 32) :=
  ⟨P.range.2.2.2.2.2.1, fun pos => (Nat.pow_le_pow_iff_right Nat.one_lt_two).1
    ((Nat.le_mul_of_pos_left _ pos).trans P.range.2.2.2.2.2.2.2)⟩

theorem toList_c (l t Y x y z : ℕ) : (address l t Y x y z).c.toList = (toByte l 1).toList ++ (toByte t 8).toList ++
    (toByte Y 1).toList ++ (toByte x 4).toList ++ (toByte y 4).toList ++ (toByte z 4).toList := by
  have get (i : ℕ) (hi : i < 32) : (address l t Y x y z)[i] = (address l t Y x y z).toList[i]'(by simpa) := rfl
  refine Vector.toList_append.trans ?_
  simp only [Vector.toList_append]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have : i < 22 := by simpa using hi
  interval_cases i <;> simp [get, toList_address, getElem_toByte]

/-- Table 3 does on compressed addresses what Table 1 does on addresses. -/
theorem table3 (A : Address) (i : ℕ) :
    (A.setLayerAddress i).c = A.c.setLayerAddress i ∧ (A.setTreeAddress i).c = A.c.setTreeAddress i ∧
    (A.setTypeAndClear i).c = A.c.setTypeAndClear i ∧ (A.setKeyPairAddress i).c = A.c.setKeyPairAddress i ∧
    (A.setChainAddress i).c = A.c.setChainAddress i ∧ (A.setTreeHeight i).c = A.c.setTreeHeight i ∧
    (A.setHashAddress i).c = A.c.setHashAddress i ∧ (A.setTreeIndex i).c = A.c.setTreeIndex i ∧
    A.getKeyPairAddress = A.c.getKeyPairAddress ∧ A.getTreeIndex = A.c.getTreeIndex := by
  obtain ⟨l, t, Y, x, y, z, rfl⟩ := exists_address A
  have three {a b c} (X : 𝔹 a) (Y : 𝔹 b) (Z : 𝔹 c) : (X ++ Y ++ Z).toList = X.toList ++ Y.toList ++ Z.toList := by
    simp only [Vector.toList_append]
  have zero : (toByte 0 12).toList = (toByte 0 4).toList ++ ((toByte 0 4).toList ++ (toByte 0 4).toList) := by
    simp only [toList_toByte_zero]; rfl
  simp only [setLayerAddress_address, setTreeAddress_address, setTypeAndClear_address, setKeyPairAddress_address,
    setChainAddress_address, setTreeHeight_address, setHashAddress_address, setTreeIndex_address,
    getKeyPairAddress_address, getTreeIndex_address, ← Vector.toList_inj, toList_c]
  refine ⟨Eq.symm (Vector.toList_append.trans ?_), Eq.symm ((three ..).trans ?_), Eq.symm ((three ..).trans ?_),
    Eq.symm ((three ..).trans ?_), Eq.symm ((three ..).trans ?_), Eq.symm ((three ..).trans ?_),
    Eq.symm (Vector.toList_append.trans ?_), Eq.symm (Vector.toList_append.trans ?_),
    (toInt_toByte x 4).symm.trans (congrArg toInt (Vector.toList_inj.1 ?_)),
    (toInt_toByte z 4).symm.trans (congrArg toInt (Vector.toList_inj.1 ?_))⟩ <;>
  simp [toList_slice, toList_c, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, zero]

/-- Compression loses nothing if the layer and the type fit one byte and the tree eight. -/
theorem c_inj {l t Y x y z l' t' Y' x' y' z' : ℕ} (e : (address l t Y x y z).c = (address l' t' Y' x' y' z').c)
    (hl : l < 256 ^ 1 ∧ l' < 256 ^ 1) (ht : t < 256 ^ 8 ∧ t' < 256 ^ 8) (hY : Y < 256 ^ 1 ∧ Y' < 256 ^ 1) :
    address l t Y x y z = address l' t' Y' x' y' z' := by
  have := congrArg Vector.toList e
  simp only [toList_c] at this
  iterate 5 obtain ⟨this, _⟩ := List.append_inj' this (by simp)
  simp only [Vector.toList_inj] at *
  rw [toByte_inj hl.1 hl.2 ‹_›, toByte_inj ht.1 ht.2 ‹_›, toByte_inj hY.1 hY.2 ‹_›, ← Vector.toList_inj]
  simp [toList_address, *]

/-! ## The checksum -/

variable [ParameterSet] (M : 𝔹 n)

/-- The digits of the message. -/
def digit (i : Fin len₁) : ℕ := toInt M >>> (8 * n - (i + 1) * lg_w) % w

def checksum : ℕ := ∑ i, (w - 1 - digit M i)

/-- Step 3 of Algorithm 1 gives the largest checksum. -/
theorem checksum_max : checksum M ≤ len₁ * (w - 1) ∧ checksum (toByte 0 n) = len₁ * (w - 1) :=
  ⟨(Finset.sum_le_card_nsmul _ _ (w - 1) fun _ _ => Nat.sub_le ..).trans (by simp),
    by simp [checksum, digit, toInt_toByte]⟩

theorem checksum_lt : checksum M < w ^ len₂ := by
  refine (checksum_max M).1.trans_lt ?_
  rw [len₂, Nat.log2_eq_log_two, ← Nat.log_pow_left]
  exact Nat.lt_pow_succ_log_self (Nat.one_lt_two_pow (NeZero.ne _)) _

/-- `msg` is the message in base `w`, followed by the checksum in base `w`. -/
theorem wots_msg_eq : (∀ i : Fin len₁, ((wots_msg M)[i.val]'(by unfold len; omega)).val = digit M i) ∧
    ∀ j : Fin len₂, ((wots_msg M)[len₁ + j]'(by unfold len; omega)).val = checksum M / w ^ (len₂ - 1 - j) % w := by
  have sum (msg : Vector (Fin w) len₁) : (List.finRange len₁).foldl (fun c i => c + w - 1 - msg[i].val) 0 =
      ∑ i : Fin len₁, (w - 1 - msg[i].val) := by
    rw [Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
    congr; funext c i; have := msg[i].isLt; omega
  simp only [wots_msg, List.forIn_pure_yield_eq_foldl, sum]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · erw [Vector.getElem_append_left i.isLt]; exact getElem_base_2b ..
  · erw [Vector.getElem_append_right _ (Nat.le_add_right ..)]
    simp only [Fin.getElem_fin, getElem_base_2b, Nat.add_sub_cancel_left]
    change toInt (toByte (checksum M <<< _) _) >>> _ % _ = _
    generalize hs : (8 - len₂ * lg_w % 8) % 8 = s
    have e : 8 * ceilDiv (len₂ * lg_w) 8 = len₂ * lg_w + s := by unfold ceilDiv; omega
    have e' : len₂ * lg_w = (j + 1) * lg_w + lg_w * (len₂ - 1 - j) := by
      rw [Nat.mul_comm lg_w, ← Nat.add_mul]; congr 1; omega
    have := checksum_lt M
    rw [toInt_toByte, show 256 = 2 ^ 8 from rfl, ← pow_mul, e, Nat.shiftLeft_eq, pow_add, Nat.mod_eq_of_lt
      (Nat.mul_lt_mul_of_pos_right (by rwa [w, ← pow_mul, Nat.mul_comm] at this) (Nat.two_pow_pos s)),
      show len₂ * lg_w + s - (j + 1) * lg_w = s + lg_w * (len₂ - 1 - j) by omega, Nat.shiftRight_eq_div_pow, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos s), pow_mul]

end Standards.Fips205
